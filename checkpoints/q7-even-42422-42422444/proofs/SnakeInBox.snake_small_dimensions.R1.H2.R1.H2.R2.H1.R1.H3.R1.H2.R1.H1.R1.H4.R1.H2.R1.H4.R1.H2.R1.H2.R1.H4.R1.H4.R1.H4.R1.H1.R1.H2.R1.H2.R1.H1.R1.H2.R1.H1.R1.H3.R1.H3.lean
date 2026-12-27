import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s43555 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 98967321215016) (lf 53328528777233) (lf 53328528777233)) (node (lf 1417373) (lf 123159530176596) (lf 1417373) (lf 1417373)) (node (lf 23623114784) (lf 6272559594774731063308) (lf 23623114784) (lf 23623114784))) (node (node (lf 756683911430455428) (lf 3424615) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 8053899336) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857656139946) (lf 7231844334202947633172) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715081) (lf 11543863340) (lf 10805715081) (lf 10805715081)) (node (lf 11068532859376786292748) (lf 12080578612) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 1144031961552978006) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 972881983854592032) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 128652189565034) (lf 14563942549) (lf 14563942549)) (node (lf 12550856883) (lf 1144014369366786102) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708356) (lf 6493884492663606050824) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293453) (lf 7674728344649111994430) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866527) (lf 125358956118106) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 22542605918217) (lf 7896125292435443646508) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477220814650114056) (lf 963882478497087564) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856929895) (lf 972862191973908502) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 12483387450) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 963869284357554228) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 128650914381926) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 7305703376888051138596) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 774704905868115996) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405351) (lf 8855355991966666555450) (lf 3691405351) (lf 3691405351)) (node (lf 135804250415303) (lf 5903651732698609958920) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195163) (lf 1071975471858434118) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 55528357437477) (lf 963862687287787560) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 139653278580836) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 7305658327697637818380) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 11342749833) (lf 8412697176895033917484) (lf 11342749833) (lf 11342749833)) (node (lf 129207314800843) (lf 963886875335639124) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735759) (lf 7453340372176197894166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 14630871130) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 7822257256844736544822) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 118756652048396) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007707) (lf 7453340380972290916390) (lf 1007707) (lf 1007707))) (node (node (lf 1279039888305635340) (lf 139648446742556) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855784546461073558) (lf 9371954898024021098554) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558312547387064394) (lf 7010510420318724866056) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3227941))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 810742498980167724) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289283) (lf 1026937269984591944) (lf 117111747289283) (lf 117111747289283)) (node (lf 1966248) (lf 972886380558991372) (lf 1966248) (lf 1966248))) (node (node (lf 7600842271574581133446) (lf 9060286475) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 7896026217641687826484) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124496039062568972) (lf 1144030862041350228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194321) (lf 972867689800564762) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279781031942) (lf 1138808) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 100062403821622) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 936853183950094398) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 7305793452179133595690) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 8634103132980131954716) (lf 4228128799) (lf 4228128799)) (node (lf 11585104751532957909034) (lf 15704342600) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114603679) (lf 8781442887394336833544) (lf 17114603679) (lf 17114603679)) (lf 3178801)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 1297089471455674384) (lf 102265856147496) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 69823216705591) (lf 131955623329876) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272225) (lf 7305577262904345001996) (lf 15101272225) (lf 15101272225))) (node (node (lf 614411) (lf 3391851) (lf 614411) (lf 614411)) (node (lf 96218610196643) (lf 123156845821996) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768159698950) (lf 1144042956669141064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194667) (lf 7305649324896429572116) (lf 7584194667) (lf 7584194667))) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 963869282075738164) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 9371999951612480929882) (lf 1712335) (lf 1712335)) (node (lf 2023635) (lf 972885282389524512) (lf 2023635) (lf 2023635))) (node (node (lf 972865490509791368) (lf 139647305891960) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824083) (lf 12482838586) (lf 12550824083) (lf 12550824083)) (node (lf 118761551593620) (lf 7674476113383164837896) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260687) (lf 972886383914434622) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3457353) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 918826688061177896) (lf 15235063971) (lf 15235063971)) (node (lf 1144019321196298414) (lf 14630715482) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1053967672365564066) (lf 7674539165976971395084) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670245) (lf 8855355984270085161004) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 1008918474770874444) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 6272631657866327261206) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 1105992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1026919679140855860) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1080992561483350122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 8781505953182282924068) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 102265050841116) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691307031) (lf 8634031091878768312378) (lf 3691307031) (lf 3691307031)) (node (lf 14430134423) (lf 7231844327605877866504) (lf 14430134423) (lf 14430134423)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 1008898683561574440) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 17046683750) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 972870987395973132) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8634103141776224976940) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 9371927890719907987540) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144046262788374734) (lf 7305793441184017317910) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295474325) (lf 15301927012) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672361) (lf 112162400469046) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 891797396467007514) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7674737338654227218470) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397517) (lf 85769960620060) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107989974220062870) (lf 1144016568390041658) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698569931) (lf 7674593206973476683784) (lf 14698569931) (lf 14698569931)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 8043600165833586163756) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1144030862041055304) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930564976683) (lf 8781587004781436207116) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473613) (lf 981870490002604060) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695816810634) (lf 8633913994989921583156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1008923971121053782) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 7231979445490303877146) (lf 974965) (lf 974965))) (node (node (lf 14429708439) (lf 1026932874555457612) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 918834387595395126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569875) (lf 118760410144836) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7231979457584931782704) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1144000075715624988) (lf 10805829787) (lf 10805829787)) (node (lf 12819325099) (lf 116561923440716) (lf 12819325099) (lf 12819325099)) (node (lf 17114554575) (lf 972881982243979272) (lf 17114554575) (lf 17114554575)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 11274879016) (lf 10805813393) (lf 10805813393)) (node (lf 11732696719070832541742) (lf 123159664394326) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3211631) (lf 1663115) (lf 1663115)) (node (lf 6715398561535624495238) (lf 131952938975276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 8412670172889455689804) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584194661) (lf 8781505944386189901844) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 981883684142137396) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 7896125296833490157620) (lf 11879686309) (lf 11879686309)) (node (lf 16040714443) (lf 123153356210272) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 6494001601647080685604) (lf 1728691) (lf 1728691))) (node (node (lf 118757994430600) (lf 7895963154052764991516) (lf 118757994430600) (lf 118757994430600)) (node (lf 3557187605) (lf 123157785346106) (lf 3557187605) (lf 3557187605)) (node (lf 12618104419007622332438) (lf 5903624711100845686792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227925) (lf 1071975471321563198) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 8633995053186144632872) (lf 12013887651) (lf 12013887651)) (node (lf 9371806279240076607646) (lf 128657893703776) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 59930162274341) (lf 7010483400919983849484) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121824421) (lf 8412670155297269645356) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455107) (lf 1080976068271980620) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291503) (lf 6494001593950499291158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465157) (lf 13691347020) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702699) (lf 8855491096656953032756) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 738665113934135304) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986667575) (lf 6494019617145101828134) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 116558702215196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 65425170161703) (lf 8265105217603160948794) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 8781370829800298774536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 1053934679835361320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530236715075) (lf 16107110512) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208364209366475784230) (lf 972874285930905612) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1433739) (lf 3539325) (lf 1433739) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 1080958476085936172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1053958868151615572) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788145326) (lf 6051252716781923729434) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108525670533) (lf 835595) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795126800) (lf 123157516910646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 936838890701586468) (lf 6107619411) (lf 6107619411)) (node (lf 17114783983) (lf 972891879862042662) (lf 17114783983) (lf 17114783983))) (node (node (lf 10537361549) (lf 9371864809538799108124) (lf 10537361549) (lf 10537361549)) (node (lf 8120623145) (lf 1144016568390189114) (lf 8120623145) (lf 8120623145)) (node (lf 15101288663) (lf 7305676339897124077576) (lf 15101288663) (lf 15101288663)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 102266124582956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 954875284410613892) (lf 1144031961552699464) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 109412288176133265261609034) (lf 7010456383720266088468) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957257) (lf 11275395112) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 116560312827956) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 8634103164865969160278) (lf 114362968260748) (lf 114362968260748)) (node (lf 1007735) (lf 972885281986871322) (lf 1007735) (lf 1007735))) (node (node (lf 7896026205551422750854) (lf 116557561659476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 954863184614424630) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 118761215451216) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211529) (lf 7674728336952530599984) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 94569274638376) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 125358016593996) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465285902542) (lf 972886380290555912) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 1008894837821505680) (lf 119858042454056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015911309487) (lf 131955757547606) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806307) (lf 972859992279531532) (lf 6778806307) (lf 6778806307))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 819750800901554310) (lf 1053936877918814252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 972888580119150612) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 918833288083767348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1144037459111116896) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 7010528450110397169700) (lf 958549) (lf 958549))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170901) (lf 12483231802) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748119) (lf 7231799291609604079624) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 972891881875308612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902627) (lf 954855488033030184) (lf 29139809902627) (lf 29139809902627)) (node (lf 5033746499) (lf 15301656676) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 972865489837752332) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 253963) (lf 3449251) (lf 253963) (lf 253963)) (node (lf 11879653543) (lf 954857687056285740) (lf 11879653543) (lf 11879653543)) (node (lf 129206375243971) (lf 1053954471044661324) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 972868789043773462) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981059645083369476) (lf 14228217940) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11745452199) (lf 9372026952319524274228) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 738667312957390860) (lf 132505178579089) (lf 132505178579089)) (node (lf 139654554370230) (lf 972874287675736102) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 18143888236557) (lf 10469818396) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 8265123232001670463546) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 7305649318299359805448) (lf 15101272277) (lf 15101272277)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130211) (lf 7527082324569524437036) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042054213) (lf 1053954470104891464) (lf 55531042054213) (lf 55531042054213)) (node (lf 1966308) (lf 7305793435686459179020) (lf 1966308) (lf 1966308))) (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 9371999926323713490988) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 8855491114249139077204) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7305631313796454940698) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 16107233392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 118758665314346) (lf 14430150867) (lf 14430150867)) (node (lf 140204243271870) (lf 972874287944171562) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720662262378037388) (lf 8634040082585348653084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 171531867439144) (lf 14630469704) (lf 171531867439144) (lf 171531867439144)) (node (lf 15101255887) (lf 7305703361494888349704) (lf 15101255887) (lf 15101255887)) (lf 3326251))) (node (node (node (lf 9740205152082650513412) (lf 3506533) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 56628003282983) (lf 8855274919476792344620) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026937276964839556) (lf 123153356161096) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407411962059) (lf 972862191839690772) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 92368305700904) (lf 9731940489) (lf 9731940489)) (node (lf 59926403964965) (lf 125356405981236) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 117655798071382) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 972867690203217952) (lf 1007715) (lf 1007715))) (node (node (lf 10805764233) (lf 123154631426144) (lf 10805764233) (lf 10805764233)) (node (lf 12282405043) (lf 1026920777444524086) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 5903588682303826657288) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 972888581998198832) (lf 3326217) (lf 3326217))) (node (node (lf 1302679) (lf 7895981175048344272936) (lf 1302679) (lf 1302679)) (node (lf 1532077) (lf 13691191372) (lf 1532077) (lf 1532077)) (node (lf 1144037465017401502) (lf 5682263784414951669772) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3227961))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 1297054836638056464) (lf 810740299956912168) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 102266662387868) (lf 125358553464916) (lf 102266662387868) (lf 102266662387868)) (node (lf 193520556703776) (lf 6493920523659648335884) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 116559775957036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 139646433280072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 7305631310497920057364) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456905) (lf 94567329103916) (lf 11879456905) (lf 11879456905)) (node (lf 11068532857727317475340) (lf 139650057355316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 1026940569861783642) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 8781505950983259668512) (lf 679987) (lf 679987))) (node (node (lf 14563844233) (lf 131949449314311) (lf 14563844233) (lf 14563844233)) (node (lf 12282388643) (lf 1053942376416755766) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708308) (lf 7010393326728413020168) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162383) (lf 972885284402790462) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 131952670539816) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 14630568026) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 7231817308207136849932) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670247) (lf 8043699245025388494892) (lf 3288670247) (lf 3288670247)) (node (lf 1477224663142137864) (lf 8634058123372137234508) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826572574827) (lf 7010483406417541988374) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 981886982677020730) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 131949449314406) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 972874287541518372) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405335) (lf 918836586618650682) (lf 3691405335) (lf 3691405335)) (node (lf 119311441649815) (lf 7305604282303086018568) (lf 119311441649815) (lf 119311441649815)) (lf 3277083))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 9371909852132142661672) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 15704342630) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 972868788372684812) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879653513) (lf 8634058105779951190060) (lf 11879653513) (lf 11879653513)) (node (lf 129207314768067) (lf 963886876543598676) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735727) (lf 7674701301061115166742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 15033491552) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 8043618185729653817398) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670224) (lf 118757188919316) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007675) (lf 972881984257245222) (lf 1007675) (lf 1007675))) (node (node (lf 1279038238836817932) (lf 918820090991411228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1107989974220161190) (lf 8634103149472806371386) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558312547387064346) (lf 7231871349203642138632) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3309861))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 99517145063557) (lf 100067101294636) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311491) (lf 116555078336584) (lf 125907840311491) (lf 125907840311491)) (node (lf 16107995304) (lf 8781541968785162420236) (lf 16107995304) (lf 16107995304))) (node (node (lf 1187857) (lf 810733704162213916) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 819754096281436212) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124497688531337228) (lf 8412697199984778100822) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194289) (lf 972868789312208922) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282159251) (lf 17046757502) (lf 12282159251) (lf 12282159251)) (node (lf 132503030800529) (lf 100063611781174) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134467) (lf 118760007491646) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 972885283060613162) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1026906485001322524) (lf 2080595991) (lf 2080595991)) (node (lf 11585104751532957909018) (lf 16107044936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14698602703) (lf 7231979435594699227144) (lf 14698602703) (lf 14698602703)) (lf 3211569)))) (node (node (node (node (lf 286731) (lf 3162431) (lf 286731) (lf 286731)) (node (lf 1297089471455658000) (lf 7822257249148155150376) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 69823216705583) (lf 14228062292) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 7453151215494289850380) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155211) (lf 3441003) (lf 1155211) (lf 1155211)) (node (lf 100616656707747) (lf 125355869110316) (lf 100616656707747) (lf 100616656707747)) (node (lf 118211393151171) (lf 131949449314376) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315742821) (lf 972874286467776532) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027202705) (lf 12080021515) (lf 14027202705) (lf 14027202705)) (node (lf 11611234469) (lf 1026919677798449204) (lf 11611234469) (lf 11611234469)) (node (lf 16040730831) (lf 1080983765390327898) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 7674737335355692335136) (lf 2023603) (lf 2023603))) (node (node (lf 118757994446996) (lf 6715371533333206204444) (lf 118757994446996) (lf 118757994446996)) (node (lf 6863008549520194945170) (lf 112162668904506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 972854494452875272) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 8781541996272953114686) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3490121) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 1053934678895558696) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298398) (lf 139652607492186) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876069) (lf 972862191302819852) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 918828890037256236) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 8634103159368411021388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 6493992586751244533782) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 1138760) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 1053941275965571124) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 9372026982006338224234) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 972886382169604132) (lf 8523800631) (lf 8523800631))) (node (node (lf 6862900449933387776138) (lf 9371783744745506291740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7986405415) (lf 8855392020763685584954) (lf 7986405415) (lf 7986405415)) (node (lf 16577650887) (lf 7305631303900850290696) (lf 16577650887) (lf 16577650887)) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1026913082071089192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 131957099724906) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7010555458514021908492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 1026915281094344748) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 1008922872817385556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144046262788374702) (lf 7674728322658879438870) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12147925125) (lf 15301640203) (lf 12147925125) (lf 12147925125)) (node (lf 62125695672337) (lf 116560447045686) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 118757591523354) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884832141422) (lf 972886382303821862) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805813403) (lf 7896125283639350624284) (lf 10805813403) (lf 10805813403)) (node (lf 9076653868811560468630) (lf 1053944575440011322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569883) (lf 972868788104249352) (lf 14698569883) (lf 14698569883)) (lf 3260711))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 8264961094718503436332) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 117654589980744) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801099) (lf 972859992816402452) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957261) (lf 1008892087766876188) (lf 5435957261) (lf 5435957261)) (node (lf 8633913990596238000266) (lf 837768494790950964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 1008923972329013334) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 972881983451938842) (lf 958563) (lf 958563))) (node (node (lf 14429905047) (lf 1053954472319729740) (lf 14429905047) (lf 14429905047)) (node (lf 1080961229026328720) (lf 7896161326730020814902) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8043744303020015894674) (lf 118760544362566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3482023) (lf 972881984928333872) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 1053928082765594652) (lf 10805829783) (lf 10805829783)) (node (lf 12819325083) (lf 117661435084876) (lf 12819325083) (lf 12819325083)) (node (lf 17114554527) (lf 8781505937789120135176) (lf 17114554527) (lf 17114554527)) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 112161460944936) (lf 15100813469) (lf 15100813469)) (node (lf 11732696719070832541726) (lf 125358687682646) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6913040483) (lf 6051207673089068548108) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 783718705347707014) (lf 11543707692) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 117661570228358) (lf 8634031101774372962380) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584194637) (lf 7305793440084505690132) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 98964099989511) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 8043699249423435006004) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 1144037459110969440) (lf 1695943) (lf 1695943)) (node (lf 135255098540210) (lf 7010510435711887654948) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269787) (lf 756690507358601244) (lf 1269787) (lf 1269787)) (node (lf 3557072917) (lf 125356808634426) (lf 3557072917) (lf 3557072917)) (node (lf 1540295949585793046) (lf 6124994647185017716744) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3162391) (lf 972886384317087812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 918826691014000680) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426180) (lf 7231844329804901122060) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 92919941079177) (lf 954857685848326188) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 112158239932492) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 7010510428015306260502) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 14227767303) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 1053941276905127988) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 118756383612936) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783959) (lf 7010555472807673069606) (lf 17114783959) (lf 17114783959))) (node (node (lf 8043618172539877081226) (lf 117658213859356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841255) (lf 8855401027962940342330) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 6125057697579801018376) (lf 123709622509781) (lf 123709622509781)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608580) (lf 9371999924124690235432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042021443) (lf 139654083887216) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 7231979437793722482700) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695883) (lf 3359103) (lf 1695883) (lf 1695883)) (node (lf 96218878664867) (lf 94566053888044) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928551710789) (lf 1080980466318491732) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696787118) (lf 6125039693076896153626) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136283269) (lf 1138790) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124826914795094032) (lf 125356540198966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151123) (lf 118758262661156) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 1071975469710950438) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223348365) (lf 954848890963263516) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120606761) (lf 13690830920) (lf 8120606761) (lf 8120606761)) (node (lf 15101288655) (lf 972870987127537672) (lf 15101288655) (lf 15101288655)) (lf 3195179))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526037914533249156) (lf 7527109346167288709164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1026940568519524424) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 109412288176133265261609002) (lf 7231817312605183361044) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288604689) (lf 11274616843) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 117659824472116) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 1026938370838528086) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 972886381498515482) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 1026938372113596502) (lf 10805764245) (lf 10805764245)) (node (lf 3691421747) (lf 963870383869182006) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304852) (lf 130856380227694) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227913) (lf 972885283463266352) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 774711499716657192) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 13691043916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008926177661403294) (lf 8781541966586139164680) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 14362280022) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 6051225687487578062860) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017453136398098442) (lf 3375473) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1384489) (lf 1080958476085690412) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 8043744298613848326220) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 972891878654083092) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 12214255627) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 954862085102796852) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 125352379465828) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 7305676355290286866468) (lf 958517) (lf 958517))) (node (node (lf 85232590831888008332066826) (lf 7895981168451274506268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148056213) (lf 139650460008506) (lf 12148056213) (lf 12148056213)) (node (lf 14564384967) (lf 7305586267904576503816) (lf 14564384967) (lf 14564384967)) (node (lf 3293463) (lf 8781560015069509140550) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 9371900844932887904296) (lf 55528357404707) (lf 55528357404707)) (node (lf 13356277955) (lf 128658162139236) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 7010501415318493364236) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 385035) (lf 3473785) (lf 385035) (lf 385035)) (node (lf 11342766217) (lf 9371900847131911159852) (lf 11342766217) (lf 11342766217)) (node (lf 129207314784459) (lf 9371999943915899535436) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735787) (lf 6494019608349008805910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312403) (lf 14362402902) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 1144013269855305780) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 855760903269236748) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161204) (lf 8781442903887011250214) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15944730714125) (lf 128653330300956) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 8634058113476532584506) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687700) (lf 972867688592605192) (lf 123159866687700) (lf 123159866687700)) (lf 3293473))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 7896017206044386557996) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734143692805) (lf 112158239719496) (lf 46734143692805) (lf 46734143692805)) (node (lf 16107995304) (lf 7453367388276404027404) (lf 16107995304) (lf 16107995304))) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 1080958476622889004) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 1053958869091172436) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657386792662171728) (lf 7674566195271317061658) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256777031044682629126) (lf 983047) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849705) (lf 12214796342) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698586323) (lf 1071950177655177258) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 7231979454286396899370) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 963856090218020892) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 15033172040) (lf 1531963) (lf 1531963)) (node (lf 17114603735) (lf 7453277314084833198088) (lf 17114603735) (lf 17114603735)) (lf 3440941))) (node (node (node (lf 9740205152083120300038) (lf 3539301) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540153895) (lf 837764096744439852) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 125352379449416) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 6051252713483388846100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 1053934681110429736) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 12080431156) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1053959968602800214) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 972868789714862112) (lf 1007699) (lf 1007699))) (node (node (lf 14563942551) (lf 125353654681700) (lf 14563942551) (lf 14563942551)) (node (lf 12550840499) (lf 1026920778652483638) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 6051162634893771505672) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 972891880533131312) (lf 3178765) (lf 3178765))) (node (node (lf 1564831) (lf 8633850937998068514856) (lf 1564831) (lf 1564831)) (node (lf 1532061) (lf 139651667968076) (lf 1532061) (lf 1532061)) (node (lf 1144034166482518174) (lf 5903624713299868942348) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3277113))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 286725) (lf 286725)) (node (lf 10625756950164884652048) (lf 100066832859176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 14227914836) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 7010429357724455305228) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 221195) (lf 3506535) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 117659287601196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 1080992560946430024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 7674566191972782178324) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940553) (lf 819754097556504628) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 918833285130944564) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 119854821326938) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 7305793446681575456800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942537) (lf 131949449314315) (lf 14563942537) (lf 14563942537)) (node (lf 12282388627) (lf 1080963974181027894) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 7231754255613330292744) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211535) (lf 8781532989073698357310) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 11275272232) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 128657491050586) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442819) (lf 7305604284502109274124) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 8412634126500250615852) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 972865490508840982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 1053944576715079738) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 981883682867068980) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1144046255204073574) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 7231979450987862016036) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194820755) (lf 810733702887145500) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309031) (lf 9371864826031473524794) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415255) (lf 972862191034384392) (lf 135804250415255) (lf 135804250415255)) (lf 3293467))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 981877085797302312) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 16107044966) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 7305676342096147333132) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187979) (lf 3375485) (lf 1187979) (lf 1187979)) (node (lf 792726454291169416) (lf 981879284820557868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8043708269824413548682) (lf 9371909876321398472788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485263) (lf 972881983183503382) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537312389) (lf 15033524320) (lf 10537312389) (lf 10537312389)) (node (lf 8781505959783715651750) (lf 8412553067204515938358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653840) (lf 891795197846405142) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1007725) (lf 7305793449980110340134) (lf 1007725) (lf 1007725))) (node (node (lf 1279039888305586188) (lf 1026906483658915868) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1107989974220161174) (lf 1026922977675739194) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558312547386998810) (lf 7305658325498614562824) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3162407))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 7527091331768779194412) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 1053958868151468104) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 972888579582279692) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 10470088732) (lf 1140957193) (lf 1140957193)) (node (lf 6862972516324592599178) (lf 102266661453876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 981902374564741206) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 972870988335497242) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429642899) (lf 128652189450312) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 918834386387435574) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 1071961172771455038) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 972886382572257322) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 9371972895929856196636) (lf 4228112411) (lf 4228112411)) (node (lf 11585104749883086422042) (lf 983112) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114554583) (lf 7305766411889671651336) (lf 17114554583) (lf 17114554583)) (lf 3244337)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 7896044225443127574568) (lf 10805829789) (lf 10805829789)) (node (lf 69823216705567) (lf 139652204838996) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 7674512144379207122956) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3457387) (lf 1269899) (lf 1269899)) (node (lf 100617059377319) (lf 11543560236) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 1144046255204073544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742797) (lf 7231979442191768993812) (lf 7315742797) (lf 7315742797))) (node (node (lf 7674638256168252833928) (lf 12080734260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95119232770189) (lf 98962892193844) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1144034160576233562) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 972886381901168672) (lf 1859795) (lf 1859795))) (node (node (lf 118757323341960) (lf 6862945485923151052828) (lf 118757323341960) (lf 118757323341960)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (node (lf 1540295949585891398) (lf 8781280757807751200776) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3326223) (lf 972891881472655422) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 92367030386728) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196232862) (lf 125359358771296) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 59930162520101) (lf 6051252709085342334988) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7526974222789667537028) (lf 3473779) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2751766537) (lf 9371864818334892130348) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 1026932873280389196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 7010501420816051503126) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004465171) (lf 13690830855) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 1080962874132447284) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1144042956669255786) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 8781541981979301953572) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 10469572636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638307680295) (lf 954865383637680186) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430036119) (lf 7674566185375712411656) (lf 14430036119) (lf 14430036119)) (lf 3473693))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 92367030632488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8338874188302428700867) (lf 15704457322) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 7305703363693911605260) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 9371972904725949218860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 9371954912317672259668) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 7674737329858134196246) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295408773) (lf 15301959780) (lf 14295408773) (lf 14295408773)) (node (lf 11215841098488869093392) (lf 117659958689846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 118757591572506) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529086) (lf 8781541983078813581350) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86322065875085) (lf 8412634117704157593628) (lf 86322065875085) (lf 86322065875085)) (node (lf 3691421737) (lf 9371999934020294885434) (lf 3691421737) (lf 3691421737)) (node (lf 14698504347) (lf 8781397851398063046664) (lf 14698504347) (lf 14698504347)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 8855256905078282829868) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1053959967663112264) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 6051225691885624573972) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 85771236081692) (lf 2214731785) (lf 2214731785)) (node (lf 8633913991695749628042) (lf 12080185396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260804) (lf 9371954913417183887446) (lf 114362968260804) (lf 114362968260804)) (node (lf 958547) (lf 8781505947684724785178) (lf 958547) (lf 958547))) (node (node (lf 100615985488019) (lf 1080976070084001868) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026295952) (lf 954863183406465078) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1744981) (lf 1071965570817966150) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 8781505959779352690736) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 1080949680529866780) (lf 12819112095) (lf 12819112095)) (node (lf 12550824107) (lf 119860458373196) (lf 12550824107) (lf 12550824107)) (node (lf 17114521807) (lf 7305793433487435923464) (lf 17114521807) (lf 17114521807)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 116559507521576) (lf 123705863938193) (lf 123705863938193)) (node (lf 11732696719070564040734) (lf 14362132566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181475939) (lf 6272568601973985820684) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 819747502366670982) (lf 139649520484396) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 963883583311200390) (lf 8855392030659290234956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194605) (lf 972886381095862292) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 98965375615028) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 8633995059783214399540) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 1053965466160939104) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7305658340891777351716) (lf 991349) (lf 991349))) (node (node (lf 50031738724379) (lf 6715389547731715719196) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363716796102272647188) (lf 12483084346) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384979) (lf 6493929528659879837704) (lf 14564384979) (lf 14564384979)) (node (lf 3211543) (lf 8781541999571487998020) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 7896161319033439420456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 15033368672) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426148) (lf 7305631306099873546252) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 11342766245) (lf 8634031084182186917932) (lf 11342766245) (lf 11342766245)) (node (lf 129206509478091) (lf 1144026463994691660) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567638062) (lf 7305658333195195957270) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801122309) (lf 14228185172) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819243183) (lf 9371999930721760002100) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 666609718516678668) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783927) (lf 7305703377987562766374) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 963872582892437562) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 6272631650169745866760) (lf 14564384981) (lf 14564384981)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552483) (lf 1144006672785539112) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412161093) (lf 17046683768) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012120989734) (lf 972881982512414732) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 8855491092258906521644) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 116556286443604) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7010483408616565243930) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 15704580202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914660876304) (lf 12214648886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 891803993939427366) (lf 6107586627) (lf 6107586627)) (node (lf 17114783935) (lf 7010555475006696325162) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805813389) (lf 9371900838335818137628) (lf 10805813389) (lf 10805813389)) (node (lf 171527438237736) (lf 14227767368) (lf 171527438237736) (lf 171527438237736)) (node (lf 17114603739) (lf 7010555456314998652936) (lf 17114603739) (lf 17114603739)) (lf 3244331))) (node (node (node (lf 9740205138888510980100) (lf 3424613) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 8043618180232095678508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1080983764853276744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261412394) (lf 7305604288900155785236) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5436088337) (lf 11275427880) (lf 5436088337) (lf 5436088337)) (node (lf 59926672416811) (lf 119858847760436) (lf 59926672416811) (lf 59926672416811)) (node (lf 114362968211596) (lf 1053959967663243350) (lf 114362968211596) (lf 114362968211596)) (node (lf 974931) (lf 972888580521803802) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 117657073287254) (lf 10134659209) (lf 10134659209)) (node (lf 3959857203) (lf 981884782378696758) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 5460866824533992112136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 7674737344151785357360) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 7527046293573482151976) (lf 1302683) (lf 1302683)) (node (lf 855786745484361882) (lf 128656551526476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465285902494) (lf 972891877848776712) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913024067) (lf 6125012663782550487052) (lf 6913024067) (lf 6913024067))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663461) (lf 94566053642284) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 963882477289128012) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 5903651740395191353366) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 12214951990) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 9371900851529957670964) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 1053967665184194660) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 972870989006585892) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99517749035156) (lf 102262635036730) (lf 99517749035156) (lf 99517749035156)) (node (lf 16577667287) (lf 7674521149379438624776) (lf 16577667287) (lf 16577667287)) (node (lf 3326231) (lf 972891882009526342) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8043744278822639026216) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 7305649320498383061004) (lf 15369789637) (lf 15369789637))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 8855401020266358947884) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439491) (lf 1080976068808933452) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090831) (lf 972874286601994262) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147925139) (lf 14362435670) (lf 12147925139) (lf 12147925139)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 936825696159399948) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1040507) (lf 7231979452087373643814) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322647) (lf 981886981401952314) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 8633886968994110799916) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 963886874261880904) (lf 55531042086981) (lf 55531042086981)) (node (lf 16107995304) (lf 972885281047347212) (lf 16107995304) (lf 16107995304))) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 1144008871808794668) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386436) (lf 9371999948313946046548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657386792662171696) (lf 972865490777276442) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10256777044238822162438) (lf 1106040) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97318390276241) (lf 139650191573046) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916739) (lf 936845487368699952) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 972881984525680682) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 9371909845535072895004) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 15301640264) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101255839) (lf 7674638242969750470664) (lf 15101255839) (lf 15101255839)) (lf 3457325))) (node (node (node (lf 11342520453) (lf 3359079) (lf 11342520453) (lf 11342520453)) (node (lf 56628540203047) (lf 9371783753541599313964) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655337027) (lf 128649974825032) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411765419) (lf 6125039689778361270292) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 92368305848360) (lf 11879456909) (lf 11879456909)) (node (lf 59926403915789) (lf 128654940913716) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 1080981566367072342) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 972870988738150432) (lf 1007667) (lf 1007667))) (node (node (lf 14563860617) (lf 9329115238) (lf 14563860617) (lf 14563860617)) (node (lf 12148170915) (lf 1080963973644075062) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 6124949611188743929864) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 1071975470382039088) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 774711502937882664) (lf 1318945) (lf 1318945)) (node (lf 1482925) (lf 117661971955796) (lf 1482925) (lf 1482925)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (lf 3309881))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 548869) (lf 548869)) (node (lf 1297089471455674396) (lf 819747499211669544) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 34638576148527) (lf 128657088397396) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272273) (lf 7231790286609372577804) (lf 15101272273) (lf 15101272273))) (node (node (lf 352267) (lf 3359083) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 119858310889516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 128650914381896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071985919098699946) (lf 972865490374623252) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 837768496066019380) (lf 11879587985) (lf 11879587985)) (node (lf 11879686315) (lf 954862082686779444) (lf 11879686315) (lf 11879686315)) (node (lf 14027448519) (lf 1053962167626055770) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 7674728328156437577760) (lf 2023651) (lf 2023651))) (node (node (lf 87970997764232) (lf 131950724448368) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550824099) (lf 1144014369366933558) (lf 12550824099) (lf 12550824099)) (node (lf 117112082825364) (lf 7305541231908302716936) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244303) (lf 7674737351848366751806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 139649252048936) (lf 12013838499) (lf 12013838499)) (node (lf 860289795624386718) (lf 131956025983066) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 7453178237092054122508) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751782921) (lf 8633995055385167888428) (lf 2751782921) (lf 2751782921)) (node (lf 58829979623499) (lf 981896877006602316) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 6125057705276382412822) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 102263910498362) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 1008905280631341108) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 139646433427558) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 972881984123027492) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309015) (lf 8265096210403906191418) (lf 4228309015) (lf 4228309015)) (node (lf 14430134471) (lf 8781343808202534502408) (lf 14430134471) (lf 14430134471)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404677) (lf 9371927866530652176424) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235342531) (lf 983142) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 7453250294686092181516) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1008900882584829996) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 981901275053113428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485231) (lf 8781505945485701529622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990677) (lf 15301640199) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 12214403126) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 118757323137046) (lf 1728595) (lf 1728595)) (node (lf 208915397509228) (lf 7674728331454972461094) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 88521223397525) (lf 1080949679992668188) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986125593821334) (lf 102262635282490) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696388194831515674) (lf 7453232278088559411208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211559))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 125905424130181) (lf 7822239236948668891180) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 116556286296136) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030211084331) (lf 972891878117212172) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 2214731789) (lf 10470121500) (lf 2214731789) (lf 2214731789)) (node (lf 8633859947400709554314) (lf 8043618184630142189620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507124760752) (lf 972874286870429722) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12282224791) (lf 9329115208) (lf 12282224791) (lf 12282224791)) (node (lf 1080961229026328744) (lf 8855355989767643299894) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569923) (lf 891820486613844036) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 8781541985277836836906) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 85769960865820) (lf 4228112407) (lf 4228112407)) (node (lf 12819325107) (lf 17046683720) (lf 12819325107) (lf 12819325107)) (node (lf 14698602655) (lf 7674701293364533772296) (lf 14698602655) (lf 14698602655)) (lf 3260721)))) (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 837761897721184296) (lf 15100813471) (lf 15100813471)) (node (lf 11732412989545260630046) (lf 119861129461846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709555343520) (lf 972858892767887372) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1400971) (lf 3342701) (lf 1400971) (lf 1400971)) (node (lf 100617059360931) (lf 128654404042796) (lf 100617059360931) (lf 100617059360931)) (node (lf 113263053914246) (lf 139646433427528) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742765) (lf 972881983049285652) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 963869285632622644) (lf 1204243) (lf 1204243)) (node (lf 11611234445) (lf 98964100153396) (lf 11611234445) (lf 11611234445)) (node (lf 1695947) (lf 1026943868396666976) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 972888580924456992) (lf 1859763) (lf 1859763))) (node (node (lf 118757994446984) (lf 92369446043676) (lf 118757994446984) (lf 118757994446984)) (node (lf 3557187621) (lf 119859250413626) (lf 3557187621) (lf 3557187621)) (node (lf 1540295949585891350) (lf 5682263782215928414216) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195157) (lf 8781587032269226901566) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 7896125290236420390952) (lf 15235080355) (lf 15235080355)) (node (lf 1144019320927797406) (lf 15033221216) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 55531981545509) (lf 6125039685380314759180) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288670217) (lf 7896161321232462676012) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385788735498) (lf 9371972922318135263308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 6272640665065582018582) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801122323) (lf 13690830859) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 98964100399156) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1144046255204139120) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 972891879727824932) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 112160655638556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638307581975) (lf 9371900854828492554298) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 972865489569316872) (lf 16577650839) (lf 16577650839)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1144006672785391656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 139653681234026) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 7674638245168773726220) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302667) (lf 3506557) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 1053936877919060012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1026937271326900308) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 972886381230080022) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295670933) (lf 1106022) (lf 14295670933) (lf 14295670933)) (node (lf 91882494582086001678942224) (lf 119858981978166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933395) (lf 891802894427799588) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884832141374) (lf 972888581327110182) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10537361557) (lf 918820093944234012) (lf 10537361557) (lf 10537361557)) (node (lf 8120623157) (lf 1080966173204283450) (lf 8120623157) (lf 8120623157)) (node (lf 120410617757850) (lf 6494019600652427411464) (lf 120410617757850) (lf 120410617757850)) (lf 3326247))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 819749698234925100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839618) (lf 117655797940296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 58830516477995) (lf 6125012668180596998164) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 774711504212951080) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1026938369630568534) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958515) (lf 7305793443383040573466) (lf 958515) (lf 958515))) (node (node (lf 118209782145171) (lf 112159515148364) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961228892078224) (lf 8855392018564662329398) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 118760812798026) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 7305793455477668479024) (lf 3178761) (lf 3178761))) (node (node (lf 1319071) (lf 1144000075715772444) (lf 1319071) (lf 1319071)) (node (lf 12550758555) (lf 123158993305676) (lf 12550758555) (lf 12550758555)) (node (lf 17114521759) (lf 972885280778911752) (lf 17114521759) (lf 17114521759)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 117659019165736) (lf 15100813457) (lf 15100813457)) (node (lf 96114251522628260181950494) (lf 128657222615126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778806339) (lf 6493929530858903093260) (lf 6778806339) (lf 6778806339))) (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800968704134) (lf 954857684640268332) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535120453701) (lf 954875279242330188) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693645) (lf 7674755343157132083220) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (node (lf 11611185293) (lf 8855355988668131672116) (lf 11611185293) (lf 11611185293)) (node (lf 1958095) (lf 1080987063925211232) (lf 1958095) (lf 1958095)) (node (lf 958565) (lf 972868789983297572) (lf 958565) (lf 958565))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170917) (lf 128655343566906) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748167) (lf 7010438362724686807048) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 972888583340376132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8043735271623384268840) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 139653010145376) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 7674566187574735667212) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 8855392013067104190508) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221763) (lf 8855491109851092566092) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 7453232285785140805654) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836931262867980292) (lf 14227767307) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 1080962874669400116) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 666609718919331852) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 7453277330577507614758) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 9371909862027747311674) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 6493992579054663139336) (lf 15101272279) (lf 15101272279)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063587) (lf 98967589650476) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505183301) (lf 981896874993221704) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175112361) (lf 8781505939988143390732) (lf 16175112361) (lf 16175112361))) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 1053936878858616876) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710733) (lf 1144030862041202772) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946257) (lf 7231844337501482516506) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 15704612970) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 128655075131446) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 118758396878886) (lf 6107586579) (lf 6107586579)) (node (lf 17114718399) (lf 7305703380186586021930) (lf 17114718399) (lf 17114718399))) (node (node (lf 10537312397) (lf 8043744272225569259548) (lf 10537312397) (lf 10537312397)) (node (lf 171531867439156) (lf 14362001480) (lf 171531867439156) (lf 171531867439156)) (node (lf 15101288607) (lf 7231916385199915925512) (lf 15101288607) (lf 15101288607)) (lf 3309867))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 8633913990591875072044) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 119854821228616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288167125515646877738) (lf 7674539170375017906196) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436219409) (lf 92368305455144) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1080981565830119510) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 972891879056736282) (lf 974899) (lf 974899))) (node (node (lf 14563860629) (lf 119856096542810) (lf 14563860629) (lf 14563860629)) (node (lf 3959873587) (lf 1008906380142968886) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685190164) (lf 5682227753418909384712) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3293449) (lf 972886382974910512) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 7822194198753371848744) (lf 12819095703) (lf 12819095703)) (node (lf 1532085) (lf 131955086458956) (lf 1532085) (lf 1532085)) (node (lf 1144037465285836958) (lf 5534689831825006821388) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 11275124776) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 123159932829786) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772459235) (lf 6272586616372495335436) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782949) (lf 7822338316140471222316) (lf 2751782949) (lf 2751782949)) (node (lf 1477224663142154308) (lf 8855401037858544992332) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1957999) (lf 7010456384819777716246) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 8043744285419708792884) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1080989262948466788) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 7010555471708161441828) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407194837147) (lf 8633850931400998748188) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 1144016568389795898) (lf 1499191) (lf 1499191)) (node (lf 14564384919) (lf 8781325793804024987656) (lf 14564384919) (lf 14564384919)) (node (lf 3162395) (lf 8781587036667273412678) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 8634040089182418419752) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 15301804132) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 972867688861040652) (lf 15369789605) (lf 15369789605))) (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (node (lf 11879653541) (lf 963864886311043116) (lf 11879653541) (lf 11879653541)) (node (lf 129206509461699) (lf 1144026463994839116) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090799) (lf 7305766419586253045782) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408787) (lf 14630838362) (lf 14295408787) (lf 14295408787)) (node (lf 12819226791) (lf 7527109351664846848054) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 936825696562053132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007723) (lf 7305766428382346068006) (lf 1007723) (lf 1007723))) (node (node (lf 1279039888305635348) (lf 10469965852) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135801968320663) (lf 9371927876426256826426) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 6494001586253917896712) (lf 50033349713947) (lf 50033349713947)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 8855247897879028072492) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 981901273039798344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1867944) (lf 7674737324360576057356) (lf 1867944) (lf 1867944))) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 100067638165556) (lf 129204361715875) (lf 129204361715875)) (node (lf 12249124497688531386380) (lf 1080980466855444564) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657386792527724592) (lf 6493992588950267789338) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10256777044239291965446) (lf 983051) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030833321) (lf 963870381587365942) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 936845487771353136) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 8781505956480817807402) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1008892086491807772) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 835656) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114603727) (lf 972874285662470152) (lf 17114603727) (lf 17114603727)) (lf 3522861))) (node (node (node (lf 11342585993) (lf 3408231) (lf 11342585993) (lf 11342585993)) (node (lf 88858040197222780681601030) (lf 11543314476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 131948912361544) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139978) (lf 7010483405318030360596) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (node (lf 11068532859376786292772) (lf 131953475846196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 9372026971011221946454) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 972874287273082912) (lf 811091) (lf 811091))) (node (node (lf 10805747849) (lf 1080992562758418538) (lf 10805747849) (lf 10805747849)) (node (lf 12148170899) (lf 100063612026934) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 6272523563778688778248) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793629) (lf 9371720700947792756776) (lf 53328528793629) (lf 53328528793629)) (node (lf 1482909) (lf 119860995244116) (lf 1482909) (lf 1482909)) (node (lf 23623114832) (lf 6124985642184786214924) (lf 23623114832) (lf 23623114832)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p43555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4452899c061054e01cc002827ea12342440615131864a419a40dc81b105f230c417512f811e0cc407044c981221322896c3a5050d44ae153806101861e0c460876f00ee0014835512986c20382849c0c32126056a40ec0c30f061e1c46088b10ede207403a80070905132e04884caa24f01b419980e08a5b17f42965125875e41ea891c3af218519ae3358fc0a2431a84644511f854a0d4c7fe9066a23713e4030843922354476030911b8936121288cc0c30f0e1dcc03b478d8f1a030a88bc06102b5445633684aea2270bc41a651118f06030a835d06b050122a646488a90e09443e372836ca21b0184150803b00e5442e1ee840ea2131dcc3f2510781da0a9418f907aa20b1b541b6507b80c2428443287cd04fe003c002907aa14301843bb879b214142468488284a207030c20a8789101f225440751018dca0da283ec0c320fa082287fc2ef06c9420600a80c321021d7a3ebc8650fad43f60fb83c2902f22c440b48239026208a87dc6e306d943e602a830d21ef089413747858f0a030a3c7c78f026d43168628202a1eb03241b250f38ee61dfa878c11502b10b361ee82cca1df15442e148a180da2282876c335085943ae04382cc9003232440050e980c203b40ef820302b2439e84a87b68f031f5c4328780a1cb04cc60350b3811603f418990b2a1c721943b350e186660a4286fc747116a2324463476d8eda212a450c3331141437646b885b9192216a45bc8b9116d1e2e3c580c2a1b7215c43788dc908b23244224ffb8fa23fec1a650d9851a0f0a86bc5350dcd1d3e394874ea1ab0ddc20483e2a11703ec845478f8f1e230c3b850d38a160382868c5170bed1da607c8768a0bf0324067905ea19f030c84087d2a19b23043e850cb8c0e16c2864c2210c960a1a863c8b10f9143163db877391621dca85ec065054a42f2861c0630186424c0b050c18fc20d4a3ffc8d50ffd42fe3e9909d069d42f601c80728efb230c3be50bba0c60d3a7e0c7050e8e3f0445350b991a61d3a85bc715208e234e3a38fc111a542d631a90738e0a41cc43850b380aa02aa858c8c30fa5424684887c8a15f0194852508d81d20bec1a747698116012c055475d8f8a1f343ae87690ede208484650ad8f0e030a846d08d00ed42ae458881ca1531f344328820a14f1fa41a750a584420a02851c115211d1d8e03180ef055e030c3c187870eba1d8c3b78797214301cc00181589faf013c7eb509f812e0d343be909d91861f8a84dc091213314140705097a126030a847d08f018542564588796a1271e5c848c8b10f0d423e3c48ff902b11fa63b487e8a11b001c242508b8116074c82f508980c60e4c1ea81590fee1e4e4608792a10f018c01d80ed20c301cc06190610edd1e8e44a87a2a0ef41dc3e2508583c60562841c8c10f891e8646187a09033230440c508191861e1283fc203018641f683087b2835f02340d747998f3222543e5507b82b201cc83cc79320ef23043b7507591861e3a839c8d5114d41a604790689fdb02447f6507187260114125506f8ed21f32836c33f078d222646b88c9111141ae3e680c30ed21e2a834c33b05d1419e110827ea0cb0d34831c0c30fc241864608782a0bf014c055505d80da0cfc450c22305211dae3b588a0a0b71c7c3a690599f6a1cea82bc01f006209ba82ac0511f9d10ae28c84ec836702340d944298856036c21450538a4a4022828c22d045e1c4a827c5250bfd1db63b688bca09b05ac1e3504b814213d2824c7210e7506fe0ca81bea08f1c7c8175023a0461ffa3f6c8c90fd9411625d84f0a087042410c50418e5a11fc2c6503f83f610b481ec0df0bf140d61c180328c071d1c3019035118d40ee7f88032a0731cac3a750378bfe211481ac8c910d140ce2ac85b5206305242c1502f8e7a1d3a816c47f1f4122ae4558704a05714e437347ab8f56211e45c8846a05321844378806a04f210c42cc8d510b1409642c902391aa22ca810c10706c9407e2e1870510ba22e4455501d8b1a406e421884f91aa213a80cd0170e251fbe45c87eea02f00b40178628a02b08cc19e82e6a0270cec172501186720b9a807c46709d9403625d84eca0171cf43a586db11a6235444d50098e76401e2ff8545916e22e4435453d8a7a03342a250058e3215242b85003803600bc2385001844a0c2c1724fff8b5a169c0944fd388863f4a7fec7c51ff723043f0480b9182202a7fcc8950f313fde06980d900653fd638b863b1fe71d1c43a88b911953fc611382290e253fbe037850d091d1236037850d09193fb628784ca9fd70fe45e74fe98a2e03827f3c11d0ad53f960f785f29fc70fe45da4fe1818e035410c4fdf95260fe45cc4fdd8c163f6e28485429fb3036c10c42bd80d2040c15e80809faf01a416080809fab041c1b54fd3812214342624fcd812210f47e64fd18a0e17d6037843b091d17c62fa80dd0be13f3e034810501013f36272850509893f2e283848c9f9309b412e80329f8f1d04253868d1f8b17047e1c74710b23f0646a88c49f7f0cf41744fbd84560b9233ac7410d1a129c33a4fbb916a21ce46488729f731d1c3ee88a311993ede3a084a70b8d3ed64598fb391aa234a7d8c12703593ebe2ae855f00653eb6115833905313eae3a085510b813ea628f8fa29f4f1a4c26e473b8e2a1cea7d2c5210a4a32a27d1c47f093d) (q (ReplayFast.packedGroup 6 0x6404051a98d761a0a8d3c3fb085946961618080a3470a6c04051a1874a419a8a4c06b2291467e84a90f0a33b037c29f519b8c1608628ccc1fb084d06661ee81e50331465e19a81fb22793fa60fd8fe8a18b087c16790c5049d432601f90c8a32b1af40705193822e05c28c8c76b111d463e01c8072a31b1df43da518b809e0202864c2f7219146268778474a30f45dc1f0516d8a2e45b28c2c3bd076a1c4a7f4c3431fd1460e28991828f23187c342445388a6094209bc097026e1e443bf51838b5a124a8b6c75722d9460631f8712a2ff0dd41f0517d8daa19728bdcff90ec945e6283853ea2ef1ffc45751758876166c24a5173806211ca8b7c82d0f1a1dbc411916ea2e33fc4138516f80ee001c241516d86861b428b5c43b092945a62d68494a2cf3fc413a51658ee601da8b1c5150be942fe18e90bf059d45760ea80aaa26f1d5c1a1842ea2673fcc31c5131a0ce1e6480a511f90ae1c1288ec0f90101445e1ed8426a22b03fc27580aea223190c21d8474a20f1e041674ffb810e0bc410f8ffaa1df110421f8712a1c301cc83c9014a1ab1dcc03950c9843e0e4c167824b218b1f043ea50bd91a61d2a85cc8c7216f21b42ff50a9863e0a7484fc0e900820bec81c5091821214fa843c83b118d41ae2a584550ae10f2602a81d522b90f061e0870b0791416e85484848f0701b43c14ffb863a3fea81cc083213d3fbe032906a9f4f019484848d58e7a42e2468c0ed2265233e18f911e8ebb019c3ae48cd83be421a465c4431fdd0b3604382cc9193022488a48c580ce4322461c73d216d1e1e03787869183077c88b48b983be441a458c4fb223922ae3a190d491471cf482d48998e7a40e203bc06100ed01ce030807280f3018403c407580c201d203dc06100f519de39f86768ce71cfc33946718e7e19c22e2c7410b8917063a085c08c6f1c5c31b46398e2e18e20ccc085033109fe032827e8133020c04c42cf810e0b3a0cec085033912160338484812f020c04b44ad811212b2241c067090512260338488890f019c243428380ca0a0a143c065050d0a060328280850b0194142416180c605820adc06302b50576031815c82bf018c0af415980c60562255c0890955026e041809a912f148c7d343958e360e522bbc7190aed15d638c85748ae71c642b942d1810e0b42257c089095d1d2e39e874a87c31d0c1f045c78e82171a2e1c7410b850f963a183e487c71d0c1f145718e3215c23a6c73d0e9918ee38b863a8c671c5c31946358e2e18d2446c8b91155220645c888090a722e442948279172209a43ac8b910e921be46488c4906f232441b47a991921ea23b0c8b10ec11fe645887f88f8322c43e0479191621e42416c8c122211d6e460875a902b23044164809902a20223fac8150fe91f7e40a87de8f6320543d8486d90de21b2430c86f10c1215e4378856909721bc425483b90de20ea415c86f10551ebe43787ae910f228c44648839146220a41cc8a3107120a6451882890ef228c43b476791aa1d9a43ec8d5110d204e46a887c8d3b204c34e489590262262420c8131081219643288968ffb21943fe47c390ca1f0a3fdc8950ff51ee644a87b88ebf230c3af47bf91861efa3a3c8d10e8d231e4678746918b231c3a348af918a1d1a456c8cd0e8d229e46587468e0b22bc382488f915a1c123b3c8a70e091a76447869c802b1d9c00a47658eca00523b0c76100291d7e3af80148eb71d6c00a50a581da0184862508587ba0794193840ea0cf01948985015822a018c84250138a0e44da808c06d21c140063a090ee8e9f1cf43a74fdd811e40527e5c08f20213ef604790129f63023c8004fad80de3f2a3e8c1091fb9131604884c48167022c05940af811602ba148c06d0521131e04884c6853301b414c429580da0a52149c06d05250a5e036829685db023c17642e5811e0b92173c08f05cd0ba604782e88f8b023c7de42eb811e0baa247c06f091d05c60358170815b022c05640ab811602aa058c08b01611e7e0468fb0835b02340d641ab811a06aa0d8c08d036112460378490892701bc249448d8886123230ec1051fad0f7e0368fac83370a9407981dd0442021418f8065022606dc01c90bd0ede23043ad879f0f8a1f4400a91630336429483382cf0c3a15541ef872f05ea3f02862d0c500e53fee7fd82cea2c7021408981b70331458631280328fbb228c3ee515f81de42f28aec0fb01160c5c055515b86424276079834c8f930e943e447d3a13a1f4a873d0e7040543c60f28065075e43c28acc021005e123a24ac06f0929455e0f785faa2170a9488551558bee17e48a9c5610b9d20464328810a21703bc83d47c9865601940f2910b0f92419a6edc2a31bb545460f190e3875241ea3e4c7c9116220326edc2a71bb53ade1d283a71d6d20d640988348f9b005487187cca29f02340fa913ca29b00bc00d8474a1130444844514b820602060348080857b013c15e514983d603828a3c517224d45160ba85b0a287058c0945141844609c2867d0cf05a13efe0478fbea25b0cf436945bf8b7e3f023c4c0652259030e3c480c2a27b042c3cbc50901c11e1e16180808f07018406180610f061e1c46088b10ede1e5c039913d02b144fe30485b0a27b0a6c1cf8290a277021c861513990321dba88fc061223d44de0368492a26b439c10451158872) (ReplayFast.packedGroup 6 0x158c9a2c44b0e253f4e2e68fd2a6870c94143534180b611ca99fc1e702c14cf623680590c89073e0e79248a677144433c844b098d4ce645688870ce1217e443885ea66f479c278533580da0a4c01480e0a66722d44398632a03f1d041bb8195203d1eae04a87aaa6631564997c7370e254ca634b9328a65b1164995c6150c654ca622b8632a64f1c7c39d532588b248e22b7c6ff0ade18e2922c61f0f22491433f5323897613ca990c6130d2e18cc26e931f907621e298ec61f05aa1a0298dc69b012a4c66456883909c54c5e8438896a62b1a8430d86708f5707143d58574a62716e491d531180ae02ca79dc66d1e754c3e1d38f12a61b213c2c7530b8e5e186c7e053098e320ddc2049186a60f10148c353058a421b6a981c6130e2e3f02980c523217100563fe8014a4ef49dc30052f38122023c3c8808b0056006497952ff8e0a4bf64258570a5f715cc97cc84b0e094bde2398586a5eb1a7c2028758a5e711d427947f190ee1fc2978c261063147d62d99224a18347d486052ef9cf606e46fe4e4b85ee0bc47254e3b9c760bcc78f52ed8122022c29a84f0a5d7185431a52e9894e19c2973c2c90ce54b9625385c0a5c7152c2b952e18122023496e52df8fea213296ec55b0b9d4b6e2ac85b50b054b6601b8072a5af22b43b586da900b221c40252d5915a4b4e43b8632a5a3221c33952cda40619ca4b5c8d30e9925a6048808f0d121a4c348896b0f2225a2963c091011e46a28c3c743230d4b16045808d1c4338c471052b7819e009c0b8859f019e009c0b892c7258a250273fce8f03763952718d2b71cfe06ec71852c5819e4b1449080d1084e2474473808d032a4b347754e219c423b52967c693118d4b360688029011a0e9414c8ee28f1f03943c78072a597150c27852c99dd63c040dc8e54a58f02440469152a58b25841ff891d079e2432961c76d0ae538a60de81b71c514b06048808b09e14afe3b588aca57b485c2b852bb8d761b9a95cc7150e7622d4738c87310de1be431a4e219ce206f471052b7836e06e470252b5837638e2959c33904560a4a958d07902b14abe199822305620a4a956c057015d4aae37986ff0b194aa60b585590b0216c4953c5130be94a9639e868f0d5621bc46b9292a30f1a3c1649186a54708c41198712a543088c15a8292a53f490420080ac903713fc21c8489103612ba94ec6090bf14a6e032821d0eb54a6628084390c961222243c64b090d4a5e150821d04954a560f983f303554a4e393874ca52307b4070528f820e4a360f780e0a517145424952898dca141c2a0528786620c14942c22505c94a0e3489252a503158c2d584470e2549fe30a8638a4fb13442678e06a4f71dac45d51dba3b6120a86ed0dd0b8549e608480fb1c191f6644a87d89c4f129c71350f3a1e6025a93bc86d118d49d6047833b01c149ce08881151bf1424e0319092a4e30174019526f8bb610a2936c0cd01961d5c36747d3863a0d343e990eaa4d70c7410f82f1059d49a606f80cd24cf0a4c00e8080a4cb1b641a9526383e2047c0b852618b36497e2898492a12f077c84b815ea4bb07cc1f9833b084d496e1f98fbc8f5b025427187ad0385496643088dd10be221c35186710de61d2a1b7c0fd015d0d9e1b780cb06cd495e16486a31ebd3ed67da902ea4ab0e9c75c52538c2618d2928c5490ae5493e4098870a49b184c3b350b58c2642d2925c86d11b9492608c81aaa48f156c2c05245867a3ec223cc875111511be237801f08f1490e456876b0dbd490607f80aea47f015c274843d08e148f63878644a477156c2c15239908a21cc31986ff0ae148de2ad8586a46b1b8433f52298e3e187c25d92290cfd48ce2ad923188ce161a917c265073948b61bc921aa4571cdc1e252298d3e1d2a7dccfb90605489e45688870ced48962ac8582a4470de41ce52218976173a90fc4670c89487629a860ea4371cdc0b583c4a43315cc90bc84b118d485630f867ea42721a42ff5211889e1602907c54b241b21744238572a4170cec21652098de618ca903c1510b0d44a6311862100650d661ac9128a40b1b0c0705203910e22b2900c8af06ea1ffc1f250dfa1be1cea8ffc37507c93d0611282e69d8322dc4454eb79d823adc1d48f40a3fb142429d80e0a3f7185433b51f98a96171a3d6c8390f5947de0328821215641bc856800b050147d60448501105947ce04580fb01c147c600d826ea3df193c8f6c883111d47ae02b80aca3d30f7420b51e78992132c8f2c43d09e9466e084919aa3c703c407280ef1c9d44e6242913900ed085628981e90b4e47542e582150be547860f781090f2d477e190840ea3bb00f424c848523b744e403a51d9809602b2760ceb71d81475e0f8811f035547562e5879ea3a71ccc3ac5101857e44028e8c3a702b1473e371836aa31b025c8c6820486f704941bd81aaa34b040c02891a4a39b079c1d78158a397190c23951c982e2167c0c851c7823207a40e381aa808703ac02184d9013142fe178821f217d45863139160a38b18a43895085875e42128e1c33506d5111622384450e25433e043832707ba433a8e0d0b105a146fe1d790f10f3209fa8dec2a720cd46ee8778470a373141c24751b78ab216028dac88d10ba17028d9c54b0b8146c610e910d20ee09fa8d7c515091d443e085910ea35b01ac0fb80e0a357))) (q (ReplayFast.packedGroup 6 0x522e1e78b4ea913158c01951fb8d1647eaa43c645290b09843305483841a0382a40c6f30e7551fe22584caa82b0d643735227909621e2375c511067a51fa33bd2270dd61bb433b885f0b8d489e457922710b25052a3fc2ed0062132aa3ec6a5114551ee0f8811f035951e63818572a8ef113c32254759f56409c92854738212150a9a3d347099551c6309869125a951be90b8574a8db1c9c352874aa8d7106c1e24c7f8d461aac63f54698d461aac59650258a9617048129326a8cf15c42c684970bfd51967f38712a8c700cc1c494618aca1c4aa2fc54b23f2409c2b8545d88b248e445a545b80ba11d2a2cc3d11441515e28886e6a7e74fcc0c75455860e1b9aa29c47f0c99514622c9004a89f113c28c84f4a89b212ca25c8bd264d31f663e8c84a8931464373544782ae163aa22c8431f6650e2a21c8bd0e7551061e789a6a87f11aca1ec26b0c8950ee38a8719163550e63529292a86f11ac27a509780c6425a913c73f244d50d639e886f116a4c9a760cec1209150ce3448d1ea86328741e98c3ea85f0f4c510542d916a1ceaa0fc717283d50ae61f9429879e2d4aa13c081030d5096115833905d9508e1e08738a84307a410c541f8e7e1a2c30a9226a4031d0c900541d879e2d5aa0dcd290d2234729afc33d0d9d2ba63a1873f15d12cd639e873f166920ce2808832a39701748e5518d81ce46328e4c1f92391433e0f290cea2a30a9c8a8503981d240e2871c0f126bd392e15390e29c77392c71d532188ae4c82932c0f724c91eb634d87aca55316d495451e9864e47a28dfc32b237d442e18f910a919f03bc46753ab8e464eaa9cdc04127351d7e032875ea65b1a2c99652598d12496294bc03b252d121e2818486a513042c944529d83de4a72880c10b220147460f391d0859b0c9c16648c989fe2322462c32911894f7602e93dca7af13e49eb53d383ea4f4a9dac1f527690c2607e8308a4ff1a2c93f53158d124c5289bc1fb226d4a7e07f929ea33707bc8cd478782061e1a9a5c1f526954476025911ca3ab07d48ea4fdd8cf63f723e2c3390f89506602a8274a82f192c3ae54158dfe171aa09c085010e47faa08c517281f0cf407051758a2645d2a06c5230bfd502e38d8743115950261228302a80f0e041e154058e521d2aa01c83b11495006120869924a54ffe1998296903b2074000800d23b54ff619993a381fa4e8a8aec0fb22b94fee1118294a7f31a4431953f7917a412289cd13905054fd683c807491431c441e342b1856222829f9d19303214fc607f80b0a7df0bc48ad53ed8a220cf433e86cc8ebb44e43ae53eb843a0a7c13f53e98a2e07ec3ab85f6a68708849a153e780b2055266ccab50d2a33629d5c5490b2139fe73f8eeaa56b4eac95a8edca7cb1cb439187291a4d448663e9121190531f635286a318f927165858c61026627129f1cc8308ae32d29f0ccd508ba32ca879c03721e54d2e093934aa1cf04540dc80e721cd4f7e10e832b04fd476607c91d89333265c4ce845d13314f7615f83050c864f6e1128270a7b307d492450598e3e41643a553d7886e133c2554fcb84563f2a9d2c32b074a3e9a879c0e521e601ca79acf35054a4e929eac0ed00e5439e0ef90e723a14f4e28785cd0bed4f4631284b90cfd1b2e01c80ef00e51b2636480df0d954f3e383870d057241449e6c33305254f2e10e827f04a21efc3e3430986124f2602b80aaa78f0aa4838938d06994f1600f8494a7871a5c31953c186e63f029a9c64b26a54efe3bf87c1049d4ef62a58570a77722d49dcc54b275d4e2e10e938aa76f181c2de85f2a76b17340d653b383be03cc84953b1873e49729d7c8450ae14eb62b58712a75706f40db8e2aa753152488f53a7865a0c947b353a585423c829d1c31506c91d7e04382210ebd4e8639b83ca8397035401081cb07d606aa9cfc70d0b0d36ae2ac85869b5336a46d684971b55367624b8d9ca73b0ebc45c539b85f602629ccc76d0e754e5e1fd81aca72b1db42b8539381de0a9418f882d21261dbc0018072a72308847f750af864a42ba9c7c32d23630a848d852a98e6e4aa29c6c7bf0fc54e2e14e935aa71320a425153658e6a4d92783cf0509363c1a9c3c8b5270b21142bb481f903e42ac7fc90ad0012056a9c1c6150d1618d29c0c70d0e0e16c29bfc82f0f8d4df63098632a24b0cac892537b9bf6077c6fb4ed9a6f63b640dd8e34a6f706f40db8e24a6f31c0c37b858c9b431e4c0ac4d918e3e1d2a6c7c4bb0cfd35e61d7832b212d35de6bb8d911aea06e46c74d779aee35e40dd8da09aef06f40db8d76a6ef091434c863aa6eb0e4c31b501b8a92406c82051398026001489c53738a9241028eec43523b93cd678a82ab1e694dc614e82a11bbd4db606c80d500de01ac2fc936d0bed4dbe037806b0ab216c29b6c5610b614dae143879902c14da68179367a16e23729b2c06d00d610741c083caa037406c2b8536380da01ac1bc83c684e709cc1fe8270a23f1cb488f9040a6c3152482085ff109e219a9afc775103e126c241800700e9477e0f091dea6bb41e40af535b863e3fba3aec75d05014d66386871104694d5e17683f905cd4d5610e9353865a0a028b2d165107d205e40b8830a6a33fdc247534f887a131283fc1e120fd4d3639a8758a697172c0d94833895a1acc4328832a693078c08a8160a68f) (q (ReplayFast.packedGroup 6 0x54de38b9536abff11842c355fd80ba11cc0188270a1b7436c2c755fb8e06170aafcc15707814c3698688b29f771a2c7dd55f784ae098c01955f596060f3c5ae54f7a9ee21c2aeec3730e562232a58c7372099522e34c868b15ad2276a458af48dbb1a6438b886f115e52c444e887d0dba0bc443d52eb81ee1b6419190ba885755f421595dc9f771cec7dd92eaabe7213c45955f18e620dcc38255ef8a3213c286ec7290aa2437481755ed905621e2af5c5511f8d57a637a85c290f718543394303848a0c0c43d92eaaa8f1cfcaa3487b8fbe21ea968c8ad0c2a4b42af3c50f0be5579628893450995578e42f8670abc300c42b555df8aea489c99555ddab72564a96ec24524a5068e0d192dcabb7129c26e4ac98a922f5a552caa5159157662228494abaf1c5ca5855d588ba4ef4ae9d2270c753e5e2d885130bed397622a8f991f2e134472e55d18a421372ae7c7310b1d573606685f88857113c21555cb81ba14faae4c5631f91571e28b85f2914b22942ff55c58ac652aaae1c4a50855484e90985c0ab83143c26455bf86921b72adec5630e2556ee42c85c2a06f115428f9037277956e642e88472779229643688a4ab6f115495e55b5894e4c52ad9c72718d556c6327889b9026226aad7c73d0e7e34b2ad6c50f098d56ae3919399200956a622a9004ab4f1cfc4375559aab249ec82455a58a3217faad1c70b0eb156862a584a72b3f115428f857109ba536641c8848962b1e8c3b24ab5962a1a6c3468ab4962b324c3478a9e94bb536458a8a5ca74305ac9d0559d803a00c4238559b8b521c4aacccbd908aa2fb2acbc6f52579342639f8d08ab2b1a343478aa2ab27152c2e153f790964fda66cccd90d121a3c55b54bfa97e2b7aac8c69521bd563e392872116d9563631182590c8950de0529436ab17561cac4cb5b079a2892ac3c3d3079e2812ac2c3d31429560e28785f8a597022c04880c501a64b2aac0c54925790b76011823505ba0382abfc06b00d206325c0c71f0e4a1c845c0557da4264002abdc61b0d4219ca570c7250e462b82abcc72521bd55de0a48586962b1a6c58a55758ab252aaab9c0cd0be555c603f818687130e1c1c48032aadf188c11a556d8e4a1c8c5a6556b8e821cfc68355698e821cfc612549da93a13caab3c33105cd55962268032aac7037c2f95561887a131aaafc6a31b2155761c386230e252b6656c868d0d1e2ab256ccad90d3632ea554d2131f552a9e553868d0d1e1a2455450a380c6428a63ac5230a3e31d2aa9d5530d1e1a2456d555baab61a343478aaaaab72b5c34d8cb8aab31a9436d5557986a0f3c5a855559fe209ba684c73d0e823422a84c7412a11137e291809509bd554e694869515ad32de04a8d3895ab09147fa4aa7954e32dc34d8ad4954f1a4c34a8aa6aaa31634429885caa9f1c8486f554d80a602aa4f0c8532081267e4f08699133d552e1ad82c4aa930a3c20c83c0aa6f0914a9b55479fe64caaaa2c61b1a35550e07e86e6aa83014c07e80aaaa7f1a2c39f90deaa7b147c2ff553b9f761ceaa9cc3812661437e38a90deaa6f229ca95c7ef10ea0e54a958638a683156c9a055358e2a50d2a99c3f914ad54c65fd8095152954be1fc8a80996b1c7c3908cb4933b1a2c347899caa5b412461c54fb8d1653ea9a0c581247610f49a0552b889e04ac2c355299116220432755278ab6549602e952380b2161aa90d007264d547e1c083f49113536c444950aaa3b21dca00551b8d3221ba996c459265a4bf697e8878aa33152ca8bc54919c95456122824313e152a6a54873a98b3117422c8c58aa271a6454755118d2e117495e550f88b215c2a7fc50529fd543622c92bcaa171aac393874aaa13152c95e550787223f02a82c8a710ea0e442b78fc0aa0711645f25501914e1fbc43a83950e0218d2a7fc535099153f607d80aaa9f71a3c54554f990ea494aa7bc5490ecd5316a628878a9eb007480854f38a92306aa78c8bb11061932a77c3730e5e1d9aa76c86f116a4122a75c61b0d56514aa6ec71b29b9519e436885710961ca42a49466a9d31b4c37352bd8e324af2a3cd4790729539e0c9840507e9539638c9434a9c70d8c1ad80e0a99b533458154e18a321a7c37354df80aa02ca9a2c4492689537612294b0954b1a2c55254d18062007ca6854db8c361aac33854d98d1e1a3452c54d788ba4f0aa6ac10b06c932ae28880e095932b2434c8697154d2b26564869b19552a96347868d1549534e04a88c710761382a68c44b087a191432b826ea99f11c4322548d9816523457847f18fe20e52a65c87910f61fd442594cb072951064df94411345286e1e98a1aa99b1aac57d54cb8e0615d2a64c68d0d1632b2a63c0ff015953164258576a9871c8c60e54c1889618a2a5fc3d1140152f61e98a12a8af1414a2b54bb8a3e4c82a5cc2371fe952de90b8576a96b3e347c484971f0552ce2a88fc0a9631cfc30a868b295f3fcc31a54ad86861b9a99cc73f0c2a1a2c99c54ab8e661c4aa54c8b510b63eaaa53c0cd099552960be82c4a9471b9c1af865e9d833b0498a49b38e4626caa50c87524fd527e39488d4a93b132c28284f4a93704fc8a154998c0215162a2873aa40f11a490354978e2a1c5c594549592ba0f3c48c5029a0520f92a49c1f30859484e42d9212a9230f4c50c548f87a6289aa46c3cf1695) (ReplayFast.packedGroup 6 0x88c0cd860f0b6e074405784ed1fda143c34096750bf50746064960c8337015413782230062413487c948f0e7a50ec88e81d103ae0f24b3085d124821994340900d0d3e1b8c82c8c0b17f22f946238c1b08aa11fc7498f611e0a3bbc7b78f45033637b2920d48f0e7a50eca668c0b189a2f945808b99188e490460d5627a8762fe46148be516022e646238c0b08aa0dd4393854b25fd50ee38d943aa7534f94b13524186ea186c9d4504d8a6a49020e4c3ff2b0e40d482686450e1a1c3c311967f039217c2b3fc16b296248acb24c33f0525072688e81c8a09b561cb4296490802022c02a826f2ce200b431182232cfe413499785f0a09b561c384904d0ad559fe02a826f0446561c88e96a51fe21cdc0e4c5bb039259fcac1d5830b9d5a96ac387090ac25a8e81f83c2ad430d0c3695689909e4dcab30c513091d595637095e509d9593630f92150d0a0894b415649880240d4018801f0c4219141ff826eac6f0de49974f75896e13b27b8d6552c9937766ee8f7109323dd2b01d5ad0b9d545eb019517198d53369939059116653347d9942f07a6542c50f5037943658dcb1e969907a628645089037142540d61fd9034949328b4524851f14653ade2538eb6ac6759cc3895035ac660bbc02b808b0c7a190c81a80fd015e0d94274846301ae036c06f833106665a2281ac3ff2069445621d9350a06b58cc1779115206a592491f84e9255a03ecb3b5649ac660bbc88a90350dce190c31e8057011607440eb915d0a2e59843c896790da602bc06b80db0682118cb245661ac660bbc88a860f0a2e015c88e808b2cc20cf401180310b7211c405080e103f2061a81ac63d2c6640d491f843d09d2561c17792ad019a03240638057011659c499885f8a06b40d4ac3569facda2812b46d1c9030d59861759683242940d631e963305de015c045966108ce119495680c70192033481a5661ac660bbc88a96610f8a1e44b46833f085a0374a745697a64e4e1cb4c568dac660bbcb30968d0f8a1e44227948f0e7a5a5cb4f8c0b189a1a3ca7992bcad3f4c9c45a88452d3215c42a4969d95e65a6e1e98a16ad33561457856978116015c036967124355a4e7b58f2705e23d72b46c03108c60a4c06592acacc3190c31e963305de015c88e808b2d1a5a4405784632d265a14b389661046a00ccb4b83bd027606327dacfb50e755a5e1e3969582461c4ab30d20b2cc207b40c7569385de015cb4880af08c6022c2dd873702d60f1cb429670ad23032c064842cad1b190c31e963305de015c045968d08c60284b4883c12d0a59c4b499695046a058c019569585d240f606d903cad27022c90a86bd0d7e059c070569181161cdcb42967107855a3e34792bcad1b58cc17792ad01920334b4654b78e3252dab46d6530bf12cce57582c916655a2e2ca859d1fe158ce20080572c6603f405784e906ca0ccc19880df01b6035c231808b0c7a190cb44c3ff03a25926ac39671046a00ccb2494618e6e5182b41c6850d7e0b92b19c401222a015c045863d2c6648fc21e84e9255a031c06480cd01f60ffcac39671266217e4b3bc5b90c1d58ce1ff9632ace70df41bf8032ac6759dcb3986430c7a100488a805701165a0c23195872d0a59c437385170da658cc1a08234ad0f1c7c99384051f6959c61c19670ad0b01b406b9634ad0759cc2009115255a5a06b3c86e6a06b17dc2fc9155034240d4998511580ae4452b3fc20d0b4b07e40c745998b4a16643895649ac9217eab3ec3750e364bfab3dc165030d59e606580cd0da559deb39840100ae0ba4065833d015e13ac37356738802485434f9672aceb3fa4b1f567387fe523c82c8a92ac670734b3986d301ba3fdc0b19632ace7035c1a1965d006559c61c28032acdf142429f566d881228220e6c341052507260e481cd032159ae3a596698e4e311a9c9c0652725599e5cc840916b559961e396610785598e28f8604acc30cec0fb842ca99b533457e565f97961aac5e34a1b94362bdaad0c68d2b4159760b183c0a91f2c0ca478c54acb71cdc2b283850e2559662a89040acaf3ebc01981410b0558f6b1e8c34acab2f9c5fd84551819594e0b583c0aca31c441e152018e364802b27cb810e75593662a8c49181a30ac9ddd3bb2091592e2908fa2903b019c40e56498ad2173ab23cb8d08122d2ab22c19f0b9d590e08d811d0e25583e38f960ea9070844a41564183da10b2b1fc1f9078158f65fc8c29181640dc5f2563b87a6288a50dca1b186958e611090ceab13147cac4563795ee2bb457a8aef206e2bc26aecd5d248558d603580d52c6710b41e056318d26437ab17cadf08122b92ac3d4bf2b0d315e2928c7518ad562622a8f98ab0f562458054bfab0e52fab16c459191512c627891e709623fb2765c4592a8d3b262a596109b333b2c6cc849b1d9158ae99394c30e7533fe38f872319fd58a629985faac4f1c9c67c562595a609145975623889a0e22b10c43b0921587e30a8670ac3b507457e561b88fe1642b0cc72321bd337639e873f19b9303e2a58549181d582622e9608ac2f1a84a29561584823fd2b09cadb048a2cdab08d5bb115d583e394872b16e5583606685faac1741cc941560988b2316ab02c45d2c09581e20f86c30eb1581622c8c56ac07152c2a88cc28dbb1a8436e4fb78a6e14bc070485f90be3edab00d42915f1)))) (q (q (ReplayFast.packedGroup 6 0xf3c48c936507825bdc48f8405125244c44ac873b0a4a22d445d88010ed645fc163970f2e1a2552b87c6890db61a844a7570d8eae1a02b85c6bb0d0144c6b83890912760f3c1e9806d00d6246449483c1080a4d9448f88f10e46195c39d8949129e22d445d88b308fe184c4008883109e164c32996ff226245fab84c845104958d6b43890901ae01b403583cf123258d41c083c6a62f1a4c98b570781b203542fc568792ba01b40358909079e246439a83c12d0e258a82dc503043a416ab82c4a50cfd5c0e1229282ae03065480056ff86ea0f8ab7ec5490b193cfe32590589d8f0e9c79f4eb380de01b40358ec71d66192c75f56fb826615dab7cc8bb0e755bde036806b2deb1c3c38383c6ade71d0c1ba8766ade3061c0a785baaddf0ffc7f052c3a5861ceab76c6bb24295bae4229004a9ff4e7c32251e7a9fe479ab74d2a326ad1f3610e87cd27bd49961919264a3d307948f4510b8752442a054c0a909e5587e345961e90f71a2c43d46eb8cfa1baa995c68b26554e6e074939a977f1cf45df4bcd8e7a2f32a4bc71b292d4f0638d93c0a6171cfc98545bf8e8216fa6bcc0651af1423e031908ea39f0cdc8e7481f80c6207a8edc3a527bd416e325905b26a5438e24e803d00e92306871849b1ff22304008800323b5546e38b951a9ce31c5c73856e7814212c2b72c7230e755b8e02d8470adc301fc07050d38212434ab6fc7510dcd48162dc85828d831b0490256dd866e4a3ab6dd6db1a521a4c65c56db8d121a3465e56d98116024427956d3811a02442e756cb919646e427656c9a9260f12b60c16f2cc216c2b5bd67128c159560468091019e4552b13c163078d56f64b083cf1239066e384870b025103e632b819a815f03e405755b9ac1a173aacfd55715ed5336a4983c0a89f1c3c38383c4a86b188c12c93b9851608d29d4c28d08594b9e38f93a8a483186c62350f983f610b20cdc4010335421e2ad855f03654136311904ca06f0e04a5850078e6e56f2469c13b2285066e1ff88d30336561c803846709e65344abb846709ea1c2438687110ab6527437083fb0d024accb32500791a6066c81b819b11a6523c8038a1b0e7a2c045f28a9317f21c6c34d851f2171401e8038a1b206f0fec81ac149042616e40ec934b0b05401e81a9025264e147c80348d387fe234a81acaed07a62842469d48f0336234c1fd90350a6a13d4278844f206e084c30785b718162f946238c1b2482152425d904118524ee442850378a6a13c427a844f2d324c9c45a8845277a533425d9490a06b234c1fd948f033640d487c8c0b189a1cf462390870c361744b13503587f640d481b8c0b2caa16dc843cbe5188e5b2480d8c1aa06f5a641fd9035287659542db9025264e22d442294350d365b4c8028a84a04b52f457748d3a91e066c50d9025181640dc8438c4d15261a3c4695087ad6e129425d8c290a96421ca279212a10f56e48d95037a04a523c39e943b206e0fec626955b115a221c6238a9317321aac30d92e6a06f40946058a1b28762f945498bf92d920fec34d9087094a567a812d48f033640dca669699291e5adc25284bb204a5242b5fc26f2d2f088ca585491a9222bd281bd48f206e533287cd4cd291d40deac3819b291e286c81b83fb2d0a187c87c964d0122534499388bd10da5afc99388b5108a5a6409580592d2e4944b5d8beb08aa2f5a87cd6c121f24c9c45e886d2d7d5956109860f07f6187cb6c964d2caa1b840a296caadb30fecb60965521f15b5e35f96af0dcd5b5635f868085ff0b2417f56558b9a076281ad65520695b4e5418a7f08aa2a02b68d6a928ad5b3e0a49312ad9b11fc68056cba1ee1a02b64cc0b17ca11545fc56c7a77a2a1a5e6c7430e7e2f325dfc7410e862efab62c4650aba161ab61c69b0d1e2fd2469c73d189a302c623950b0e32234aacfd64d21f1421e28f959f09ba1bec84356c18c3e43e48d3c64500b6469ab06c0912c19469e8d394cead7b5af47ac8e5105ee3c8ab5fd3d30c0207f40ec56bdad7a0bc417d8e48ad7b38fc1798f1cad7759c499756b98a1217e2b5bd2150dc213c2b5ac0c501a20d92b59c33105d14cbe2b0932ead63534426356a981be5aa2b57c331066e1a02b2ac61f07f60ffcb2a90f929a21b8ca678681003a5a9619882e4aceb0b241f05035ad4a40d2ae5c0c92b9540d6b3a903521f143d606d90f4ad5b5a44b55c33506c95aa60668364ad4f089417556a5ac9a40d4b3ac6bd28ae4852b2ad2872c6f187cb11c6e30d0147c601691f0ac1b10f401955c9887a515c26251a7887a191287cd2150c3e5a0c826c01d0062533a81ad4d109892cce5998a609d2719b416741d7889213120cdc3ff07f6066c81a8e9303ae3ed62dc85889ddf1c343224e93833640d474986450e1a55da749d5872d0a066c81a808b00aa43e4749861f08025934340826f29a21af435f822704463bbc26281d70142161c070870902ce0f1a749c19b206a05242c3871100aa561cb42948f1436066c81a808b0b0e1c242ac855b1f5e096c1118e93078e0f0c0b38405234e0cd437385191e0a4ea49b44f058e3e3ed2777c55b2aed3a4eb3c9655015d066e1fd819a9bdb58dca3095c883931c44387962283370ffc81a95870336191438786230c3e59fc920419ba06a07240ea95872d0a1004045805504de43e482680310c46) (q (ReplayFast.packedGroup 6 0x603627f84fb1c1638340488796b0171394703580988025dcac03c39f085d5c4e0f285cd1bf1442e8858df6907b13340ed883d1c0a07940f38df91bee1734b89811f23830fec0d9483d8a1e02d405e81db0eae45b4b50842d0daa199433e83db0a5638048e0883cb00b1d242fc514185664502c01ce0322130c8c07b829b0936505c6ff86d9056a37f401d910900ed600619186d9053603dc15d82c11bfe37f43259355218e1f941a957ff8b3e383abfcc1932ff25ff66ba97fb82fa383abfcc1f700e2126424d8e0f1c0e38340bd859f0a12181c8e485f90be6006c017812102461d54389863d08e613942e757f7a1de00cabfac2bd053e37f22d1c5a31c1d5fce32584350a061222bf8c3e908023ef2b9dc58320624922755c0e10d8214243734def9d5637bc24d8f989d57125c24c8df489ab1cfc26a4aad8d321a5c55645a196a610245c945978b42165c3894a7194c629c42048a948b4f169c2d590509d2f599c62a4e178c26194a709ce1305ee0bc470b4e139c260bcc7554bbb981626fc0998b0089b359c491544d58e821d0c5dd44cf899e3a5c26a8e0c899f13642678e0aa2cb03c48b2973a8ecb3fe43b253e1a7c2346abf7c16b0b755fb60298154afd7133cb9d866d107a20bc25657e980b60552b9dc4cf2e755f9e0288080afcb10f423a4011a126207c0088482a41b152c90685c0ad8f1a6422c96c6afc74ce407057e1824a06aabefc54b24255f761228a94afb72804a8a8a1cafb31c6c98d55b38e5256cabebc6970e2e21babeac3eb2d215f4e2378475087a13c2473c8e712015f4606780c5043124963a1873f12495e06291860492af373438696d291cf239c4ab894112622484723c2c90122022c047808d012a391c70f84a7032a249295ad2b52f015f3e9638956af9b119cb6c49238e821d0c49155e3894e1a34af185c0af971c34342533981a65952977c3fd06c93b6638b933892f71a44344897b2f7a2602768c237063139ee04a84e29cdb4bbc7364e2d9c5a3b440dd8e7a9c5f06ec7174e759db239d26bfc7a3033935ee6bf97cb1af60bc46c057cb85e60bdc6db57c981a2033c21351ab818a46aabe3c08f011a1074a8f4dcd8122023c3424dbd9b7a19b46e64205837208126dac57f08e935fe6bf8db505f6373aa2ac6bb28aa5c2abe2c031005e0e2a9cfc467273e487abe1c02f0ace5f06bad85ceaa7754ec99557bf88c212dc27957bd811e02443c8543d88da50f2bddc62304b6487abdcc27705895ede34890deaf6b12d433f569bad36306abd9d6a10dcd5ec62e68fe4a21344241a9411182220572bd7c21d05420a0abd6c69709c64c7c31d5073a0e618cabd5c76f00e547ae27591eaaf530a6416252d58c264b52aa3c68b2a8d5e9629d97a4af4f04cc59757a5842e183a831c0f720c55e8e16483e492d71cac39e840912d55e860fd85f2af3f166c246444988921724265579d8ab6160cbcdd3d90b9d48e691c942ca2e700748b9579980a602cabcbc4670b015adeb5b8032adbb145cb6e5795ae124ef26d6c0ef01e603dc6d65793aec60aacbb3549b8ab60e040d4949aa1b71564804c73702d616c240bc7232011117e39490db205d02be21b84ad102e117a025c04b015d5e468fa85b32f1f016c2c0501da00a152480e52e58aa24b92bc6c16b03195e2e1b18292a0171a94393900aaf1314d42764e1d837a06dc70e56518e125942a0bc503282d5e1e0f080f50f195e1628b86ccaf070cf417655e98a0e124a76bcfb310b257a43a546778e7e19da719c71910dd388e71181bb036e38ca711ce23037a3b5a73ace751c1139be7378dfeaf03383c73c81b91d0d39f673981b91d0139d674181b91ce939be73781b91cf95dfe017817092cb19b44b253bf80820bec9df939aaec700ecbb1577d807601d2bbdc7b90fcd5de60158472aeef04540ad57758c3e5abc89e5773a5460b92bb8c50f269d5dbe3f4834caedb0bcc18e834caed711042395769a5463ef2bb3d10906995d9684a91d09d3f078474f5763855601cabb0c0c901ba1502bafc12302e155862829560aea7006cba9575d86ee0f8abadc1f503555d6627e85031cbd5d5e3209738a0c70c8c83192648fa7087c17887d2aeab380c6fe8ffb1c015d4e0178472aea300c4017838b21dd44d60ef913502b15d3e043831d05e24192ba6c31d06a53a9e1d28ea69d8f0ea4763574b84560ce4148574986660db2ba3d1f7090a3fbe00680131fdd5d1621e95acae8713f42ff574186820a5ab9fcb49079e2bbab9ec16b031d5cee27c852aae73017413a57378a9251342b9569786f25a5cb3f57358d224ae638b92b90de61bc4a5757338e421aac3a5444b8e1a173c22595acae63143c262572f88b254ec31d51eda3da1932b96c73d12d55cae27a8543096a13cab94c69f11455c9ea2b86bd0cfd5c9644188da9d83570c760572380ba5832968c71725a15c8668e971f8d2e32e284cc1e9011a042484c571d83d206aa3b2c43700921d9288cc06122315c6e828829491df023c045831911dd5c661118290a37b0ea48de4797820a01a40fd8796ae2f023c19c80e0ae2b13fc21c848284670ba417282330cfd5c4e08f93b4ae230414303966ea6bf19f49af44e781fe141427380ad003e1312b87c61f0d0144c6898895cae1b113cb83c2610c8944c6b8389091276250c036806b0e46) (ReplayFast.packedGroup 6 0x607c3b78777219a202c40c8793102a1fa428b8d7523c6380c1a086d10d9a1d24332926b1c020f7c9f6839f1c1610e4b8a84af0b7a61646fb83b91c0a0c84208834d07b60bbc3e258598b1601b480a8e0f1bf207d4b8b85f30c1204328a3c03b0a3214542fa91471c0e199424e981f0ede433440a926b1c024fb470584cf09f210dc25651bf8572380a8a3c3410a2a1b32141c2bb24d1080e1018e0509f60a0c6ff833f228e0aec9335147850637fcc008dfb01ea077c03381031c065d3c70087a785764aca141d8011bf601a4141864b1c220d4470591470206380c18f87a727d5451e0488fe88507087414187a7b0ba1f2a209c2c3221d0ade1018e0505360a7c1548dff1c060cfc0819266840760046fd81df00ce46fc70684fb01ea61646ff820305360aa470181030666499a101c067300237ec0ef84fb01ea61646ff83a730ba451c3cd909510221ff43db88d107b20f541018e010456104c04280c306420cbc7018e11056e0732209c1c30f4e3ecc3ff91ff081e104c1978d90a28f60046fd81df00ce05640049273018602340fa8321065e380c7088103228d6176c008dfb01ea077c7fc87b902b2080c0879273036a4ed4c2dc3511c1561661d3821d053e0cac13f98578f96431c7fc90ad304700240ac51bf874e60046fd81df304637fc10e829f065609fc8df87cb1bf23fe4407815f082a162c3a481f50c0e5ae2c11d85730451fee1ec87fb0fcd615e08283a7080a08dc0ab844f30ae488ca2782bb30b2191470182a9046e5f6c9598318b0b30aec199910eb0af53d470182a905762812c2ac80b0829614e19b90fab0a34fac6fe584f9196382ac26c445091d612e1ee819ca6d7079c03183af26d642b486190c7001e0a1a9b5c00900164daac24c33f304f3ff46ff534986360ccc19a8dff1c0a08841d782870f324d22bbec59b1c1d5d3636a86d90a863832a30c1df03c2445e6fb83b91c0941de10f832505420a02466d07700ed14b60818d750076041c6fd810b1c1a038c06581df222e37fc29684f909f6169c7058e0905260a64246829b073e162c9ae80728a5b038c0818d75020e37ec88b8dff03be00ec04380cd019614b4704982705260a6414d839f00e623343b783270f2638140af83b30776162caec452d820e37ec0818d7503be021c030810b1c1a038c06680c909362304bbe858b0ede1de43b9882d108223441948e051c2245b43ab86d50a5a17e22d3c4f909f6382c70485a70919445e0ef83251c9543ae18e82f1222e43aa0aec10f005a02342c5833f00da0a4c14c829b073e5184700815d0f361fa47f4916d01c61b54bc5974d1c0551860f983b3067e08ac1f982ed0cf64cbca3081b2b08f1e4c1ef839f0772057c6fb5845a4c2383a934d269091d610e37186d0b08301a408180e0b07f1d241cf83db083a104c702583d89363834c1cc6071c1d60ce416800b04fd4f5e0da81aaa6b7042c70680e3019a0324703927d21c612743b78779102a21049eb85290b7a17f42f942739c060abc0fe8071021a064407193d52ec600d40028dfd076a190c9ad8dff04460ad413948d1810e0c9c85640c19c1e05acc1997fb1aea13dc0b5816700d657a470484ff0a06382c7088607018202442fc85f31bfe1cd42e483b706821c4c070933b0cf214e4bc240c180e202fc06084f702d6059c1cf98391c0a60b46fd81910c0e17e43a48415101a1dcc86388d0b077142c3ab86070bf160e60b5816700d613dc27f85031c16384404887571fd217e4303816b307206440829833b0663832c1cd279306713ec27c8e0924e312347055141a1de49c2514c06d2ec601cc6fe8035044600f401990ef1c0d0d4603384f9011203d451484971c0e383c02891a51c0660dc884882d0f661f84104852506a60d4415182a905de37fc6fe8643228144260ef817d1bed28a607a806709f202245148e03306e442485681df306528a628c84a5234a13bc93e810305863f5c0408a291bfa007414f93cd1bfd442627c843921561214b8a858b218e01a488481e103be07747028df71bf20234931839f077237fc32582a320ce384470087571fd20fccb485109b06e13e421c90ab2e2a162c07a8067011220b43c287b30fc220bc8848dfd1fae082406580c9019a17f4c1285f31bfe16f415184ab0a460d4a884d83700ce022427c80f5105a1f84863910905522842884d83705360aec8848dff1c22476c1a98e050daa45b2c1bc31b063a0c7c7008dff045660d615d8292b0675fec6fb58319c0660c46ff9811305d60c6c0d8e0301ee0aac01d80770eee1fa4c15982f8a2e3842c16c17b1c1d60ae70182ab01ee0c8cc0186d925660d3c1788e00b053040493c8d7530360aac01d981eb04f0334018848eb04b088c1598292b047381c15d9054b043003c13f581f81e201dac0ec3211c09606e24d98199aea60060c28e0ea21360048848d74a9eb0adca7a80808fb30ca416787d90d655fde2878448a723059c1e245cb810e4e421dac05d03b607840ef81dd1c0a37dc6fc85090c0e167c035808d023e17e42f992630eaa172c1da8ff12fed5eae1428fa721060004bd55817853a0a946fe8d75302b3ff430e8e0c9ffb0a8c7fe58138c96140c85590c7090a004c9a94ffdb02235d4196864b1c1e05f46fb83a924ca3ff4142581181ee0cb4152980f8936505aab0c4e52ac1))) (q (ReplayFast.packedGroup 6 0x46fc05b831b005a0a4c14d82b91c060c741908e011c0a19ec1dc83bb0e2637dc0938df924ce438401d90f0a7bf46fc18d802d0646380c9ebc2b905254f160168298a25746fc9e28e1106523804a12832f22554f1628b91bf06360084013802d017603849e282ed1c020c74701978b0d994f16013831b004202ec07091bf005a0a6436682930da60d8c20e981d1c054bae1fc8fcb07e946fe6ff832b064a381470083e91bfe02ec1958e05064a38041968e110eae482a895c3e91c0908b6895822d045e165c707512b80621242884c66d1c0142966fd80e31c06077c1cf834101760abc8508811307e42940ac8ff90eea5d8c878d2a11bf942960ef810f000649cc9eb90a4a17713f419790ac8fc3019413e82a7074a419c86388d103c2079c3f0509d8c9612123c3c51501760cdcc2080190f0d3f5e6ff8e09043a4d4c3e58ff9218e140c1968065300237ec13c8e0d04fa383c0be91091bee42b41d498229d270b0c37286609af3234470047e19bee1e9ec168dfa8f330ca4749436984fa02ec3cc8d7509361e9c6ff833305724abc959933505260da46fe8e010a2e143c10d82ef0076384470583290cda0b3c3ea8773055a01da3d3c7991aea13ec13e80670176192c7088517066e1b348b686651c0a1e9c89780e11c02023411090cf1bf11e9e195806b1bee079c7254799817660041618dfb23560d44705850f224e61046ff83370f31104ec008dfb06a2382c28780910176104c7018103224e1b8c6ff87998c963842209c413089311241548dfc88933f5c06592a1054637fa209d8370daa60046fd910909f609f403384131bfa3f5c065817d254237dc6ff835307521f943f090c73065104ec1b86d5300237ec1a88e0b09f609f403380690f32104c70084491c22192c3d38dfe8893032c287867d2cf211243a896e88f33143c04884fb04fa019c05d80e10f3237fc3258e11067a5d3c700479981765c5c1a08e011c22021c17892ea84f3611470498011bf614240828e0f2212181c2a1861d0dca37f470182a9300237ec3728e0301e61b8470883230a0618746fe86d5020a019c03480bb04f237fcb8b8e010827021c17890ba84f31b9470186e11c220c8c30e8dfd020a60046fd821d01e601a405d93530f96431c3dc87e5213a0d4c700974d24ea17f470281e10411056e83793428177076c0ad8dff0826383413e80bb04f235d4c008dfb03f207ec0fa8df71c0a37e4939832b075e0214847851b226909e605d84131c1a1e6470480dd093a17d470340bb8826383405d84f91c161e640f8ce092f3e383a05dd85f0826383413e82791af235d49ef815b1bfe104c706827d0176076c19587991c120ebc9b58fa70b160a6c9e240bb8826383413e87991c12056c6ff80dd0112021405d8e0b1bf2110c0f881f31bee38149b5858b092935e62098e0d04fa056c6ff8d79010a00040048df903e207cc6fb8e0527ea47326bcc15b1bfe35e4195985e9af3104c706827d04f2056c6ff81db225509f607880f52ec909e613c8d75300237ec3cc8e0902b637fc06e84931196162c705808902d237dc6bc985e84f31e64704815b1bfe076c06e8279091e232c21d8e0b1c0e022401e82a7223109e60ad8dff065609f413c8e05237e4fba80ac2a70eb91e669ef84131c1a13ec0ad8dff03b607bc6fd80f503f607d47028df924e60cac1d7986a882740546ba815b1bfe104c701831f0f31104e06d84128f334f7c0fa8df903f638140ad8dff075e43c43cc815b1bfe40546ba861d30a1405680a985f83f6381280ad01527bf07e46fb5101888646ba80ac15b1bfe0ebc19581db220240546fd80ed1c9544060ad8dff0f3641bc153815b1bfe0ebc0ed80db224a4f7c83380ef1bfa38047018305220146fe83c807aa2274a8c176415b82b646fc889981981e603bcbb2d8191bf5444e0ad91130fca1dccc2f9267857635d2889d76502b6499c15a8dfd07be380418e9112a13b0c74178909cb0bf056c15c82b51c0637f4c2cc0ef2ec55d960ad82b502b637f4bb291bea02b07ac0f49014aecb5d946ba803b073e499c0ed80ef00e61dbc405879327de103c70253ef83ee07cc80ad0151bed103e07783212f26103c17782f127dd5d9615d815aa7df38041ed87c4931b124c704415b83f2056a17cc2230525056ec3680c9003a02046fb82f91bee056c70742f981b60a4c6fd81ed1c0a07a49398df924ce037406d80d5019e34d469b821b045a088c1158dfd1c020fd41ee9483131a07143d8874705f20b34bb287d482b735d493380ed30b23844c368223045637f4700803b00e61dbc3bb87930fd2056c9f78e0482b7076c0f9985f24e6056ac2ccd7530e6616401d98691bf96166933986f01da076cc2c807300124ac2c2cc06124ce076c076986f21c241846fc832f03e638129e2c0dd01924f140405267b0b20a6c06480db24cd616606d8d7525426162c36c0db05254fbe9f7986d1c0561ce28185011c125e7c70558718ede1e4c8e8586f873e036c14b586d8192036c87d586b810a423ac34c0db2541405680a8df8b0cf0c141b4586583fa055c0c35863a2d6381ac30c0811ae9617e1158e01044637f42c580290046383c28b8fe90eae07ec296929d30760432c2ec515092961661568dfca293041c8a451478536146415d82b9056a35d47018dfd0076451c704849b09f6) (q (ReplayFast.packedGroup 6 0xd0c19e8e051c020ebc1ee82d11f5a067427f84fb0b7a382c70684cb0d8e17ec86885652195172e8428dff023e37dc0f18085075a382405b864b0a06433c4628e03303222c47e98d75075e172c70248c5a19e037c1d68e09210a37fc325811f1bee078c08780bb06620cd47008e0526920f741d7858b118a3f4c70787c704fa1e8470693b70339433e3c4811f1bee42146ff83a91fa51e26010802701761e22842c02d210a6064701833327ad42160c99085023e37dc867833f1c0a0e9c7d650cfa19e3844042811f1bee078c05b8193210a0eb4704810f005a02ec14c8293073e0e148df90c3025238342c585691c1e1424869c6070be5433e042811f1bee078c05b8063032642140618ff9021e00b41a08299073e0562842c3ad1c12047c6fb8021004e00b405d84f70a0613ec7088e0d0682434c89e829901c20e1408281291aea15a42b290a503a13f4e1d68e090a063eb608f8df7010a078c7d3c10f016e423a2e5c3350676380c7009819054a172a749c11f1bee008401380bb232e042c7029127075e37fa3d2c6d50db245b47084753807a09f48b2852b1c1613347e945a387e638021d8c3a91bfd0eb6289915885a31e944089084823f00bc1d88e11023e4fd4704411f875a0ec470883371c060d046ff82a30686381419e8e0123420eb41d88e11068237fc032811f1bf20d0c702833d1c020f7411083371c0660642d180df010a02dc087802f0f8e431c85887a1215a0b440ce84ff0cca3a4a1d8cfa70f8e0eb41d88e03066637fc19a8e05066238043a98e09074a23127d3c11f1bf20eb41d88e03066a38141988e0107ba0ccc6ff82210b46037c05b810f005e42c43d082d1033a19943368e938b7a132c70543b1876237fc7498d75055e047c6fc83ad067e381419c8e0107ba3e9cc0c87d321c13e9e08f8df9075a0ec46ff833f1c0a0ce470083dd1d2635d409082af07ea2822749c11f1bf20eb41d88dff067e381419c8e0107ba04841fa80cb0036468cc0c87d31bfa0acc50443b1875a032c00d83b105360a94c3048b1b032192c9c598151bf91d4e1d680df22b10ec6017875309fa140c70683b11c111d4e03298190b460eb408f8df9010a02dc017878b20de1d4c70285a3023e37e404283ad01be00bc8b48e090f4f192c9d2475381be0cec700822126a645a470445a3823e0ef66fc81dd0f4d0ec62d68fac875b0ec41d691591c110eb61de8e110b46009c01080bb0762038407183ad1c0a499c6ff811f1bf202dc32585030ea637ec0ee88b08ea7038cc009279095f606ca0b8d74877b168c013802101760ec407080e3075a38149338dff00ca047c6fc80850246048405b802f0ea63a4c3328fa71c160ef499d87130cf610bc700839f02de088483387c7218e42c441790ad05a2065c25743bd81760eb41de8e049f4f19e41de87129d271d4c1d883ad2d423812458c0851f4e5d1c1cf97f88ea70eb43ab8e04895f1994257985d087238222d1c3b1005e168c2478e088b47009c05d83b124ce37fc2d18e11302e380cc2085be8b470ec49338dff075a38143ab86d10dc60a8c70143bd8ea60ef421743b1a4ce37fc1d885131c12168cc1745bf854e35d21d8c3b1090b144c70443b18a1238349338dff0b7e0ec4700982f04424d4c32587cf1046121421c87a38a1e382a2dfc5bf1aea03b43d345bf84fa3834c008dfb01e63a4c70145a3b02e380c15397f51ae90ec627b92671bfe047c6fc80b7076207746fd85170a261424c008e111c1238346ba864b303640521d8c4f7019a0eb470292671bfe019408f8df9010a02dc3c590ad20de219485585171c220ec428685051c123834325848500264d4c14d98171c06168c33291050d65168e01683e905d9121645897fc8763047c6fc8085016e13dc9338dff00ca145c70890ad21560eb47028e0b0a2638243258439090a058cbfc43ad8b46145c0138021017603849f787a30b463ffc08f8df903ca499c6ff81230242043c017802d26760eb4705963926ae3fb470085bd30950eb601785a327ea38247ff811f1bf2021405b81e524ce37fc03281210246009c01080bb01c24cec3c688350f161f5c9f7880f0f46043c0168d3508724f7c9ab86d31c021d243a8822107ba47a41668713219e06741d883ad0c221a3c2df53df80ca02ec33284af0b7a5ba4389867b27bd5ba63a885af0bf558e603286650cfa4f7eb1c8e00a67702ec9fa8e0909f6383499d84ff1c154cee9ef85390a7656b499d86bb0e2616bc2fc53f58b5a61729f7c5a31ffe047c6fc81e524ce37fc0328085016e030c9f784fb09f2382470585ad09194fbe01781210246168c08f8df903ca021405b92671bfe01947ff80c3004e008405d84f701c21f9c706913d020a380c6ba82a506a61b548d78e0909fe382c9efc6cd0da219e49e2c7510e253ffe01080270176038c13e80e10a1638322d1c021004e02ec2d1878981c609f407085091c19168e708811f1bf207949338dff00ca021405b8fff0f1642b483790ab278a162c2d18e090c9612240098788a78b499c6ff8065023e37e404280b703ca3ffc3c5906f005e1244704864b074a4e949f59817054e37f470182bd1ae93ffe090811f005e13f42818e0d1c123ffc7d6526782c64f128dfc2bb1aea44ae15c9802a1c30ad46fe40b7863600b48df8299070a0e7c9ef8e112256) (ReplayFast.packedGroup 6 0xe7c8d88dfd044a0abc030801300ba58340198e0b0876022470484ff20ca1e2c17788110da260fc17244879c0637ec6ba8dff086237dc00991c885eb08b47018519033a49e46fd81051aea142c37083ad1bfe10c46fb801305ea0e7c8e442f5845a380c18f82af30321a7c28c8d351a6e419c46790c70fca0d3417a92d688630ea445c43ad9c060abc6fd80cb30324a8436886cd1bfa1994bb197550ede0f7c405839f28c242942079116833b383c370850b03390b468858d74845b142c08586e11c1e0676303854282c3443c706415d866a40820adc2b9045a0a4a08fd7f1252902dec328dfa802700bc1d68e09033a37e40928127002613dc28184ff09f638447058e0d0b9a132c33c87130ea260e49e94013833a37e408f8df7016e043c0108027017612ac0ad81611c2210c428b80e10026383493c914f1bf64ecc701401382b6058470884310f1212ac08f8df7016e043c00982d11bf5004e0ae815b0f120eb47049801303635d400988230ef201ea009c3ad1c12606c0b08e1102ba60046ba811f1bee02dc03184ab02b61e24218916f0a2e06746fc802f2e2a120c70580130b9a20f4262415d82c238440ae8dff0042009c2438dfb30025b746ba82a51c05121e0ad81611c2210c43c484ab023e37dc05b810f05a3077c849416182b61e24255819d1bf20eb4704811f1bee02dc0878021004e02ec0b08e03229e38341688dfb03be23046ba98410a1e382c044909285a30b4414d815b004206746fc81611c06453c70684ab02ba37fc05b83ad1c12192c0139801251e041cc0d8d750a1e5aa41b684870542382c36a88211bfa219418291090d650b460ad8021033a37e40b08e03229e38341d68e0902ba37fc32587890956047c6fb80b705a2077c6fd9801095d05861d68e0902ba37fc325815b0f1212ac08f8df7016e0084013981705a2077c6fd980123c235d4c088e0c82b712ac0ae8dff075a382408f8df7016e14a40ad87851c22192c9b58e05066a0cec7018e01302e61248578e0d0f9e208c94c97f31c163f34703415b81be12ac0ae8dff075a382408f8df7021e02d413e98191c1a380c7498337066205847088e010f36192c0ad4785895605746ff811f1bee02dc0878343067a381470081e7075e44ea294c4ab02ba37fc0ce8df9023e37dc05b810f0b9a382c04485290f0a38441a18e0503ce448a3c2c529033a37e42e68e0b0b7a12ac0ae8dff075a382408f8df7016e192c9b5881b1c0a19b419d8e008a53037c255811f1bee043c05a827d303238347018e93066e0cc40b08e111c021e544178528895705746ff83ad1c1202ec2c58e0f095609f4c0c87891c1a380c06f86071d260cdc19885f31c223804325934326fe14a2255c3ad1c12047c6fb8e0f0b1605746ff819d1bf202dc01080270956077c0f38dfb1c0a60044628d751c221e148f08e0d30360a9ca0b47858c12032c06f8fe503425082255c11f1bee05746ff83a9023e37dc05b810f09561e147088431211d1e1608f8df7016e043c84783ad1c1205743c28dfe895705746ff83ad1c1212ac0438e01067a38443c2c64b12a112ae08f8fa71bed05760ae83391c020d047088087016e0ccc7019819023e37dc031833f1c0a079c3c688350a5220b43d980df021e02ec2558dfb2126079c2c585f30bfa0822294c19d1bf20eb470485bd0b9a232470544ab82ba0ce47008087016e0ccc7019819023e37dc031833f1c0a079c3c688350682384406f819d1bf20eb470484ab0b16383c304881d1fca382c2de88c8895705741998e033032047c6fb833f1c0a079c19c8e01010e1e820aec19d1bf2047c6fb80b7021e0084013802d01761e2429484ab1c2210c428b829901c20e7c86181e71c0a1d5c0ae8fef03a112ae25587851f5a35d2294c5291aea1e1601698348a53047c6fb8e0f0b1612ac3c480b7021e00b4294878503be079c6fd8e05118a3f4a7f7c1a908593f4e70884ab1f5b0eb4704802d22560a4a462c5170eae4a7240ec50f2f6114a61d68e09093606746fc802f017602240008e0b00ea143c2e684c50ef217cc26688410bfa14a23c2d08f0f070e7c14c44ab8f1206746fc83ad1c12047c6fb8063016e043c0178021004e00b405d8e0d23c214246fd80e103be04146ba881d0b16383c30385f30b7a1734705808908721e143c1882f007a00ec2558e071bfa13348e5481d833a37e41d68e09023e37dc05b810f2126207404484991c16381c2e68fcc91630cfc14c47a1816e043c8494431833a37e4017802d010e022470084311c15172e325981705a110c6288867d05da06a426542d1a3ee3fbc244419d916238140138fd31c060b4401080bb118a03842e58e11210a37fc08f83ad1c1237dc3ab819d09f6603493c8d751bf6601c45c419d8b9638444588e050eae009c7e98e0305a2008405d9819118a038408f8df703c602140c98063016e043c017801b0f0a1e847d6839f08620f6c1c4819d025216f42b281d09f5b3f4c70198191f5922c67e98e03210a37fc08f8df7075e22c27e9c5cb1c2242146ff811f1bee078c05b802701760cdc7ff88c53082392c6ba48c58b9660ba458c2d1303242146ff8fad075a382408f8df70042009c05d84f709f60384706810524f235d49ce8dfa85a360642e58e11210a37fc08f8193033637dc0f183ad1c12043c01780bb01be))))) (q (q (q (ReplayFast.packedGroup 6 0x674708866d045a0674708850901b200346ba8543307a0bd487088f6845b067470098190daa42fc3418dfd056a23ea0add8451c1203641a3800d1aea02ec9508dfd00760aac1a887770fd260ac0ad982f2669056ec228e0901b20d1c9508dfd001a35d4155803b06a21ddc3f4982b1c2260648a386d502c238040ad83de82c30c7414b415b80da03641a3800d1aea02ecb8b8487306237ea06cce0301b205840ad8dfe82c300346ba82a7045a383470180d900de05840068d75017609f46fe83311c0242bc3e390b1069e0c94705809101c20cdc19a8e111c0a13f43f0432584fa37f41988e011c06058485787c721620d3c192822d1c1a0364037800d1aea02ec27c87e11c0a0cd447c80e0869f08841928e0301b2037c28685151c16384487f879886630c941168e0d1c060364037800d1aea02ec897852d27ba143436a8e071c1600f424e916484fb08b47068e0301b201bc0b0800d1aea02ec13e4325845a383470180d900de05840068d7501760a6c15f82b91bfa37fc13ec27d0ede420c83b93551c02384428a912e84fb00346ba827d221908b670180d900de05840068d750176067437285071c2244bc2a18e01065208b46ff8221064a0a6c15f82811bfa420c01d876f27aa0cc46fd432581760364283822d1bfe01bc8978e0104421b940ce8e1102c20d9c17783250f8e42c43cc984e864b00341a78d74845b0ae4199933481b308b437280d91bfe0ae4ba440d9845a1b9406c800d1aea0c940768dfb0a860cc63068e0e864b08b40ce8e11065a382428186e501b205840068d7506d21d74c1e8542845b03647048161001a35d405d8e0d04fa126c27d83251c16446c855883f045a380404791271bfe0cc436a86e30a56384493e832d09ee4f741508dfc845b0b1c1928e0b1c1200346ba8e0d0936036405d836d1bfe0ae49e7822d224e1a1c4b28e1086db05840068d7522362084837834f854e42ba192ce091c1a13ec0068d75093609f406c8161017602448938dff0a520cc41928e00866305840068d7501760cc4897836b06da01ac182829b1bee37f41d4834e864b0c9480a45a791a2431c9a1452d8662619a294c0d9017602448938dff1c1a38240068d750dc6384419682a709ef00346ba827d301d0da600685be81b3058470480d92d520bbc0b080d909ee037cc29836d1c221b5418383111c0237f410f87d90cda1e8a06cc0df01b2034c0068d7501760a6c15f82b91bfa37fc01d85171c224d54841876f06a244f470643518936607a0b0c1611bfe0d44704864b1c22067437183691c190d461a88e0d25123f4446584f286a3144c1a844cf8a3212742679165086e607c350876f102a12b21a8c00d1aea14a415f8dfd007605846ff829b017617d4703849d303e1dbc84191db1c0a0cd41a8452982c237fcc298e110c96382446585291c1a4a247e884f28a5314a4198830706c914a613e98531c2205846ff864b1c12232c705800d1aea380422484aba54e381a224c66d0a32140401e849d099e10dc05797eb0c5645f2209c7c30eed0d4603780e10056123a0b0c2b90666058415c92b31c0202ec1a88e1106664cd40ad8e09001a35d49e7849b0a1e1a14705866d001a35d49578dfd05720ab4515435185720ccc87d415b8666056a1a7d7af0076233215bd05105250a5e178834e84f312ac0d54203a0c63842006d8011bf65fec6fb806303be09e4706827d001a0a6c16182bb0582380c6ff8dfd306e0ea49f587cb218e41bc7fc87b90fca05642968353001214743c5400d801a0046c228e08801b09e470698011bf60d447058013017600340428df9276a17348e0400d856e380cc1b97fb1bee018cc008dfb03be09e4706827d09f642b484a882d0f6600342c582031c220d447058511017608242fe85f30bf217343ab927323a23812006d8011bf65fec6fb82791c1a09f415b8e03306e13ec0ef800d0022425c24b839f1c0e5f9c06582970761003615b8e03306e5fec6fb82791c1a13ecc008dfb03be09f440f8e0f040638441a88e0b0a22021c0068e0109120cf433e84130d99080e15b8e03308a383c70482791c1a080c6ff98170a510adec008dfb235609e4706827d2ff637dc0ef80630206112470884fd057a02046fe801f03160adc70492691bfe0ea4196985727d50ade13c8e0d2ff637dc23d8203056e3f5a224c2791c1a60046fd80bb0f0e1124c2d8e088a5b606410444498a220cdcc20420388f605f46fb82031c061124294420382060af4a7a8dfd073e0adc10145299c12609cc008dfb064613ec033827d057649943f4817d1bee077c479878a895f38246ff8ffd305d12ae1ed91de890f380c047828b051a0abcc0c84871c0a0c8425582e505de5e4c87844aba8c20e7cc0c801307b60e048ef880d10221dcc8508a29077e37da243c1fd00e20ee40c3443188620ae49ff4431a55e37f401d81071bf6042c706806101c6032ca3082ad00e60ae43b982932566169c70088d10a5a445a1d6c61f0c890bd601d83233032505c03b8dff0ede01b486680bb064649aca0b8e012e2e37fa116c341266906761168e030dc2142c28c80bb033a031406380cb24f204146fd8d75075a37fc70784311bee0bd4700848709560784702859f307512ae18f82af30321a7c69a8d370956381c01e93d50eee1fa41a683530d2a4b5a255c31f3032) (q (ReplayFast.packedGroup 6 0x1dc6fb800d0a320674701810d1c1e072c3b78793267e162c304881c8397001c0669829039505660ac90792ec5067603b8007001a041c0c3407584060024000839f00ee37dc0f3800701c600346ba819d1c06042c706849d256201d20cec203010a37e4004839f00ee37dc0f38007001a35d400980bb033a49e46fd815921d21e6c0da881104f106761cf80771bee36840068d750ede0abc0ce420380ee37dc0f3800d1aea0e7c05f87631c0507c6111914082b7056c416908f0ede000c87180751c0e126c0e5c5f51c11056e003810b1c1a01dc6fb80e3001a35d404380091c0205649ee8ff91c0e1dd487140d980ee09dc1e04077affe01da060c2b5052101de00380e3019603140068d75002602ec0b880d91c0601dc6ff83b9077e0edc7028321055e28a43b7877710161fa41a690f105de0c841cf8007019a032c0068d7501760bc42078e0128c208ac1728dfb07b6085cc02841080ef036403b8e09000e0034060827d305a0432060c0d91c060c7c0068d75054a01dc7048013017605c4060839f000e038c8ee875d050a5eac703849b210602e493c876f04e637ea06cc0771c12004c05d817101820e7c00380e3001a35d40858e0d0936036470283b91bfe0a9c03d876f210644e400380cd0196192c70887573085036600381071bf6042c70680771c12004c05d817101820e7c071800d1aea01840f080bf1bfe0cac8d88dfd01b2192c70886e3057e056c703935b21c6382c3b993ed1af1056e321865c81b3001c071800d1aea0cac8d88dfd020e37ec0f0806123ba381c9ee85a71c0102fe003800d086235d203bc013017605c40608007019a00346ba8e0f02f645acaf4810d26b649c2005c1070321001e0038e090a26001c704800d1aea01dc6ff800b017e37dc0f38e05017601bc93a8e0103e21dbc84191bc817f072c0ad8e0d017e001c704806f01b201dc6ff831f001a35d41528013017605c41cf81f10ede420c833827f050a3804002808f091a45ac0708e0b1c0e0cf42678e1083e3072c0ad8e0d000e38240068d7501b201dc6ff82a5033a618a0e5c0072efa3822005c15b1c1a02fc0038e0900de036403b8dff063e00346ba82a5303202ec0e58e0103e2381c01e849d033a44643b780890016420c705827f0a1a49d41d28e0483e3001c704843b000e382424780070909072e0ad8e0d017e001c70480d900ee37fc18f800d1aea0a94c0c8061010e42b43b9819d1c0e10ec8d78202833b00f424e981e82b706740038e09001a35d406c80771bfe0a94c0c8fd11c0e00f40ad90d51061056e0038e090a0e123c21995e902b6382c70880bb00de07c40e592751c0219b405f84ad099a45e42d6860b26f508b60ef8dfa83e3036403b8dff063e60640ad8e0b011200346ba8061017e001c70482a51fa2381c01e9060839738140f391831bed056e00381f0817f383cc398e11000e38242cd928a800f004c05d8007017e072c116858b018205c2003c0130176383c003839f02b637dc2cf817082b7001c03b83b0800f01dc6ff815b1c1a09f40068d7501b20a9418f828521061dbc3e7889510460a5cc0c819d1c221d7424c8e071c1e46c40398dfd000e0ed42448dfb0b1614243e8929d0daa1d2435b429780ee37fc0ad8e0d04fa036418f800d1aea0a94c0c80130176072c116858b02e20e7cbd5427d8c960882116c27d09fe08b4705427d82b6383406c80771bfe0c7cc0c85cb044108b60ad8e0d0a1200346ba822d093260f4c05853e845b056c70680d900ee37fc18f800d1aea0a94c0c94170443067470841cb81b201dc6ff800d05a1056e23d80d900ee37fc18f800d1aea0a94c0c80bb302212bc24d84fb1c22056c700808f067a03840358df70396238411041cb83ce072c702415b80ee37fc0068d7501b26044708847b095e056c7028343045a072c6fb91ad011a0ef20e5c3430176078c0ef8df91bf602340e580e0845b01dc6ff808709f600346ba849b01b20c7c152981904430184116415b80ee37fc110815a845b20b4116415b801a35d424d80d900ee37fc18f82a53032056c13f9083045b1dbc03d415b80ee0e946ff4077801a35d406c981902b60c6c1a08e11067238041168e0d052e382424d80771bfa0d1cc0182f51c0e00f4157800d04fa35d214bc22d1c1a056c19c8e010682384418d80df01b260640068d750bea381c465803d093a382c14b844884fb0d443bb87e924c901de01d82ab05e25d9c03b422d82b60ce47008087067e38141a08e11063603640068d75045a382480991b91196111c70585010cda09f415a93fb073e401c1db8df703ce1d8a13ece01303200346ba8dfd05563fea116c15b06723804043833f1c0a0d04708831b01b260640068d7500c2140c13e822d1c16558421e84e51f9a1994b8784732e2601743c58dfd0fae49aa116c15b067238041a08e1101b260641a3866d045a0a6c15a9754845b056c19c8e0106823844336827d01b260641a3822d2eaa0bd6321865e84fb056c19c8e01063603640068d751c0e00f424c827d052f60640068d7505360ad403b8dfd0eee0bc4bb7427d801a35d4703849901b20abc508422d801a0abc6ba415b80da03640068d750176056c706909b1c1609f470482af045909f60ad8e0d00da02ec28380e1005646e2116c15b1c1a01b406c80bb094a1424b8b80e11c02) (ReplayFast.packedGroup 6 0x56e2418c46f08ea015c278482f8a4a3e8a410cc4d285e2bf240fcaff103b2d641e78c509037206440d86a30d4a5074595481b903651a435583cf16f9206ea0e8b309033206469186ab1a51206635186a51a412056afa8c549023349c69786a11a59202e25b846309e5201634595128fc3303409989c08fb317a407047d78e2e1c6463047d38b7e0aa41518f12824304841c547cf8d3621ba3e5c6850cfe0cf436847c780b636d22e5c5cb1c2638523e1d1f127cd1ece17182348f4b0dd41ca47a3878a0f1c19f82b68f43129c42f86708f330de46f6479582d6415c14b96712d7d1e363a1837711511e2e39e88ad11aa21dc9044789816e1c34910478788b252da3c2c1d907f6421a3bcd1610d091d8e0a8857f2ac91d762ad84bb2f36161a3a9c4bb2f351b663458eca8d9b50fcb5d46b78a365482043c61f016e0eb4991822500aa0c3404346798e5a4aac3294673a08e197646b860d9002216cafd83e28b97024c7098ea905f63aea2dfcf1f055a37522d5c33f2331169e5858b0508ba2c1a2d1c05b2311151607d80b08a5b12ec6c7900d09e21c3c295c057231114a63a1886e83ef07dc19f84268a1b10245f3450781e60f743e94199810a087c58a81988a03141426244f78b5a167c7bb40bd859202f2267c8a70df218ca257c45d2bbd12b608e9488895711fca789048890f053c2c187110aba157cafb839c87c319cc40283e0890b4f648a94483823206b2224c053298d07a608c81e9035910ce07d8053015910c62228490882315a42b38fc8881f1aec8e943bd8d3e41621ddc69b0d2e2b021dacc5718ea32921d8c6912e5d0db601882e505d60cf49e84369897646a21a7c627016d0d1e29186da86731a2c96843378d761d62198c167070251aa192c6bf23290c8e234858685eb0de40a5839c85a31bd43789218852f0164027818c85230fdc216428586f252c2140c31907f21bac278427d8d2656da13cc52125ad09ce3908c22845b484c2ff86f50a890886048806d068232aa10ac0910a1e4a32101c1f52bcd07c638487110789072e23f8654833b536c30d952882c337bc24e8df082b7187c32c4159a42a5dac33f411f8bbe5e9407040d98ab25e5a060c69b29a502fe34d80951f7102f6344957a81771a8436d40b98066189c17180b789761a12043c0ab019603fc80682e680ef00cc7d795fe80eb13b4030c4f3002703fc05540118e821c64764400d8e1e1c1c1e1400986864a42003c6c90da21444342400389d24ab2000c00d00060004003819d1c060434191822080070004003800d1aea041c701831f1bfe002415580031bf900260008007020e380c1908e05063a38041918e11063e37fc05e80090ede611c2c588c51c1d002606c80068003000400880771bee001c00684fb24f202da001c0070196088c14d8292800300346ba80b91bfe000414d82af055a380c6fe82232799000603b8df7000608b400181590eee1fa43b78819219a01dc6fb81e31bf2000405c8dff010e01d47018007002649e400483b30776611470480611bfa02ec05f8e008177001c071926b02c2199436a86d924da3842030c00724f2032c06380c5001a35d4009822303e2381c24e84350906383c149858b300623147084009800e000c0ac876f219a01dc6fb81e31bf2000405c8dff010e01d470180cb0176497470080091bfa0ad482e4009843e43aa001c001017237fc04380771bee001c071800d1aea018483080030076423c6fe839f0011021e0098087010a38046fc80bf8456047a05cc0771bee0da405c8dfd043a02fc3b79083075209fa05fc0b91bfa00346ba803b06d2001c0718072817302fc7018369000201dc6fb8007019600346ba80bb017203040f181df1bf237ec93c81590ede1de4841884102b63824c088e11226e1d5c1cf842d20ce168a0adc00700ee37dc0ef8dfb24f2078c6fc83690002033406380c5001a35d4009821502b6072c70387a50ea5072e02e843b00663fc42d5916a82b7001c03b8df703be37ec93c800d1aea12742554159800e01dc6fb81df1bf6036693c80e3001a35d4871807b1c0e606c70491751c1d030605f8e0306d201dc6fb800701c603340068d7500c220b4856906127261dbc86380050b1601ec140847f131902e603b8df7000e038c0068d75010e021405c8e011bf24ec483d40bf80ee37dc00380e3001a35d40838dfb03be392a03ac0771bee001c0838dfb03be042c70680e3019a00346ba8061105a41843b78003007a01ec8498e070936162c8b58e08800301dc6fb800701c603340068d7500c238140f380011c06042c70680751bfe0ebc8d8815b1bf901d600080bf1c05000603a800d1aea000415582a5039637f41118dfe8003001c071800d1aea01dc6fb8e0503ce00048928dfe800301d40068d75000200ec6fe80098446001c06580c0800301dc6fb8e0503ce00346ba8061000e038c83080751c0a01dc6fb80870002002470080d91bfa08940e5987102b1072e00380cb001a35d414d82a5052237fa0acc00701c600340398d7481b338140068d75001201dc6fb81e7000e038c1d3815880eb01dc6fb8e0503ce001c07180c7001a35d4009839f01b237fc1018087011200247008e0b045601d470397231bfa072c706810b02b2380a0e5c013010e380411580891c16001c06397231bfa02146fc8009073e))) (q (ReplayFast.packedGroup 6 0x14b439b85610b3e05ac2d886cd1196454a366c5e70bc61cdcbf0984c8b3f167c36690650bce178c2e883f9080214b42f287370ac25b4cb42900b1ffe5f8483b91528d9b1b3478f8bf88d9b1b341fc84010b3e179c2f185d10a5a179439b8ecb1e3e1584b6983fd20ca5a148058fff2fc2454c837907787f25a142008e13097659c482b80a704be0c62837caef17e22fa44d78bd320cf2fcc22c90490eda5bea832c6cd0cbd418e60286ab180d202e6888d152a163462366cecb0ba20fe4200859f0bce14b42f287371e3e1584b6983fd2d0a402c38797e107060e148a9880b087a5fa4b0686cd00a2061c0fe8bf9196a52645f7480b8e1e14b478f85612da60ff4322831704c209acb38880b20c32bbca5e8bf8a0bb19141d6844a9d3350c457c452d8bca0ff42968b0107fa14b456f8b0305de0fe446f881b88123c12296c3f907fa1004765881b0b6e14b462a8b5b1776302c5f29667186a1cac44c936911ae14944228c510aee561c22c8e6b8cae30fa296c81b0b6e0f3c1e98a0516ba1c7c78f8b49168e3b2c5a8881b0b3a414c5ac865720b2548474c869f0a3214b246fc8df1679206e1fe83f905de39ac40d88dfa0ca2b9240dc8df07fa3fec73583f907fa237c83084090bca10a482e861f0d92206c7c8505d9d96100446f8e6b07fa4184204958704c2191422788991e0a235c5dd9385181539ae2f28b5d07fa3c7c46f901316b6561c5aa904911663ecc9148b570cae1a245ac48dfa0c641741fc84010ac2419c73589a7136e26a434588df244226ea833d06320ba0fe41fe856115f22b7c572868b11be488457e4e6ba0ba158473592211d3250ac34583cf18993a665a9868b16ad39ae831905d08020fe476585e5085215842c591d720ce246c5a98b4b167a1a2c0998b5709761214be0810f16aa1c9c5ad8e6b0ba2555a735d4991d1e3a6473595210402077c20584f92185419e17788df20cb0f3c7ef48df83261024455880911be2262831c3fd20c3179440a505d87fa3c7c8095057a41650941e0503b8a4a54827f7d12d06313b2e7f78eca9f73178c20083f91c261584b6983fd0b6a3ee42c085d10046095481d4fef8bc610041fc8e130ac25b4c1fe8fef2b0e16d496d8fb904aa16042e88485004640ee27485e50bce3ffc18c822b05a65b841624fef8bc610041fc8e131fdd40c615c942506313fbe2478e0a9d970fe42008fef1d954056ba997c0a0275cfc5fc4fef8ac25b4c20083fd07f2404c236846508ce17942da92db1f72174424280230c46096cad696bb0bc6179c7f785af02ea4144ac38fff05893fbe16c970f22c616c43858feea02716d4923500b878e0f149d487a29fff0d5c1ae97e29f731584b6985b525b6385cb43936e9e3f3ee42da856107fa3c7c7dc85e50d265b4c2c085d108da18f42328fa72d763ff640f8ffb8cae561a7fcc3df05320d04b874fef8c7a190c16c82352e1e0d04ba086570da13f9638585b09f731a4c7f28c091fca1a4c6288fe51f723c7c349868d080258ec1308c4b0c3e1794322844f137a5bec425944b18a53f967dc8f1f08020ff47f78ff90cae17941e98a1108aa3f927fcc3fd0cae5a627f7cc0b05de3f7c7f78fb91e3e1a3420083fd17762f944df8c4d08aa5bec1d6884d046e1fd43d24fef9f723c7c266856108020ff41fc82ef089e400cbe097e9247e179432b8fe518163f7c7f78bbb0aee4b7c3d24fef9f720ff42008fe518162eec5f28a250aee000442484db055a4e227f2d69907a6263c513944d2df53f5e96f83949f730ff45808f1f0d1a0ff457e861f0d261584b69840107f23ee4ac3965b2f82130457f85e5291e5a142e885e720b2286c1ac869f289254827dcc3fd0cae2bfa78fcf1f1f713f4e4db813318053ee634b83fd15f21a5c61f84011f5b26dc6018bdd08aa5bec42588bd2a5916862d08c409f4f5a1c9b64f1f899a10041fc8ecb8b6a48ec9a084849d931c2c38891129d7715442c64ea98e46154439d95f30b193a4eb078731170d392e2a8955125c9385e09f814d006508160ee82049c2712dcbe14e1181d25db217fc68f05fd383e3908e169c1b1a448054df78e7a37da0fbc3b903ed08a611497569c1716d486d4e09866a5902703c51126bd10ce036971683d31d2497341d383a610ca0e3c1c703d138162ac97909c0703fc8f54e018d3254da6ffcd912cd50b761c382dc9bfb1c6497f4dfb8d16577a181c69906051b7639f86dc9bf31a5caea4df78e3657726f8c699281137be38f94c28a2b19fc3428515281d37b644e8c28840717341014db580b240ea6d0c1df0411081607382049af30ccc9474d7583c65dda69bd095218e60848e64d358b9a3fb2450c709114105866f781611f2532ae383870f086131d622e923898c3053c96d4c578e2a229c86f88750de64ca25bec877117a520431b4b31ab2e437a595c65710412c562ff95c30b812c2e3909630960f57b47d44b05916e4122560c72114571a6486f4a29a1be1cec37c9332931b064c2e749658d264c024a8c6992c290d1e349834691f711fc80e48f98e32486247bd75f2326160a470c40911a9233e986873a919b16e481848c987860f14462d47b25d523060ca961091731a54453486583e606ba42fc7170c261a5c7f993289083015c8ae483f8c26193241ec0a3096105860b08f9c906b1c441c083830356) (q (ReplayFast.packedGroup 6 0x59c421c419987f25a1420083fd03323824216920b067e52c41c297ed27ce0c620ccc16b08020ff4a2796532cb610cc0aa97ed27ce00646bc8318821f01748884011847210041fe83f905de37b400888df032a5102044c2051351010e1de86e680230ff42db958705360fe42ee80630c1e08e420081af05de3bdc008831706220c2c12f82611c563b9c77280eb1c221f943f187730efa4b640218da51de205fc8fa97d2802316dc1fc85dd24de08e420081af1dd6018c77b83fd2b0e183c10b85d905de3b840088ee5060e10cc77382c51dc603dc190817f043a4f1c73c40118b6e0fe411c84010bba06bc770926f1dd6018c77b860f05de0c9c10f80111c560c5477380f7278e5e4c73c817f1b4900462db83f90bba49bc11c8401035e3bac19382c71dc20ff40318ef72b0e0a6c6f6860f0b160bbc04980eb00820c641af881f03c20044a4691f502fe05cc6d28ea100e60e9c0f3935c80c70fe411c84010bba06bc2db83fd05de02240318d4b1a9a043c183831506223b947158ee10082066493795871bda52342ed8eeb05360d7c2a58815064e207c0f09219115e0e4c3ff854e83c31a4434490c4833316dc0b5919b0bb6063c0c590ed009a48ac088c38502a9043e03183f9047210042ee81af0b6e17f4773810f02220c6c1908eeb0bb610b2088c16b1d420e7c2c5840105de06646d281e1022202d407480f31c563b7418b817f1dc2422473c411182220d320f0c2a90c3a3b82088c7e50fce42543dc81111b4239e40bf8edc833301c48cd973c821f16dc1fc85dd00c617f493783f9047210040d78ee71dd60c841fe958705363bac20082ef021e466c76e410f83c213fa04dc25504be00ca031c0890b6e17f42c583fd07f20bbc2ee85db0bb2182c04d843703ba018c0878e5101e608243db87bb212a1fa46ba8e1902d610a4ac38e550536456a087c3fd07f20bbc183810b1c9243b472a83dd021e2b941e98fde821f0f743e489211f4d018e2db80890c16026c21b81dd0bb2176c2ee85fd047210041fe83f905de022c273830f062e0c5470180ff09ae01a4070831b223a0a6c03197ed031605ac21484ff1d1613dc7b58f591e463dcc0898045036e019c21a819880c70c6c0ee858b021e059427f8ebd00c6122227fc0f3069a5dec1044437810a08e42c5840107fa0bbc71c84e7061e0c5c18a8e031e1e3bf477c8eff1e12087c1548049086e135c27f97ed02ea043c752806322f635d227fc08503163a1c2d6811320e23c343de80670eb5135e0c7819102ca5fb2244c0851eb23c8c7bc8f731d7a087c3b28d74840b199c4e0409b8c1617642ed85dd011216dc2fe809a8237400cbf4409b8472162c20083fd07f208140c5818f00d201340828155004e00bc08d80e1087235846ba879b0fd20fe418d83fd28762efc177948d2b0e37b414d835701363bfc074834c88731cdc83684d8840b0ff4a1d809304720fe45df819308020bbc0b58165256e5234ac38ded0a96026c10281bb256a483490c97e9094a135c2799012840b0a6c03582ef21e636bc0ba81051d0e038401f831b06ae40e477f409b8a9606e40ee80e7040a46343da803f24321df490684d7013502262db823908020ff41fc82ef0ab247d48db813f0bba380c044806b02d616bc95b97511c2e36d49518319227a0d5cac340898b6e46dc7018fcd0c1647d49ec85db08723a8476e8ef51c56039c7e880890b16382c7798429102a13fc77583a7212e102c59e44398b6e46dc2ed860b1f9a063c82a829b020a380c2ec85dd0b1614b471c8e191cca35d43cd879d0fd2208c7e88e0b1cc210a440a84ff0872122472a966722b60e9c79f8e51123a3e9e8938e428a5b16dc8db8fcd1fa216dc8db90550c16176c2fe858b1c1610a46b08d750f3a425441187b7040a3c3c7808f0d0a5a10e424488152cce3cfc15d8efa9ac310a47628ea5102a06e44d486678812269a2a6c0e525b114b627f8fd11e19121642292e284731744296856d07f210042f282390e6e10a42b083fd102a567cac3873d0b6a4b6c2c08485029a10f425286672026153438a94972cce195c5f2853d0a3e35822a6c3fd2026113cac39317103e195c239452d84721cdc38e85e50a5a0ff4a1d88150a9a23522a7cae511562b7a2a6c3fd07f2205439e90df2ccd08e61fc84010bca14b41fe82390a9a3154a1d85e516062e6c3a18c0d0fc20b4486f454d87f20ff48329153047217942da8fa70a9e205211cd06522a60fe429683fd1f72153411c454f9c1616b491d85610b02016c21e96d32ce2179c2f2900a8a9b16d4580871b12ba1584b69923b0b0210f402d854d2cd223522a6c40520de599a11cc4010a5a0ff41778fdf28761cf445388470fde21bc46b8869186a26fc580895f12b62eec60592770bfe080490c87a505a215dc0ff854f0a9a23543a580490812102c85d974321021fe411c83d8a0df382c2d684d8a0cb14b4832953507f217945cd90650e2a0fe420085e72fc2475c0c985e50a5a0ff43a188af0ffe2c0cb7f8405079e0f145ae50658bca31541fc84010bce5f848eb81930a5a0ff41778fdf0e7a2c0438d88af0ffe22acb7f8b5b080a0f127ffc0e701313ee629695349e3f45dc4554ecb97ca1b361e78b468ccf0ff4a468fb92b0d167e71988690e32115428f94b70c0a06f498c42cf8cce0b3a296c3f90802) (ReplayFast.packedGroup 6 0x3f7c0ca8c0b0e82010c62386130ab20c9c1778fdf06ea1c6c46388ad114e48043d788772a560b1c31982370486113c512858706be04ac18c8093038513fe02184e7181615646238741064e1c6c27f8c3f28e2113c28ac5b50b0113fe200804309ce26fc1778fdf032a302c6238741064e1c6c5f2852509fe480496b82c70d3e1a84b878c4c89ff1b543448693189a2fe430f9485243d139e021840107fa0bbc2738fdf032a26fa27bc61308b237f2273c54b0ada2eec26bd2e32b76210a254c691260512263a0874315cd105638b86910a510f9657a89a3032a2b921f1c7172a8d0c9e1fe804316010b2e2a58743243103662da80d883c3149496b41c1880226fa0dfc30f062e191491f8684808708e4200804307ca06fc4da89b9209222d41e78845134e4aa497189b0837f08e41f2848906ea1d0c02183fd07a606fc0ca8a19113a308c390904921be22d445987ed108a1e9411b81c118424aa45ff8577089e195c1d68c270d1230920e0c721128224fc38a86130d1618c43b38c250aee151c5ff92db0b6a04fc0a68e0b082a0b2a0dfc3e50086122411c83d3037e308c50c83750e860bbc390904921be22d43d487ed1002070c3d283e323fe024c11b8041058e0c9c0f0831906be309a0dfc3e50086122425481c107a60dd438a82ef09ae06fc43488b50e764c9c82486f50e3a312461c84e70f6220240e183e323fe024c20282c7209e1d6462286e325e2287a0dfc3750f521fb44008529037e070c3d283e323fe010410f8327049e43143e0868d0efe3ffa26bc3750e861c5409684d70f4a08f412484f7116a1ea44008529037e070c1f191ff0d163ffc193910689ef0dd426b87a504921d0c09683cf0e764c9c37a84e70f6220240df81c307c647fc0ff8fff064e61543bd44e790c6170a26bc7430e2a1fac3fa87ff117e1d1c1f1932720921a443458405189231142078c4289530f9402180110472307caab8c2f0e424aa4600854b2585121624288b483830f941e784a90ab207045a344a987ca0f4c2548239080212243a180430e2a2f545ee89ad17b228442a592e3032a4864421884d0d221ffc3d887f517c647fc0e187a506be0b1c0498ed0895308e45ec83e5079e12a41e98489008618ac1ba87430e2a10041778bd5135a152c9718195108621345ef88590ffe1ec43fa872123f20f8c8ff81c30f4a1d9c337832700824312254c559125624a45a392db027e053439b843922520e0c389448987f22e541fc8239008612245c68b8f27ee4b8a244c3f907ca15641e781c1167910e62ac92db0b6a382c70b8415887616021f2c01107fa1004010890d07c9008600b802100d201ac7f08187031e16d40aa43e587fa0fe457283e504720ff402184391bda065420a83e507fa08e421c8ded032a10041fc855925b604fc2da858103622b7c57d9049116a2004bae854f074a2054771873320a25d4470b4439a55208e41fe8af507ca010c0ca841587fa2bc4971884310b2564a1f2c3fd0802268a0e0ce0b0b6a144c2fa8580808710041fe8043134607040db813104720ff40218af515e20ff42a58afb209213dc45a41c180860ff411c8af500222bdc21c819502622bc45768489116a22f43d4885b10da07048fc96630c0a024c25295ef15dd0b3e080918a84971efc12542cbace200cc3139330826304ac96d412d8d2e315a056c0192ef1010e09592db015a135c5a58737087208e45ff84011362065449c8935008613fc2a386f5025a301c30f852d09ce1c4c21e9671287e5cc2096c439002208e4200804309ae30045ff89b1026204b427f84a90aaa1bd405682ef0a2a06540968131126624dc1ba87430e2a5bfc1f2832705961d842e287d5101a218442d8fc3059e23744348d910c0207fc20a44a98aaa1bd420089b1032a24cc49b83750e861c54252852d180e12a428a96ff07ca19a416592770ec207fc10088d08a5b1e4416391ff0a2b408c39d44ff8802135c21c823917fe26c40ca84f7116a412460244f790b6170a273c3fd0c8a0984b4c44d78802010c21c83750e861c5411c8133136a152c1e9898f04c226e43909049116a211445493bd0c2251da021c2390802010c2b681331fa626d42a58133072626b4a8784591092212c5be404382564b6c021410987265cd2021c011015a04ac60089351272300c5a5816b07265614b9a95d71812301c1af8043181a103c35d8423084a1b9c75581090f2e061a021d5210a32010a21cc3f908020ff421c44438ae2113c1d640ad87f20ff420080ad087304ac4d48ae502664b6c5c640ad87fa00440568725073e567c1e7905315d902b611c840107fa10e4056839f02662bd457f854b08862054204806288870654392871508861014bae8803116e12268248afa8887103c57d8afd0c36407a21cc39f02560ff496d948c886f022c18c4433885a0cd4a5643bda58a23b2190c02f003e0552141d661270106665ae83d1144d02b61e789a280c70654339401187f216dc2ee85db0022018c0b5873700da01bc06b85b1085a1c449d040638bba16dc031860f0bb6176410b801107f20c840cc816b0e6e063414180ad0b620d360f8833f114102b6068816b07f21004b30801f088610ec223851509da020482b80ad06ae0b0418c428382d61cdc10b842d01c207c4b29802b050644fa190c5b7236e17d4705420581a2)))) (q (q (ReplayFast.packedGroup 6 0x5c459884f116a20dc49a92e10ab61fac2c3846d12325b141c489550df61bc427082e30066511c3ea44e1802e246449a92e10fd62554b62855b0b0e11b430f83890e261cd41fb83fb08ce113c3c8970b094a0fe48098745112e138454d8095138d256600b91608fd724d42ea8017126a4b844aa87bb0ab624643f585cf07de1a123f5c017123224d4970814f12aa1eec0a6855b094a12ec2618e1707120b8c389970b0d021cd434f86590cc256342278be5103e567cb9f87eb112d255639f8be0929f16d491d4949923210744a1cb4717ca0f3c1fb8aec927f12ec1f486829277005c12b95f70c4a26a2101c2030cfd24d63a08bd89253107c3638758923f1894b9849198e862e223c0c7411f890b362308580812f010417b821f012e1e0416649098e7649ec70d48ff89323d1a478c61b2c2d239636f927b0e751ec63d88ea71d590ec621a905a87471bc437d92c28743152447c420b8e223f92103c68d25d102d610580b5040d035e24c8f0a81ab11643099451244e4fe2063c5bd098901be388858680db4a7c0ec406b8e82229a034c68f2615009634b8c748043184c969401780422424036806b00d22574a4a83c11142101400b802512761c8c39d88b5100221140379365123e5bfc2ea893f032a239410988cd030e24d409592e280df25740109634804b01b481b85db2d09005e4ae8929002e25644a190530e42253a010c01700421982011c2a31b6d00860108265129208dc03580690046061cabf96ef1252005c4ac85b70b7224ec4ae89350e460ec2011c0170042256413289490d2224a411b812b029e24d422c94c50c75008600b80d7018e01b403482c507fa0daa00bc0d701aa01bc03580691252253c0108919292a24241fb891f084e008c4b18409002e365c75f8eb30dc2126c761401792ba24a44a78021292a242448c83d111e20fdc48f802312c6102406a80d7084e01bc0368069004a005c76383a908fe370449d865709323d0c79e85b508e9008e0108919129e525448483f7123e0ddc06a80d7084e0e84036806b00461d6419b869f12aa0bb430d83fd11fe0b2434783e1074e0e947574021929e0e84494895d01ae0354036806b00d20f1c1e088a126c65bdc1b88381121210b448f83d311e200844aa970b2ed20d7c18582c480431d0c035806d0782101438a861b0746176c0109187080223fa1d1c715127644c488f85d50aa224fa1d0c94f07425a1c1d180d5018e01ac03483ff04325bc40c743a392ba5a1c38e87330e6e258c48c873d07a223c41fe88ff1456195c4a443a192522574063806f00d601a400b83a112761cdc48c949507a2242447883fd0b6e0ffcabf818f0156053c8cd81610cae5f4a1d0c95d0e0e01b403583a10e6a0f044b19685080a228c34f86ab12aa0fa434043a1925211fc4ae871d00de01b4035891907a223c41d08f4b1aaa3ad432b85b9074639b21d0c95d07a223c4494847f00de01ac1d483a11a8a3b3c32b85b91cdb252449a86131ccb1164728c5491bf902ee34480ba85570aac6e54e49832a55f271cc457012a147cbd64e378cfe1a1419e97729c5b0cec7644e2b82020614bf385889c371a4c9824e19aaba518a704c41d066d11e699584792c3d0ace1598e6c9bff37fc0dd81b91d0937fe00081b71c6d0ace71681bd036e386a027c04f0566020406598249b6b5bec0998fd69b432bb450883d317c935e604290a29ac31c4c0ebc5c90a1e075a6a5c19521b90a4606782908b631cdc2d893810e222e5262bc7170e32333a075c0eb01ea38e260fcfaf0b0d2e5680396b6942f2d3460d83d1142d2df60d7812895cf0de41e249b98aa22ffa4dac02f276926a638989378ad2159c019493396a630fc1e88a1c9243263c4d383d1137d04de074803f807e04da46fc7590bf523461e88b58917f0ab49ea411d823a4f9a455c1ef0c1d218e30f87ca909b186c35095e2907f4f9cbf486449057187ca43482380fe085c08648118a761b9a406c73d0e862f42403c47f1ce91faea01834683cf189c16c868083bf1fac0f181df03ce3b523f5c7eb03ba079475147eb9d3e3a723f3d39707e91f8e3e2906907851f560d487cd8ad204a23e4c08f28211eee31286271c2d1ed6ad2900c8f630ea4987478b918623543c5872b2c122dc23cec6e7020a59ba09dc13b03b104de08981bb026d1dee08585428ee72064408476788ba5314a6b4765a6964f642c1476189e24f2427646738ce632b434d8aca8ce71a6434b8aaa8cdf522c565868f1a3919a62a881950f41199e8029709093d183630d8dfc8b8b1a4c45745c38c264ca22d6c2d90c4e4ee22b6c07f0589155e16c82348aab5e5c386921e8a5b154488f451588fe1cb44388879102620ac41f94e11f4513fe1c2914289cf1a7ca02432785b2092631382348473212c97140438e4e40ba008c043002230d411c80431852010c27f8c510492195c02184e718160c9c954958a8493010c2738c0b0ab214540218c3f0a5a1a2c62684ff18a210044df82ef1fbe065411c8327089e092432f835f0dce14647e685548493311c309869f0d76092462a82431dae21c431b45558d060b1c8ff90b7100d0926623861306ea256c4af87410e361a7c35d8c550e4e37fc76b88d711b221c440088a90c1a220431b88ab0aae155432782490f9914b602184ff18a2100427389bf05de) (q (ReplayFast.packedGroup 6 0x24da5cac01717291eee00b87ba9c33005c70c4439802e10e204dc0170135385e00b8e16840b005c1024795802e1e5241ac017106939e600b94e28ef3005c3bc4763802e1d8a243c017090d104600b8410842b005c10a44ad802e12b2736c0172c65047e00b811e864b005c1924e33802e4502004c017001101de00b807689b3005c26c4db7802e3aaa6cbc017225135fe00b97e29ae7005ca314d6f802e5dd26b1c01721311b0600b86c09ab3005ca414d57802e58323ccc0170f31355600b96569a9b005cb394d47802e3eda6a2c0172ce1350e00b95f68713005c1c44d41802e44ba69cc017251d31d600b927486b3005c1ac4c73802e47ca635c01723f9318e00b8fe898bf005c7e440e1802e0382019c0170065317600b8fae97b70b6c3af4b61857e1b9a448c89117a92d7e31295c493873584342489182121f5c01a8bdd17c62f9434890df0dea0fdc57686911121258e1c0841d24351f661fb810888570fec084c42b0bca10ac084896306d22f745f28be10d162c321b4c0170d764b1c1b489c3159217ac16a835920561f62586cbd7006a5862564c6bb09760da46c782330e0e271e19d833692c7258c5ea49c5a7e2550c058496388562f742f28963138a1a5c5e949c5806a2b2495e49c3802e037c06680dd0fb1258e22e8bd292bb184c396960a92ab0b241f0410997ca2f8c5ee869108561f5c01a85e50212586462e41098bca1a4401a973521be08dc37a87250e4648645af812b0212488c584402588ba009437986f525fa4f0a4a4c12b244524fe1fe8a7e907b005c97685350bc20d6437386bb107a1b0248cc70b0e1e0df4407c3371f7a5c2a35cc61b25f110ae5ea842b0fae00d45ee8be514fe1a6426bc8a7116e203a215c4d717121ae41fe840117b200445768bdb135a2f5c099819508561294a3a42ed85da5e0c449c33b0eb1203e8248bde89af203c35c87d709ae224c5ee891917b1247e3b0891f0155246648c80350a9614d495e844f09da12943c049358a6a183c25880fb22ba1d8448fc01f1fd9246634c868b1531224e00b92ed0a6a1aec37385e10bbe538c32f44d78d72203c5c483fd17ba10044498be10d16135c5ec48938a6a1aeca5144d78a96224c4d681950266135a449c035161e38cc45a9049161922460849218901f2f545ec8bdd101e1a445f1480f8fae2f745c4880f112232043eb8be3112600d42a5921902122bb2449c03506f2152c90c9735025608dc1ce489197ca00d4a76480f806a203c43788b516c22f94392873a901f152c01a8613101e0ddc3978fc0901f00d4aa78b628fd7005c2ef91fd28291e0e19d823303ae5da23afd1a9123e5c2a35ccbd30d7231cc62f8c770d2e581401a8b308d732f545ee845d0d2e542235ac19523fd192e01695e08b4f184ca5940678b4e1c2403345a78976187c34283ef24411386099883f00010fce00b9221035212ec1f987790d063fa429c84d1813a13c221ac3ef0b9d105e236933d0b0d0ec6059931100a6161a121c0b3262201541d641e5ad5e03f41b541c981860fcc91040c3897645b43414035806a1cf45f34067802e0fecbde861f0b4e021a01ac73f17c200d430f84e1126a1cfc378873d0fd6019c35d970b0bca48542dd848d1ae635ac32b85032566355c196864b0d7232046358c6311261cec85588b5213a211421a900480cf072400b8243123224d401a83b11ac6179492f8d6b00ce17ac2f487eb2f7a187c3a1873d242a5c3c6b98d8f0b9a0b8c170832f0a0614f46a6866101c235c404281e50536038c85d80c33026203c6ab8783082d072600b89350bca497c12187eb006a5ef430f89190ea20fe40e484d10b4f02dc23582e307da26a2268c017126a17a42f597bd0d8e0384071891907ee0fec1d88d6309c214f46b890032fd256749888d431a8213442e693ed2e4635346ac8d530376025a268c91907f61e446b783ef09a235340dd89c28393005cbde861f0c8a198412c826713520e2426181c887631d5c194c3e92e1d090e3f584e1126a17942dd423d98ce582463d403589c21fac49a85e50b7617ac01a89190e7e1cf492f86591ad61b5435d8d730a06252419b8d63269a1c1c19791932e161ad46a383ef07be224c6a6919f1aad00d63f584e1126a24642f285bb1a8619641fc86bb1ae64b1c36a89350bd617a42f284e112321cfc39e925f1ad6140c11e801d006a090c8d48d592e160da42e683290e1e11bc1fa8d4d0d6a35a420e88b10226224421a875f1aad090e00b850300ce1d0c3a082e107de0fa40708d4d1ac6038c04281e502260cbc6bf80c2847b138448c83f707f6271435d8d73126a08f438787070c4e462419b82751ad2107449f88b11aa6169c6ab8243076108f600b86bb1ae6140c03384e112320fdc1fd89c5258e24d4b858d8f05c60b841f783e908de09d40708d4d1ac635a46a980e3010a0794089832f008e169c21a823d21011fae2ea893489c324d42ad87eb0b0e4b8448c895509c225744b180b9802e11cc91081a90171258e49a855b0fd6161c4aa895d09c2118421e86590d7605624aec4e1126a1fac2ad858712320fdc234952700ae0fe44ae8c5b161e31ec54e82451a7202541fd89c892bb24d42ad87eb0b0e13842278bdd17be1d1437c933320911f564ac871289c31384378873b17c913863f589350ab648144a78bd717b6) (ReplayFast.packedGroup 6 0x1a344fa415182a205046cb5125aa2a5f6c1208a56a2371a3caa74cd194ce4b8c5344c93812a446a632ccd11926170c63251238d1e1a24548511b8a42138a88cc68f21bd445e29280baa2271a345fb51118e7e1c945b6d0c321bd2dae5b5847f16d9443e0848c68a21b1a3c3468a6485af317416b9358a2171a3c437510995e62bec4788afea0db487cbe6906d273d26b623f8ea88837106c4d651078e365bca41ec5d510793a4e3918e929d771ca475d4e2d8a6a13d245fc03b117d315e38a8c5687e30fc471647638aba57fa2bdc57b0ec544163a188c0a1ff1cfc96644cf8e2e133a41ac74121711ba61c28834895f1a5c257419d8d560672168c6e905a10b7601482dc8f431a343d043398e7e0ce2843d0872e7543ee3908652a1e31c6ca7750eba196311a874c3792cfd137e34d84de9adf5ef46b748f18e5a23c2228c4510c2e18ca871cc0724a2305a7d3cf1f1f4e131a23bd0ef00b611da870c71321de15f4b7150dd8e22157c2ae8d430739436e2d0869914e10296052805ea1ab591c60650d182ea0b12148c0d10521433e38895ff06fa3b541918d4ca0cb55b486f49b993722ff2671cbcd0baa1352511d2e319c50dbe189836e91a323445114ed38e7e0e82737c13324a138be39e90649c4f064408b818e99cf4b8c9288ce69c3b069c2e74b79812a06547134b659cde38747178ed28a9f1bd439287212b1e2d94a888b7887cb0f942a750cb96aa0f3c57d50c5a77a401467350c3900a53ec61d499f87a228224cec99d133d42fe37f8638852f0a5c13a4a318d1e28c24aac37712a942ee2af8c5ea16f064c0e150b188ca0df476a50af8b6a15641668c859c2e4b6a54cca99190a1a3c54d4a998d121a5454c50ab8df615c2586c3771619429649b81a50b9d428e1e78af8a1430fdc214509d81b6558a6aac4651aa9426e0fc85f2a1331b0c2f085b9023d3ffe3208ffe94ef1d0c39f8a76a12b10949c85093ae1e1e4436284c487971cd43ec83cb0eb1423eb618a810d1a2a3a844c7430e7e2e5a1e5c3410795421638787a2a017159480546c388461b0c9a650818abe41da83dc13d1b2d41e65fb869b152134ae39e873f1a5541de13382590065413e62e904ea0df064482a860ea0db18843118ed4a0cb1cfc529505b87fe02aa82bc3b70319413e70b9204963f2c7c2b85047841e061a821c61f2cb540e65f4869b150540d695981cd0d0140be35e934ea05705bc3d150298526073498e502382ce106c1e0501f8e862eba6dad64107812c7e2a58549163e1c0c2a585491b6a275a805c7372d81401e0c5818d00fe50827ffc5790e253fa6ae590429fcb0634167818a9fc33f6427a42838c420a0a7efc50f0ec13f6629c853101c13f5e06680dd043101b61fd806c9fa71524a884fc98e864af27e2c13311f13f0e80b965a9f73154c8474fb79e1e1d827d7c405208d2f0e3a18bc29f4f143c78f4f7382e60f027acc2330d053d1e0c5818f009a3f3a79fc1872fce161a78fc55b2f353c3e06495cc9e17156c3894f099dca00ca77ed6eb11ad3be60bd83c69def108c07044198832106c0704ed582a63b5277acee71de3160c2c084611c2d3b9e2ae8c5d1c2e11a42c4452b89da14ac2784ec7841e063a702ce051d8d3b96bc785829dc340843074ec788e646da0d8c55b1d8d046608c81b09dbb1d0ca8d4ed7842e002276ac1430065117e2a883c3078e10140ab845e9da30e14b134ecf8d2601aa764c1a10f993b1ea9391669d87050400b4bc38e7e2f0a75fc54902663f5c2b94eb584c60bd2759cb4707a228424a1c94315a919762048899032a197256ac8c317c924fe34c8ad4918704242868e8717ba2f9c49f88c2890f16e42434eaf827a0e72756c5b3236d3aae261867e9d4f10247d9889897b3065478f4b898d2254d2286cb470a1a2e22586c2c90fad2c1695182ea935b0e040fc81f525d60f2a4c6c6bb0f052176252898c8faf129c2a881952052171a26bc28d068904265f2810917ba135c34c83f914fd135e38a803509ad13ae2f09607023d04263eb81091d4e2f745c484eb0d321a2c34b8a7f17c22f4c200801106d226b45eb8bd92e022f7c582885c89d713ac2019033161913ae01a801109d520f62ef883c9d4f2f74753893f8d3224fa753c109006a31842754ea59c660e7274fc2c910f51e0e19b87830ebd1f66bc287588faf2f745f28be30d221c5c3ec80351d3e2bb41e7886f168e22d41c0841d24361f5a74fc3f70fb32f8c5ee86910e2e2e243ec89ad1d3e042401a8be5082a231c457887f116a21843ff8ea515da0f3c5a38ea717b217943eb4ea7832a5c04b7f8bd7080a382cb29847b04ee383c5ef4ea58e2e00d434888c710c2053c91d8bd92e0231845eb4ea38aa2230274fc109006a16d45ee8be317ca3a7c5eb4ea1829e488a74fc6912c313a7616491fa86af0d5c1ae80e09d17032c7ec4e8791222f92742c5b90431068e25d81a291232d1c1e78aec8fb32f74084903308022f9401a87d714fe546c45a47d78e761c8c5eb44ebac322f5a036d035119a05242dc82130b12183c02b84eb269601b2084c10917a910ae07e80b082132f7444881090fae00d45f287d915da10ac4d68133079e2d1c39a8381083a486c19b8bd717c215243459218983f0fa43af4017802e307a3e4c0170f9116c600b85b09353005c4d44937802e))) (q (q (ReplayFast.packedGroup 6 0x3fd461f52758c4a4802848c53f212201fc0c852738582375a938c2c102c149be03f90bd842e063a662c73d2179326e6668cc5155233221ddd2e324a20eec64d4ab195621a5c34c8a9ea4db130c226525d9d2e43545c09255a70e1cea648d25524ba333a558cab10d3632427e9c6990d2e2a0269dcb451d2e34ea632c8a729423f4a62cc717114e575c7fa887518b23192934c19513a5499e3839200a47f1c5c45388751fea494c9f14fd399b632e47e98cfa9a772f145bd8d1d06ee48fa53ed25324fe34824d5c73d0e8634ec4d58ba5012a29f24cbc699155a1a5c4cb8a7314ca197455152658d0a3c8c33f525d88aa1164656525588ae116464b523f978a461c565523d875a355c71b43bdafa20ef291cc3a305a147d606d80c923e942a63868dcd18b93e367938e551e863dac96490a89f133e346f4849b1f11468eae091a2a4534d0478f4e819d0237a290cc717295d484e24791af1196037c7ac52099e922d1a900d6830cfd47f66ab968302b147ee017916ea3f3036c064836aa3ef37a424c8f88a39f036c06482e50d020a648e782c4a3eb0dacbd451f38d021f1416251eba7064a0c69051e9aa3223e28f0c4c31e3d2ef63a087431779477e69495d71a3d477670993390065476e17291be8cd3274c6638bad192e19a4661516f89865f02338d61f2a8a19c27d2c62505563fdc3684f8789721a127c0c6950d32347a7bfd243179e2e144b58d2e9c0b16cc756843b1c0936f6965895881f714e407d84ee8cdb19b46de4d778e2a45ba5b2cd77054e2d92733cfa5197a147c68b4d9d9b3a399a6fac59d0e250ace1598d7681d7323452840979b4a37a46fa8d8b1ba636ec6d780eb0372025a740cf8d093a3e0a6ebce811bae126424e8f869d033e046f1849b1efd39ce73a8d770932388c0008e81037239ca7b7d34f0f953a0e24e849b1edd3a0674084991d0547461a280e0a0fb41f41548ddf1ef6126c7bb51cd85d208d2766cc8b18b6148c63c4de7819a1d826f2c6230c89071e0e384832ec2183a159c2b305422d926ebcde5092e379a6cec49b1cc1366e246928b24293666ba597412e1d36266cc8ecd1b3a366a63fc8ff054636246ec8ddd092e375a63ecc7f18f947261d68d570f2147067d28cbd19be562468b441388264a5a8dfc0070d013c8e19e82e485571a04341809112b10a9615593711b760a9479142ab9e720aac78b507d9b763cbc24d8f2a9e63016c23a40e781ce41f2336c2a3054e19b26decdbd055e3cc2890d12105460a9c6ef51219b960abc79c4f499e920ea41d28ec49e9349547a14dc3a516113247fc8ff1b853cee66d95532b5e52da79bd005157933662bb8cd880f301e4788c41304a1378630d86a123d9376e06f88de9b930abc15682a71e21370e6e48dc3092e3712336cddb1bc219b46e74d89854e23fe47f849d09363d1247fc8ff1e9136166c28d89092e361a798cf311e763cda6e3cdd7092e376263fd12118fd36f66de8dc6a37b03b41044ecd893a126476651b9948211fc52651b78a7a05828d8c70f0899323651984a71489204e409884298ff31fc64648a585922ae236fc8a50dbd1ae692885490e321cc41bb86b88db31c5c36c51ab88b2574ca2851a3a4c21132644c719115a21dc22c86330dfe4af263ecc7d1911467e290919ea343115433347678c261d9a8cfc45508fe199a8cbcd971a8a4cc28c9d193273d46565e994eb17e5464ebe684672d8a527402a80172f7602ac06680ff0996403a8c6c5e125da1b0c08f517d8a6a12c28bdc55b226210f42e751798702384c6a251098e421c8c60a50a38e464422168c2d121bd2d168518b4516ad45de5a283ff2c3945be43788b52c9d459622780c0a223422c05585370c1d44361a087589ffb5f349cf921f027e05346cb4e8784ca48f49174b45968a0ff4851873f14c61a3c86f872116a92d165a2873f1ff6207c86586892a9d2d165a287152c02523436c8e86968b2d14851873f221a03645a6872321be1a247fe510ba21653fa886d6010d16428c39f83e321be113c391915b16992d165a290a316922d2c8868455168d443639f8b4916961a345984b45a1462d141fe910d0e7e437c630956c968b1cfcb9f868d0e2a229c45b8b41a092432a2a7c54f21bd01be037839c967f2d045a28025167d42eebe690baa14745bc8b290a322221c9454783f72112437c34a8c4b0cae516285dc14f217545be8b290c322de44428bac8b5116e21cc267516f8e4a0fdc8b5d08921bd45a68fa906ea2cb0ff4888516188aa00d2888d0a32c39442e1358016a147428c39f910b224655e2885d0a322221c941e8873b116a195c8855111a14644428adc5b5236d247e2db921d0a6a174410b891f0961451e2db9146a2b30654a2f515387a2284a851c0112145453e1bf837d0c8a118c235803287e31c2cbc183f10eb1451e109921ca28339e4373513f889e48da89ec0c501a20daa773d7cd2f763b9cbcb51098c3612aa837c5b90b124424715906ea2771a2486f49b9981e26e2884c5b90b0606440c6855f041e05c2851c72521460f44884873f0e7622d41fe910b21be195c89151098e7e0ff45b650bb88ce41b43b190bb0b0d428e39283cf1d0e1cec45d88832a7e428c7fd9108a2731a2c86f5137a18621ba898c55b2c05442e39f8715221627c2897c4651a9944ae23f8652a253) (ReplayFast.packedGroup 6 0xff400383ff08522a6432b8ad50b421da44d5807d18ae1c44385870f06fa0dfc6e68e3700665c449e984c31c420b0c373869f132e19cc4f1878b13dd265e6bb88a3132e27922ccc3f707fe0ff40038a990cae01bc56a85a108de10a46b28599032206342d28fd71d163fa48a48e8129d116661ff83fd07ee10a4003806f1532195c2378ad50b4210ac6b285bb1cae3a046eb8fe90dc21b940c3967b1d0a098c1cb89590b313a1602f82c507be0aaa2d0d0db0b412a661ff806f000e0fdc21483fd025604f40a580b30cae11bc56a8c571532060c03f86cb13563a14748ce81296a14fc06980df0a0a1af4119877895330ffc1fe814b016604ac037800707ee10a42378ad518ae1b2c4d58a990b4a3a04742cb45154a34ec64880209d03232c909803124e92a661fb83ff07fa01bc09586cb15aa11bc0a580b3027a0e6c1cc8007085216ec72b83bd011e024454c86829caf10a44d58c57168a2a942cbcd3b19124a921dec9590b2e375c37086e523e501be003806f077a38469768486877b01bc0a783f707fe38441de82c107390ef6214870f219e37345a28e97077938461fb8007029e195c0378c7d08d21d8c96d83fd07fe1ce46b290dd219e0e7438982571a8618a479885f09acb4adcbe8818698fb5b6493d406f800e053c32b92db07fa0ffc1fb806f015a45ccba990dd090e160c63e87391d4a1c3c1cb91fd1bce01446b281869bcf3f5c94e4d65a39e05c263ed7532e8a4b32037c14f24f601bc2c480c5019e4adc74282c1030d2c1629a97891196375a215c42b27e202cc3738dd7003e46ba125c24b0ee100864568021251d2a663718a99058a0d04117829895331b846eb8e810b2e4a2a4aac06f0b0e095c13190a88d97435486d92391d2d19ee313867a8a1b5abc1b5404583d65dfa003c6cb07ee011428683fd15aa09940038b45190e2a6463e8c81153a2d8c5ce861b12a91f967ea82c48d970fdc0228ad504ca0eb45a28be48b4b47dc7c14499a3123edc23740459d9a0112223c5a527e503c67468f251ca643247ad4045888e0fdc21483fd07fe0e3414d8499000e2d1436487731d2e3ca432c862b1bce0e7474887110e1601145828f5f043e09443e087bf0fca1dc407887690586395c7088f6c81e31b243b98d652aa62f346f5918f0d9603c47bf4e0788da44ba6f3c6c90ee60ff41ff83f700b6381c6f3876902fe395c78193d91dda06e44df4de78d921dcc7c28de70c0e3e426f3d2910876123c6f384709f0b232cab092909c0f15fc7c8400787fa0fdc32c861f000e0e74388870b06fa0dfc96240078cb2187c003921502b7145c3e5400780b60e6432c815b088e0ff41fb843d08e2139425a84bb000e05fc94c40078c3e3e14003868104560b7c16291f91a823f5430785b703a1001e7038007051208d27c2c61f1ff24ac48ed415b82b619646e686cf88da11946a6814f073912661fb842907fa1b3c9688b450d921dcc74b8f850cb21914ac6870f0c420bac1ce8f5f114a115424c8f8b2d962fe224cc4991bd6060c7c846cf87ee0ff4037815302864b44367865925a7365c32252d1a51a1962367cb4501a2034c36752998306183a949d54109e949ee86e85868bef21bc41245a18b42435474b85f708b249763788a28a29f475cac150a5978a0b245654fb788ea1c1c93e4f3189764294b5c8fb6888f111c766c2650cb136f68548586891711ccba98d570c4a49ea223c48b2596111c1ce870f229e19622fbc5f70b41111e1fb8429088e3b346de8b450d9216ec3b98e971f2136f676684470256122c96584cd07ee10a41fe83ff027a052c4ac8dbd25261da40ba807f03065cac227962124fa00cc798862b24ba4b4c904529389160ff42238ecd029604f46de92cb12b20b148fc96af02e23f542dd818e8bef435486d8c88888f3b341fb842907fa111c5a28bcd2aa61b243b98e971aca4a9445792991f664a4c62a4079807601e2223cecd088e00d41fe8659075a04ac22792d114fe1a54a5b8d771815111e24592cb1d9a0fdc1fe84470cb20eb4235846307fe04ac227925d027a00cc30f8dbd0c56133421485f725a7086c14d8f2725a61da41618e55277e3daa969cf89254e1dec16245f789160ff432c83ad08d604f46de92cb08c600cc30f8183254e0b143e584bb0bed36f61ef8dbc8bef47e42fb52d198a22e0439d88b5108a15dc6044ecd891641b432c4dbd9b7a0aac1a091be8cf7256433d808f0555122e1fb842909163b32966d7c10be14b161d68ff9247a476c02892b1ad5e0b12245c3f707fa122c1ce870f0e161c441bf837d23b65abc32c92ad9ff248f47c7c07d0589122e1fb842909163b365a28e97168a14f436487731f1e399e7338ecc89170fdc1fe814f0cb2187c1d6805b08e2567421e927a888f232c909844709161f2a924d2491f194a9e06f80cd237e0dac11582c4888b11147fb95d8a54b336c6708cd5254a2ae292bcf5b1e4a0bdc72946cf8d9e023c21489811206249c4c489871d2e495a94ccbc715a63484693930916fd4a56b2f8bd0a5233e2c7c7849b1bd54a3e1f18d20a363184c326924f0c69229666d88a51759093638891b0800b09340028252a51b09941d6456f915a52dc95e88770add4a26a458d3aa4ff189493ec36d1f0d49ee3e580df23b53e9606580cd0da119ee36489590cf603447d25279901a)) (q (ReplayFast.packedGroup 6 0x3bb42d183f7029e437448c83ff073a098c5b085871e063ba47e681589e07098c9638ac92ea6378a776c659000e2d1496386bb0e6617b42f285ef07ee39e44c686e707fe4f448cd85ab0582350c1cd967a8b57001c35d91d30bde109c19d970b0c4e1c342f685e50e6626349e892c71cf2123c2d582c50d963b048a245a38b4619645a283f715ab001c35d8b6104ae0ffc56a8b531dd22634383970b250a036c160919b27e53ba629a85311d9a5c2c38397a1066d3b3694280db0be52d4e12b8ac916a6130c93a4b538baa1aec5b092c71a8604f42f4909095ab1aec5b08a2315aa2634280870724ea5c2c25f928501b6434a56ac5350b7514064c6850124cd288e2ea85ba8b4719640038b450d760fdc3e3836d003a00b41be862705560e7433f87c505be04ac4078ad5170255b4832873b116a21142d18c0324a2288a407d2c7098217ac73c856d01c10db61fb8007258e1aec407839d029604f4155895900661f147de96a506da19fc37382c5094a14640ba8ad51e922d4c5aa932116911f1e1ff83f70d763b0400e802d00620df431382ab073a19fc3e28183058a550437285bb0f8e13d42ea97309d830fdc35d880f073a052c0c1813d05561f14aa582e4901f1c2c387880e9d2318a49984e8da3c23b52742c3790786488c1fb90ed1aed395e7098629265d394e8fc96b321da003411a4e338e6a108c86c4de384ae24dc8b78d429b530d0c19d86809b3b26a414596650469362e4ac8d650e2600c47f34d77a1a20f1a6b2c95900664d1433f86850d8e0b925c7d2e10ab647ec0198c61171e3cc4ba94bc39786437a6b1d0dd002e1c4c80b8ea49ac34b847859237202e38ca69dc7230e4233ba686d10921bd32be3908c3897b318449324bc3aa6a2ea63908c4881773b0405d49498c26193a18dc31b24c902be29280ae927715cc60246358e2a21cc43786f90e861cfc5e18635175208dc4a483a2818712ec12b92651d6a0de449d893702c6513cbb480c2971f121c0a7808f01225f2c90245c7832a171a5c0c7410e862e3a3c1c6bb0e6617943c14b05960a1a5434c8c3c960b2a443488a8a959b1cac54cc71711a9279634d806a939b4d04bce49abacf220424ccd4c92e3d265e657869b15991e2e39e87411a191b7664386ab1901177638b92d48b471a64b638a8281af36a4783849d01ad168630f82352391166662686dd1525165e0d089588857232c8b1867e86f7037c14c431b805a5f020b2cf8115b61a445654137a38232447cc40e5ae8a4052037cd9d1b15001e0038657000e059403783fd07fe10ac3b4807d00fe0394078c53509ea5f943b040e588560b0c15d82c107fa0ffc3b483f7000e01bc0b285a115aa1b54214829b08de03945a28c910b2e394c7928f3d1ed23a3410e831f05f641c49c6908c81cb01bc237842b05860aec160807d07fa0ffc3b4800701ca1ce41fb85a115aa10a41c6829b1d0203c437085a3073a1c3c1be837f0d020b9406d831b0356166409b8ad5085226ac73f837a8b331da421481851c4216647298f25213e3da22d1c399027a0aac04789591ac219fa078c6650ed210a437394b50d7e060c0c2839d0e220dfcbad97731c42166479e8f69063e03c22ccc42913560dea215c00702ca039439c83f707fe0ff403785a115aa10a421585350b462c142cc86e72cf21d84a2b843d0da611d41a082632a951666037800702ca039439c83f708522b541ff83fd0b4210ac58285990a6a0afc1ad8363073a1d841bf82152d19168e1fe83f71d02375c2cc86cb04c60e5c24c45998732168a215c3f707fe0ff4003806f0b42315c56a8429071a0a6c237842b135616645a29289192234ec7298de30a9a1dc43be87bf0bba3da49478c5910be4e6a2eec2bf05725acc7928f3d24ae4a5a2ccc3f708520ff4003806f02ca168456a846f1d0216943038dd686f732444cc8b8121be3f4c34d89cc81cb0ffc1fb842907fa001c0b285dd0b3201bc2d085b701ca1da44d5846f18ae2b5416082bb05860dec5a292890ba232447298f251ed20bec5378add14f626845ec8ac486f71da423785b715aa10a474094b50f160e741bd919b1f1904de7298f251ed23ba474682fb026d1e2e2db84290ed205fc92445998b6e247c97685350c1e144e10b85d9063b0c948a040e595aa1b5414d846f085616947408513168a123c64880310056394c6f182eb1cf215340728f5b1ed21ddc18e82f3214d165e0c1817f243a32442378f8282cb01bc00383fd07ee195c56a8c570b4205942cb43bd88b24df20b2c3f707fe0ff4003806f077a195c2d08ad50b3210a474086cb04ae098c1cb84992db249cc00984f3097200cc16085a50b7605942b2967b02523a2c6b146cb873a1c44385870f06fa0dfc93e8dcd1c6e00cc25a807d239e39e416283df2daa0a622d0c5a115a90ef6003865707ee0ff4003806f02561b2c56a8c570b2e01bc1fb83bd030605fc1fe83ff0ed2001c095839b0d96052c1cc859908521264991811905760b0c7c643bd800e195c1fb83fd000e01bc095839b0d96052c09e83990b3210a456a8c57077a165e5a28bcd2512165a1dece8109321694b6c83bd0b751b2e32b86ca8b3301bc00383f707fa0ffc32b8ad50b4216643b48e571532001c2cc82c1073a0dfc03f807d07ee0ff432b806f15aa168423784291d2216640c2806f07ee) (ReplayFast.packedGroup 6 0x43411040058b16063c10a80e304a2001471f80371b75001600287bd0f821efc866877f0ee249ac17e82f70082026217ece4f1b02393401d835084a33c7400287bd0f7e1e4c3b88251277e15346e742519c3e35d470a40798cae168416f85a900f100de8f180370a9a1dbc3b887930efa02642e582f31aea3b7a002c251000a00ec6bd4073968a0564946827308d65ef42318d4d245e04f4783826520da187c2278657000e01cc17e86810cfe0f7c16f84b50f4e05cc0ba84468f4f55b4095807900e201fc070873b116a22ec42288290aee07ec9048f4916d6128217ecb450c3e077c25d875119dd077e36286c70cae5ef43c883df03be032403f817100f1077e3b080e10bc2150a03cc7e5031d01ceab68b4502b24a34139846b2f7a118c6a6922f027a3c1c10d812b04ca41b430f842b089e195c003862b05360e342dd8183030205dc2ea811919de1d44340867f07be139427482c50a1a1d5407180730f620bf439d8abd21bd01ce0ef956d00e601e4129cb8121bd01e6ab6873b116a22ec3d48845105215dc12989b12eb2070c0e2808500f235f46c187a71b0d01e645f803b1e2101ce03c804104a21efc3b880731b62369c6f590e71b3d01e67348d8d1cc6126c03c4abd916a211466885770d2a2dba139c3f704e52a6e703957484a7010412942fd9a9e00d46a8849b1a61094e17e82530f821dfc04c869309b62b4455e8fa3153533be87793ac99d31c443858e370baa5dc2139c159168a187c132928d2f7a001c13987330d9e12b4858857d295512b602d861f2f7a567480184ad24791b3e399839d0e22179471b85ed269d09ce0ac8265168a4a34bde86cf04e52db63a897310cfd09ce0ac8265168a4a34003959d200609cc1ce805b239223a66ab863585ca1b1c90a4273968a0564132928d2b3a3fe480186570c3e1c44385923d00b601448fa82c502e25abc7ea818682b30fdc31a8c6107fe05620cdc0191e49056631a8159050a0a345c7815906f2066c1398635050a0a2c72b8eb50e6e19642f685ef268e4624792828d1fb213b231ac65904e618d470888e8933b552c8e648eb856a488a474c63504e6066c4748bcd1bde2db2474c14f0ec6066c0ac922304ae18a463e8eb507fe0de438a87351ac61c4c6b0808d0116034cbe88579266e4ad428c899d11d620d44744caf8bc21b02078cba901e226ae1b189aa975302ac07e89aa92e714d439a85df231213b49a285d5099518d60cd90c302b2066c31a8869979a37bc86f4635821221a431a88b490d31cec82486f50e4633d4660932d19dd09ce0cd8aa504e63ca22e3cba921bd09ce139819b0bca1354552810921be32bc86f812d0e422fca139c15904e6066c1bc814f24461cd412b8d611d6a358c26a8237154a437c3798723243225ca139c19b04e62f342e38237154a21a264ec28518b30a345c74869a1be1bcc3909219187109ce13985c7033608dc2f284d5154a437c62c8cae84e705640cd85c7154a21a411b8aa519d21c8c3908273198232746fc8cee99d3135486f48698e6a0de4218810908de17542dd92710a3218d443488b50bfe1cec824872319d1171e2e3819b154a3ca65e68bc2971f43e491645c782b2488c0cd85c70bca04ac552899789aa24ee38a8865918e437c42586f50e4224ea2e3c15906f2488c1ff819b0cb21cd4218810908de171c1e38d7702ee05d437281608b8f1cd4218810908de1b0c14582bb0b8e17842ea8865023e00ac314946490cb1cd40bb83c50c0e1d5c24c45c78b7605843708fe9269a0ee40c745a38aa2171a1ddc8650781066e1dd826304ae168c32c815907fe265c79483f7029e31f45c782b51e621afc0cd8f071e0637320cdc1631da253340cd4f3196c23f3490086831f7a0032794c9970b4605641dd865907ee098c12b82b5073607ca781c291001907ce7928f0702c63b440cd83c10e0e5f540f9925b1d0b0c94340499782b2168c09489968acb11ccba98d5724e904a61bc922d050a05ac781828d027a159409483f72925378e49b926c932f168c6f78159077619641fb8e850d7e3ca46f18bbf0d3e41644cb4de387fe098c4ab90f92cba378a794c2b507753a160ac83bb04c60ad474282ab0d021c1c7684e8582b20eec13183f7056a0ffc2d18257011e4a147de80db01be0f040b18de30bf5265e4cb90de99371da42784aad86f20f1c87e8e84932f2ab44cb449985721b9a1ddc159244604ac1bc83ff07ee168c32c8eb5029e04f46ce8f031bde0eec79289591e0e49f4145823505be1bac28c8fd9002614d40b38499078213cc39d8405094a22d44228f0519ce326a375cf290dd611d42764f298dce550424c84f49e4b00ac23a96d89e0f256493e80329e073ad41bc922d050a0a44145895917290eee2d183f70cb205641bc922307fe3ad40a7813d1bde36745df812b07752ac60e885fb18c658fa1ddc73b21be2ac43b683ba8f8b1f147de96a521a20f026cec95712b23674384979b09861304019828b046a0b7c87c83c102ea059c73c82c49ddb00cc26187789d570aac04789591d5600ca2d1c65902b20de41fb8735258e168c12b82631aca0ad476845a38cb20564119d2230e6a0cdc96386bb0d860fdc1bc8eb5029e04f41558d650f8a5da411980312962203c2b545018d7614044c686e70e0e5a94b8541598cb2001c5a292c70d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c32b81090fae153209bc005026e094455386d1028626fc5fc8c351816167c5f241438016179400282510da2050c3e2854c82870014568855904ca111c0a181531b2e2a6c3224447873a381c2c342518016094432c873304ca187c94684ad0d9d094600580050bca09440848bbd187e311c42f8bf884a3187c94697bd153504de2ed800b87fa094400580050cae042461f86d10ecd002e128800b029e04f40a584dd088e1cd41bc8005026e46ec13287a90c8a2b446cb444789ba0014128800b029e04f40a5812b026e0994223877f0f534174322808d1b2d1dfeaad86d10ddf113ca5b8c0a8cef1c2438386452f3656746ab4447888e1dfa26ec00b04a2001426e85d515a21cd41bc813d029e052c8dd865904ca4b4a26ec00504a217543c94447aab61bba1b6c7192a3251ba128c3fd04a10b0e8cc833684a3002c0a782c304a217541b68a2304650db6020814f17850946161800b027a053c0a582510d764b1c56a82ab1d5625641ef82df101e19fa128c2c3001604f40a7814b000a175409b82650c3e4a34223959d087e3fe491e870b04a10b0e005814f027a052c161836d0e6a22c21b6c00b0296053c09e82c30cb2263456a87070f8e2db4018836c86a3231c96a883b09ba32ca161d28d157a5674474400b800a0ff400582c306f21cd43f18eb5244648bc1a880e5046e1cd462b86d1154a04242189189192231945c7454d954a32b468e8bc513c6340c1f88195094e19da1a8c00b05860de439a8eb52446095c1a8823707fa48bc3f180050862462408484d5154a32443d48b8e88f317842ef8e7901c214ec4114351a45e0ff40028ad11ac50b0e5b5800b06a22d4c0728c57000a1b441fe8aa5021211bc6488cd10b760b0c11b96a71ec622942b783f1a14a3472161c00b16a603942dd80050212324423783fd154a0e74388837d06fe0fc42f497c1092642442528b8f02c20b0c3ce854d0d3e11e2668c5d506a12e3e68e8bc5159633cc68d82c908fe3d825b5c00b06a22d4c32c40e58ab6039491b4b5384ca48bc388870f06fe1914ba297c08faf13543b3466999aa186c33443518fae002e1fe800b0082488c1a88b6b171e288e5118b52971f2dac0059223056a2e3a5e1c005026d2e3e12b8eb50e6a0de476883c322da3aaa5b5c3fd00161cd44c680410cb10d4675a873506f20d445e18f0a86a30de41a849c39bc600ca09bc46f021216ec29e81368017270c286800b0cb114361fe891915aa0e72005c9c307fa099430f8657251a48bc674959d20061c4438585bb255a1434161800a93870ff45b589c30ab647ec9709237247645ccba98d431d8219624e1cb6b07fa0d4448c8b6b0cb10d461fe839d04ae098c5c7835113862f0e386862525ed2e3e38487070b0e5d4c6ab8b6f8d0a19fc363928496d74a34bde8e07245d2c367d393451e3d2b464c088ed124e240c4b78e4712ed1f5e1fe80050f251f0638b87a68ddf13543e091e90dde336c6638cc3192e2eb44e988a50fad2af694689eda12610f43c84273800a09ca458c98d0cb121962f78e788f8b1d9c08440019c4639f400047c1aad647a44578cc719b6325c66a887d2b691ea638b8c648f4f3fcc53e4299853222c48864793952626fc5ad8bf918362e646148b0d18991dfe6948cbd170a33f456d89ed1a162c345e7477d80660344be487d883a7074c224860e8ecf1c5caad88ad10ee2fe499485c30c2a3482368c7430e7e2f2a2cccc51187e1664623463595ae0f8c565457d9f7e41a43ac454d9a4233ec28a937c897f30a41658c0a888f5b8c946435185ca3ef406d80df0d8e237a184c2e51f7a3f7417ec0db1bb506ce0fa81b284e730fc6238bf90ece302a128d28d0b425b8cace843d0c69086e00f801d0d8e1b1417284c50d0906be34086830c4a13120acc1f5035d038e34d8695197900161fe800480f312fc362867e800b0564132800506f2488c1fb80e3043601e432296d90e0e2ab414690f9078a045c17a8d9680f3086c0ac826501c641b403c800507ee488c02d846304e6195c128427382d608145c74251889e04ac6f78bcd0e2a1cec45a88b7108a3364453421b82b2099407180052446086c322958d2db2188475a813d0065014ea4e8053002602ac27680cd28fd086e0ac865702b20994002922300f2038c1fb83790e6a1f8c09e846300b641b40b4863d039f1cd4389856b0baa4b2c9dc803282d30994911813d050a0a2c01985db2595042e55390de81c7056403c83f701c62f3432b8aa71785038e03c815904ca00141fb80e324461cd41bc8e330cae1f6421281cf20ba1354553958d0c8a04ac1ff871510ca18844738ed481c700141bc81590e6a43bc132922300b611c42be80998c7a1c4a03cc15904ca0014911837907fe0fdcbde928d0c3e195c02d804120da118c03987350e6e04f4783828b046a01e40ba83c103f6482a03cc2df05164a9c16286d10a1a363c0e8407380b61c4cb218f07051652c46bb82350ad61434184810b208901061329223251a016c1fb814f027a56743e291c8806f15f4389400587ee0ffc0ac8b452f7a4a34139846308d63534132861f000e0e34917813d1e0e01cc2f294ab0bda04642ca800500fe0aec2d085ef05be0382002cb4508d65ef4783821b099a187c21586650c560a6c03c83df05120ae4b87879109ca13a4002817302d2) (q (ReplayFast.packedGroup 6 0x841bc8e330e6a002c0b492230cae095c1318159023217bc0e78fc3088200ac7488f24839f1aec9638fd916c105665648e131ac218a479289a882330084911826302d2195c39a8379001605641658119039e16ec8c48109086249c4009949d268a13ca0e7c37912e6002a08cc6570e6a0de4002810908620464128808b12ea23b44be97d1100d0466708800a804305a408c85e503be0e640e780050cae00821ccc39b0b55008661f866f18162ef4010810883bf00140b48657039e30fc5498699177a04240ef8c0b0043116401041df82d2046434c873302da2464b85839d0c2208dc90c41cf98c204660e7812b000a05a4005811915921b441cc86570cde302c0848787187d073e00281df073205a400581191592195c6058c57187e19bc70985bb0212073c22c823704c65a9c23a86d11ec615bc45241cf873a1c44385837d2da617a414c8d4d00fa0644162954b1a71046625f812b000a0e640b481190cae315c33781ce82330e640ef84bf0296046409e812b001605a400286bb12323a049e882ab0cae1b7461f86eb0a32073c34c8a7b13422afc5628e49158d12fe1cc8169000a195c286866f18160014a8c8c3f177a54340844399801605a485d814f07322b2497090cf073a095cb538d61090e14e429885eb1fb21b0473c8755056a0d12243c75116c10e66002800b217605a40a783990cde2ef463e844f004230fa1ccc00b0d960b2e35d8ee916c1077e00581690baa4bb432b84870a6a077c1cc85e10bbe39e437386bb0ea2579429541dfa5da121c28681df2f1238b43b48fed005e007ca7e968c83bf4bb432b84870a6a077c017843d09e21da4420968c83bf3fb4418416987fa05a20e7cbbd114e1df44634169801600140e78c6103be0de42f282851d6a0a2c25f812b027a05a40b28c57088225c449382cb12ed11065ca80331e0e5304220807482d33ad41bc800b02d21884ae244bf91d60a120efc1cf0bca001400581cf18c2077c09587d702ca315c25f800517311f5e09e814b025631842ed839904ca00145de92cb1b2e1914a55844f0a8e31442be87d70e32302a3ebc8a7108e15d4605457d8d2a2a4a0efc57d0cb1073e0ef800b1162384c2ea87d70cb2053c09e8eb50e6a0de400582652596365c32280730fc6073a458c7d7029e077c39a813d0cb2001475a837904ca203c4b08d96901f33bc32247d783be0de491786588f8f116408447c58e862e623bec84710c219a43e086ef05961df23e0c9d324a2276a3bed25119c91bbe6619701198d19a65d692511769077e32c800b000a099485d857d0256052c09e866903be554c36885d52596365c377864483bf187c2ea84bb1b1e16ec0ef4669801642ec3348265000a15f40a5813d0efa1914b6c8d968efb0464095844f2c421b745de88a7108e302c3b3d5190ae91b7638c8bad19aa330c6638c6708fe49a46a44669800a2a4c34a8c508afb002c132922f1d0e1c44385870f06fa0dfc231846b247a1df2256cc57177a30fc7f984ac89bb302c9068c28897b47a460544ada4a6311a1f8d05105310d463878d4d068711ac322416d8afa271c161400b87fe0fdc0054137ab5a5e6a072c7071b5243e2020d1d702da560a005c00b000e0de426e800b000a010400383fd1d6a02cc0728137047a315c334813d095a0d0c11b82572d4e1b74be082b50ecd0d0e2568669027a04ac00280e50016001c0208137047a0ff475a80b306f20d0c145828d1f9643e41a88431078a0fc48eb844b13521c4c62689710a8e37ea1a8cfcb051a0a2c32c867301662034384979b2da61294246803307e212f436984990a3208f462b83508687002c00380050082039409b823d095a19643348c5707fa3ad40598aad0e125e6cb6984a5091a0d0c1e0817502ce0b143d3c50f1cf10d0e339880d21f20cec1a1833507e21b9c28c8350895b0014005800707fa010407281370ce6203425687a68f5311fc8d847a78cd204f400580070082039409b8eb506f2367432c477f82ea0f02334c0050016001c1fe804101ca04dc3344767926e0a44b2846dd8ce6203424687a707e104de75a837904ca48bc09e87a90cee46ea072c0410016001c1bc814f026e48bc07246cf9986335423f8c668cd319cc4069223095b08dc25643f1995a278c5658cf31a360fc463d809508fe3912020c00b000e327402044dd98b252c2223cc59155909ce38c88a51ab509461bc922304ae09941318d628083010400583fd000a09cc132825084e70014020800b07fa09cc128d55b04a2137461f42738cae002c0038005088e01041fe8ad104e604ac334844f0c8a3ad483d46698ee6556c5df91e90cd23cea128cc3f177e1c5c2b2886f03d221fc1288457196632e4a758ca084a307a436e82508acb32fc647885f1a4d13765df80218e2e0082223c14f04e70104005800707fa488c1328005088e08dc139823d992208f2139caa504e5111e00580070082488c00283fd15a20994552826304ae08dc00b844f04e72efc3e08c3e8083002c00383fd09ba04ac223804104e51376005800707fa488c0028041088e08dc3398bbf17ca30fc6488ff4895b315c456927910ee4f849298c3e89171c5c89944478016053c09b425198f6323c38b8cc482870a2c14691da826f001c1fe80412446095c13189550aca122a005c3fd001617940058137000a) (ReplayFast.packedGroup 6 0x11226ed4c92e410116377804518c21ccc1fe8b45181613745498b9916b61c641bb875305921a3c92090fe8ea71a7c98387588ddf077c0228733000a0b0c20786bb06765c3c32f46eba5460bb236ec00511a11ae61a48a928cb70b1c25287908b5729b434d8b668b471c3420886448a9f090490c453f8c3606543d04501832a15443d0404587fa0112256c005126507ce5a697011679073e0e78b730e5a2dfa0e7c72f0e6233e2022c0050cbe01140e7839703e50b2e919919283e70dfc1be870f0e220014322846b08c6355c6a68ff70cc2023406792ed0b9e17ca0e7c045072e01141bf870f0e2200140e781df0c8a19a4be0843d0a7d073e00289190cc101e6bde8e0707590116002807903e601140e782cb0467315c61f8a251732302c3a1823285972d1456482cb12660f447e98b3f0e86153a165ca1d142a009450941cf839e01160f980790596011409581df04ca2d143688b5b188e306c5cc8c0b0d723132132cac90a1907ce0a7804480f3001432f84ad03be0b2c0f98079168a1374549868f04c913765a28c4c80f3001430f86bb0b4201e41d684e50b765b5c37390f5204246949f941f3859607cc0ef44ad83be0b2c022800503e60e6c836865e85971104022814b029e04f4256839b0baa0b2c0ef853525da365c258880f2a825b7a165c0450736175409e814f029604ac00297bd1b160eb438e844f0cc2168425284dd059626e42808851142e0f44759865b0b191406422885b0aee17045ff42cba85a211442d8577059628dc50585a3146912b625685d50cd112b602281df0baa1684bb8839b0759095e51e8991147e28bc5bc8a0c808b011422042338b562a4a0f9c4ad0cd104a60028256808b04a41ce800504da08cc02285bb1fca475c2cc81f3233614022ccd11d22ba0642022c39d0252077c11986dd000a19a449094df0b763f948eb8599256a011429f46dd8d76187c03c8d8f0a1908ce0ef839d04da097485d86dd046619a236ed2c70c86005a365c6950d262a0225fc69514c504a6220839d000a09b40ef84bf0d961b742ea81291fd91b76017843d1c5a44748ae968c8d97190cbc444bf8baa12fc334cb450f25140632184f48253187c09444bd897a264a25fc00520de097435d861f0a025c3c01784bf0196036cb6b918b02e2182c0c3465b88fe2d522d5cb5b188e306c5cc83770e5e184ca7b94008b431aec8d4867f0e0e05b22ccd1d70b9e17acbaf450d8d76187cb879215097e1304286453fada2131a286c0cb0a7e5b5a25fd285209a0b9225eca5113fa283c5198a2d23720b2404a8e44895b1aec4c687072e1619fc28797310be600c4223c0db05c91106002865e8733291451c899322b2283a165c9b1200a4ef44eb42738e821d0c53a4265977a30a460589bf173226e438c88c084c731749024257abfa48da128c4bb248908ce321923682b32ad434d868f277a328a071c0e315561a4c56d40798d76097430f970f02b201e476641f3a56a24820efc0050cc1073e002865a82b31404094cee92e165b5c94241199f7a1d62078c44f297101ce39687a8808337747418dc6800b0fdc00240219a8e13c2005c5612955001ea0d868b286500161ff800b0042001c1fe837900e6046400280410cae03c412b82631f863c9422040f1839e001a020c021000e04a4002c041073601040958159023201cc010800707fa0de4002880d001607cc62b866f01e2229c457884710b219a43e0813d029608cc8ee828b155a1c1c11a81df133908ce8f486ee81e30ff4005814b01e107ce32b80728083056408c800b00e6008400383fd06f2001440692230cae095c1318c570cde3c9407881f323ba24dc02087cd0b76401a0f9c8af1f66202c85c851916c259e405587610a224cda0acc1590736056408c800b00e6008400383fd06f2195c09e814b1b3a3c94783895900620a2c11a86eb0a6a17c20acc119001601cc010800707fa488c32b825704c60ad40f94119829e00840039223001631f4227823707fa0564002811924f105a6b668c8e823330fc061c699152501ce010800707fa0de4002880d00e6554c364877302321cdc3f1816904e608cc11b8265114e21d40618c3e846700840038119039f1cdc223411982320e6c32c8021000e0464002807307fa0de400581cf1c2604f40a5823312c200ca119c28b0c46394c11a82c503bf41a43bf41cf804205a408c812b000a01cc1fe9553101a12f20b4c00b0cb20566132906c823301cc010800707fa001491182650b31030e8f591de80e7008400381290cb20084061814f0016001c1bc83fd04ca4a3430f97bd08c611ac0a18073027a16843848f0705be04643a985f08233050c08c80dd23f21f2c16284e5030622aa08ccd4724160f040b981770c1d030e010800707fa002c9118257023212ec932870d0e0e5b4c061411982320014010800707fa488c1328165046e12b208cc021000e488c00583fd18fa09942278237000a059493c402187fa0082029c6bb258e3f648a04021823200841bc8735001605a40a780531c2617a41cd81cf027a052c0308f251cf200cc1458d7680a705a401087350232002c0ac814f06f21f8c0e7813d02960e6c02940618e6a4252029c73506f23c948c4805300664d14030852a80a700c414580530469073e32b816882b30de47198735066e10940e782328233))) (q (ReplayFast.packedGroup 6 0x1ae425d8c9b0c811ae605985f08cd302cc002866921f205dc82c83c10d3e4accb87467780f2001405984bd0c8a488c227837d06f219dc142932f25661e4425289c1181a2e6c8ac8c2a8cef04ac0598def0e7622d4422857718190566227807906fa0de4059959d21c247f438e8677179a1ae4993876d02b11ae65e686b88ddf5aa437340b1816259e44e24159a1be056455a93bd15461a3456146b995b2437a320cd8f016e1b8c95982a4897b188c310800524460bd409e87d7138e3c0a23bc4bd075a11da25ec4bd08ef02cc00286410e3e38bc23b90de8c8300140598e2f13fe294c88d8a4e897b113c03c837d0c3e12f4227837d00f219049114669a43a444410b821509e119060958005264e22d442285771429168e27286e1242912f61bc80b3000a28ec5279049116a21149de9005148e4cbc5214477800a095a222d21501821b9cb54934e86fb3a8403c40c18dc23f3490a407987ee01e401b8b45075a113c93f835120da02cc002819904ca0e7438f812b24a901e6bde8b44806f00dc060807886031a5c34c8a6480f302cc03c8005126631841328fd329c903061be873d0e2a00145a283ad089e111449083d11692298c04a869b01821d1c25287df0f220b1c05f82a906011116b4f8f0486fb02cc03cc005033100de01b844500f202cc74b86732c1e001454c8932806f01e423b80b3101a00dc1bf837d0e1e1c2c388800508523a5c50b8c0b0e3212f4322844f2b0112f6059880d000a556c0718645247a48046cc844f00a2129425e87d30a9b5a94b1b44d5992e025455c44bd932628cc06089fc88ef00dc3878e070c89111603c80b318a901e603c80b3000a24cc0cc83099fa654d203cc03700f202cc0028b45075a113c50b819904ca08cea26900480f301e45a240379d5e00da0a9d70f242a0b9406f934e826f1bbc539869314f100de1ce80b30e7200dc0a98137000a08cc09580b3000a285c0cc973704cb28541e88b4a826f02cc39c8037073a054c132904d11fa007c02d85a3026d09960598739073a187c87083ac82a7054c7858959161900de220839d01661ce401b81f70cd100de0a98d97006e1912117c6b9144907de30f880e81670ffc1fb804503ee077c2f6816b050a3184361837900c21cd400290e92d2e4acc99a87a3045e488c2b083fd2e164d1c13280b301d714e429540b3800a01140ef81f718c20a142f690e92d2e1b0c1bc8061266a05ac39a87a324460ff4959822f2e1615849a382650256151c00e80b308ee2a9462b84d5132e03ac2a688f9115a3354a8e8ab884cb15848268539266e16544f9425793e21a3c51041f787fa110402281df0d861cd41bc800503ee0be41e18ed104ae0994184839b008a0de439a826d04ba23f4be880052d6a077c32196d903221d5c3ce4309808a1cd41bc83c702ee16ec7ff923684cb095c022837903be0014361806112310586370816084af07dc1cd804506f2077c0fb87350d8601841328257023e17544ce918084af1754022873506f200140ef86c303ee0be41e3817d1df209942ef815704ba09b47688061035626c422292850c820c24b5a90b318be365c8f384f32346151c12b84bd16ca27244f389db13a6273c23f872d1163115480e42578e2a1f344588b6504ae27e2458c9d713b23f1c4e547cd8e46233a184c73506f2177c1e1806121a625ca132c1f70b72190c2c441f783be0114361837900c21cd400292230256053c458830925660a4c4f1802920a241346f285e904ca151c7ec844f0bea16ec0fb876930825af4373869f13ee2a4a0fbc0452446053c39a800503be1b0c14990510a8e4acc0958a0b03ee1d6434f86e321121f345098c4718362f9480d8c0a94274424507c73b21be22d43478a0d908a438a505c0452446053c2dd812b03be1b0c002818f21164084b5e86e714ee1a7c3e6c9f70b761f3483e8a9c93ef2a3c3f18575109622f4477d04915191f8e5598a9721462aba184c045244604f40a782f50e6a0de400283c702ee05d418482650fc623bc6cb823513510c26022873506f200144078d970c460c24477c08b2d6a0a9447748b1808a22c42ea89e2916301141bc80612446053c17a81df0d861cd400283c702ee05d408f918d03a6023c04896b5237622c24fac97121bd27ce3b4908b2e79278e911814f0e6a00144f181f70eb20734325905093c70de40028ae70f46192cb2449c7845e365c068829291fb365c4d4466d989a19b447e46418c8233ba4d8d7bd1ac923beb5e88ee91cf4bb4473499197e630145ef8c232b4230ba418c6e310610bf64c8871285d33efc174906905f92686002917086270c4c0518db6933b009c015856a932308d462e49738eae1b9a4b8c72317f92556bde8786923323ac2f9836501a636da475c0c92ae523a634b8bf491630a9445848c18a8a4fc430748b1ad7a23bc4fa89f713e631ac72e4875989a1a3c5494841932628cc04a89fc853b3cd46e2829d1bb101161fb804490631b8408686c0900f1aec75546b98d7231423ebc13d029600ca3e6ca5113fa5a3c51c40eb947227f44c98a3301d6292c04a845d1cb51f0622a847f1cb11ea65fc8c4d094e30a23d0c2e101c11e4e7f891c48f0f1b1c36280e08eff0ddcbd1477da30e4bd487f436f80aa0dba3a9c753192a1a6c55b47538d2a1a4c54f46ef8d361a545d0404587fe) (q (ReplayFast.packedGroup 6 0x567403c811b089e002c21584bd02d616dc0f889fe8beb05ac2db818c885701e422781f70016195c2fa82330b6e40248ea842a8beb3f442fa91630ddd10ae2db90090e224e84975840283ef002c03c842b0fa607da4b8c61f2f7a0b944d489ec8fcb45b422247d3883a100a0fbc42b03ee0eb4227861f001601e4ace87d30cae12f439b87e50e220e04bb4916d2e1d1f960b5873729624cbc15c82bb1ede3f5c50547d38c3e5ef481a82330e6e52c438883812ed25a44631970e89370f4c52b442b83ee1f4c0058735066e0eb4227861f00f210ac08d959d200614f43308a450b7625c424d8711247a01440c890571d161f9224dc44f00161cd48dd871300a2126a4b8c66100160e04a0387130576126e2a3849b148e437c95e8970948f1d4c2b8884b2212510a522d21b0702054e2f281528fa7187c1d6800b00f2291422786610fa60e0490d84bc948b0eb4227861f00f2195c82690350466594c005444583ae19fa0fbc079080607dc1d680790236113c005841d088a195c25e8a3fa06e16dc15d978c888b002c1d68079023656741c08661088a07dc20e8a3e888b187cbde816b265e2e542db844500a224ec0c441f780f207dc20147d38286594c25e41f780160e041d6900300f2113c5228657243612f439a85d503ed12f66f7873b116a21143e986fb097929160058661148a1aec9a64a458c3e002c1c083ad2b3a40d49d08a3e94870b847424a3f875a113c03c8233ad325a74119948e853b3cd414e8db882a31c340a88586947b1c348424a3b88da11948cb4a39af3a48ec923843d1f4d28de2ac8e0b2cc228d62328580906f156c41b4a31ac8620fa517c1912fde061a511c5950c1d26c638a8a5d07a626c2510c64529fe1c3438781770f45284e8c2818c941f15642da873702d63e5a505c187058a0ecc87049ff82d6063480480512229190682a864093f738cc3ec49f982d616dc14149f78576063241bd0872b051f5e5db8b9f17922e947d48bc0868f1cdcacd922a8017002c200800b22ee1f5c03c83ad089e52fcb9f959f0cae207c1a38b408faf002c8bb8837001601e4a5f806d07f61f5c4ebc5d502a516ae4eb85aa93e71d043a18b4293c722d44228b8b068e2e9c8028bb093b350f46aa46b98d261ae247ccbab200a2eca431cc4917f62f9cb258c1c8faf0eb41fd861f0fae400cace91db01be5abc43186778cee355a41bc00b080245dc1d680f90baa23e2286c3ad01f223e41fd850c868f22ec3b588b5106e0d1a4e2c9c514be1a6c58b49d78d2a1a4c53249cb8d765c3a4e3c44f1f512716349869514b126c64d8912913f526c63a287cf1461267638a886f2a6a1cfc65d4897908a20dc38a886f2a6a1bec01a8571157627546498c988faf187c1ef8ff9051246fa334c3890cd119de02882c4897b437c3a988970437401410d449b893600d21dac53d0e821d0c6b883b51771126e6998d6b093635c2005c0792b0e2d1432b83ad0016119c227861f00f212f43eb85a38976056c6c744bd968a187c1d6800b08c612f4a1f8467089e5ef403c87d708ef12ec6c780b705b200cc49b85cf024a4f12005c0792b0e01e400586570ced002e25e83f9168a187c4ce85a3075a567403c90030716002c03c8ffb0b4601e44ce85d50b7614f4865881f2e7e11dcacf499d968a01e41d685a3089e1f5a4b9c6bb132e10f490a45a380f2561c03c8b45075a113c32b89730baa17942d1499b83ea03824b9cb45075a11944cb89730cc1265e35d9731242925ce03c84bd07f2195c865881f2e7e2e04585493b841e085c19244bd897a195c03c94be92331b94b578ee091f3195c35d8444886b3bb46ab89370869233e0c8818d03d605c23efd7e70202062a10dc21b193d12f625e8079168a0eb4bde87df08c611ac3bd47df8fbe01e45a283ad089e432c40f948d2e7e412458588b50df64eba3efc4bd00f22d141d697bd08ca11b43bdc389080512f65a283ad089e187c03c84bd0ef61f5c3ef87e38976363c3e58fa50a161d823efc77b00f219da3e9c5710ea654d4606477b897a2d141d6844f0c3e01e43ef87e30cc21f5c3e984bb1b1e02dc27886c507be1dec2b68542912f1a542bb9005133604cc52d47e38fbe12f403c8b45075a113c30f87e30b4755b42d147e3a95615843eb47df897a2d141d6844f00f217543ebd0cb291a4eec6f647d3875a187c3b481e509d20b141ef87908edb42ac43746b98ea61a548028aa084371d4c34d8f3682a70eb430f959d2006054c363821b05ca472225ec079168a187c90f84bd0cef207cb9f88150d2654d2334c7131e1642a47b782e301be46fa25ecb450c3e0eb490f844f00f255d4ab684bd0b471cec45a88bb106e1dac5a2959f103e5cfc1a3c897068e0df6252837c897b12f45a283ad08da119430f921f2f7a175484982e3209d12f603c840288ef148c6b88b0a86fb1a7c90a407987fa0ffc03c415982ce482a03cc3f7016601e425e8645089e488c095837d02b211dc99388b5108a19a491684050b46228a334c0b3179a113c0959327116a211438f90e30aee283c83187e28c834694b4097e68b4715dc8314477816605645e68079244604ac1be893b152a1a3c627415980f2488c17a813d016612f400286450cc205642d196d70cee19a423b8285245a4acc20297292e1d11de00286450cc2168c23b837d0b76) (ReplayFast.packedGroup 6 0x4dc1d6811f001603e41fd904d0cae191436182930e1e52c40a94137823e100409b908f089e047c1fd908921be1c841198c04876b42242e34153a112423c68641378cee047c286859f0c3e113c005813702a60ed209bd1090e7622d4422813721be1d0c4f188f88cef167c4eb800b023e19dc2cf861f076919de2ab80f88b3f0fec08f442388460a34b2945798e6a1f941e145578c3e1cd436189cb0d760cdc33f841d03ae6022273cbf71522279461343b58cc25674801814323b6037cb5786770f95086e70d95d102bb1a7cb8241378ea61ae410d411f82ba002c08f81370d6a0ed4509910922d6106e39a8381083a5f1ca0383c5148a23121daca1309cd04de08f841b00f2057400587152f7a0eb430f8a3b0cc211b423291091a8a1cec45a88010b3e1cd4785871313da15e462e82c704560b8c2ab83c3076a1014437813722fe27122cfc11f0836002c0ae8a3b22121cec45d8829075a1194236844f0cc2187cbde859f0cd319a486f95350e861f5a334d1090e7622f443688b31f6622ec4148863141a282a2cfcd450cd226c43848e170066526c8a18f6f01be0fbc8df441b823e057400592a90836167c35a910919c6437a3e9ca1f07a62bea2cfc41b023e002c2cf83cb8bc217541e5459f823e002c20d86b502ba4aa4273d109086b437ca9a873f189d106e0ae97bd075a1194236904f0016351408f866100f2187c2ab89b10805047e0ae800b00f2284c20d811f086a139cab486570b3d171e84790de8b3f2084b4e87d32c31139e39a92e11472195c04c8a20886b2f342e3411f883601e40ae800b1426047c88497bd075a187c32b846d08ca5a746a2873b11663ecc21a89970e7622cc7d988b510b65a74a4794050d3e19fc2528fab292110d630f855b1e161cd4072948f280a1a7cb8792b31339106e005815d1426047c21a841b00f2195c410873f0b8d10d6005838100f2057450991092f7a0eb432b846d08ca5a7439d88b31f6610d44c882e32152385c01983ef228510d623697bd2936291421a873505c6523c273970e823f002c0ae8a1300f216e43f0859f19c6195c2e386c30bc2047c486c90d07a623d22e3d10921be442439d865711762084a4788830b8d167e2cf84028fc3002c0ae8a13149628dc1fc846d08ca1f84847844a946f11b423287e125c2175451b4a45870229121e5c735070210749a683cb0fb2058c19e87e694a711fc7304a4f9dde16024b6c96912d9026623684650af21cd46a2809888371cd41c097c7083a4d3420d85170be629162ad949b1e16557447e862108da291a51dd7bd075a410c51d4a3788da1194522904f2b5a365c32b8641146d292e322870d0b7216022e3c68d232a171a523ce17246d29160d4917a946f0e042dc855b22f63c2c2e98e1d07de08d414783bf217a4cd2509c5b5146d2836349946d17e5282e6198be32a7a2fda431c86318a5155e145855693630a2c3d9459f875a119423697bd209e16e416c859f1322074c989499d8782059c8a749918c3e1a14817970e8fc35ef482785b905c65c3c370893b0c1d057603c815d13221f8435a910903ed25ceb1d8afe8fc301e44c8910902ba195c410873f21be1f4e34690248d6b1ad48898c4a8d6b1a4c3448bf484671c543b688b50e761bc4acb415d80f22644884800b02ba0fe411987e10fa61ad486f874317191f4e03c89912212002c11987e1075a113c3e9476d908a1db23f0c3ad0fc217944b9423382ba0fe41d6844f04662644884899d0d6a54d480f90de933b44243e9c73b116a211438a90050ae21bec3e9886e932300440ae4233875a113c0ae83f90c3e5ef40058079209a195c1198897a06a594cb4881fb24163a123f0c61f075a1cd482686bb066e25cc33f90030236175440381d70b76014450947d398321a4c5f546b598121a4c5f445c7982e1a345f5459fae1e1b8c18c44bd975e2c7466486b513a9095e3f08b0283ef437c39d873f116a2bf442289bb21ca438a0aec15d03ee01e412b8aa7021612f42f285bb2212437c39d873f1aa622d457e8393141912f6ab490df0e42117e4c88c42821717542ed95692212042a12bc15d03ee01e422f910904ae437c39f8b2a88bf002c39a807902d6095c32b9699104228f439f8645089e2cc2225d109085755a486f425780f229741e9865704ad05760fb815d08562a9ca9a844b0de21c8465a8c8313d2335c2cf8d1288972a9c39d899d21be22d444b8d2a885701e40fb842b1bde1cec45a8657141510ae005816b0e6e07dc2158657147a1912215c079089e195ca4787d3264e26c445a415d83ee01e40ae8aa7097a174468490df0e3e3dc20aec42b03ee01e4005904d02ba37bc2e386570c8a5924387870708963424b4e948f1042437c22f95948897112c1f584028b8f01e400581f70856057432b844f046505760b589f90b6e191432b811b0c8206240ae919b0bb25eca215c1f700f2002c21584bd154e54d490d8381179a171a25ec4bd1bde2a9c4cec73b116a437c4ce916119b91bd64fc8644885710ac0fb800b00f2195c32286f51bde1cec45a8a0ba91e26c439e90de8deb1c3c90d442b83ee01e40058715089e10ac55384bd24360e045e690df114e54d437a88470ae230323e9d699291e1cf4598442b8cae113c03c823303ee1904215959d00f2046c0058a2f2ca63a2c149442ba006)))) (q (q (ReplayFast.packedGroup 6 0x22d434f90db10b6079c48e90af03e50f9640d83e5291a4c9c46283f9132d144e29a921d1156144a52dd2ed243a24ec4968402949724ec37343e590361d2439e9327116a200452583cf07ca2966a8d953294974c9c45a884510362274a9a822d168a18ac3488699103e298c29a92ed07f2230c49687eb127659dca46454f8d32153a462c8bd10da22d442d88450e7a546c4624a3b832a564a4f1c375048a04cc1ca481b9036278c1fb94be94435edc40f49e3800a206c39e83f921d628ec1e78ac114ad1b7636e881e9037206c38f873d13c60014bdb88d093c7206c5c4881e934f475c0c6481b93c6206c1fe94be903700144d383cf10362b924d3c22d000a278c4cb89a72919265e38f873d132e437a4d3cb4509760c544ab87490ab600449108f0f03ea064c9938325116a1a0c40082c715be47fc59e4997a64e22d43f6884515be2cf44d38133132e5bea4f1c403000a278c1e8966d144227c24f1c403000a298c34c873d0e2e22b443b89e29477298c39e8ac094431a6456649e396aa298ca008a04932b2c0c572865d15e91e8625d900d26465b6428c80ff0db61a7c2f586830bd21e820f9cb4f03e6269a4b8c613220d24be2a891ec925b14d4a5143e587ca2c0a18ad2ed0a6a12ec80684f100ae028c18a830f0dce1e243bc81a506491d7630983f28b83103c2f685ef083e014a0e4d2c70d760da46c7870d0e0e072419b44898ab612ec3ae97c1089e00b45ec863284e71c5c4378e7109120914139415d9b2205742e048c5932a29ac5338a6925c6564c0db8600845b18ac11646b79d1a48da116c6b7045a001444ad15316911fae22c93bc845b5cfc116812c8d6f1a5c01b8237257112b68b99738845b1cf434b8037046e23147fa4037801600dc5f8800b006e08b425680b305a354d4620422d895a08b401b800b0d6e0b446098c2d0e465864a9a873b0e861cfc62088bd172630ec39a886d083a0cdca068c3c8f670e1c3d946b7845a002c01b8c130e4612b4a9a8c4121be1d042ea8c208d671c3422244ad895a1a6c01b800b07fa2a2a256c4ad045a00dc0058c13185a14a6391873b117a21b429444ad895a1a6c349868d045a00dc00589b7182630ec61e8a8b15f21b341fc8c4117ba30e423f962b116a22cc422884f1cde3aec6018971184112b60058037095a5802168c00b006e5802116c22d000a0b4401b800b1d4224ca294d53d17b9134e14594b0845b002c01b82d10e2a5804705847b13da30b45ee851f2a7a5484435886d188222dc41385e50e76127c61086f1045a134c46342d1801600dc29480b318821cf40028c031266488c1fe812b15161a6c1684529801600dc7d68af8861300442014037806e1fac1fe80b306122fea01bc00b0fd6278c01b832b0212409438a8aef17d61c8c39d88b51176220c35992b90a520914a978b8a8d671a2c3488fd317ea2fdc1af86bb17e611fc707879d2f710cae812829b135e24bc4968bef17d62f4c5fd86b72c561c8ca9a88bb1166414c7829059293254843458883109e0cbcbc381ff040242b444a86b308fe19e41958592806f00dc95487eb0016288408489af17d2419c5774a218fd626bc5f48aef17a62fec0998459270e4c9a4f1c7eb1476288401b89e30baa24c45f58bed21321c8c3a097b717ed278e3f58a3b0b722884005871515de2fac5fd87230e7a1ceca9a88b31fa60fe45c589cd06ea278c9268bf2948b26bc5f48aef137204cc9614a3b94421fac51bcbe917d625745e94a21806e002c4f687eb0ba2176c4d78be915de2fec5f68133090b12149934a1f88fe3e4a3f5c7eb001604b650f812d0211287e0968be6941b17843c3934d0bbe3bda505c45d0ae927b67028e0a91eb2f7c57692dd14fd1fae34b95348d9b178435d92c70d861faa01bc6cd053652fc1e883f7123a00da022c9a3008a2702366c6cd297e0fdc47a803787fa00da366c005202604b43668005202604b457649e595e60f3c5a649e397da15445f549d781b60cec74249b18c2609143a19218825b1a5c09649a1848a32da4cec245257104b6096845724b9266622e823288bf54d422f823322ea443c39d86f10259265e31887a492e316e4914931292bb1164ad549438aa2441247cc6a50955232639e931a918b115c4a145418d424b5a082c1050a81117e315845e90d318ac4cc47b38c4e1eca431c55b23f520ae017900a86570ebc19547e5800a43a23f0c0052d2d1f5e32b882a8deb162c74946258c4a3e1a166c55d05991ae63a096108cef1d048da46698e2e41ca2e3c72911c115ee0a0857a8b3f26848b3452d8e2e25720dfc61f037d0fce3a0852c83930fcc0e441e383c635e22bcc17f1c55155e15a903086570cac69b419d8e4e0672255c723095514361638df088bf117422b910e876b1ad421a4153870210741fd8f0b1191047e22a823282171b2c548400b823e1004085811f20660524884800b075a48dc847842a8017042c08f90332212002c847813787f645aa005c44f02a604dc085811f2066002c1fd806d076a0524b62846d2f7a351430f87351c661c4c2bc828b12e10ed6884873b117620a433441538cc204de085811f2066442400580f907f6155c1da410b823e100409b83ad023e423c08583fb2112437c38f8721221231242f2845e8217054c09b83ad00161bd40858137075a167c847886882a7) (q (ReplayFast.packedGroup 6 0x14d41af8005062a1af41fc8281014e43e42fd816703de04441e241ed8a6a0d7c0f6842d07f210cc1e0816306420b140be8179243910b606d80dd0da50c8604d831723ca13c20f7c167208d07b618a86bd156103ee002812d0c5619641af8327086e442407d82b5057607b421a842d0d162f820f6c00506be10dc2dd83f903da1c241df818f031a471c91085f083db0fe414685bb000a0d7c21b81ed070a058c7139641078907b600283f905160a341af84370c56066c0f68fd903de12ec8ee80a709e107be1468fd905160d7c00281ef0066029c140849883df0c849e88a2f0d7a31cc14041ed8b76059c0f7818e81f70fe4002812d0c5619641af8327086e07b4884873b11663ecc45a88451002066c07d8163207e0f020f6d1090e761fb445940fb8b760d7c00280fb058a01fc03e815503da0c940f393d1006507b60b3818b03da0f0207dc5bb000a08dc12a825f05824f9c04d91dd145e06349e88625097207ac10c869f058e03ec2278b1f1b2212f221bc62b03361cd408486c30e4a10b6884873b116a2114216868b03ed10b660b9451180d0c9e0968037046e28dc34b92b8825b00143158659025a0c9c9768535125a16e41fc90990c1e145c76b8a5b22ae1b4c989828d1ee50c9e096862b0cb20014884842d0e7622d442d88c3086e0c9c15a82bb051a0a2c4ca8864886f0fe43da4327800a0d7c21b82c500fe01f41938865966a219221bc005046e0b047dd8afd061a0fe421b48c3800a1cec45a885b06be1cd436183f90f6a1c944624865a2722bf23dad2e1121e238c483970112211e861af86c30e6a1c942cb85c11da236dc7ec825504be0c5c01980cd2f7e4cda216d1090e7622cc42788bb110604b43158659085a21943da88c304ee0aec146828b132a10d434587a117c1265602f83f91281017e053814d08d2017a4a0cc5d1de223a438383bf120a385c6f38186920b11849e884b91b8523a662e824d070a058c09f96c909fd093662e80330faa11849e884b925160932461d1090e7622cc427886506be0b1403f807d064e1fb621a868b100d0c9e1fc87ed07060c9a3f6cc5d1de2060c0be876307825bd401989d7292613fa3dad1090e7622cc4278865116a1fb409682371f761ed2432d2e1125624f44a9965912811ed616082b507f21ed2403c84f1f6644245f08c4f182e310c3a7847f080a57e42c947b5846e10dc3b1830d02561e945cb443784aa026c70b8163030e0f047459640861b189423084b9061a13ca216d1090e7622ec44188b5025a18ac32c835f0e2e1cd408486c307f210b421b85c104ee1c94844886f0d161e8660b8c430c2644aa392d2bb066e07ec7ec45c18d860b142cb807f1b6d165e212963e885b18ac32c812d07f21cd4884873b116a216c11b82b5062e0c2c7dd8ed12f9e026c31289bb182e2e5cb8097bf184904b6315865906be0014884803704aa097c15a812d0b720fe44e680ad006e08dc7dd88e9257102b62dc90a9061648142c0813f2b9202b43bc412d825a0cae01b823725721a5c195412d806e08dc884862b0e921cd41fc8ed11f761cec0968bf5116a26bc5f58b8b100e216cb808bec83e310b40f8450b883a501a282c9bd183239bc6044437811e10da254c73d0e8230aa0b6c7090e1a05b2244c3fb12ae12ec2ad96451c6e165cac1431d83aa13c404884b50639105695d85ed258e21920d0c70d12b20684910415b82b619fa0d1c55b034612ec9039221034225646c787511c6d0da606f84b51eb212d428584ec85fb1414a39422d98ba1f520f9d3d10d020b8c0194063a2f6491a022c2fd07f2018c0cc80b303e61c9439d88b510b60f3c0228b45045a0c2457289e5082a5c0440f81c911390bf60318199016612a4acf81f30e4a1cec45e886d079e22d45a2822d14ae1a64a8d8a290e82113c3da889c83e708b40318199095218ac17e83f90166567c5a2830913ca1c8c39d88b510b607cc1b4881f20a6230a17ec063033202cc1168a630d3212242e0881f132a2d1495c8237048a241417e89e515c2586439d8a290e8222ec22787a085fb15642da92db215e1ccc77287bb05c60e1c82882fc8b8302cca5f8b45039217044cfc89d0e824192244c063033202cc5318699132a2d1424489f3158243aa4cac063033202cca46899507f2268a4cac063033202cc4ca87250e7622d41e7948d0c56295c34c9325021126560318199016652344cf83f900c626540cc47a1913a1dac3d0499f80c60664059948d133e268e0318199016618ac00888c312ba27924cfc063033202cca4689958c56298c34c87c7046512a60318199016626541e785d5113a1c94254874107f202cc5158a56932f5b5c10a44a980c606640598995079e2b941bb840300c60664059822d0baa22742ed89e50aa21c8c3a0883d21d612a440f499580c60664059822d0bb6279439185d5113a1d044ca883d1441265603181990baa02cc2ed89e50e4622743a08a2b14c505b60b6970a833306640028814918b2bf4574913890371e1cbda4489845a179424488772ada5be21f2c4590465018e40d83e5000a24841fb88c507a2267cb368063143123161f2873d264e22d4a8d83fd14c50f9640d874907ca0f3c4d189950e7a4c9c52c88b487cb18ac116881b07ca231439e9327116a0fe4a8d8a62918b2d1438f87490e7a4c9c82c8f0521be) (ReplayFast.packedGroup 6 0x151c00281b1046e1d8c8198bbd05d203c4244828b1142055caeb8afd0e2e229ca6e921910a633ec379858e81e302e4315800503622ef407842e9a50a1c340a48b6f0d0212d43c38d5901421e12052c3230b3d00361fd862b034605243b180a51a8a38cc030873520660edcabb8589002e0a2c9ac88a11df20ba40be878506d2014c00643b78c56068c5de844f000a066a11ac72d11e9068e0a48763014a351471980610e6a17a40d18f0b01c218a403f828b058a0d8c32c4215842a02e45494077958e2b7454e862b07f601dc56d823515a5085610a83b689135064a4e43b7a06617c2052c14900fa11a4052415985164d64b288159114109361268712846b149470642158292001405c821480ef052491b84690ec6351423d8077051640cc2ad923b076e1c1c0cf903f046a0f04b5994a488f7058c764419f9b1e488435e86bf033e3c3c6bf43b7829248dc234855b24761d8c81984890e2618a414583c3078e43e40be954a849b189c126427181722a4c05c8271076e1cd422f83fb177a263400290330e2e11ec58c8b21164a57ac57e43b784e21cd40a480050c5606c491b855b22e60edc32c419b8e2e066a250c6d111dd0ede2f587350d8617a40708d591cf201fc0c382c5076e0ee48778713066e18a2138c0b91526001405c82710f162c0423dc717115a21dc49f824524a609ce6408457196509c60028149042b1c5c91b844f07f620340cdd2d5127e2cba07dc93f160102e605c8019005203ec315821504e224341ff8ea1033600da10ac0b901f6240434c862b01f602e400c8029000a09d410a8273127218ac0cd8999126109ce04585b91202023c036803725da44f4b5e4215817200141398939004a24c410a8945127200944988091011608cc22784ef0a32205c49e4273817218ac06780c525c2243c10c8273104a22d497080cf0e761c8c49e915b1c1616d4507973d089e11ec0848071094109ce07d80b90e2e1b4cbe38272921f40cc49e872325c20fec49190de91eb1c5c85a48ef927e2bf2402c24509a518ee02c82748c5b12d47ac44d38e2e540224dc53b2dcd0f961fd8ae4838f1a644ce40b9838e02e2198c49b13e10cb62db8513123d085607d862b042a108c08485e512c62e04196862d06622012196cc890659085610a869914fe295c5418a9508b24c9c1ea88b4866317b42f78052817302e407d92a906621a6453f8a57150611641ea88b511dd0f5643988450ae215dc37f9374877b451c32c4331817218ac07d92a9042a04241f2832d95e226745414215aa6a4ae4bee9535163a0f945f341e58706134a05cc0b9038f18ac220400d858a03f40f291c3001902e605c80fb22121cec45a8873108a0cb447a81c706622bea0e3c21508b2071c31d4331877a2bc2196c69914fe2a0ca288a84842b301496e8a82838f071c31940b9817204a6315865e8173117c1ea812901f602e40f7c5b9213214d477a921d1156085c3b0850f042a17ec989840302e6552205cc0fb06621a6453f80b9150e2a344d68a8481730cc434c91090e7622d4439829b07aa04a407d862b073e156c0f7844f08d2118454688050c2612ec05c86372f360cb2198d1090e7622d407d83d50e2e45d422781ef0da61cd4201841d066224420f7d10908be0f5409480fb0c56491c91b814d02ee45e44878631078e08dc13a87351f7608941a781ee921f156c146828b148e3dd470984b71c3a3f62318d247246e060c16286e5252518b63158b0488bf18ac32c43d58c56197c036814901f60e7c14d91090e7622d4439832d25721a6453f8a8d132a2a12196d1090e7622ec4418829065a1a64316863114fe2a34542890f15110cb6884873b1176220c45a887311ea117c57d8af307aa184c23f84ab0fee194c196908327d5117e1228a8d0c264df489f845e932b184c23f86371d52113c91b8a86921f3e8c23f84ab0a4e194c9c784a0920f18ac892445f8e2e09141c78a8d150a0fcc5434129825203ec7e9862b08be28da0e3c6ff048a0e4c2ba8a82825303ec31581290b72071c0028ea1029e57f42c444eba8d22bf2195d6290c1d071e07d812900da100c01b85b90c5612b42c08589248e1c242ae8e170662088c11288a102e6183c0e384eb2c51071e03685b90c5603ec01b84ad248e162411b84031fa6071ca8f841d095254d491f412981f618ac19580b3120e3a841fb814f02522efc7e990de865703ec315890f006e0cac2018735083a0cc40d88911ab8e4d32487d10901f605241fd8fd30e7622d41399237089e28a2483c0b31bdd238e2c988c584ee57e2461c20521f12196425950e8fbf1f7c0c648238a6e028c1ae88229037097c02f480789de24c23f6c81b01c11ed62128fd8886f00cc62e84368da712a4437424d91d209341468ed0897b17a48bc8e3300c2038202fc07d00bd10de1c28163027e01845be41cd839a4abc37340fb8c56197c00880fa86af05ac2da818f2fa210e207dc40101f50c9e95d95cb1b6d0c8639a86c30b2e1aec7688db703ce3aac47541efac56201c459412d9a8e03841ab80a3104504468118167078259040c740fb800a04b4315865922120d7c193819b086e03ec496869f03da0ad415d828d03de0c5435e8111077e17ec8239059025630349cc8ce683df18ac4969109135610b41109789089e1ceca9d88b5182e21148028c068223))) (q (ReplayFast.packedGroup 6 0x52dc1c9856e81bb1d0c7f540ad913623c2052c23d1cce3e6202fc7350a15003600685b9000a117c036909900be3bd490e801d051607940f7835f04aa0b5c162817f2409017e006845f017201b484c85b90c5627b405283f906be273404d805f0bf60aec0ac409b8a66145c373405f86be18ac02f80dd240a157c04d405f80da16e431583f9139a4264406835f058a095412f80ad04c621a4095805e814b003422f80b902220a2c3158673000a01b484c85b902a6053409f8e1718ba16046ab80f1014905660b38ec6822318ac4f6909902b204442dc855b1142059c0b9832a822318ac0ac80dd213216e4088858081bb27b484c806d0b7201fc0bf81750c1e0f040fd853301ba17ea088c62b000a12b433982c52a960d8c08880e10ba602920acc62b0ce6001484c8153a6260292079c17f020a183a078c28d0b7216044e68e1d0702174c87780e1077e49ba06ec9cd0ba6106204dc5b9240a16242ae809b1f1e11ca052c78b033d01de21e8e3680bf001411482c4801b017c09f814d00ee003405c87170c5603c495480a508be054c39a810907f21e8414594251dea00cc0c1857f0302384c06e831709e612949a28371183630a46268c470e5a154430a867681bb1b0c1af86d505de0a6c1cf8319014636dc06e842509264d34370804101ae03cc3fd835482a701dc02f80f1014a02e4ad78717189a311c34588af1f66542c62a40a5a5521eec052855d120903c69548077001a117c02f80b9042a03c41fc862b021221a438b8159042a0fe4368862b02121cd409f855b0bd228e4be08fa70dd6124c0c1857f268a07041b88869000a0d7c095829b0e2e229c46387ef0f5e2c041ca82370b820c641d9809308924d346eb81c3038a010434f8c4d0a0e0ce2078d2a901720fe438b800510d256bc463886d114e1fbc1af813f02562c04078855b14725f040c184a502a63b64a0f869f252a0b1c3d2823706320b142248498842b0d7c09f814d014a00c42ae82150e6a0cdc35d87d507661e741ab8320842b4aa41fc886309a603c2052c13f029a385c04d8d450b59017e03b800d0c56017c39a845f0d860d7c1fc80a50ec6206c39287a11a8a0a2c3148f0b086d029603b845f05d2003402f83f906be02e431581090e2e02944348215246e0566193845702b10c9e65089cf1746250c6534215889e05663688869094102963618735066e4aec1938fe90f2e23ac0c3923710c60ee48e585c080bf01dc052876300be085491b8587293a157c053809b00660fe40ac4215889e02e402f83e31899017e052876300ee003402f84691a8a0fe412682e90ec6351410a803318ba0eec14682bb1281128638b92d5188d08562ad8215016d029603b82e9001a001405c8717014a48dc1fc84ff01e31c5c078878b0e2e22bc42c84a110be31bc4e48c771d462e7227fc69719422c6462d8ba31966329c1ba875c814b113c05284d38d2e2fe216bc25505160b5c0ac424d84aa16b202fc7630b0e1c442af809b00be16b46de42158e0e0932052c71707f2203446392d510da02946884153997230c4a9e8c8680ef0034315821500ee117c39a800508060e0420e8337280e0f140a9828b1dea18a40bb876280ef4aa403b85f08777058c1dd84fe80ef085422f80b9001a4aa4269814d22f213bc2c780771e1e118425b862faa9a13ca2c7c62b0cde1c5c00295af115a21dc09f814d02564aa48ee828b2d461c1c2c78631045308dc114458f8c5619bc227857f14fa20dc11b80db239913be2ad87bb016d134e2ad845f042a02e495480050e2e18ac91b844f06461c1c05b866f2b5e22b443b8a7d160209145494077a93600cc787828b204601dcb5c8d350ec102de6c780b724423c3c0fa87c88647156c19187631a8a48ec954800503623c2c269828b051a00cc314949b11d1134e1e183c702ce05f403b954b07d6524a1b4c1691a4d085600680b906d20852250cca11746273cb808ca686d30014315867308be0da41db956b033d0da6002845f06d25e642018735070210742f5934d078a05cc0ba883089130f8c31584a10c690da63158673000a0da21dbc7351c1226321b4c62b0212117c39a819f06d22ef4704956a86d3067c315894f246e06c4988962115262c041228d4f04e626844ed847f13cd09ce650847f196509c61f18ff525aa2bf41228ace84531c5c456887724a6134c5974215801a02e43158673000a08a4bcc819f0e7a00d410a89ef1a322b7465f82371c71067e0d1819f04e508a631580b90ce60034002822904e10ba60f285590b6a36ac41589fe84e31c5c3c580f1033f1c5c45688770346494c0cf8aab08ae2a72078cc8101e23442114c62b246e113c25693110346085639e89ef16762b744d08cbe83471c5c0cd92d515a5067e122862f16324ca458740778ab6560a006c401017218ac006867300ee1cd4a4581650d860fec19b86bb0e4a10943d38f5880ef003403b81490c5602e43399033000a522c0b285f1246e156c114819e80ef052431580b9001a19cc3b190330d322afc002871700ee2a74530849115a62b1430983f308fe0e3c1c88e8881e33414659851f10690296659953d1901003600280b90e2e18ac13882150e6a042400680a5158a06c40d140a5a0662afc3a08551114e214c8208ad2801b0fec10a862b029209c439a80b9001a02943888e3300c2) (q (ReplayFast.packedGroup 6 0xefc365445f8d2a149440b8a8487ab1c5429290530de242e21d9c52507661a54a908a94876754d4624872120a50d1e1d9857d068d0efe4b181e5069749fc019907708d60eb21a3cb01188e1c6c29283b9077e0d2c1c0841d00be09dc22f86a1189a187c1a3434b8e3614941a586d108924b5a1a5c71b0a4a2a4c1a587c525ad0d2e3a4839f0d3e1aa4353970f058e179438d8bbd0e8e490c404834b1732256c4af8c2923fe45fc0cb9102877f1cd436a83bf07aa11ce1c0841d13f50f561ea84498d4231321dfc52507721cd430f83bf0702107402f83c50e2609dc22f869f242a1724224445fa5ae1b6c37c86f12b61112690a850f21350f5629292d70db61be43a186f1113e2ed44409452877f14943e290b88773003461f43b38a4a0ee41d983bd8e362c021dcc69515ba093456943b3988e3154292828c86e30b342aa90812f2d0d5e34a953485ef0bdc7ab435585460abc78a8db92566447478d82f31c790cae30f8d8e864f00345ee426384c6407218ad46726e64d8446e885110a6149c28d94050e9e211443586b124a21804099907e86071a5495f95be85cf1b54582426390a6113c42d886b162909362ff924b28d9092634a86df21720d2438d8a00846b088c81a416f803600bc0b788c309b107168918a8f0d2a312a0e1c55b0c3e3c2c43184171a89068e13a97392a45067e149864b056d066e231846b1a8904a60118a24801b003409440f18d2e117407841958e8628220c0c4051189008e0c08dc9004636ca0c0c2a9053e0ab46df4165832a5bfa096c7f125050446070832528ae3d6207fc3830499033606684b50a5e1d8207dc38305163fc4951824881ab1a8c66240c386ea066a05cc7291989027e05093368127116480d407388ae2c1c2e1400d801a02e44b040158b6e05ac9a885db03e24022006c111001a001405c80150702024c39a8963083a017c71983c502c601cc2f085d5070210743f385df01c20a2c39a833708f20b9c975809f035901ce3158109083a4d3434f83f902ca01cc07d80c301aa306a061ccf92c4a46aa039ccd516362ae40398cc2812700541fc80c2802b044400680050172005422f835f0126178436686c30bbe11e46db812d0bb6027c2ea951718162fe45dd84af1899024e00a801101722f9405c800d0222005422f8c0b000a18ac049892d0d3e07b413b8459101a1c5c36c8c470c2603fc37b864f10fe21cc422863728a20e3c59040ff84be340467d81e9062a545c8f7409388b2203404985650d2e07a46508cb316322e8c2a486132cf903ee22c8cfd2036348a049c71725aa03c459740158222003400280b90c56005407d85e102121b0c2ef84791cf2038404980ff2576176c0c08b1b15fa04bc590418183862ae4452830319b503ee00680050172203407d8b0f1636298422c8699034503ee05c800d022200540c0880d0c5603ec0e2823d033d07161de832c833f16dc002862b03461224289867281f7203407d8b9d191e31bc6408a9d2b660dd42a486990337091447a40fb901a001422c819b01f62afa0cdc459101a15249f2893f28a22b4c53d8971108506064068cd5157204d63098699064d04be2a4932c802b04440068005017218ac0b280150212176c0978b37163629840cf8459033504be00681110bb602e43158165000a04bc09a80b90302067e3a18bc701aa2ed20c0c4590172068a09ac62b02ca348cb098bcf0e860dd42ed8cfd0a9208d2097c62b02ca335455c89b11759005600280b9160202e4088880d0c560594006800505361c5c1cf8c0b025e00543a381a3033e1fd422c83bd038900564068181173207a45f28c1b0a920dd422c86690c2e1864309801515a504be315880d02ca098c0d140158a924ddc43888790ffe212ca098575026a04bc1ec895b002906064068181191d07165878b9d153a278c4e441818d223222039c24500e5056639e90b8814b14f423785bb0149054e77e94048223117c002815303ca056408885ed0bde39e4008862b0212258c361873701720b940c081c388b212220c0c7250bca1d7a088c1530022030e0ac800501721c5c0c086130186116401a8b0f191e2a743938699048a1d1c45387f5108e51e438b9504818702e400281810c261c5c0618035161e2a7434c82452265030e05c80050302184c00280b9018604420c0c71719022b4cb1284590d32070a0a9c0b902a6540c0ac4153801a117c00280b90c5607141af8c0b03020424361873501720cac80d8b2107c633ec0a987250d2e3282195c6c30e6a02e467c90051092211c43b83e3099e348434b87251965060605c8be5017200346058c47000a306c309854927ca401411488491096060459d41c5817218ac0ac832b021200140e286130222001434c8a61157e0f5423f872d10a25bf2088c1a3022218ca195c0b9000a07141aa8035153a1a641954355800a0d5434c8abf04522b721aac32b02a61cf459d41c595a61a640e2432b8e2e03c44638b27161e2c84a338b3a82b300340ac4327848a4862056c0ad222d0ba62a48fc50802279a009c05500250b5e2a4950707410a3639e86a525ad098eb168cde84bf15243968dfc84531c9c47d418190ee060210ac4bb1c6d071638b9625038715bc37c86fb25fa18e20c0c7170c6618dc3a2838f0e09056605c8c0a82a703c49be81118df6219443c40f18e2e) (ReplayFast.packedGroup 6 0x50ec4068b3b1a02349c6708bd11a5a0da49f2854906ea186c8f6416f909e1642021c61f075a12ec5b740178086005c6d0409f8d561a3c6624043802e027c02186570211010e021801717be1c8401a8be32b2229fa04fc09f0cae005c5f38043002e2f8c1ab8a7e82871cec45d876b0175027e00b832680ef1cd4239404397ca005e00b8a1b002e06540068c2d0cae30ca00bc09f032a010c00b8077066225cc3e987210286258c0b78821211244620b7c9630d861cd43c184af20421c920a1c7210662050c410873f2231050e39a86bb066e272c90a8425083a5da428785c90be501de00b809f001a0ada00bc1430cae050c021809f032a005c03b81c50bca10ac3908c4480ef07944b1842305ca187c82187912e1e232c1a5800b04ce190c15a89c327d2594a00bc195013e050c0218c190e4601dc00b83fb038a106c0fb401780861cd403b841d07020f140ab8195013e3064391873b1166213c45b8143002e30249d5847f188901de04f8195183201dc84481c52c3101de04f819518321c8c39d88b5108a22dc0a180430c3e366c00b85bb181256ac928844f02560eb41608b6f24e20bf451740178e2a01dc00b84e68287010c04f800d02de258c61c8721028505be0068195013e30f402187351a7630e439d88bb1106050c20e805f269a0cdc13b869f0396193c30d8cf08287027c39d88bd10da22d40068195187a010c38a8143211244da0a1c6c30e6a003435d83371eb2109428780530645010e021948f0286010c124809f0e7a1c7c99388b5108a05bc41090df0d1e0cc20b7c00d013e0adc07c87370c3e05bc1c090372a72486c389833f2d32151c950844282df410c30f816b142620fc44b801d0062081426c96412d22509a0a1c043013e06544b940438086195c0ca8c530492010c04f873d0e3e050c1c0921b080a228c86f869f065207120a1c09f264e22cc7d982490086050c04f81c50e3e10d20a1c61f02863ebcb2941458c3e46fa021c249013e0034620873d0e3e437c58283b5001a30e46209327117a21b44598fb30e7a1c7c86f90c3064605141c0921b080a010a0a2c1e502d605bc783807d028a061c0fe8211041a181428c831c876b092404f800d18824c9c4598fb3076a0e047d7921a876b0924006809f18820f541da85610e7a1c7c86f9327117a21b4861816f064612ecbe043b5936e2be409984851841092604f82491bde1cec45d88b311063ecc427948f2d3a1f4c3a7847f080a238c33c42b7943a0f4c57c42498492195c15b4385a80a519c83142b7813e00346f7873b117a0adc6208c0328ce304a15bc09f1bde1cec45e886d001a0adc191d53d17e10ade04f82491bde0adc19190c308690c8e2ad84ef064602da15bc09f1bde1cec459884f001a30e460996591841092604f819512e6027c0ca8cff0e7622f460c82491812519c6294249856e065404f824919fe0efc005826704b20ed430f815b098635140198e17293611ec20142b7832a027c60c824919fe1cec45e886d1166213c45a84a92a7a0adc20b8c0926e60e1220bc09f0e2a005c0e2886e870b33dc66994671a490d56b1084ec856f32c464f9659194909260068c3c813f027c61a41ff8c3643fa04fcb0103fe027c2f28499032a07fc1dc809f0536314436185e909262a4cb4d8c47047e11fc12485bb1e564a8402f8b99250a272c7b282c91041092639a829b0ab6092415b83551e2a165c79082a701c2040c6dc41ff83fe2c02100c729040107fe04f8499053612b41dc80f903fe1cdc2b0816b0f460e0420141ff893212b41dc80f9053626fc04f839f188e1c6c549948f2d36133c83087290e7a257c4ad847f062a07fc60588750ab6119c27785868403542cb9294ea83ff21bc93b8cc511aa214410081ff065e1abc8208fb90b25027e04f8b0084731544820885110a6216c4358fab0bfe54f425285191632098c8078c0a813f065424c838507720a6c62886c3152630a4623823f082e17bc2f6896301c22e645098c0b0472356425788212b42418429c809e895f1b0c2f685ef01c2258c39a84ae84732eec3d282390fe5105e38d969b0aa24104428885b20023eac0c984a5082e2e641ba83f30c365bb441044178e6a0e0420e805f066e4baa1c2cb01095a0ee407c878b09320a6c20b85f1185226fc5dd8c0b0a960e149068fc51732129443a8381206e1e44115967e89ff20ac322883f0fbd134e02a94fc882f0ee450985f0870b04cc9078a3a81f714f47ce40778ab61cd430f80fb1e16105c6cd83850702351403b89c2842b187c10a44cf8d36147c0ac43bf8ab6119cac692372aee291c0a683be86471c1c19144af8f061c9425781032e7912be4e585952ee512b60ca8c508943038cadb8cbc84c7152c396904108fe098c4284499944a0654628845f801a39aa06cc0d9002d06560ca829b0daa1982124c55b04910d1e6af8d5c832b06541a3845f15121a5461787212a6a30dc4b18b910e86437a22fca8918221a5439190df2a6a1cec37c8743186e22ec5c8888300be30bc13b847f21f5005e30f84671ffa56341338c5d002e241470b4347832a30d2124d5272aa906561a3845f09125a744f886952a6a523c4b181950a4a0922244c72320a5117e1a38a2487ab00349548c02877f12dc03a43b39986336c0568cd4868f0d1c1d983d508be1b5458281c52086))))) (q (q (q (ReplayFast.packedGroup 6 0x98400580ff0c3e1f5ca1e844f08ca31746a283f90e261cd46478d19167632fc5e88fa90d2620a4a054077801219641308ffd0016314439e80090cb209847fe800b1cce01f46888b2f00ee32ca03ec24d186901de38d896480df1a2495e40178e82180a004c00d002e01bc00485b702d601dc15b879513f2002c2aa882b0cc2176c32280f9013d01de004816b002e17442db806f001a01dc2ed882b00fa084c07c818b07aa3084620812b090901f60f2816b0b6e0cb401b807d052d01de00b800902d616dc03b80f300ee005c004816b0b6e01bc01b81e503220a5a03ec9f900f901de00b80090b6e20ac32c89f902750026037801700ee5a743918009204a028403696991b421f4c0c0c47f1161028603b800d00de0adc004800b03020284a4786c305f20c72050c331204a1a6ca9a4009802e0604006806f00ee0adc00480f900da17542f086c30bbe028424d80e08013060403b801700121cd40cf400980de01dc0c087d32d3a368400b8535291e0024993967711665a24b4c41818cc201de03b865700ee01bc00b800d15162f740f78bf10d360604006806f15162fc434d8017006e537c16886c308f107be037800d18261c8c00b807718721cec459884f026e01b40f74137a6e6300a03bc23300ee042e365907880ef005c08585d500de01dc1fd910904a5042e32c806f0466002c03b810b221204dc12c8267126e187c0ad84c30b9a41dc6a288d2846701bc00b865900ee01b411985d50142071422542338cb208cc12b83270389095e119806f002e196403b806d2c5622d442283710426071460785710ae6113c095958d075a0b040c3816307f60d2a119c06f0cb2442408583270869042e88484a921bd01de32c806f002e01dc01b826704b2084412b85d504664424085869b148908ce1d18233076a437c3918b11023e2c221dac741006a047c58942338466303cacc874121be3f144d943a397fe1d044fa4257ac5622d44228257138a1b2c28242578e2a54d44378c0d04ae0e8a108c5b9209e317451a40778cb201bc00b9109044201dcb1588b5108a0dc41da8a9504221a542828b38842310d486f821109510ed6b1588b3109e22d44229535076a306428281c5165a0844591965917c50ed6b1588b510b61a540e2861f019a08443e58a87094a46ca1b8cc09181a30145ea8bfd11f21bfc05a42218b720dc20c0c06d023e300a05ac7230e7622cc42788bb110611fca3e86a50b22060432a406f802e02d403783b50bb601b460d8c0b07a6418411085d5076e368461488212b52409c97243d3816a005c03783b50bb601b42f083b90baa028433086c309360d946db43b5816a0ee403780f90cc10cae0a484671f6901be00b806f0bb6005c0378735016a08840cfc6c3213217540cf831c844302d4330406f802e02d41dc806f0e6e16dc0b58795142628f427f409fafd21f7a037c0b5002e0ee460d89bf152601bc3308da1013e146429a90610d36088460584552b52536473d42218a6614ec29a85190b723d1c0b38c6b0bf64c4c923812b0806113c23287ad0442064c898409f98362a4c04f967720c2302c34d8549291e1cf4adb409f9836523c0f4873d137e2a4c90e8da10b7250ec6058549076a1d2c34f86e721ea5aa42fd832b10421a3c04f8fc5165d0ed62a488d711b22114429857326e65e9a037c0170c1601ba110c61f148501be1dc8017016a198410b820f137e2a4c004854520c2025411096a92d56449c1e0817b02f23684249806e844326fc0fe8c1b0dce36849458221181611545dd85490f5508863738217041e16e42bc809b02c2455c3e480e108da11943748643068255bc8274009842e083c3b080092d525aac8938d41076a0f02004c2170ec2083c37394570012088449d83c1225a0ed60b18403276a547a194c1032fcd06d630f904d299e191401791fc816b0ee432b80b4832327e4415807c816b005c1dc80b503ca16dc0b589f9105604ec03e80f384265cf40c585d901e501f621c816b0b6e20fc2fa807d006616c421d81268277079421c85b702765e34b9e8213107d04ee03e803308c6049e1608644816b0ee432b80b481731a6c5fc40b59602064400b83b9287602e405a8cfd1916337c2a4807707f62f3c3a184a1179e1d0c6918c8b19fa337c0509553036902d605c8191002e0ee4a1d83b5016a038c60583fb024e320467c8cb3178e152422a8fc8824f0ca460d40b585fa302c05a8c468143084c2ea83fb0e6a283430f927f014214dca1b904b1a8a33bc389812702750efe227901c836b229c4299372816b0fec10985d5177a545c0da829b0bfa0e7c5f28c1b07b22e6423f872d0ff20dd43db80b51e1a181c80e911f089e184432282c101ad0ed605c8191002e01dc1dc43558e821754653432997ca467c5fc40778e6a100c1c0841d0baa017c03b83c50c3e058c15a880e817306446288c4718362a4ca1d869518aa1a9405c43278c3e168a17ec48d2bd20d520c8c3b90cae2c0400b83b9073e0bf42f085b900da17541b888c10bbe497c14d85fd17ca2a4c6238c5118360f644df8bf908fe1fe404a85210f6e397c082860b0322361c71a8483237a077471243238d42186c280431d80be100a17ec017077216e41b880e30e3609265f28c4718aa31445fc873d0d4a09e2108c61f0fc508166408cf919aa56a465941958ee6) (q (ReplayFast.packedGroup 6 0x1844454839115f501f699388bb0ed6220c45a884503ca40142a4844f016a02ec5f0406f80121964130803500163ff403b8823221203fc30f87d7141a50fc227846300661cec0b188b5117622cc2d188451106213c03f806f00fa306203fd0c5181901f6884806f182a51f43528405078209dc32786ff0ae22ff2037d005180a2f54b2c8bfe806b314403f8077014250ec004865904c201f4b6d806f01ba00d46378cfb19421cfc350827881bb50ec69082050e7e485a01acc5507965b6ca1d86d1114e22043968035089e191430885d50386545c4788fc1013f2bf41ba8bca806b5b6ca1d803480fb306c32c800904c201dc050807f00de027c00482610c8a184438780b71a5a1a2403e40b7904602da04fc6590012098403b80a100fe01bc227819b013e1a246968afd19b61cd4719900507f207042ea87d910862f2c68384050ffe059204fc0770012028403f844f0cb2066c130806f1046027c05bc5e11c66177c070409f99c256bcac0406f98361d24364881903d201bc322861119561cf4a1d81c3013e348466a819f165d027e39e943b181611fc2a48f2d23da0e3c580406f889e1cf40a9809f1a4201bc66a409f98164014424888311e2313203fc00900ee19643eb844f014250ec14d82ef013e01fc6378cc3164234047f18a0d0e86208c65086930a421db4a5b9319104a04cc87984a280ff027c00480770cb209843eb844f014202dc03f8cb319aa0fe434985491f922f1a03fc00928761cb462a83f9141a0d7403f82c504ee00d43498c5b192e11fc802866710921b5c44181ca806b037401a958118cd037623f80dd0a92199c29083552579037664b8bad2c961d0c2fb40b78fae113c4118a0d1a4e1cb467083692039027e60d80090cb2028462387d7089e302c802809f1085028600480770cb209842dc822101425b6c527846d08ca08446a2828b286a0b4c163813b0246037405b871b164104ee39a83c3078e0c1c2ef856d2359048e6938b3b1a5a1dcc38d81fe81bb002432c826100ee16e4527962101421d2440c86c9016e1c6c6b68b2f08fe2c3a05bc00901421d2411096db0491028607f861f287a084203ed43b19c22cec9f295af05ad01de03e8c1901ba01f403b85bb0012196405b80a1182e4424079c73f22750286130800b014233b46f7905318e102de06e807d00ee16ec0048659264e22cc7d980b7024603ccaaf8c6c82474c9c4598fb32abe33d2079d32711761dac60b9117182102de99388b31f6622d4422874904c2002c07f861f0fae50fc22784630066058c07985710aee151c09580b7031a0fe420082bb077503cea368cc081bb01f460d40a18e6a03fc30f87d7287e066c23184770e2600cc7f3812313ee228203ec0770b76002432c826100fa002c29e8e67014232f466f8d171a46322cac4847f2c423e72050c5bb04c2002c733853d1ae20374b6d80a11966320466a84552b0103762dd82610016399c29e8d712876187c6cd87d71f3a113c36790051092212c41c876b01ba09cc349821a81bb4b3c62d407d80fa1c8c07980770b76002432c8261053600341cf80dd089e1f5c3228611195630245f1873b08b622d445d8845110610042828b2d15fa12ac23f86ad1e564f2c32940ddab56302203ec0f300fa01dc2dd943b001219641308cdf166e345c6918c8b01ba34bc2a4872d08fe04ec694861b03de1914655818b1e5507be23f844f2c42097c1c78f2a8277348c6458cdf0c3e1f5ca1f846308ee098c68540f380ee03cc391873b117620a445a884500fa16eca1d80090cb2098409d81ef180a15242b89251089e1914308840103ee1d1434488a907222bf20f7c7230e7622ec44188b5108a09840f285490ae249442278645195607bc01a913b17c107be23f88f11e560e4c57e41e597aa23c4603413b81fe187c3eb943f089e118c019900502c604ec6668c69105e335a0c8c61f287e11da079c07d00ee002432c826101e602846908cd5165e1cfc34482e8814316eca1d872d014219143088cab038611fc0c88d6b19962c9c0cf8d14838750ec01a8b0f18ce321c0cfc68905ad0646396943b08fe0ecc0568d6b1e56152457e818b87260e3c97d40a18b76113cb10815308fe02846b58ccb1a2a01be2a4806e82a7319c64385490d1200d495e40a188fe02841d940f38b7603fc30f87d7287e113c231803302c603cc09dc7352c8627dc76840f399c2323c68c836901431494333407d80ee028407981e90e7622f44598fb300fa30cc1c28be280fb0284004865903d201dc3eb844f00fa1cec45a8845200a3022079ccdf166e260c4c28d171a460c5464540a183d201dc03e873b117a02846028bdf28ce30ba050c73b1166027e7d9946c80fb1d24004865900fa1b2403b82611032311c2dd809f0c8a32ac7d0847f17c9027e2dd844f2c423e840a986ce80fb196430f87490b461d242f84077801219641308ffd0016399c03b807d194233f46808b2119f21a4c38d80a1013e33ea050c73501fe187c3eb83f9014250f423289d9038610da03ec0090cb209847fe800b18a2002432c82611ffa002c03e8c46814302643eb409f8e7e150203ec0090cb209847fe800b00ee01f404f87351cce14f4050863d08da1194b1080991a8a3cbc7ce90e108fe3a6c1c98b0e81430984ac686450c42385ca7f409f991e34640568d2c80fb) (ReplayFast.packedGroup 6 0x57c3cd87fd07ad018e1bc8005073a097413680a11729018600483ff00c200241cd8061001200fc1fe80632f3202cc1fb8079101a04ac0028ea1029604f46cb86610c8a06d403f904d234e533c227843f05d6556cbcd836d13a61b3c45284d51c8901de5168a4d148221045294063801200fc03c8061016641b40a5813d1b2e19142278be51816311c60d822918a901860048379007e02cc030806300ee0e7412e826d042200141fe83f7013201fca6f86430c7e029c9939535116a423c42282352072026c34d8a7f2b522a1204dd3271166213c45a884517a62fcc5f5900508fe5964acc809b2755029e6068c49183a27045f395310f822fea04dc157135203941e0409980fe084460594df0c86026404d8c5b0d362a7204dc0b9157e2b4c555847f08aa396426d866681332f9438c880d118e212c5fc95a9183501feaf4849325161bba03bc379073a09b412e83f707fa001429a81cd0c8614d47168ba9216609440668ab10dcd018e0ef800880c3018c004803f01660de41ce83f7000a3f940b391d700c21c24ac185f080c300241bc839d000a3f940b18c5f04da0ff42cc80b300c209741fb8ea511fa4d1492284f31ee2423ca9a963c80c7002401f80b30b7601861bc839d04da09741fb800518ba5b142c180bb02c6317a01fc441001100d6a22857480130024200800d007e00d474c80610b6e05ac4fc92a9105620fc3ef80fe80c3048c01a803f00c205ec09d81ed0e5a368423f800900c617842ef86cd0d860d6407088211022186c41e869f20c2193440995a880c7048c01f80351b4207b4030817b02761cb423f800d1d320024a4780631b4211fc396817b26e6215444194eb104206fc1df8e2c80c722c48304061801a00fc01a8e99001216e4773866121320fe403096770a661b847a3876503f231ac2fd931d00c50186330813b24be16e41078ee71b4207b423f80610b72083c8438217248e5e748bd860b0c7a265a030d48f0bf6026c3718311060e5c3c005850f10421ea43558f9a807f00242008009002201dc09180990b7600d46d081ed14360024177813b08fe02d439a86c307f2029c00e802d0062188c12d838300fe56740aa849100c2203c7ec8f9d1e563a540d585e90a4e0e4c779818b007e3982053c123006a01dc0f68da1013204ec05a87350e5a11fc0bd85bb1436002406e80a720c2147c8d040a78d860a4c2cb87351da2029c0798644814f365c0538fe081bb152422780dd200a046c421815702dd02d60bd85491436523c9b9946710a222f44229049177615ca04cc03500ee36840f68a1b001204ec23f819b0e6a02d4018862304b60e0c03f97bb0922002c04c90e11e163a547958153072608e205ac035024600240cd83f90d861cd403b813b1b4207b450d82931da2165c0d5819f20c2147c05a81cb04d618fc0f288210e7e1a34a9e90b910d61bb44f040b588ca11b405a419f88ce067a0cdc03500ee04ec6d08a1b0012523c0cd825b2f76070a0cdc03500ee286c0f6948f02761cb46d0847f0012066c77390610a3e54f49b4886b10ce10144298fb30b26542c0ab882120520f020f6d69d18350796b8583050641072e830800b0c8a0eb460d8621104244c423f872d1c96054a0cfcffd01e70c4c7f040bb81e602ea0cdc00907f201dc01a8a1b1b4204eca478009033e070c321863f04d6418428f807d01e6072c0cd8033291e286c6cd89c3089a054c25295211552306a0e5c02f027e058c5238187009e0eea0e1d0610016306ca9e820110d6208441389c70759067ea478da11ffa119c8858e17061a066e41086ab0402416460d4099813216ea0c5c38304b6028c18780e1051e55ba08dc11b0fbd05eeb4c8c0a82a7524461441438e2a0ef209dc7d3188d048e01a86608003000473a84971bfe048c76d41378a4a4d82091cdff1c5239da07fcfe50c8903ce745817b052636d205acd4501690376231819b08d602d205dc1871e7e013cb4883c0816f16042328e1681431c3431080a0816b00cc0b18ed12c920f12050c7371a8a40ac019407f8c46096c322407d8e1a50f462e4077806a003415b83b8806b0024008803480df0d340f84035806a195c004803500de01dc0068c1317ba1c8c03e8bf100fe310484c8c03030230e203fcbf117ba4c9c45a88b3108a213cad48c030b7201b41fc89cd1842596461c407d80ee003401a8c13001201bc5ee8723104624b461c869f195e11fc62093271176220c32a827703d901be01a865700ee00346098c2d00de14a45f8406f80ee003401a8c130e4630b439d88b3109e002417784cd00fa31042008c3917ba11fc7548c21026e1b0c1af87350e4a0fe440d806f0f4101f6391873b117a21b44598fb30daa1cf482c86010e9e5d0c19795211296251cbc38c392c325ccc34e407788be00d2037c4bd0146155a01ac06f006a442403b8c1701e6306203bc0090cb2098403b803500163ff4037807d221201fc6048c530142113cad540a184c2191438780b680ff09840058ffd0e7622d4422807f0796100484490df0d122bf46038e6f137501fe39d88b5108a30346249005089e050c627407da2121d2403e8c1718321a2421a407da64e22d4422873d0e2a01f45f18c09200a49442a4844f0c8a1844454839109d612ac596407da64e22d4422873d00161c5403e8c05200a49442a4844f0c8a))) (q (ReplayFast.packedGroup 6 0xe3402681eb020e08641fe96a906ce350485994fd0a8a0e7400d870f02e23a1448f404d9d1e3bac08980391caa39fc3c7403d828e032c07983f7009a01bc01e80891bd100f6065803b01e60fdc026806f1e8601940278f6b063e03bc0a58f01140a289c479898f1e920eac0a791d71dd64b240ee803d0ede1dd43bb882d0f721fa410483530a3a4da201ec07127aa01ec45f803d1e4e3e0c701810f1f11013e02680cb007605fc0b9804e82ff01c4065803b01e60fdc026806f1e860e34780817f1242063c8eb92c882ff42ccaa08f2705de104c45f414b81de0c7c0b991c71d8a45447754089819600ec0ba804f9e922812026c0cb00760134890804f042605cc7a483ff027a052c04440f787fa0d9a044c91d16b62d14022895912665abc0b59020809f00ec065804d02060fdc079814703fa4484044804f1b960ab478b90b3031e390c8eb81b91dc5013e14f83a5054e2cf46dd92871ba60f746d291d7031d0136026914b019600ec0ba8f49123603cc5ae891707ee2cf4026817f02560e347e7821f081610341248f391ea23bec75c80f7029e2d2c12084f909f613f47a7804f1e95092648d891702560e341518eff1d7a3dec07a814f1696090427c84fb09fa3de47bb804fa202013a120d097105a5cdc3fb83d6843f3d0c1518f6a84273bec1538dae82073d0c1538de8819703cc214809787ee0552027cf5305463df201dd58707fa03cc027974b2b0e42841fb806f00760ac47b5971901963d744f882f31caa015482d403b81e6013cba5958721420fdc037958b07fe090449080971bd200ec8088333005a0ff49fe90f52042084c964403b80763d7410f8f6b2d26092cc2c4097ab0e03cc027974b21420fdc03780972d260ff44f840978666040c977404fae9603ccac390a107ee013c15890110666090401682ad07fa4ff487a836529aa40841098103012d013e079958721420fdc9fd8241055a0aa40274241ab0e03cc79382411d2e01e4499424187fe3c9c0228e96809f03ccac390a107ee377c7b5804f1d2e0ffc03c823f808a24ca0b3c61b0d56059a11cc5a92ebd059e34782c906ee059a119c00927f508ae0fa819f064a4852114c5170eae5a82025d1d90802012a109c3ff07ee06aa0f4c09918e90656004948d000a099204fcc5f00f101261fc82130c3e09847fe82290c22195c00280490d3e05bc0088c4703d2070c396822b0c9901261fc82130c3e09847fe8229188e184432b8005002205bc02480090da250eca46881f03861524350809f223d012610986210e0e0654b3083f90c3e188c17682611ffa08a40028c470c7a184432b829b05de18ac008816f03d23e547968f670092087c12787bd210608ac32686510e5e4e9c13f422b910a215c43f86d12876070c437937319b61a2466f41e98436311a0cac3f904c23ff41148005188e084c30f86110cae1dcc008816f032a07a4115874d11b2220410d864c8457002474b42298426187c064422798ea1f2446f421b88fe070a109c2610c8a113c90f800500220024875816f291a406c0e1420583523bb20ffc72b11c107de30f84bb0ac2019c18d41f1801224ca0f7c6c906820f7c8df41ed8e5e1c9c5c341e586820be20efc0091d650736004948c83970024b0041c5a6ce50120e1c00913ca306a0cfc5cd2e61066e2de85f0832332cc65e946d197d01de152807682df05bc0c5caed00123b2a0bdcf33054e37520b7c009000a3acc5f2416b84d201e20b3c40907c1058e135825b0065057e00494be82bb09a40aac0092b0d054e1c483f48243104473640ed844e048203dc0ed00f504ee05987352b0d048e32b81230c8a41548d286e68247187415e86e68237195c07fc00901e702ccac340e5920e5f6c57c823f151503765288a4d191a2222067c0090e71033600488ce819300245a240bb801243aa054c22504ea00149ed404387f612ec05480428173152413e40b58e3622b2050c24504822b8c0028a0681371f5c231861f0322168a04cc0cb0192109a03fc8b51166216c7d9815c80df5a7c513406391d659ba01fc0cb233900564758fda801b1c5c138400980120054006922d01660a42006c015000a002406283f707fe003401f894d07fa5ef4059829101a603440678091011a4cd4b2885cf11ce077a030c091011e19b201fc0150166002406980cf0bf1005601f80610012018c06880cf0056009c00c8029002a4d441fd8e0b02aa28fa030c06100de0022030c00900c200344a697bd01a603142a1807f2f8e249404c892b1272026c00881c4813702440458b31023e113c403409992c2002203fd3390011018601596611c1500fe004800d129a018c32b803f00c200244b0809101164424495893d12721cec45a88bb108a20a4ad48931258213cc28c844f1f46254a030c009001a2534bde92e12f9a01b4030807f2f8e112c4c3898112fa25d44bb896f11da0c8c493407f8012034c06785fa807f002401f806f80c6002400686571299018e4868960807f01bc004803f2f7a034c06280910116150c031892b127a24e4ad5844f08aa201a037c00925c2034c06785f280c725f44c08975130e25e4056896680c325a44b6868d12fd00fe004800d1299002603087370b160024002838d073e00fc1fe806307fe1f943f0922d050a05ac11583f700f241440598a9300de5ab40ed905f0b96) (q (ReplayFast.packedGroup 6 0x4440058c47003a195c81a81210036019cb9384930dc20304b87860b00be175407c405f81b6012c1f784470355012e159805f1ce9003e32b8113001e044432b80811f9e4aec03381d10222019c30f97270926195c007804b1f9e020409192bb020203e4b3b804100ee002c321807b046a5b5cbde84110c1e0fdc1cb871321f205f4a11407b9bde002c34f90f70f861e440779059000227744f489d10302275203bc65702aa0fdc088800f0cae02040808fcf2cee01dc12e8643257603e4020861f0096019cb9384932f7a59344df810100f604f4077800080f7270c0e8407787ee06d2032cc5b153a272404a8c6701221384587400f801e010632b807a801f01dc32b86070c1204a40ae811100ce187cb9384930c86010432b823511fe0c7c0328dad01ae4aec07c86e70d3e5ef42fe8243021a318c1928dd703b607d40fc8d89273a0ebc6c280832cee039c1049135014e1edc007811520b2431c1438da30902306a094c11100ee181c95d80f90dce182432b861f2f7a002c32281210486043419285d713224acc09441218cae044e1fe815481b7264c027829c80ef01dc08897bd0c16292a03bc11b01f2044432b860f0dc25c3c95992150a764a7c033861f2e4e124cbde811b01b6130c2eb80e1263a044c321800b00ed044e30f97bd0c8a43dc067812081b71b8490a970f0c3e030426285fb0c8a036c1858fb107ee5342088c0a9022200741fb83fd0a9904461fb86e32e1e0014088861f250e191421e847107fa16e448c41118dc64852033c0670153195c0aa409d944637d43074091803600bc8f894ce80cf019c00285b701221874167860e8123176c00283f700ce09a430f97bd0f323a0421486430b6e024403785a51421024600283f700ce09a430f823504ba15342db912080f7077c5f240678b6e187c32280670ba20302033c61f07ee5ef4b6b800507fa183c4558919042e044202fcc47148211fc516403b87ee0fec01d815480b314d432184f500aa2ea201dc07b07ee0fe402c84bb013a019c054803b2a4e062202cc07b07ee0fe432b803b012212cc69a97f7056a0b0424781470bd617942ea805f02961e4c0b980a91e82006c02c95271d1605c4089414b82121c2c1c383e703621d64b9c85bb02c1051e1fc807b07ee195c0a3838702965064b9c8e2c828f0fe403d83f70cae00ec0488d35057e5fdc259879302e60fa40a3414b87f20fdca4b807b07020e1c5a294192e7219bc27a8519029502461fc8657012201ec1fb803b057e0ad40c4855b2a4e06c470e85cf01520fac0cf86e1068a3f620cfc487027106260c4945b09d90626a2d801309e501ee03d81698cae025a075d5a307e901ee075809d00f6025a04ec4bb12ae1e241a78683040a069c35f83251fb21342048c01925c23c9203dc0eb012202745a2807a813b0fec1c081690bd6107436187352f8e547c9a68fd90a5647540d486c109e213b4230809d006641441e1416987f20fec09c85350a6214e437286e126721064a8f81a709ae3f6209cc4f10ec203f607e968080f7024403d84ed089e04e2050c0a116f504e662683e3187d01ee04880eb07ee0fe429a85390dca1b841fd81690bca17ac10c813925c2156c03d8fd90b9e107c0d49263068a0aec144817f030e15fc317417f859a3c2209cc5350a3219bca4b85bb02fe04e20b4c3f90a6a14641fb866f292e052ead7814a812303ac1fb83f9012212cc25b85cd02e605a400e8153045210140fd8e790dce146429a85391fb2525c20c841f168a311cad7866f03da231c46a886d0bfe34620b9c0910e161c741fa840503f61d5473c82290dce14e4a4b8419168a19bc46a881482d353041fb97f7096e12cc04884a507f21c4c1c0838907ce2d143378c4702d21794626888918a905a60b48469148d05a65a281cf188e19bca4b81730a6a17542eb8e790dce1a7c0c4861b0ce2222c443888111b619343a58168831333146964173968a19bca4b85bb02fe22b44438c4d188e2224338869f0eb2205209cc173217231e2075c0eb097612dcbfb83ed02721c4c951862882730fe407584bb09665fdc1f4809702720fdca4b83ed1f9612dc0478707028e17942ea85eb0e6a1d440848b450dce19bc28c853909ca0b7452385bb02e605fe39f8d5315fa2b5c1228d1c82e7231c85c884b180233aca288d0e828f1c1ca4b84b3097644b437385190a6a051c9978b452b5e19bc0a5c8af1f6642e440541479f965ae4b1f873882733f2c04795671cf24a8c2f581f90bce508a075c3e907de173c2ad856701d613c427985350a6211d400e813881d70fe41fd83ef07d203ac0558761003a14d429881398dc2173c38687091b1e1d649ab80db22a903ae1f785cf0ab61c241f680ea822716ec0c4410f86fe317c1a8410780122d6a081c009168d03be4da819e8087010c043407f8a9601fa065d49d0156529c03a40898012207a042c1a11b1d01ee36186e70f6a4d32038c7170d321e02027c9db08fe2722026c69103960ff4173403b8062007c13a4039819600ec7a180390206087c14f82bd1e4d00e61ff803d019600e40bc803b1e9204041fb898b223a39fcb8e801b010100e601e80cb1d1e00ec7a183f7071a37a41ff8039031a4adc8eb8eeb010a044c026804f1ed6457c3b7877120ea1efc09c83fd29fa134c02b8f271f060874229929a809f) (ReplayFast.packedGroup 6 0x5840129327015622d442287eb01023c14008803b14e10406004889081eb1a4439d945d02dd021600483ff0089013e004804507fe00240229033012e2d14332805b03864164993869f117a21b4027818b2a7a02ac90380f501024ce404240f5a64e22f4436953d1166213c82c8f05065e1c7c75d81012cb2414c23e8832809f4c9c45e886d1166213c45a885b20b23c14197871f0a8e156c02787cd0b1a02042819001102e03d43004161801201141ff81610d3254d40584161838e02cc06b87210012011439d88b51dba02cc1f2415d8166016a0a9c61b2322445a04fc1cb013e2ca202bc0b300ad052e1308154828f01140e5413d8c26153a09cd60f0dea3402096cd6904bd009e01397528253091409641238922124c018837a81973b9c19580ca823b085c29b9676822b001406040cb859a0b2c233814d248e032a089c6c101c21d6419a86e68223044415182a71b2904466c982af1d61017602e859e821f14940b74027805a009c77a914c81eb03d40f1410d801208fa080c723295103f6be6822081e7002444a40e78012279206ec0d113ad036e004826481af002486540cf80122342066c03b159103060048a168163002440a40ab80125cfa053c009113902860049556813f0024a15409d801250a204bc00903310246ab681ce81070024ac54081801237b203cc7190ed9019e34695da80cb0984024800a80c3186c103405fa4b24b9202dc0092b3d015ebe28b5e80ab3a7c97a967480a31a541a3404f8f9a0e9c782404b814229ba020c5510a5900e6a2892270b8500be28f84e3263e170a007c53d1a7d000602f85d50cae003c00080790ba2017a007c05f0ba2003a011cc8708fe33ea007c00f00822f92007c041188e019c32b804b001e0ff4a47400f801e01040258039197e195c52a8083188e00bc92f80b115ba0254720827b0045012e0258041001e3132025c041188e015430d86ab0c9a220c46d950a805f27ac4e489ef0402276a000c041188e195c041805f0072003c384870d0e2215842ad843100aa024400086450c8200bc02789eb139227bc4c9805101b61aac28c86e3010237ca017c0910082311c02f856100aa000400786570e1a191432085670ab600e4a67805700b61c4401787090862020c8ea804a8003017c2ad808300720184000831729bd01861cd811c800300e402f80410106195c03286430e2200bc2b087090862156c623806123aa181c00089cf009e274c45889da80cb156c2b385690e1a259c0b1841100c901863218711005e017c2b087090862156c2b385690e1a01046238657010600e430791d50a32187403081630822019473980508123017c01c86570ab6024482680090529024632b8232810703e42ea805e81033d347cf82a1093a3cb43218f9480f70ffc0aa407980121ce4b8d406f86e6097a030c08b12ce39cc476405f8cae044c0208155016600e40078c4700f6041a020c00f019100e608d80f9007200bc90e92610a6a003c02080fd00b202ac3b48139003e11ac28784cb0bae00ec02f807905ea10cc74b8dd717c9017e007853500b204e402080fd0a1e02ac00f805f099501660248112808300e429a92ed001e13c4258850f0bae01041ac8fef0dcd01067168535001e12c42e884f10c7a00ec235843d2fee4bb420180cf1cd900e601c86431c5900e6007831700b100be01c8643005e0f24716402f8cae00e4167800f005e14cc29d86e50dc20024ac380f327f62d14107826907ee0184b53842923a100be32b80ff0cae055401780410dce003c21683f70866195c01c81e5059e190c1cb80811bae31fc004806e81034a2c94091ae805f195c07f802f0c12195c01c82cf06225aa487a863f01f217ec0b48403072e0e6c3f0818d047216bc389402f8c1200bc32b8039059e0c44b5a85d501f2025c20184110736269c2e7402f8cae00e400782cf06de0c44b5484c72d62479c017839b0ba2182406640398c1202a40028079016600241fb8e97007101eeaad807b01ba295203dcc5504f631343d4819c80ef01240aa405f8076100a02ac7270e5a3402011c009170d006e0049012801f5ef400785350036292c02a801b001e187c29a96d70cae408200dc6570036187c00785352dae4e8c00d800f0a6a187cb6b802306ca015630f83072c45008e007853509e212ec716802301fe0742011c01b06c2003c231846b0c3e14d4bde85db013a03e4087877a8037003c29a860f0b6e003c29a86e70036015427884bb050219f4252861f0c8a118c235844f243e4aec07c86572e4e5ef40e885fb2fce318c0fa8153080601e41cc802300125d0202ac00f0c3e006c3228463243e14d495d80f90dce183c93086572dae5ef488e84e9037e1a143b092b300aa074401d8f23005a017c04f8c4717ca289414e806788fe306a02fc00f0c3e006c90f81bf0a6a4aec07c864509d21d84b6b860f0d0a01540e8803b0dce3c8c0168657223a20fc004968c80ab0274511859d07da5dca00dc00f0a6a4aec07c86570c1e187cbde8643201a38b4bc4831700aa02ac25c81d1013a5a2c087826e801f003c00d826704da0552028c9d313b6273c02791a080370444bde801b0dce24ec03381110c3e5c9c249800f0cae002c00e9035188e1914028801b257603e406d805700b6007cbde810d0456012a00dc00f0c3e191402b805b00a2)))) (q (q (ReplayFast.packedGroup 6 0x54011817902761ccc38e800719f634a472886570f8e3472003c177014a0dcc00a802302f204ec62380b328761ccc38e870701ee1a2c34780fb19fa001c56d970d1ca103ee07d85492be2212c32b85730cde04cc0e040fb8cae33ca07bc37329e64c2a011c023014b1cd45ad4023986a033c011813b0cae0292071c61b189902960a9817706e6311c39980a50c2616ec237823d025902960a9817700460dcc62380b328761ccc38380a50d7619fc24685bb08de042411e8a1e814b152462384dd26163472011c733014a054c623802319be038c056ccdb015a319a071c023192e337c29187330b761b3c6cd80fa8047054c07b80e3004615240bb8373188e1cd4399871d031637f4b1085bb0a7a399cace8f9d1ff219247a8418b8e6616ec29e8e671ae1008e071815301ee15240bb83730e661c7462385bb0a7a399cb108f9d1ae2183401140e382a603dc2a4813b0e661c1cb8380e3257a16ec6b440f782a615240bb83730276311c059943b0e661c1c227970701c605ec9858cb9024e316c6cd80f682f711540b741538e6602cc0e140158e6605dc62387350e3a054c00a95171986067c5eb4015988e00540a9818502f61cd45b88b7b170604bc5b141858c26186c68e417b82ee0dcc0a980152ad61ccca8b8c47016650ecaf8884b02f60fcc66394511a0505ee0848153802a05bc39981770276311c059943b0e6a1c740a9865702f5054eab5951702a633ac5bb8d1508fe0dcc6f04153aad6545c0c28b7319f60dcc0a941858a4a02b49b08cda82f734a45c28cfd1a16186c1b983f2802b311c399801502f6046c67e8d0b17c61c1c07a84a5031505ee00a873302ee311c059943b0e6a05ec5c28cfd1a3e342c1b9861307e62f8a0bdc17b0e66545c0bb8c470e6a1c7438386bb2e1616ec084867f07be12942468185033f2dcc6728cf306e61d0427b418588fe03d48168d6b1e96340c5ba864708b20dcc6fe417b82ee311c059943b0e6a1ccc6618b71198e333c1b9861307e6042200ac73302ee311c059943b0e6a05ec6618b71198e0dcc00a8ccf0c260fcc633401598021b542dd8c670d9e366c29280151f3905ee39980b30386311c0ae813702dd05e638387511b1d05de0598b0082eb2bf40978b0e82d721fc3294167978a091457540ed816603b4b4a41618b725dc42c041119ffa16ea086c03d142a00140e641038686002a07bc5bb236d01767f8805d0c761612067c0b303990306801959d071502de0b0875a810f197c000866080ff177c113407b871a070a028c07d016e160a01ec29b001200f402887110e165c6a028c29b001200f414a80cf001200f402883f700fe0f44111839d1d2e00f411180c1019e0ff402880090536428403d808700fe0f4411785be8183033c1fe83ff00a2002401e829b214201ecba5807f07a21da40ba8a930b960e9c71d807b0536002401e974b1eaa0aa478c407b819e021c14d80f680a30a6c07f403d807a002408180ce807b01fc1e881a1160201fc01e8f4900a206141fb83fd01810146043829b00f60554088805101ee0432028c07f07a226fc14d80ff02aa021c628805118161c6462a873d001244740c183f71d2e2e64718975d10120ff42be8746822301fc01e8f4880f70a6c03d410d807a01fc08883a9074e37041578f32807b033c086829b001205dc01e410d853603fc03f83d10012033c1fb8e9707fe0ff48eb89bf018205e43b48e2080a30a6c004814f22d201fc1e88087053630d40b786630a4a0ff485d8367152608bc29e805081830a6c043836701fe01fc1e880091d2e08bc0bd4087810e01fc1e88c3f019e043463080b300fe0f441fb8b9900123a5c62a829b01821d3c46b83fd1dba2a4a086c08700fe0f4461f8be5019e302c22c80b300fe0f4462a873d07fa2544549410381664282043c07f07a2068458083fd016601fc1e8829b00122a4c07c8be5188e040c12e864327f60fdc03f827b07a226fc0598c5512c200242148e9717323cf432e8167033e313404386b717f21154605410380fe09ec05983d118aa0a6c00483f708523a5c5cc8167189a36641d68f13055a0aa46e083291e6501fe081807f019f0a6c0aa407f83521cf403f829b020e1c7c1ff8009021a00040b580cf01b75644531407f8536041c0d487490e7a00240128715034e2d640f88155168a2d4407c816b0c3e298c99388b5117a1f3c07990bb01b601fca33819f03ee03020d4c29b020e05540598096834f069c14d800902aa041c059809702d61c7c5a88a630a4a1a541a488e4834f0a6c0f88025020d068614d8082833f00245a783d118510676059808083330bcc17d8f1a83171d4433f41898a12266a0c0c4dd00025b6a0bec5230d260eb4227931706fa4b5a0b9c519264100be34b802e82e32c644d2809514c105a6130815e82c71a24ad3416192be00240b0891b12160f4400288f282c3257c00483cf123503d67d585510e5a11fcaa840858d7617b42f2840f0bde06bc5ed81e8804b18ac01280b300b600240228109010a073481981c301ea122404440f5801218ac08480b3008a02140e6903303861c8c39d88b510e62d1420080d70b8611fc0558ea9019a0202042c62b021202cc22c895d0386179404093bd109622f4027d049017500960278085039a04044ae81c30012021408080970e3e013c0e680f50112) (q (ReplayFast.packedGroup 6 0x79c0f9840280c311640b74057874e573a024c36302a9011e90f84670cc2099c12c8ec320ed010e0648043008e0122027c0b3066e0b0c19a833b257646a401f84bb06124272023c009006f02cc0af861f009a011c01b811b008602cc00a8a312f7a016c0e680890176412445e886d00c2019422781270202013c29280570c0a00cc0fe967a80cb22d442280b3277a401405385e501cd018605981cd0176412445a88452b1a113c02793bd0bca029a023c0150166011caae854702aa073405d958d2092113c9ca4047808e5c3c34f811b2f7a187c00a80b302aa022405d804d0e420404484801b009e18946b94047808e013e08d80370166016c04481010912070a023d7bd0c3e0054059811b05b619840268d73009e12e42618046809f02cc08d82db0cc2010c30f80151462179402385630c3e118c22681272306166c0c6404d84ce040a023c047020101260598009028d011e38a81cd014e02ac05d84550a96412445a88b7108a15c43a9806a80870fec0598037004a072c0238009168a005420080490bca010c10a956d089e151c39d88b5108a15c40864049802a00240238401168a5ef430f800b16de130c260804920ee09642f5964301da01347918118809b2d14bde970f0d8e25546ac9570809302cc0af4047880200dc01280b30396011c01b804d00122d14059805b039a029c0448b810a9602cc0aa97bd0c3e040405d827d0a4a1c84824801b102e4b0c45a804924fe039c09588451ab24ef422783ad024e59ec83b404780122d1400a86c7008e224cb874047806e0094023404d806e0094059811b03950126362862c806f00dc20085d50166029c2ed8049009a008a024c0610e82437c004804d0d2a02cc02785d50092295a030c0b30e46039a027c3fb006d013601b80150012177c2ea8b450bb61aec19b92c7007206bc2f0822707f6026201cc6bb0a6a435c2f0811306c6021a01bc039006e175400a80b3001205540e680a7168a01142a592f30396176c30f81c308060404518872312525b9403088b32b56213c2278127030e02ec0ab961a807302cc2ea87150012073405380ab008a072c00080891d9e211c8358100806f002401b40158e6a013400a8401006f011405981cb00ca055200ac04d000e175401b80b3002a1cd43998039000227144cf4039816602ec01b804d01660054067873302122be4577803901cd013600385d5016600dc5928741002a2c643998b21019e01345948001011202e4587404d806e02cc00a8b190e662c8462380cf00722c3a00ac03702ee001c00a92f30baa1cd439987070166013c02686bb0cfe435c25a81550bc239e2026c089009a267a027c007006e175438e80b3000202240aa80a700ca1d04ac88a5680930f3c4f99065097e022201bc0b30e6a001c2ea804f00d200dc38e83cf0002029c0448a630e82564201bc069006e013c059804902bd01a6027873500de001c02780cf0baa1cd4399871d013a02cc02283fb0176070c1e78b810a92298c59e8699018500de034804f0e6a00dc037c401008a027201bc069009e027439a804f006e0f3c18092b8806f01a402780cf000e17540598237006e0fec0e580ab170203c2034c04f000e000406780b30e6a002c0b483cf0b562d2408f8b4680c3083c10b87ec809f1d44399807b002a013c90a84a5000e175462380cf00c24dcc0b7406190a2216c8d98c28809f005400387070cb21aec33f804f0a6a12d4b6b808700a71784029404f800e175439980150cb21c1c35d867f091a1cd4b8583df02a6545c62380cf021208f4237847f1e8a359c8028f950c8e210c878804f00722da2027cb7b00de33ca00ac735168a311c00a8185000e17543999517019e013c03081c1026630fc08485d5168a55ac22c87671bf6210c8788b5680c31ccc39a8007019e17545a29517002a013c62381852ad602cc38e866f0212027c22c866906e62d5c0978b72809f2d140598b2102ea2ca200ac015000e0004011c0b30111005600385d52ad602cc00a8023009e2c0400387330baa545c62387350166018403b8a6e80c3186ca1d871d06e622a443f8077157e23c454e404f8e6a02cc5ab8afd15ae01241e68a508047313400385d50e66545c62380b328761cd438e81810baa55ac027806116ea008c5b440618c3655ac9e0404f8d4217540598b251632480c030401582ee1cd400a8b5a80471a84030887d0b8900561b980070baa1ccca8b8c47016650ec00a806919f500566238449000e1ccc1b985d52ad6545c62380b328761c7400a847f01c647b200ac37300d2321a003c007032a02cc0038023009e22d400a943b014a1a4c03c916110dd029605980aa8047001c01280b30046011e05981ca802b001c01280b30396005405980238236022200ac15d0e6a001c5a28179099a199401280b30e661c7439d88b5108a216c0739251200a011c0ce88171f5614740574007816650ec399871d188e05dc00a802302f202941b98007015a03dc39f861b01f633ac2a4888f18f2220c47840fb988e1a84344873f0e6603ec0f08bd681f7311c1b98549261503de6238d1519f604dc64340ad800e00540118179188e1ccc60080ad1985001e05981cd0276005401180f702f203ec694873f000d03ee09d8015004603dc0bc803b0da2001a07bc179188e186c0c286571a51001e0bb80a506e6) (ReplayFast.packedGroup 6 0x1cb8582e5080600b403181b30006052410681d880e7013c05a81190b4212940b68b8100ca02dc08d804d258e077401c80b30a3214e47e6840300c61ccc20782c301ba1c3c31380730b0e481c0a0822c80e704d408497df0225018e02780b5023205b401c9577002a4274161404f816a046402980ff00720d7c95d807300c6100402787090e0e001cb85809d06160152031c039010a018a039c0ff016a04641af816f2576146408d804d0d76077401c81c9007e0b0c383867f094a01cc990814680e702d408c86bb01fe0d7c95d8039039200fc16187070cfe12942f2816f023601340ee80732976055a039c0b5023207240b7811b009a02cc0ee8073003502d605a80b90d1e040a05cc115031602dc08d80b503ba03fc14d86d502060dd405994970c360b240d080b9002a1df205cc04d048a186c05c806529f2091416483750fb6200c4458df105fe1dfcb3a887b1d3a03a40cb8407218102e612283750ab654ac401888b0efe217474e40b7816604ba05ac16f002202cc0ee821b012203fc32b80b300a6070c0c58115080201340ee868b0166525c1af861b0e7e00e41bb8e65016a2bdc08f807307e61774985815f00ca113c2a38e13016d02d639f81dd0c3602cca4b80b52be21e3442b887f0ca60ea42c840b58e7e01340ee861b06ee3994200868b01660d7c01c85470aa2019402d81cd00e6054c70980b5016f5b4c02a8255148d02d622785150c6501562c0858703060b12029c0ff0166077413b8657009a525c04c81192112014c3458011012202cc309816f00aa086c3098653110602d202ac18d10de11fc0b540538132422408c80ff02de0ad415c82bb03ba195c02686130166525c1ef82772186014c0d48127025a02e40e8872f06ee0154399818d024611fc3298f1b1eae374443f82470476616443988a90ede11442a980b680ab0a64828854700a9014e04c8053023102661ef970b0e0e189c14c405381fe195c02681dd02061cfc09a40498bca0192021cf1b1c7a0bcc79040398baa00e402181d50bb60464000804d016616e40b789b9265a073201cc039107a010e021815280731aec2ea80490072014c2ef8337131a0fa40d740538baa058201cc6bb000214d401c87070cbe19fcb6b84b500a500e696385df0071012696380150bbe00e42ea85db1372010c03287410002013405981c102be055c1db816902ea0914398837311ea0772021c04900860462024c001009a05bc22b83e280871334000804d0d76010c04c81dd0e0e19fc0b784a502e65152021c6bb0bb613342ea80b303c200543af8043009220420f0c6bb099a17540f08759183e26320f0c4cd0baa1aec0b0c6b30e0e058433f40998baa2f6c36682c30bbe02620ead21d22fa20f40ea893480ab223c4468887100601520efc73d0161020685c805a8017002c040406f801601ba0c2c00b0309059e005816682e3002c0b84139801604e2025c00b0095041e005810683bb002c6234191801606420edc00b149107460058b32839f002c73341cb801608f20e3c00b101907060058672837f002c74b41b980162eea0dac00b12f506c6005896e8357002c48a41a98016244a0d3c00b11d90686005895a833f002c4b0419d801626220cac00b16e506360058b208317002c5cc4181801630d20bcc00b18a105de0058c9682eb002c5b4416980162aaa0afc00b1631055e0058ca082a7002c5fc4147801632a209dc00b132504de00589de825f002c580412d80162baa093c00b15c5047e0058b1a8233002c626411580162d6a089c00b157104260058ac68207002c549410180162b7207ec00b120503ee0058c5481ef002c69740f3801632fa078c00b17a103b60058d1881cf002c53d40e380162cea06dc00b14dd035e00589be8193002c4f740c3801628ca05dc00b157d02e60058a60815f002c4fe40ad80162692055c00b1405029e0058a24814b002c503402f88ae00ba04fc00b0afa022204ec4e52469026e2ad806481330b5435f81ae801700240054097a46e0192040c401071a002402683fb010220340588a930d3209145cc8b5b06ea1cac0b780bb00da073430988f51cca152c0e180938ba20192040c38d00da073402685db038605bc04980ba80ff1cf43c0866b198901ee28f816e809b07c4002809e808b3e8c0b740438baa178403f4037822a070a015c5d500c90096018802b0421002e02280250cae2d140228043004a05bcbde861f00f60264005804d006e022404b80810a421a4caac80d6809b09640268210813301ec022802501fa009401b8097004a0114021871f0e7622d4422809901120274044871f0e7622d442280990e7a0f3c06d4099af7a026c04c8064813b0d5c52b40998fae113c9de819480f701ec01280370dba010c0b7805b2076025a03dc0252f7a011406c86dd008605bc02d808100f61bc4829407b8e2a2592022c15f008702cc04b8005007a0fdcb4f80b31e0a025a012c07b004a011402196cf00f6009402185d502de01140868459007a025c99388b510e60fec782969f000a58bc9bb840114e1020600d800501e5010e0b7807b00ca0204021810d0fd6212c45e9327012d020603d802500da011203dc1cb000a07c203cc45702dd01be3528c4680d714840b740518b720142032c065010101a622e90bf14150196002803d14310076313802d003a))) (q (q (ReplayFast.packedGroup 6 0xf8c08c8011160a002c2ed81df009a3fd409782450205002e01e801d160a16d4819800b0a3200242ac81cf22b6021c9128ee5004e4b043dd817f009600b201fc44f22b500762ac85b52422000c6308011007e00f4026801d009e077c7fa401d98c240cc01e804d00161464008803f2bae04642ac915b08c24b046428309003a1ecc34f827720a2077438e86131292493c31b403f807a01348ad844f00aa00f4026800303ba04bc2ee8245024d002e630803f007a01342ac800b206601e42da915b1dca113c01384e507c6014c08c85db0a5e19ec3e54079a066002c01f85310a6a000c01e804d22b6113c27283e302320c24b2a85b5007a456c01385591dca42bc171877880a7004496590af22b6113c96d803d009a00242ac8b0507c604643dd868505c608c4aba802c801700f401f800b0a7a0044001804d2066006c03c8052801704bc01e80111d5a113c2ed804d0016014e38b801b0162040c46480d6807f004401f8c61007a021c8ad844f009a077c0ee80550bb9012e004808503de1eca016c04d07c6046438b81c7005a1d1c4378ff51012235c025805311320324078816501c5021e96d85b5007a456c013844f0ab23b94819804d000600443998b0507c6046496090af0f761f541c3802d03ba1d042ee405380960134538824502ce1024071403fa2b600f4220803e809f00f400881c0807f113c01e8011038201340ee86590bba000c39e8d512fba038a01ec5b5244a456c232813f029e00f4004804f007e41da027c14f02a900f601e814f015100f67fe803d009e16d48ad820b08ca5982027c03d011a16cc02787d10a1204140c7404f809e053c00d806b0111013e04685db007a16cc75684652066004408593110506113c0a7804f010e014c04980c702b5023601e85b5050655d401e9033039e16d48ad8465027e05340a7808705060024bde80330612056c0a087b305c603bc06680b507e9021e0ee86b50162019e04481430519014e28b80d90a1e1d0490a88c710de046441d88d700ce064201ec03d07f600f408b8009029a456c23280532f7a187c01983890f660b8caba8d990512195c0a24053807a05347fe81170232021c3118d97011a014a043c03d22b611940a68559010e02342d78e18810f046401e814d1ffa045c2ac80530b5e5572029c73f22b611942ac8c851aae06c40d38065094e014c00880fc80a7051c38d9164807b3ff4008803d000a40cc201403d829a002495b81171b2e198402986450022000c0e38087089e053c01e81db015502961ca803d06e6029207bc73d0dfa040407b812901c505b61c6808882d704340bd857082d322b40be8839046e137c32d80be82c302240afc693003505260028006828f0fdc0d5411b82361c4a0a0c03305c60aac34280e98a22031a065c0cb01d2019209dc54b019d04d607d8df7022904262888108825b129c08c41278e7a0402061c061009902be037896a8157030c05780ab2fb204ea092c09b0b0500b607c926500ca00b4bad4123893e05ba08fc47f02dd046e2de856a821316f426440658b9e019207cc4bb00c903d6260806481d3130c03240e5896e019206fc1a500c903762eb806481b3178c03240cd8bce0192065c56700c902e62b48064801b5f3400640698d2e01a205ac33f085d0276bde80d8804b16e4065401f803e009204cc08d031102166e681f280e7037c3e5405f894e017a031d7bb0071014e00180f8809f1c6c0b88d3c80870e340e6403b875a113ca5b40398b723bd2017c043005e39141788e4c805f066417b400da4623ff409f9076800f00f405340038012001c1fd8002800f00f40ee80090006001c01d80530072029c081818101ae054c32b809502de00bc0264007823605bc02680b303ba01943a0885f0036197c00680070eae0024001841f0842014c02740558d32040a027cfd90dce39e41b18fde801b0024059803e800f013c03280090006014c01c80b3001a046c35d83370132103c07587090e0e001c17181dd0cfe068c252850f0be607e40b7804d0c26525c03180550f6203d40ca406381ea0632006c06500a602cc004800d0e66046c031400d801a17bc08d806500a602cc004806383ba04640269497030a575c0b7812f00ab0134025824506e60fcc05d400d809e014c00480032c0e1d6437186e10d3e019405980550e220e1c1f8800d0236068c08c804d007e36dcaeb856d01c900363a0811b0232014c059804d2186003476c844f094a13b40e540558012000c3ac869f07ea0b1c08c811b06720132027c1f500aa018c08d804e80c707d424191d528f6023401c8733000e1d4484e88eb031208640c386e7234a161a02ac0390d760cdc20787070405014e00483f90005013e0d6879f024a406201fd5bd0355000e01c80b303ba03fc02980b50232046c35d92c7009a013c00185e5019a070401f870d0e0e189c19b85e90bd63ef40b78e7923524aec3ce84a50a320b1499082370346055c8d58176807f033401c970b00aa5a94172803f2575015635d867f09825c2c06692c7023600e41128063066e111400385eb1cf245cc02a4063ae160b7c35d867f019a1d540eb97728007013c05a81190d76000c3c1898d0e0e5c2c33f806300625cc2031c039213a0b92001c04f016a046407f86bb258e00e405985a1096a01cc373841506c60d6c73c82c30e0e) (ReplayFast.packedGroup 6 0x4d2013c717114e1fbc2dc92050b0204ac227802d0729008e001800b002e05240e180b10aa2006c0c583f90206002409c804d01ae04541b982450d321cf438b88ad114e01c466286b900fe3f043ee87ef094a1a7c08c8611072a1a1c0dd850c8037000c00580170292070c058800907b606fc00d8d4b01ad006e004801707b606fc001800b029202c409c804d002b1cf4001800b03861d3c46b88012fae04bc00d96ff0326005200ec01701610056001809b0e2e019407c88d50d160462003c09b0029000e0018179004e001c00e8033021a035c1c681b9004600d407d803f020500d6081871b001204541b9803511721fbc1ca82450076013201ac741007a00ac01b818124a2077475f8849046e0914414804d075a113c08780448047008c3a18078804700cc0048115071a055401381b9021a1c6c00e8007118e212c01a80230aea113c3eb80c2806b03ec1fc80af031500ce0a4812e803b007408c80330166001c01381b9021a00d40278036806b3b4c08c4033816650ec003812f03160dd4004811500464c2c0ee4023821a15242a58034803b0464086871901f601040b188d70066008c013873f0372001c1fc801d074200da020c11901f61a8c08687190e7e001c00280a700820fe4181810280831a8c0c5896b020d00cea1c81dc804f00241fd80070006008401381bf0e3605e408a80fb0e5601bcb9640278042000c40e8021071a073401384010205009e003802103161c6c3a188ad10ee009c026970303b9009e00380210316009c08c82ef00421c6c003818b0e86003c30f88c7109622bc42c8033075a113ca849005006b012401b403396de12948d980f8804f1c6c3a188af10fa100408180bd03b9000e0838007029250ec00180fb004e07fc0c54027800603ec39e810d004e001c1fc801d2b0200da013c149021a02a40614023801206fa008c13d03b9001e019812f0022009c0118009000e01340e6840100c2035cb7d88431d4e0452019c3fd004d004600880fa804f001c02a804c80470044003804d0d3201e4089810101ce018400e80bb0a92401442180091f66213c06d80570e9d0046008802280430ffc09740078022001c0bc401381f2485430f8685067a191402584f3250a0fec00940078cae001a008c03300420044349815700d203cc2fe86d500de073c0e240118022009a019c691009a0164013c6950205008636a802108020ffc04f40218d2a040c01083fd025d0086013803300420282019c38d02bd0086348804d07f20e343448119036a1b5402180210a960024058808301ae06fc3eb813303ba113c01a40218c3e50fc07c8073242a1a1416c80332eb6037c01080a30f9100ce0658065017200ca013c38d0d22013403b800e802b4f64029400f816604bc00780150e86021438d89650045005e0018658802b000c0598089002e00540ae80b30036100408c81dd0056129c059800f0e8601a43509315110e502c45680ad0dda14fa00bc0150166016c08180b7023200ac00782c900d202cca058887002e19d400d40178d42077200ac15d002a005c007804d00561d0c059810303ba02dc1ba85db048a01040e1401781660054a4b804d02ba00ac004800f0e8601a409783750022077404885a7038500560ae80b3002e055430f97bd0056002400783db0bb6040c3eb801500a216e40f385e111ee49bc3c3401581660054ba890030182046a00bc15d005602cc177801703ba006c0e685db02f6070c035811f2f2a048a00bc00f07b602cc0368402801f02cc00b802b00b6008c00780170056062c03480b300f20fec04988c7109620ec3d78085003a000c08181c301ae025426f84a5010e026c01390b700c9021e0e681b924a1009e463886d010d005e00b80d707f6062a00bc00900f2062c00e800f00d2023404980b70046029408188c710c220ec0a98037004e005c800804d036e2012052c52302a5024e0598142811b02cc09781150166016c04285df016601e4034800f0e36231c43080ff0316007400180930b72178447b8089038649bc2a8819f01c2077404681932001024e007871b00d2231c425813b02d5023620f808d0f0e0d040848eb70231023620f80eb05c2213408c402782d204b426f400f831602cc0978741005602cc02d83fb01ae01e40818079010a0fec046804d012a1d0401586fd000605e4013852301360ec4007408d810a02543a0802b07f601e439f81190006090c0bc8523001d021e04397808047000c01140878256026c2c3844f039e4c640de8965026d0216059801a80f30fe40c54069800602cc0b0405d8e361d1c3fa80090149014ead68064809f004400ec3fb003900b6380848a804f0e3408181b9021a091422e839529961fcc4258068803b00741c6800b037200b4001801d071a02c439e810302aa007401680090cae01341228055004d00b6016816d003900ee38d88a70fde0e5411b803a809703e4276402d820600b400e838d0162007401fc6950e361cf44578fb328da0772016c103003a00b406b403d8e820122016c00b019e1a54024874102763f12013c71b114e1fbc1ca8373022900761fb812e801700440058237007a013400e800318c20774309805503be486200ecc61003a00f4582800b046e01340ee8613243204c407b401d807a002c2ac80b30e6616d402e400b98c200f4026801d007e)) (q (ReplayFast.packedGroup 5 0xc0068005001e00040bc800b006e04640a9805f01362332007c19f00120ff400480050242003c0e78161001a04bc38d873d0101003e00480050006002c009400d801a003c008815d01d9003e00280032f9a003c0ce4011800a000c00480fb00c6003a006c5fd000a0024001800b001a0044be68013af760ff403e979702960442008c00f01e50036266800f01f500260a480050006002c0cf8037025e1c6c00a815308ce005c0bc800907f605440c5874306ea003408c81dd008e1cb408f86a10c3624bc00c400d833e0014001801502a6119c004815107f6005c0084009802e00540a98009002a054c0018005001a040c00b81790d2a04bc38d80250e82060408790b8801b006c07d8103002e05e434a8005000600540a98467025e002c04d8013012e00acbcb81190256044439f82372a4a017403a80e50019006e00b817902061a54001812f0e36002c01b873d115e3ecc0379404802b04bc38d8103000a133434d800f01f6006c00080148037040c0bc84cd001e03ec34d806b00ce077200cc00500065f342338151013648c4bcb800b0062039417e857a802f02a40024011a4fe011a004c66100060274002c005003a006a002c04d0012054c34b801701f6000c00580370e2e00141fd818b0b8e041a002c103009a005c07d873d0032001400880a68033013400b80fb0012054c00c8103025e0134122800301ae00240a98697002e03ec39e8717017e0b1c013804d0012054c34b801701f61cf438b88af10b2000c00580370e22026ca4f802129ce400200cc6970e2e005601681808013005c001800b0032066c004802307ee0052011c003002e00241fc809b0032007400590c301f20194787903d01321d8200ac0170162013438b873d10de2144097873d000600241fc809b004601340058103006e4aac9bc8e00801300cc1c68017009a000c00580090162062c09c81bf0029006600e801900370fe400d818a8043013438b8003001600dc06b8943031500660a480030046002c2dc82cd02060084014808f0032022c06280d101a64bb413a836b092a00ba010c04d0206000c00e8017001600e400480b1038604e409780210c4e006c0c582e30d0a129407c855100e10086122873d0d32000c38b80270232000c06a80890a6a0474bfb8760803b00841fd801d08020e3400b8003001600240e18103037e00d200ec38d003900d602686990e522a62016c07b02b1008e01180210006002c1c681c3023e0772011c003002e0524026801b03160fe4081812f0046026c058873d005a380430981dc805b013438b8017029202c439e801b03160fe40818699001204bc45387010e06) (ReplayFast.packedGroup 2 0x90802001c00180050012000430f800f033e007c2dc805104b6079c16c868501d203d409281d301ba0c646b796af1a7259da003c003000a0024007819f00c50006002800f0006009408c8009001a0014007800107f2000c005803702f2054c02f809b0022007c00392048023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43555 : (runProg 6 (evenMask 217) (s43555,get4 s43555 0) p43555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h64 h76 h94 h96 h100 h111 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s43555 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R (R Z5075 u32 32) u96 96),Z773,Z773⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5610 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6889,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R Z190 u100 100),Z3787,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z940,(R (R Z5236 u32 32) u96 96),Z940,Z940⟩,⟨Z1782,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1782,Z1782⟩,⟨(R (R Z2767 u118 118) u125 125),Z7074,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4204 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5350 u32 32) u96 96) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5816 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z7457 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4716 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1274 121),(R Z5502 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6720,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3378,Z7771,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z5123 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1595,(R (R Z5626 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,⟨Z973,Z5259,Z973,Z973⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5723 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2826,(R Z7184 u44 44),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4372 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R Z5388 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R (R Z5864 u115 115) u124 124),Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z7515,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,(R Z4935 u124 124),Z632,Z632⟩,⟨(R u28 Z1343 28),Z5539,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2223,Z6764,Z2223,Z2223⟩,⟨Z3443,(R Z7829 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z877,(R Z5163 u124 124),Z877,Z877⟩,⟨(R u65 Z1695 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6964,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 Z1012 116),Z5286,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1911,(R Z5756 u115 115),Z1911,Z1911⟩,⟨Z2859,Z7259,Z2859,Z2859⟩⟩,⟨⟨Z473,(R (R Z4440 u32 32) u96 96),Z473,Z473⟩,⟨(R u71 Z1174 71),Z5421,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),(R Z6087 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7599,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4990 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1388 u92 92),Z5571,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6809,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,(R Z5206 u124 124),Z903,Z903⟩,⟨Z1743,(R Z5666 u100 100),Z1743,Z1743⟩,⟨(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),(R Z7018 u44 44),(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3927 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1064,Z5318,Z1064,Z1064⟩,⟨(R Z1949 u46 46),(R Z5788 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u116 Z2910 116),(R Z7316 u44 44),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z519,(R (R (R Z4464 u32 32) u96 96) u124 124),Z519,Z519⟩,⟨Z1224,(R (R Z5449 u100 100) u115 115),Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6581,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,Z7660,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z5043,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2437 111),Z6838,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z783 u12 12) u32 32),(R (R Z5102 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1566,(R (R Z5614 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u111 Z2487 111),Z6894,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z944,(R (R Z5240 u32 32) u96 96),Z944,Z944⟩,⟨Z1791,(R Z5704 u100 100),Z1791,Z1791⟩,⟨(R u62 Z2774 62),Z7088,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4262 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R Z5354 u100 100),Z1105,Z1105⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5834,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2956 121),(R Z7464 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4732 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6726,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3386,(R Z7778 u44 44),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z5127 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1601 u96 96),(R (R (R Z5630 u32 32) u96 96) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2556 u115 115),Z6927,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,⟨(R u28 Z981 28),Z5265,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1885,(R Z5736 u124 124),Z1885,Z1885⟩,⟨Z2832,Z7203,Z2832,Z2832⟩⟩,⟨⟨Z436,(R (R (R Z4422 u32 32) u96 96) u100 100),Z436,Z436⟩,⟨(R u7 Z1145 7),(R Z5406 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R Z5869 u124 124),Z2052,Z2052⟩,⟨(R u57 Z3030 57),Z7538,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z644,(R (R Z4966 u32 32) u96 96),Z644,Z644⟩,⟨(R u28 Z1349 28),Z5547,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 Z2228 111),Z6785,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,(R Z5176 u124 124),Z884,Z884⟩,⟨(R u65 Z1703 65),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,(R Z6978 u44 44),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5299,Z1032,Z1032⟩,⟨Z1921,Z5767,Z1921,Z1921⟩,⟨(R Z2872 u115 115),Z7265,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4446 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1195,(R (R Z5432 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u57 Z2086 57),Z6265,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7613,Z3211,Z3211⟩⟩,⟨⟨Z680,(R (R Z5000 u100 100) u124 124),Z680,Z680⟩,⟨(R Z1392 u92 92),(R Z5580 u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u111 Z2332 111),Z6813,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,Z5214,Z908,Z908⟩,⟨Z1756,(R Z5671 u100 100),Z1756,Z1756⟩,⟨Z2729,Z7030,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z337 7),Z4092,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1073,Z5336,Z1073,Z1073⟩,⟨Z1957,(R Z5797 u115 115),Z1957,Z1957⟩,⟨(R u57 Z2933 57),Z7362,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4532,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1231,(R Z5462 u124 124),Z1231,Z1231⟩,⟨(R u121 Z2128 121),(R Z6615 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7697,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R Z5050 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1475 94),(R (R Z5598 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u111 Z2441 111),(R Z6852 u44 44),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1575 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3820,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z964,(R (R Z5244 u32 32) u96 96),Z964,Z964⟩,⟨(R (R Z1815 u100 100) u115 115),Z5711,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u62 Z2783 62),Z7144,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4284,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1113 94),Z5364,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2019 71),(R (R Z5845 u115 115) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7490,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4912,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1291 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2213 u44 44),Z6733,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3415,(R Z7793 u44 44),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5144,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1605,(R (R Z5634 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2579,Z6937,Z2579,Z2579⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨Z997,Z5271,Z997,Z997⟩,⟨Z1898,(R Z5744 u115 115),Z1898,Z1898⟩,⟨Z2843,Z7216,Z2843,Z2843⟩⟩,⟨⟨Z457,(R (R Z4428 u32 32) u96 96),Z457,Z457⟩,⟨(R u71 Z1158 71),Z5412,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z5975,Z2059,Z2059⟩,⟨(R u57 Z3034 57),Z7567,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,(R (R Z4981 u32 32) u96 96),Z650,Z650⟩,⟨Z1359,Z5552,Z1359,Z1359⟩,⟨Z2239,Z6792,Z2239,Z2239⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z888,(R Z5188 u124 124),Z888,Z888⟩,⟨Z1715,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1715,Z1715⟩,⟨(R Z2636 u52 52),(R Z6988 u44 44),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1049,(R Z5304 u115 115),Z1049,Z1049⟩,⟨Z1928,(R Z5779 u115 115),Z1928,Z1928⟩,⟨(R Z2876 u115 115),Z7293,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z484,(R (R (R Z4451 u32 32) u96 96) u115 115),Z484,Z484⟩,⟨(R Z1206 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2095 57),Z6383,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u111 Z3254 111),(R Z7623 u44 44),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u94 Z686 94),Z5011,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u28 Z1403 28),(R Z5586 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u111 Z2428 111),Z6822,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,⟨Z913,(R (R Z5222 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1760 u100 100),(R Z5679 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2740,Z7059,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4138 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,(R (R Z5342 u32 32) u96 96),Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),Z5803,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2938 57),(R Z7373 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z545,(R Z4584 u124 124),Z545,Z545⟩,⟨Z1235,(R Z5471 u124 124),Z1235,Z1235⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6675 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3352,Z7707,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5060 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,(R (R Z5602 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 Z2448 111),(R Z6865 u44 44),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z808 u96 96),(R (R Z5119 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1590,(R (R Z5622 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u57 Z2516 57),(R Z6913 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨(R Z969 u115 115),(R Z5254 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z7159 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4318 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1125 u118 118),(R Z5371 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z5852 u124 124),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7503,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u94 Z1320 94),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2219,Z6756,Z2219,Z2219⟩,⟨Z3427,(R Z7808 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z866,(R Z5155 u124 124),Z866,Z866⟩,⟨(R u1 Z1672 1),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,(R Z6942 u44 44),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z308 7),Z3861,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 Z1003 116),(R Z5275 u124 124),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1903,(R Z5748 u124 124),Z1903,Z1903⟩,⟨Z2851,(R Z7223 u44 44),Z2851,Z2851⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4432 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1167 71),Z5416,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z6047,Z2072,Z2072⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7584 u44 44),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨Z654,(R (R (R Z4986 u32 32) u96 96) u115 115),Z654,Z654⟩,⟨Z1384,Z5559,Z1384,Z1384⟩,⟨(R u76 Z2281 76),Z6799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,Z5197,Z894,Z894⟩,⟨Z1726,(R Z5659 u100 100),Z1726,Z1726⟩,⟨(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),Z7009,(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),Z3883,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,Z5309,Z1056,Z1056⟩,⟨Z1937,Z5783,Z1937,Z1937⟩,⟨Z2888,Z7300,Z2888,Z2888⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4458 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1212,(R (R Z5440 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2112 121),(R Z6479 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7639 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),Z5025,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u111 Z2432 111),Z6832,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3525⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3782,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z924,Z5232,Z924,Z924⟩,⟨(R Z1764 u100 100),(R (R Z5691 u100 100) u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2757,(R Z7064 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),(R Z4172 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1083,(R (R Z5346 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u7 Z1981 7),(R (R Z5809 u115 115) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R Z7407 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4668 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1265 121),(R Z5494 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z6716,Z2164,Z2164⟩,⟨Z3359,(R Z7719 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5064,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u111 Z2452 111),Z6885,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z5086 u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5611 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6890,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,(R (R Z5237 u32 32) u96 96),Z941,Z941⟩,⟨Z1787,(R (R Z5701 u100 100) u115 115),Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),Z7075,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4248 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1101 u30 30),(R (R Z5351 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5826 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7460,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4721 u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1276 121),(R Z5504 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6722,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3382,(R Z7772 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z5124 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1597,Z1597⟩,⟨(R u121 Z2542 121),Z6924,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R u28 Z975 28),Z5260,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5728,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2827,Z7193,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),Z4392,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5866 u115 115) u124 124),Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R Z7518 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z635,(R (R Z4939 u32 32) u96 96),Z635,Z635⟩,⟨(R u28 Z1344 28),(R Z5540 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2224,Z6772,Z2224,Z2224⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z879,Z5164,Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),(R Z6967 u44 44),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 Z1015 116),Z5288,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1914,(R Z5759 u124 124),Z1914,Z1914⟩,⟨Z2860,Z7260,Z2860,Z2860⟩⟩,⟨⟨Z476,(R (R Z4442 u32 32) u96 96),Z476,Z476⟩,⟨(R u71 Z1175 71),Z5423,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u100 100),(R Z6155 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7601 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4991 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1389 u92 92),Z5573,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6810,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z904,(R (R Z5209 u32 32) u96 96),Z904,Z904⟩,⟨Z1744,(R (R Z5667 u100 100) u115 115),Z1744,Z1744⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z7021,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,⟨Z1067,(R Z5325 u124 124),Z1067,Z1067⟩,⟨(R Z1950 u46 46),Z5790,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u116 Z2911 116),(R Z7328 u44 44),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4466 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1227,(R (R Z5452 u100 100) u124 124),Z1227,Z1227⟩,⟨(R u121 Z2123 121),(R Z6587 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,(R Z7663 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),(R Z5045 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1470 u30 30),(R (R (R Z5595 u32 32) u96 96) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2438 111),Z6848,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z784 u12 12) u32 32),Z5105,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1568,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1568,Z1568⟩,⟨(R u111 Z2489 111),Z6895,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z945,(R (R Z5241 u32 32) u96 96),Z945,Z945⟩,⟨Z1802,(R (R Z5705 u100 100) u124 124),Z1802,Z1802⟩,⟨(R u62 Z2777 62),(R Z7124 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4263 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1107 94),(R Z5357 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2013 71),(R Z5835 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7469,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4906,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1282,(R (R Z5510 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2189,(R Z6727 u44 44),Z2189,Z2189⟩,⟨Z3388,Z7781,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3658,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z5134 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1602 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2560,(R Z6928 u44 44),Z2560,Z2560⟩⟩,⟨⟨Z294,Z3837,Z294,Z294⟩,⟨Z982,(R Z5266 u124 124),Z982,Z982⟩,⟨Z1893,Z5739,Z1893,Z1893⟩,⟨Z2836,Z7204,Z2836,Z2836⟩⟩,⟨⟨Z440,(R (R (R Z4424 u32 32) u96 96) u100 100),Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z5408 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z5870,Z2053,Z2053⟩,⟨(R u57 Z3031 57),(R Z7548 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z646,Z4978,Z646,Z646⟩,⟨(R u28 Z1350 28),Z5548,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u111 Z2232 111),Z6786,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z885,(R Z5181 u124 124),Z885,Z885⟩,⟨(R u65 Z1704 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6983,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,(R Z5301 u124 124),Z1041,Z1041⟩,⟨Z1923,(R Z5772 u124 124),Z1923,Z1923⟩,⟨(R Z2873 u115 115),Z7267,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4447 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1198,(R (R Z5433 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u57 Z2089 57),(R Z6277 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7614 u44 44),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u94 Z681 94),Z5003,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1393,(R Z5582 u124 124),Z1393,Z1393⟩,⟨(R u111 Z2334 111),(R Z6814 u44 44),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z5215,Z909,Z909⟩,⟨Z1757,(R (R Z5675 u100 100) u115 115),Z1757,Z1757⟩,⟨Z2731,(R Z7049 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z338 7),Z4096,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1074,(R Z5338 u124 124),Z1074,Z1074⟩,⟨Z1963,(R Z5800 u124 124),Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R Z7366 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4540,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1232 u96 96),Z5464,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2131,(R Z6639 u44 44),Z2131,Z2131⟩,⟨Z3335,(R Z7701 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),(R Z5052 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1476 94),(R (R Z5599 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u111 Z2443 111),Z6855,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R (R Z5116 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1576 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 Z2509 57),Z6903,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R Z966 u115 115),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5713,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u62 Z2786 62),Z7145,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4305 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,Z5365,Z1114,Z1114⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5846 u115 115),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7492,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,(R Z4919 u124 124),Z599,Z599⟩,⟨(R u28 Z1302 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6751,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3422,(R Z7799 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z5146 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,(R (R Z5635 u32 32) u96 96),Z1659,Z1659⟩,⟨(R Z2581 u52 52),Z6938,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z298,Z3858,Z298,Z298⟩,⟨Z999,(R Z5272 u115 115),Z999,Z999⟩,⟨Z1899,(R (R Z5745 u115 115) u124 124),Z1899,Z1899⟩,⟨Z2848,Z7218,Z2848,Z2848⟩⟩,⟨⟨Z459,(R (R Z4429 u32 32) u96 96),Z459,Z459⟩,⟨(R u71 Z1161 71),(R Z5413 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R Z6015 u44 44),Z2064,Z2064⟩,⟨(R u121 Z3056 121),Z7579,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z651,(R (R Z4982 u32 32) u96 96),Z651,Z651⟩,⟨Z1378,Z5556,Z1378,Z1378⟩,⟨Z2269,Z6793,Z2269,Z2269⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z890,Z5189,Z890,Z890⟩,⟨Z1720,(R (R Z5651 u32 32) u96 96),Z1720,Z1720⟩,⟨(R Z2637 u52 52),Z7001,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3880,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1050,(R (R Z5305 u115 115) u124 124),Z1050,Z1050⟩,⟨Z1930,(R Z5780 u115 115),Z1930,Z1930⟩,⟨(R Z2877 u115 115),Z7294,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z486,(R (R (R Z4452 u32 32) u96 96) u115 115),Z486,Z486⟩,⟨(R Z1207 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2099 57),(R Z6387 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,(R Z7629 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z689,(R Z5019 u124 124),Z689,Z689⟩,⟨(R u28 Z1409 28),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u111 Z2429 111),(R Z6825 u44 44),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3519⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3776,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z914,Z5224,Z914,Z914⟩,⟨(R Z1761 u100 100),(R Z5681 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2741,Z7060,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4139 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,(R (R Z5343 u32 32) u96 96),Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5805 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7379 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4600,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1239 57),(R Z5479 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6699 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3353,(R Z7708 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z5061 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1487,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1487,Z1487⟩,⟨(R u111 Z2449 111),Z6868,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z5120 u32 32) u96 96),Z811,Z811⟩,⟨Z1591,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1591,Z1591⟩,⟨(R u57 Z2518 57),Z6918,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z271,Z3826,Z271,Z271⟩,⟨Z970,(R Z5255 u100 100),Z970,Z970⟩,⟨Z1825,Z5717,Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z7163 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4319 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z5380 u124 124),Z1129,Z1129⟩,⟨Z2035,(R (R Z5855 u115 115) u124 124),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7505,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z621,Z4928,Z621,Z621⟩,⟨(R u94 Z1331 94),(R (R Z5520 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u111 Z2220 111),Z6757,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3428,Z7822,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,Z5156,Z871,Z871⟩,⟨(R u65 Z1689 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z6950,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1006 116),Z5276,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1905,Z5749,Z1905,Z1905⟩,⟨Z2853,Z7227,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4434 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1169 71),(R Z5417 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z6067,Z2076,Z2076⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7587,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4987 u32 32) u96 96),Z657,Z657⟩,⟨Z1385,Z5562,Z1385,Z1385⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6802 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z5199,Z897,Z897⟩,⟨Z1727,(R (R Z5661 u100 100) u124 124),Z1727,Z1727⟩,⟨(R (R u116 (R Z2714 u115 115) 116) u124 124),Z7010,(R (R u116 (R Z2714 u115 115) 116) u124 124),(R (R u116 (R Z2714 u115 115) 116) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,(R Z5310 u124 124),Z1058,Z1058⟩,⟨Z1940,(R Z5784 u124 124),Z1940,Z1940⟩,⟨(R (R Z2899 u52 52) u64 64),Z7302,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4461 u32 32) u96 96) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1215,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1215,Z1215⟩,⟨(R u121 Z2115 121),Z6489,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7652,Z3317,Z3317⟩⟩,⟨⟨Z705,(R Z5027 u124 124),Z705,Z705⟩,⟨Z1447,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u111 Z2433 111),Z6833,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3530⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3783,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z926,(R Z5233 u124 124),Z926,Z926⟩,⟨Z1765,(R (R Z5696 u100 100) u124 124),Z1765,Z1765⟩,⟨Z2758,Z7068,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),Z4176,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5812 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R Z7419 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4688 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1268 121),(R Z5497 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,Z6717,Z2166,Z2166⟩,⟨Z3372,(R Z7723 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5069,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5607 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u111 Z2453 111),Z6886,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R (R Z5089 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R (R (R Z5612 u32 32) u96 96) u115 115),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6892,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3791,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R (R Z5238 u32 32) u96 96),Z942,Z942⟩,⟨Z1788,(R Z5702 u100 100),Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),Z7077,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4256,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,(R Z5352 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R (R Z5830 u115 115) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),Z7461,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4723 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1277 121),(R Z5506 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),Z6723,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3384,Z7775,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,(R (R Z5628 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u121 Z2550 121),Z6925,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z3831,Z291,Z291⟩,⟨Z976,Z5262,Z976,Z976⟩,⟨Z1871,Z5729,Z1871,Z1871⟩,⟨Z2830,(R Z7198 u44 44),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),Z4408,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R Z5395 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z5867 u115 115),Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z7531,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z638,(R Z4950 u124 124),Z638,Z638⟩,⟨(R u28 Z1346 28),Z5541,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2225,(R Z6775 u44 44),Z2225,Z2225⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R Z5170 u124 124),Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6975,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1017 u92 92),(R Z5290 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1919,Z5760,Z1919,Z1919⟩,⟨Z2865,(R Z7261 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4444 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1177,Z5425,Z1177,Z1177⟩,⟨(R Z2082 u100 100),Z6207,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z3181 62),Z7605,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4996 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1390 u92 92),(R Z5575 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6811,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z5211,Z905,Z905⟩,⟨Z1746,(R Z5668 u100 100),Z1746,Z1746⟩,⟨Z2719,(R Z7023 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4070 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1070,(R (R Z5327 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1951,(R Z5794 u124 124),Z1951,Z1951⟩,⟨(R u116 Z2923 116),(R Z7339 u44 44),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4500 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1229 u96 96),(R Z5459 u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2125 121),Z6597,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R Z7669 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),Z5046,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2439 111),Z6849,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z5106,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1569,(R (R Z5616 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2498,Z6896,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z948,(R (R (R Z5242 u32 32) u96 96) u115 115),Z948,Z948⟩,⟨(R Z1813 u100 100),(R Z5706 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 Z2780 62),Z7137,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z386,(R (R Z4264 u32 32) u96 96),Z386,Z386⟩,⟨Z1108,(R (R Z5358 u100 100) u115 115),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5837 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7470 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4907,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1288,(R (R Z5511 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R Z2210 u44 44) u47 47),Z6730,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3390,(R Z7787 u44 44),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5136 u100 100) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2567,Z6932,Z2567,Z2567⟩⟩,⟨⟨Z295,Z3839,Z295,Z295⟩,⟨(R u28 Z984 28),Z5267,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,(R Z5741 u124 124),Z1894,Z1894⟩,⟨Z2838,Z7206,Z2838,Z2838⟩⟩,⟨⟨Z446,(R (R Z4425 u32 32) u96 96),Z446,Z446⟩,⟨(R u7 Z1148 7),(R Z5409 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5871 u124 124),Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z7551,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R (R (R Z4979 u32 32) u96 96) u100 100),Z647,Z647⟩,⟨Z1352,(R Z5549 u124 124),Z1352,Z1352⟩,⟨(R u111 Z2233 111),Z6788,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z886,(R (R Z5185 u115 115) u124 124),Z886,Z886⟩,⟨Z1706,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z6985,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,Z5302,Z1044,Z1044⟩,⟨Z1924,Z5773,Z1924,Z1924⟩,⟨(R Z2874 u115 115),Z7273,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4448 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1203 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2091 57),(R Z6279 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3233 u64 64),Z7617,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z683,Z5006,Z683,Z683⟩,⟨(R u28 Z1396 28),Z5583,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u111 Z2336 111),Z6817,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z5219,Z910,Z910⟩,⟨Z1758,(R Z5676 u100 100),Z1758,Z1758⟩,⟨Z2735,Z7054,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4116 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1075,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1075,Z1075⟩,⟨(R (R Z1971 u110 110) u118 118),Z5801,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2936 57),Z7369,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z531,Z4544,Z531,Z531⟩,⟨(R Z1233 u96 96),(R Z5468 u115 115),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2136,Z6649,Z2136,Z2136⟩,⟨Z3337,Z7704,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),(R Z5054 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1478 94),(R (R Z5600 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u111 Z2444 111),Z6856,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,(R (R Z5117 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1578 u32 32),(R (R (R Z5620 u32 32) u96 96) u115 115),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2512 57),Z6905,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨(R Z967 u115 115),(R (R Z5246 u32 32) u96 96),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R Z1817 u115 115),Z5714,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u62 Z2787 62),(R Z7154 u44 44),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4308 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1116 94),Z5369,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2022 71),(R Z5848 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7494,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z609,Z4922,Z609,Z609⟩,⟨(R Z1313 u30 30),(R (R (R Z5516 u32 32) u96 96) u115 115),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u111 Z2216 111),Z6753,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3424,Z7802,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨Z859,Z5148,Z859,Z859⟩,⟨(R u1 Z1663 1),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u52 52),Z6939,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1000 116),Z5273,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1900,(R Z5746 u115 115),Z1900,Z1900⟩,⟨Z2849,Z7220,Z2849,Z2849⟩⟩,⟨⟨Z460,(R (R Z4430 u32 32) u96 96),Z460,Z460⟩,⟨(R u71 Z1163 71),Z5414,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,Z6029,Z2070,Z2070⟩,⟨(R u121 Z3057 121),Z7581,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z652,(R (R Z4983 u32 32) u96 96),Z652,Z652⟩,⟨Z1379,(R Z5557 u124 124),Z1379,Z1379⟩,⟨(R u76 Z2272 76),Z6794,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z891,(R Z5192 u124 124),Z891,Z891⟩,⟨Z1723,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1723,Z1723⟩,⟨(R Z2638 u52 52),(R Z7005 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z5307,Z1053,Z1053⟩,⟨Z1931,(R (R Z5781 u115 115) u124 124),Z1931,Z1931⟩,⟨Z2878,Z7298,Z2878,Z2878⟩⟩,⟨⟨Z491,(R (R Z4454 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1208 u32 32),(R (R (R Z5438 u32 32) u96 96) u115 115),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z6423,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u111 Z3256 111),Z7634,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u94 Z692 94),Z5020,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R (R Z5588 u32 32) u96 96) u100 100),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u111 Z2430 111),Z6830,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3521⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3778,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z915,Z5227,Z915,Z915⟩,⟨(R Z1762 u100 100),(R Z5684 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2743,Z7061,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4140 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1080,(R (R Z5344 u32 32) u96 96),Z1080,Z1080⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5807 u115 115),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7384 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4616 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1242 57),(R Z5486 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z6713,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3355,Z7713,Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5062,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1499 u125 125),(R (R Z5604 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2450 111),(R Z6874 u44 44),(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z5121 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,(R (R Z5624 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u57 Z2521 57),Z6919,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨Z971,(R (R Z5256 u100 100) u124 124),Z971,Z971⟩,⟨Z1831,(R Z5720 u115 115),Z1831,Z1831⟩,⟨Z2795,Z7173,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4320 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z5381,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,(R Z5858 u124 124),Z2038,Z2038⟩,⟨Z3018,(R Z7508 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5530 u100 100) u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u111 Z2221 111),Z6759,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3430,(R Z7823 u44 44),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5157,Z873,Z873⟩,⟨(R u65 Z1692 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),Z6952,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1008,Z5282,Z1008,Z1008⟩,⟨Z1908,(R Z5750 u124 124),Z1908,Z1908⟩,⟨Z2854,(R Z7244 u44 44),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4436 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1171 71),(R (R Z5418 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),Z6081,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7597,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z663,(R (R Z4988 u32 32) u96 96),Z663,Z663⟩,⟨Z1386,(R Z5564 u124 124),Z1386,Z1386⟩,⟨Z2295,Z6806,Z2295,Z2295⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z5204,Z899,Z899⟩,⟨Z1729,(R Z5663 u100 100),Z1729,Z1729⟩,⟨(R u116 (R (R Z2715 u100 100) u115 115) 116),(R Z7012 u44 44),(R u116 (R (R Z2715 u100 100) u115 115) 116),(R u116 (R (R Z2715 u100 100) u115 115) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,(R Z5312 u124 124),Z1060,Z1060⟩,⟨(R Z1945 u46 46),Z5785,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7303 u44 44),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4462 u32 32) u96 96) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1220,(R (R Z5442 u32 32) u96 96),Z1220,Z1220⟩,⟨(R u121 Z2117 121),Z6513,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7656 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),Z5028,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨(R u111 Z2434 111),Z6834,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3531⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3784,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z935,Z5234,Z935,Z935⟩,⟨Z1767,(R (R Z5698 u100 100) u115 115),Z1767,Z1767⟩,⟨Z2761,Z7069,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),(R Z4184 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1095,(R (R Z5348 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u7 Z1987 7),(R Z5814 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R Z7430 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4704 u115 115) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),(R Z5500 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6718,Z2171,Z2171⟩,⟨Z3373,(R Z7729 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z5071 u124 124),Z758,Z758⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5608 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2454,Z6887,Z2454,Z2454⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z781 u12 12) u32 32),(R Z5100 u124 124),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1564,(R (R Z5613 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u111 Z2485 111),Z6893,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z5239 u32 32) u96 96),Z943,Z943⟩,⟨Z1790,(R (R Z5703 u100 100) u124 124),Z1790,Z1790⟩,⟨(R Z2771 u125 125),(R Z7078 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4260,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1104 94),(R Z5353 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2010 71),(R Z5833 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7463,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4724 u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1279 121),(R Z5508 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6724,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3385,Z7777,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z5126 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1600 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2551 121),Z6926,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨(R u28 Z978 28),Z5264,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1879,(R Z5730 u124 124),Z1879,Z1879⟩,⟨Z2831,Z7202,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R Z5401 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R (R Z5868 u115 115) u124 124),Z2048,Z2048⟩,⟨(R u57 Z3029 57),(R Z7535 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z641,(R (R Z4953 u32 32) u96 96),Z641,Z641⟩,⟨(R u28 Z1347 28),Z5544,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u111 Z2226 111),Z6778,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5171,Z883,Z883⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,Z6976,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z5296 u124 124),Z1023,Z1023⟩,⟨Z1920,(R Z5766 u124 124),Z1920,Z1920⟩,⟨Z2866,Z7264,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4445 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1182,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1182,Z1182⟩,⟨Z2083,(R Z6219 u44 44),Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7607,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z679,(R Z4999 u100 100),Z679,Z679⟩,⟨(R Z1391 u92 92),(R (R Z5579 u115 115) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2320 u46 46),Z6812,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z906,Z5212,Z906,Z906⟩,⟨Z1755,(R (R Z5670 u100 100) u124 124),Z1755,Z1755⟩,⟨Z2723,(R Z7027 u44 44),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4072 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1072,Z5332,Z1072,Z1072⟩,⟨Z1954,Z5795,Z1954,Z1954⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7349 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4508 u100 100) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1230 u96 96),Z5461,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2126 121),Z6603,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z7672,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5049 u115 115) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1474 94),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u111 Z2440 111),Z6851,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z791 76),(R Z5113 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1574 u32 32),(R (R Z5617 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6897 u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3817,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,(R (R Z5243 u32 32) u96 96),Z954,Z954⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5707 u100 100) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u62 Z2781 62),(R Z7141 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,Z4280,Z387,Z387⟩,⟨(R u94 Z1110 94),(R (R Z5361 u100 100) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5841 u124 124),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2962 121),(R Z7475 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4908 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1290 28),(R (R Z5513 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6732,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3413,Z7790,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5139,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1604 u96 96),(R (R (R Z5633 u32 32) u96 96) u115 115),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2570,Z6933,Z2570,Z2570⟩⟩,⟨⟨Z296,Z3840,Z296,Z296⟩,⟨(R u28 Z987 28),Z5268,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1897,Z5742,Z1897,Z1897⟩,⟨Z2842,Z7215,Z2842,Z2842⟩⟩,⟨⟨Z450,(R (R Z4427 u32 32) u96 96),Z450,Z450⟩,⟨(R u7 Z1149 7),(R (R Z5410 u115 115) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z5872 u124 124),Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z7557 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,(R (R Z4980 u32 32) u96 96),Z649,Z649⟩,⟨Z1358,Z5550,Z1358,Z1358⟩,⟨(R u111 Z2234 111),(R Z6789 u44 44),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,(R Z5186 u115 115),Z887,Z887⟩,⟨Z1712,(R (R Z5649 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6987,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R Z5303 u115 115),Z1046,Z1046⟩,⟨Z1925,(R Z5777 u124 124),Z1925,Z1925⟩,⟨Z2875,(R Z7274 u44 44),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1205,(R (R Z5435 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u57 Z2093 57),Z6375,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7619 u44 44),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u94 Z684 94),(R Z5010 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u28 Z1398 28),(R Z5584 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6818,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,(R Z5220 u124 124),Z911,Z911⟩,⟨(R Z1759 u100 100),(R (R Z5678 u100 100) u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2738,Z7055,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),Z4124,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R (R Z5341 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1973 u118 118),(R Z5802 u115 115),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2937 57),Z7370,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z535,(R Z4548 u124 124),Z535,Z535⟩,⟨(R Z1234 u96 96),Z5470,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2145,(R Z6659 u44 44),Z2145,Z2145⟩,⟨Z3351,Z7705,Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5056 u124 124),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u94 Z1481 94),(R (R Z5601 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u111 Z2446 111),(R Z6859 u44 44),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z802 76),(R (R Z5118 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1579,(R (R Z5621 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u57 Z2515 57),Z6906,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z268,Z3824,Z268,Z268⟩,⟨(R Z968 u115 115),(R Z5248 u100 100),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1819,(R Z5715 u124 124),Z1819,Z1819⟩,⟨(R u62 Z2789 62),Z7158,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4317 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1119 94),Z5370,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5850 u124 124),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7497 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u94 Z1319 94),(R (R Z5517 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2217,Z6755,Z2217,Z2217⟩,⟨Z3425,(R Z7804 u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5149,Z864,Z864⟩,⟨(R u1 Z1666 1),(R (R Z5637 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u52 52),Z6941,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1002,Z5274,Z1002,Z1002⟩,⟨Z1902,Z5747,Z1902,Z1902⟩,⟨Z2850,Z7221,Z2850,Z2850⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4431 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5415 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6031,Z2071,Z2071⟩,⟨(R u121 Z3060 121),Z7582,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,(R (R Z4985 u32 32) u96 96),Z653,Z653⟩,⟨Z1381,Z5558,Z1381,Z1381⟩,⟨(R u76 Z2275 76),Z6795,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z892,(R (R Z5195 u32 32) u96 96),Z892,Z892⟩,⟨Z1724,(R Z5655 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2705 116),Z7008,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3882,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5308 u124 124),Z1054,Z1054⟩,⟨Z1934,(R Z5782 u115 115),Z1934,Z1934⟩,⟨Z2881,Z7299,Z2881,Z2881⟩⟩,⟨⟨Z493,(R (R Z4456 u32 32) u96 96),Z493,Z493⟩,⟨Z1209,(R (R Z5439 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2102 57),(R Z6435 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u111 Z3257 111),Z7636,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u94 Z695 94),Z5021,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R (R Z5589 u32 32) u96 96) u100 100),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u111 Z2431 111),Z6831,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3524⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,⟨Z917,Z5231,Z917,Z917⟩,⟨Z1763,(R (R Z5685 u100 100) u124 124),Z1763,Z1763⟩,⟨Z2744,Z7063,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z344 7),(R Z4144 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R (R Z5345 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1977,(R Z5808 u115 115),Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z7388 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4644 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1248 57),(R Z5492 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6715,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3357,(R Z7714 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),Z5063,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5605 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u111 Z2451 111),Z6884,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,(R (R Z5625 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 Z2538 121),Z6920,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z287,Z3828,Z287,Z287⟩,⟨(R u28 Z972 28),Z5258,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5722,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2825,Z7179,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4370 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z5382,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5860 u124 124),Z2041,Z2041⟩,⟨(R u57 Z3019 57),Z7513,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z629,Z4933,Z629,Z629⟩,⟨Z1341,(R Z5531 u100 100),Z1341,Z1341⟩,⟨(R u111 Z2222 111),Z6763,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3441,Z7826,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,Z5161,Z875,Z875⟩,⟨(R u65 Z1694 65),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),(R Z6955 u44 44),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 Z1009 116),(R Z5283 u124 124),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1909,(R Z5752 u124 124),Z1909,Z1909⟩,⟨Z2855,Z7258,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4438 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1172 71),Z5420,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),Z6083,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7598,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4989 u32 32) u96 96) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1387,Z5565,Z1387,Z1387⟩,⟨Z2313,Z6807,Z2313,Z2313⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3738,Z87,Z87⟩,⟨Z902,Z5205,Z902,Z902⟩,⟨Z1735,(R Z5664 u100 100),Z1735,Z1735⟩,⟨(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),Z7017,(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1062,(R (R Z5314 u32 32) u96 96),Z1062,Z1062⟩,⟨(R Z1948 u46 46),(R Z5786 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7309,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4463 u32 32) u96 96) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1221,(R Z5445 u100 100),Z1221,Z1221⟩,⟨(R u121 Z2119 121),Z6515,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7659,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R Z5040 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),Z1464,Z1464⟩,⟨(R u111 Z2435 111),(R Z6835 u44 44),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3534⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3786,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z938,(R (R (R Z5235 u32 32) u96 96) u100 100),Z938,Z938⟩,⟨Z1773,(R (R Z5699 u100 100) u115 115),Z1773,Z1773⟩,⟨(R (R Z2766 u118 118) u125 125),Z7073,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4202 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1098 u30 30),(R (R Z5349 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),Z5815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7440 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4712,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1271 121),(R (R Z5501 u115 115) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z6719,Z2177,Z2177⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z762,Z5072,Z762,Z762⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5609 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6888,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43555 ok43555)
