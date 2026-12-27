import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s17684 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035937872303882312) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 891794095449096212) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 136354006221000) (lf 9328558108)) (node (node (lf 81000834017446539126980612) (lf 131948912394336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589985) (lf 84669375315994) (lf 12416589985) (lf 12416589985)) (lf 1108012517094375590) (lf 119856096346202)) (node (node (lf 5838921751) (lf 6789149491433807593480) (lf 5838921751) (lf 5838921751)) (node (lf 44535120437257) (lf 8191210143922015158310) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 1117024657037197340)) (node (node (lf 10805821584) (lf 6051252709085342334988) (lf 10805821584) (lf 10805821584)) (lf 6107603027) (lf 3359031) (lf 126450683084852))) (node (node (node (lf 1335435) (lf 9150666036628746534988) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 8191075027137100775446) (lf 16040452263) (lf 16040452263)) (lf 105784551419033653416149022) (lf 116557561364532)) (node (node (lf 1433759) (lf 5534689829625983565832) (lf 1433759) (lf 1433759)) (node (lf 55530505183301) (lf 882793493264105504) (lf 55530505183301) (lf 55530505183301)) (lf 1630363545429098538) (lf 116553870049308)) (node (node (lf 2214764553) (lf 7305739390291907379208) (lf 2214764553) (lf 2214764553)) (node (lf 118760746287240) (lf 8191210153817619808312) (lf 118760746287240) (lf 118760746287240)) (lf 1040481) (lf 109957605818412)) (node (node (lf 15302172834) (lf 6051207677487115059220) (lf 15302172834) (lf 15302172834)) (lf 118761551708356) (lf 3342663) (lf 112156629106742))) (node (node (node (lf 13221601413) (lf 981902372954128470) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112755220) (lf 6494019608349008805910) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7181475939) (lf 9328918582)) (node (node (lf 10805715085) (lf 6493929528659879837704) (lf 10805715085) (lf 10805715085)) (node (lf 7822338331541218279556) (lf 6789194542823244169252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1974385) (lf 3892756508)) (node (node (lf 86871821664394) (lf 909801898499457032) (lf 86871821664394) (lf 86871821664394)) (node (lf 13758972100) (lf 909834882237677636) (lf 13758972100) (lf 13758972100)) (lf 3260687) (lf 136347898544172)) (node (node (lf 3825524773) (lf 6125039689778361270292) (lf 3825524773) (lf 3825524773)) (lf 135804250415255) (lf 3440987) (lf 7114326070))) (node (node (node (lf 79174032212100) (lf 1026940568519573594) (lf 79174032212100) (lf 79174032212100)) (node (lf 8120639541) (lf 7969885235038023893014) (lf 8120639541) (lf 8120639541)) (lf 15369535652) (lf 109957605818375)) (node (node (lf 14161240211) (lf 7305631303900850290696) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 6789167522324991524902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023651) (lf 981901273039798300)) (node (node (lf 4228112411) (lf 7231790286609372577804) (lf 4228112411) (lf 4228112411)) (node (lf 13893198023) (lf 1071975465952804952) (lf 13893198023) (lf 13893198023)) (lf 3227943) (lf 963886874261880884)) (node (node (lf 7046897713) (lf 6494001592850987663380) (lf 7046897713) (lf 7046897713)) (lf 8120901719) (lf 3285391) (lf 136347495694394)))) (node (node (node (node (lf 286739) (lf 1026930674659786824) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 972858889278717972) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275530) (lf 116557292929052)) (node (node (lf 112159649513604) (lf 131949851967584) (lf 112159649513604) (lf 112159649513604)) (node (lf 5033730115) (lf 8191093047033168429088) (lf 5033730115) (lf 5033730115)) (lf 7047274597) (lf 126450683084811)) (node (node (lf 963857191810515078) (lf 7969741112153366380552) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57730333810761) (lf 91266445082662) (lf 57730333810761) (lf 57730333810761)) (lf 8121147481) (lf 109955995041836)) (node (node (lf 11476967587) (lf 7969714092754625363980) (lf 11476967587) (lf 11476967587)) (lf 14295916739) (lf 3473723) (lf 8456503348))) (node (node (node (lf 7158066364012550996100) (lf 8855401042256591503444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 6493992586751244533782) (lf 7583703085) (lf 7583703085)) (lf 1004422578034032798) (lf 126452897726516)) (node (node (lf 1187857) (lf 6124985639985762959368) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 87967910199328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826572574827) (lf 8456077340)) (node (node (lf 5972860937) (lf 855758702970912776) (lf 5972860937) (lf 5972860937)) (node (lf 99740291179273090748661770) (lf 8191246182614638837816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195139) (lf 116554675683372)) (node (node (lf 15302172804) (lf 6789077440436839301140) (lf 15302172804) (lf 15302172804)) (lf 118761551593620) (lf 3457357) (lf 1117009263874179126))) (node (node (node (lf 1105927) (lf 1026938369496318038) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 7969786155846221561878) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 109960491499578)) (node (node (lf 11879587985) (lf 7969669054559328321544) (lf 11879587985) (lf 11879587985)) (node (lf 8412670172896167501956) (lf 792723701350400036) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 62129454063665) (lf 126450682740764)) (node (node (lf 981871590588432522) (lf 8191327221019652587528) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13758922892) (lf 107759119499332) (lf 13758922892) (lf 13758922892)) (lf 3277079) (lf 125351036895284)) (node (node (lf 3288653833) (lf 720657309608706068) (lf 3288653833) (lf 3288653833)) (lf 135804653068439) (lf 3318163) (lf 126452293746742))) (node (node (node (lf 109960827576452) (lf 119855223930970) (lf 109960827576452) (lf 109960827576452)) (node (lf 1414164371814629418) (lf 8191327228716233981974) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 57731273252903) (lf 109960223506504)) (node (node (lf 5704491029) (lf 720650714149552136) (lf 5704491029) (lf 5704491029)) (node (lf 44535120453701) (lf 7305703377987562766374) (lf 44535120453701) (lf 44535120453701)) (lf 1859763) (lf 116556688949276)) (node (node (lf 10805829787) (lf 7969660049559096819724) (lf 10805829787) (lf 10805829787)) (lf 16040714439) (lf 3457321) (lf 1035944469373550644)) (node (node (lf 10920940896786177097736) (lf 747678908983590932) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 66526426865737) (lf 3359091) (lf 918844281589432392)))) (node (node (node (node (lf 1138821) (lf 1117002667207360584) (lf 1138821) (lf 1138821)) (node (lf 11879702699) (lf 8781623037976501747732) (lf 11879702699) (lf 11879702699)) (lf 122060489244826) (lf 9328918556)) (node (node (lf 1302673) (lf 136347898544234) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 7969741125347505913888) (lf 14161584323) (lf 14161584323)) (lf 8121032807) (lf 9329164384)) (node (node (lf 1543675913) (lf 6789194527430081380360) (lf 1543675913) (lf 1543675913)) (node (lf 119310502125765) (lf 999892582744703018) (lf 119310502125765) (lf 119310502125765)) (lf 136905775325369) (lf 136347495333932)) (node (node (lf 12013854883) (lf 738667311682322444) (lf 12013854883) (lf 12013854883)) (lf 1744981) (lf 3178821) (lf 1117024657037197364))) (node (node (node (lf 4630618117) (lf 1035944469373648980) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 6789149499130388987926) (lf 3691421747) (lf 3691421747)) (lf 1004422578034032798) (lf 9328607286)) (node (node (lf 5435957261) (lf 7305577260705321746440) (lf 5435957261) (lf 5435957261)) (node (lf 125908377182403) (lf 7010510435711887654948) (lf 125908377182403) (lf 125908377182403)) (lf 69826438324327) (lf 116553870114844)) (node (node (lf 10330573028833030750228) (lf 7969876220142187741192) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 981896882577490058) (lf 999900279326097464) (lf 981896882577490058) (lf 981896882577490058)) (lf 3514795) (lf 1035945568885194796)) (node (node (lf 6912663591) (lf 7969669061156398088212) (lf 6912663591) (lf 6912663591)) (lf 48934106488855) (lf 3260753) (lf 1026938369496236086))) (node (node (node (lf 581639) (lf 117656200675414) (lf 581639) (lf 581639)) (node (lf 1515577) (lf 8781478923887937257494) (lf 1515577) (lf 1515577)) (lf 1603338648727339044) (lf 9328918586)) (node (node (lf 10134659219) (lf 7231817306008113594376) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 7969876235535350530084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175186096) (lf 117653516009500)) (node (node (lf 18143888187405) (lf 5682263784414951669772) (lf 18143888187405) (lf 18143888187405)) (node (lf 6376005711) (lf 108858631127110) (lf 6376005711) (lf 6376005711)) (lf 3522841) (lf 6442926132)) (node (node (lf 7046750217) (lf 6493992585651732906004) (lf 7046750217) (lf 7046750217)) (lf 9076770979996205891734) (lf 3391845) (lf 112156629106746))) (node (node (node (lf 614411) (lf 1080983765792981082) (lf 614411) (lf 614411)) (node (lf 1564857) (lf 6125039693076896153626) (lf 1564857) (lf 1564857)) (lf 131407143526599) (lf 116557293273172)) (node (node (lf 116558232961156) (lf 6789140484234552836104) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933703852103) (lf 7231952430489609371686) (lf 48933703852103) (lf 48933703852103)) (lf 8523817079) (lf 1035945568885194780)) (node (node (lf 10671579287) (lf 6051207673089068548108) (lf 10671579287) (lf 10671579287)) (lf 62128917192781) (lf 3440941) (lf 117654187327540)) (node (node (lf 95668988559498) (lf 7010555462912068419604) (lf 95668988559498) (lf 95668988559498)) (lf 8120967257) (lf 3408249) (lf 7896161336625625464904)))) (node (node (node (node (lf 1204359) (lf 1080976068271931468) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 6125039690877872898070) (lf 11745452199) (lf 11745452199)) (lf 53332690034775) (lf 9328607284)) (node (node (lf 1433739) (lf 5903588682303826657288) (lf 1433739) (lf 1433739)) (node (lf 15235342531) (lf 792721500716531744) (lf 15235342531) (lf 15235342531)) (lf 7047258185) (lf 136348502573176)) (node (node (lf 3825475607) (lf 7969786148149640167432) (lf 3825475607) (lf 3825475607)) (node (lf 118760746303684) (lf 972874282441506864) (lf 118760746303684) (lf 118760746303684)) (lf 16711876792) (lf 125351036895276)) (node (node (lf 6778363941) (lf 7969786150348663422988) (lf 6778363941) (lf 6778363941)) (lf 1531270608053633044) (lf 3162439) (lf 954873077803057206))) (node (node (node (lf 11074084997) (lf 116556689047636) (lf 11074084997) (lf 11074084997)) (node (lf 1387139475112869924) (lf 7969741119849947774998) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 53332287299617) (lf 116557561364534)) (node (node (lf 3288604689) (lf 5682272789415183171592) (lf 3288604689) (lf 3288604689)) (node (lf 125907571875973) (lf 7969741127546529169444) (lf 125907571875973) (lf 125907571875973)) (lf 110621361578709332299202606) (lf 125351036878876)) (node (node (lf 50031738724379) (lf 7969885227341442498568) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921869) (lf 8191327250706466537534) (lf 44535388921869) (lf 44535388921869)) (lf 3326221) (lf 136347495694380)) (node (node (lf 126455045701766) (lf 6493947549655459119124) (lf 126455045701766) (lf 126455045701766)) (lf 122610110881991) (lf 3490133) (lf 119853210615862))) (node (node (node (lf 1630343) (lf 8855473100950141190230) (lf 1630343) (lf 1630343)) (node (lf 8120639543) (lf 8781505945485701529622) (lf 8120639543) (lf 8120639543)) (lf 15369781444) (lf 9329164346)) (node (node (lf 10403111059) (lf 6051252706886319079432) (lf 10403111059) (lf 10403111059)) (node (lf 127007486189767) (lf 999889283538616356) (lf 127007486189767) (lf 127007486189767)) (lf 811091) (lf 1035937872303685660)) (node (node (lf 2214846487) (lf 6272559594774731063308) (lf 2214846487) (lf 2214846487)) (node (lf 7449731147) (lf 118754235842640) (lf 7449731147) (lf 7449731147)) (lf 3293467) (lf 109959619084340)) (node (node (lf 3825508361) (lf 7305649324896429572116) (lf 3825508361) (lf 3825508361)) (lf 53332287348821) (lf 3539301) (lf 125351037239354))) (node (node (node (lf 1663115) (lf 125352782102624) (lf 1663115) (lf 1663115)) (node (lf 12819243169) (lf 8191102050933888303130) (lf 12819243169) (lf 12819243169)) (lf 135805189808295) (lf 1035945571099918422)) (node (node (lf 14228299908) (lf 7969732104954111623176) (lf 14228299908) (lf 14228299908)) (node (lf 48933166964745) (lf 7969822193439333613606) (lf 48933166964745) (lf 48933166964745)) (lf 8523800631) (lf 131948912312348)) (node (node (lf 14966579351) (lf 6051225687487578062860) (lf 14966579351) (lf 14966579351)) (lf 101553901350691461298487312) (lf 3424565) (lf 117656200593460)) (node (node (lf 26941055131661) (lf 7305739396888977145876) (lf 26941055131661) (lf 26941055131661)) (lf 136903762043081) (lf 3416479) (lf 963880279876485192))))) (node (node (node (node (node (lf 155659) (lf 1080973869248675912) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 7969885233938512265236) (lf 1433647) (lf 1433647)) (lf 136354006204616) (lf 9328574492)) (node (node (lf 79174300680324) (lf 136347495776352) (lf 79174300680324) (lf 79174300680324)) (node (lf 104465954111648) (lf 6125057710773940551712) (lf 104465954111648) (lf 104465954111648)) (lf 1108016365720617126) (lf 119855828156506)) (node (node (lf 84023517546408279781031942) (lf 7010510420318724866056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57730333745221) (lf 855775195645329446) (lf 57730333745221) (lf 57730333745221)) (lf 16712130775) (lf 131949851967516)) (node (node (lf 2617548835) (lf 6125039685380314759180) (lf 2617548835) (lf 2617548835)) (lf 6107619411) (lf 3408183) (lf 7114326068))) (node (node (node (lf 1335443) (lf 1117004866230616140) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 720658410730946582) (lf 16040583343) (lf 16040583343)) (lf 105785658228184424664121374) (lf 117657073008692)) (node (node (lf 1695903) (lf 5682263782215928414216) (lf 1695903) (lf 1695903)) (node (lf 55531042054213) (lf 891800692518862880) (lf 55531042054213) (lf 55531042054213)) (lf 1630361895557480490) (lf 117653515894812)) (node (node (lf 3825475605) (lf 828737103596027912) (lf 3825475605) (lf 3825475605)) (node (lf 1663051) (lf 882806687403638840) (lf 1663051) (lf 1663051)) (lf 991345) (lf 109959619084332)) (node (node (lf 125355399856260) (lf 6124994653782087483412) (lf 125355399856260) (lf 125355399856260)) (lf 118761551708308) (lf 3162443) (lf 981901273039798326))) (node (node (node (lf 11074183301) (lf 8412697199984778100822) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930791) (lf 7231916392896497319958) (lf 34638441930791) (lf 34638441930791)) (lf 7181492323) (lf 126452897726518)) (node (node (lf 11879456909) (lf 6789077433839769534472) (lf 11879456909) (lf 11879456909)) (node (lf 8412634141899923931268) (lf 7305703376888051138596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856913489) (lf 116553870131228)) (node (node (lf 981871590588432522) (lf 972852292208951304) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713499443340) (lf 909834883848290372) (lf 112713499443340) (lf 112713499443340)) (lf 3293455) (lf 116553870131252)) (node (node (lf 2617548809) (lf 6493974571253223391252) (lf 2617548809) (lf 2617548809)) (lf 122609976631495) (lf 3162463) (lf 131948912312374))) (node (node (node (lf 900799099506311300) (lf 1035947767908532314) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 991289) (lf 8191246163922941165590) (lf 991289) (lf 991289)) (lf 1892455) (lf 109960223260744)) (node (node (lf 7748434236364146507923) (lf 720650712538939400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489772093574) (lf 765703203097755686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2023635) (lf 1026937269984591900)) (node (node (lf 6375596059) (lf 7305577262904345001996) (lf 6375596059) (lf 6375596059)) (lf 14966972619) (lf 3260711) (lf 981901273039798324)) (node (node (lf 7046832137) (lf 6789149498030877360148) (lf 7046832137) (lf 7046832137)) (lf 53332287332425) (lf 3309935) (lf 8456503354)))) (node (node (node (node (lf 548899) (lf 1035937873914544200) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 81370840432660) (lf 3154468903) (lf 3154468903)) (lf 122610245066907) (lf 116557561364508)) (node (node (lf 81605370723245044590002182) (lf 136347898544224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033746499) (lf 738678306798600224) (lf 5033746499) (lf 5033746499)) (lf 66528037642343) (lf 136348502524000)) (node (node (lf 117657878806662) (lf 8191102041038283653128) (lf 117657878806662) (lf 117657878806662)) (node (lf 48933703852041) (lf 8191327237512327004198) (lf 48933703852041) (lf 48933703852041)) (lf 8121032793) (lf 116553870114860)) (node (node (lf 12013838499) (lf 6125057699778824273932) (lf 12013838499) (lf 12013838499)) (lf 14295916691) (lf 3309887) (lf 1117018059967332404))) (node (node (node (lf 872488965) (lf 963886876946251860) (lf 872488965) (lf 872488965)) (node (lf 16174686383) (lf 7969732112650693017622) (lf 16174686383) (lf 16174686383)) (lf 122610177982622) (lf 126453166161972)) (node (node (lf 1140957193) (lf 6493920521460625080328) (lf 1140957193) (lf 1140957193)) (node (lf 97926681115943860034904068) (lf 8191327234213792120864) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 69826572574823) (lf 3624304668)) (node (node (lf 3825475593) (lf 7305793433487435923464) (lf 3825475593) (lf 3825475593)) (node (lf 99740291233317385788735498) (lf 891813888269008952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3318163) (lf 1026937269984591916)) (node (node (lf 1368103) (lf 7010438369321756573716) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 3178833) (lf 116556688949302))) (node (node (node (lf 73735) (lf 1035945568885276758) (lf 73735) (lf 73735)) (node (lf 93696104730989123407855654) (lf 8191147084731138834454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1876069) (lf 116557561364538)) (node (node (lf 1204243) (lf 8191029983444245594120) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 828752498369429540) (lf 1630279) (lf 1630279)) (lf 1974510) (lf 131948911968284)) (node (node (lf 18143888236565) (lf 972852293282758664) (lf 18143888236565) (lf 18143888236565)) (node (lf 1695823) (lf 972885278631592004) (lf 1695823) (lf 1695823)) (lf 3326231) (lf 131948911968308)) (node (node (lf 7046832167) (lf 7969714097152671875092) (lf 7046832167) (lf 7046832167)) (lf 9076798002144061571270) (lf 3342687) (lf 131949851967542))) (node (node (node (lf 106507) (lf 1026940570264436826) (lf 106507) (lf 106507)) (node (lf 69823216705591) (lf 972859989864153110) (lf 69823216705591) (lf 69823216705591)) (lf 56631493189671) (lf 116557293027412)) (node (node (lf 5704687637) (lf 6125057697579801018376) (lf 5704687637) (lf 5704687637)) (node (lf 48933166964805) (lf 7969786164642314584102) (lf 48933166964805) (lf 48933166964805)) (lf 1728691) (lf 981902372551442460)) (node (node (lf 10805829783) (lf 8191020978444014092300) (lf 10805829783) (lf 10805829783)) (lf 16040845519) (lf 3522857) (lf 1080980466318344244)) (node (node (lf 58827831877675) (lf 6494019607249497178132) (lf 58827831877675) (lf 58827831877675)) (lf 5973385289) (lf 3424627) (lf 8412634141893413404744)))) (node (node (node (node (lf 1204357) (lf 954875279644983372) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 6125012669280108625942) (lf 11879702695) (lf 11879702695)) (lf 120410617757850) (lf 9329164316)) (node (node (lf 1433745) (lf 1117024657439916144) (lf 1433745) (lf 1433745)) (node (lf 15235326147) (lf 747685506053357600) (lf 15235326147) (lf 15235326147)) (lf 7047274569) (lf 1080990363466727526)) (node (node (lf 3825393685) (lf 7010555456314998652936) (lf 3825393685) (lf 3825393685)) (node (lf 110514274869385) (lf 828759095439196208) (lf 110514274869385) (lf 110514274869385)) (lf 16712122584) (lf 8456142892)) (node (node (lf 15235080355) (lf 6789149493632830849036) (lf 15235080355) (lf 15235080355)) (lf 48933972254741) (lf 3195205) (lf 131949851967540))) (node (node (node (lf 4630683653) (lf 116555346870356) (lf 4630683653) (lf 4630683653)) (node (lf 3959857203) (lf 7231871356900223533078) (lf 3959857203) (lf 3959857203)) (lf 53332690018385) (lf 109960223064118)) (node (node (lf 2214731785) (lf 666607517010395144) (lf 2214731785) (lf 2214731785)) (node (lf 117111747322053) (lf 7305658340891777351716) (lf 117111747322053) (lf 117111747322053)) (lf 61030076833839) (lf 117653515960348)) (node (node (lf 10330573028832359645192) (lf 8191237149027105013768) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 981897982089117834) (lf 8781650079365475319864) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178765) (lf 1080981565829988396)) (node (node (lf 88859811120685952352403462) (lf 675621314945531924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232641372183) (lf 3342673) (lf 1035945568885194806))) (node (node (node (lf 1122439) (lf 8486529212276024311894) (lf 1122439) (lf 1122439)) (node (lf 3825655861) (lf 7305766419586253045782) (lf 3825655861) (lf 3825655861)) (lf 1603336999258325028) (lf 126453166161978)) (node (node (lf 10403094675) (lf 693629114774667272) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 882795693897973796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974448) (lf 6442926108)) (node (node (lf 1279039888305635348) (lf 5903624713299868942348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7449747535) (lf 972886378143219782) (lf 7449747535) (lf 7449747535)) (lf 3162395) (lf 8456192052)) (node (node (lf 3825606693) (lf 6789140490831622602772) (lf 3825606693) (lf 3825606693)) (lf 9076798002144061472918) (lf 3424613) (lf 1117004865827602490))) (node (node (node (lf 1155211) (lf 1117012562812010586) (lf 1155211) (lf 1155211)) (node (lf 1564849) (lf 7010483408616565243930) (lf 1564849) (lf 1564849)) (lf 127008828350631) (lf 981902375571374166)) (node (node (lf 14228299922) (lf 7305649318299359805448) (lf 14228299922) (lf 14228299922)) (node (lf 57729796874311) (lf 7305739406784581795878) (lf 57729796874311) (lf 57729796874311)) (lf 8121147495) (lf 1080981565829988380)) (node (node (lf 12819095707) (lf 6124994649384040972300) (lf 12819095707) (lf 12819095707)) (lf 62128917192777) (lf 3457325) (lf 1026938369496236084)) (node (node (lf 11678343306) (lf 7969786154746709934100) (lf 11678343306) (lf 11678343306)) (lf 8120901705) (lf 3449251) (lf 954873078608461896)))) (node (node (node (node (lf 1335431) (lf 1117004865827766348) (lf 1335431) (lf 1335431)) (node (lf 12819226795) (lf 6789122477532624715798) (lf 12819226795) (lf 12819226795)) (lf 69825498701915) (lf 109960223064116)) (node (node (lf 1695883) (lf 6051162634893771505672) (lf 1695883) (lf 1695883)) (node (lf 15235375299) (lf 7969786161343779700768) (lf 15235375299) (lf 15235375299)) (lf 7584161865) (lf 136348771008632)) (node (node (lf 5972959255) (lf 8191147077034557440008) (lf 5972959255) (lf 5972959255)) (node (lf 972888033719779464) (lf 8191327243009885143088) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826438225983) (lf 131948911968300)) (node (node (lf 6778429477) (lf 8191264172823892541452) (lf 6778429477) (lf 6778429477)) (lf 1531272257522401300) (lf 3211591) (lf 109957605818422))) (node (node (node (lf 13221568645) (lf 1035944470984310868) (lf 13221568645) (lf 13221568645)) (node (lf 1387139475112869908) (lf 8191102048734865047574) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 6510223393) (lf 117656804573238)) (node (node (lf 5436088337) (lf 5903633718300100444168) (lf 5436088337) (lf 5436088337)) (node (lf 125908377247941) (lf 8191102056431446442020) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058063) (lf 126450682724380)) (node (node (lf 85231410240267290920763402) (lf 8191246156226359771144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336231399437) (lf 891820483728162884) (lf 42336231399437) (lf 42336231399437)) (lf 3162383) (lf 8456503340)) (node (node (lf 126455515504774) (lf 7010456383720266088468) (lf 126455515504774) (lf 126455515504774)) (lf 122610110881943) (lf 3539285) (lf 119855223881782))) (node (node (node (lf 1122313) (lf 1035945570495938646) (lf 1122313) (lf 1122313)) (node (lf 8120639543) (lf 7305793441184017317910) (lf 8120639543) (lf 8120639543)) (lf 15369781412) (lf 954873081225707592)) (node (node (lf 12013723795) (lf 6125039683181291503624) (lf 12013723795) (lf 12013723795)) (node (lf 127008023060679) (lf 90166933454884) (lf 127008023060679) (lf 127008023060679)) (lf 811059) (lf 109959619084316)) (node (node (lf 4228128799) (lf 6493920523659648335884) (lf 4228128799) (lf 4228128799)) (node (lf 6375989319) (lf 1071975465952673872) (lf 6375989319) (lf 6375989319)) (lf 3440925) (lf 963882476215304244)) (node (node (lf 7046897701) (lf 738671708118220820) (lf 7046897701) (lf 7046897701)) (lf 5973401685) (lf 3359079) (lf 126450683084858))) (node (node (node (lf 1155085) (lf 1080990361923141728) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 8191183115727181119514) (lf 1515697) (lf 1515697)) (lf 1108016365720846534) (lf 1117010364392734806)) (node (node (lf 1237015) (lf 8191093033839028895752) (lf 1237015) (lf 1237015)) (node (lf 57729259986953) (lf 8191183122324250886182) (lf 57729259986953) (lf 57729259986953)) (lf 7986798679) (lf 136347495694364)) (node (node (lf 1318945) (lf 6125012663782550487052) (lf 1318945) (lf 1318945)) (lf 101553901350691461298454544) (lf 3473717) (lf 119853210615860)) (node (node (lf 24741897609229) (lf 828743700665794580) (lf 24741897609229) (lf 24741897609229)) (lf 136903762026697) (lf 3383707) (lf 981894676372734024))))) (node (node (node (node (node (lf 286731) (lf 1117002666804510792) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 891794097059708948) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 9328607260)) (node (node (lf 918813498284261508) (lf 8456585312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1597507) (lf 6493992592248802672672) (lf 1597507) (lf 1597507)) (lf 62129454243941) (lf 119856096591962)) (node (node (lf 118208171532435) (lf 7305658325498614562824) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933166948361) (lf 7969885243834116915238) (lf 48933166948361) (lf 48933166948361)) (lf 16577781975) (lf 136347898544156)) (node (node (lf 2886000675) (lf 6493974566855176880140) (lf 2886000675) (lf 2886000675)) (lf 14430150867) (lf 3359035) (lf 131948912312372))) (node (node (node (lf 1597587) (lf 8043744303011894837332) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 6125057705276382412822) (lf 1450033) (lf 1450033)) (lf 105785658228184424395685918) (lf 119856096297012)) (node (node (lf 1695919) (lf 5903624711100845686792) (lf 1695919) (lf 1695919)) (node (lf 55531042086981) (lf 7969885240535582031904) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 125351036813340)) (node (node (lf 5972959253) (lf 8191183105831576469512) (lf 5972959253) (lf 5972959253)) (node (lf 58829979623499) (lf 882806689014251576) (lf 58829979623499) (lf 58829979623499)) (lf 991329) (lf 1117004865827602476)) (node (node (lf 125355399856260) (lf 6272568606372032331796) (lf 125355399856260) (lf 125355399856260)) (lf 972894631594852500) (lf 3195211) (lf 116554675683382))) (node (node (node (lf 13221666949) (lf 8855419057754612645974) (lf 13221666949) (lf 13221666949)) (node (lf 34638441930775) (lf 7305703369191469744150) (lf 34638441930775) (lf 34638441930775)) (lf 15504023779) (lf 9060728886)) (node (node (lf 10805715081) (lf 7305586267904576503816) (lf 10805715081) (lf 10805715081)) (node (lf 8412670170696942895236) (lf 7453277329477995986980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856913457) (lf 117653515976732)) (node (node (lf 119857371897994) (lf 999873890375827464) (lf 119857371897994) (lf 119857371897994)) (node (lf 13758972044) (lf 972885277557784644) (lf 13758972044) (lf 13758972044)) (lf 3326223) (lf 117653515976756)) (node (node (lf 7046750245) (lf 6789122476433113088020) (lf 7046750245) (lf 7046750245)) (lf 122609976631447) (lf 3244383) (lf 136347495694390))) (node (node (node (lf 109960357789828) (lf 1080983764853325914) (lf 109960357789828) (lf 109960357789828)) (node (lf 2031801) (lf 891795196571336726) (lf 2031801) (lf 2031801)) (lf 61029942616135) (lf 1026930675263766600)) (node (node (lf 1220629) (lf 7969714090555602108424) (lf 1220629) (lf 1220629)) (node (lf 8486466157489704943750) (lf 6789194543922755797030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023603) (lf 1035944469373550620)) (node (node (lf 4228112407) (lf 7453151215494289850380) (lf 4228112407) (lf 4228112407)) (lf 16040714443) (lf 3309863) (lf 116554675683380)) (node (node (lf 7046897673) (lf 7969741118750436147220) (lf 7046897673) (lf 7046897673)) (lf 66526963769429) (lf 3342703) (lf 125352782102586)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666034429723279432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 8191327227616722354196) (lf 4228243499) (lf 4228243499)) (lf 122610245001371) (lf 117657073008668)) (node (node (lf 1187979) (lf 1117018060370149476) (lf 1187979) (lf 1187979)) (node (lf 13356277955) (lf 6494001599448057430048) (lf 13356277955) (lf 13356277955)) (lf 62129454243913) (lf 136348770959456)) (node (node (lf 117658348609670) (lf 747672311913824264) (lf 117658348609670) (lf 117658348609670)) (node (lf 57729796874249) (lf 999890383721447462) (lf 57729796874249) (lf 57729796874249)) (lf 8121032761) (lf 117653515960364)) (node (node (lf 15235063971) (lf 7305649320498383061004) (lf 15235063971) (lf 15235063971)) (lf 14698602707) (lf 3350935) (lf 125352782102580))) (node (node (node (lf 1409392645) (lf 981901275455766612) (lf 1409392645) (lf 1409392645)) (node (lf 16174686353) (lf 738672809240461334) (lf 16174686353) (lf 16174686353)) (lf 122610177917086) (lf 136348502523956)) (node (node (lf 2214731789) (lf 6789068426640514777096) (lf 2214731789) (lf 2214731789)) (node (lf 125907571876035) (lf 6494001601647080685604) (lf 125907571876035) (lf 125907571876035)) (lf 62129856897071) (lf 3892740124)) (node (node (lf 5972959241) (lf 7453367386077380771848) (lf 5972959241) (lf 5972959241)) (node (lf 8043708269824413548682) (lf 8781541992974418231352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3350935) (lf 116556688949292)) (node (node (lf 6912532515) (lf 7305586274501646270484) (lf 6912532515) (lf 6912532515)) (lf 52232775721031) (lf 3211601) (lf 981902372551442486))) (node (node (node (lf 188423) (lf 1080981565830070358) (lf 188423) (lf 188423)) (node (lf 93696104730989123407855638) (lf 792716004769005590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 57731139018789) (lf 117657073008698)) (node (node (lf 1543675923) (lf 675614717875765256) (lf 1543675923) (lf 1543675923)) (node (lf 56630687899719) (lf 7969849213937586257956) (lf 56630687899719) (lf 56630687899719)) (lf 16175186096) (lf 8456159260)) (node (node (lf 18143888236557) (lf 999873891047030792) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436465227) (lf 999906876395864132) (lf 5436465227) (lf 5436465227)) (lf 3408153) (lf 8456159284)) (node (node (lf 3825524745) (lf 720657311219318804) (lf 3825524745) (lf 3825524745)) (lf 8191327264458147414166) (lf 3514795) (lf 136347898544182))) (node (node (node (lf 221195) (lf 1035947769519194202) (lf 221195) (lf 221195)) (node (lf 11732412989545260630046) (lf 999881587628425238) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029808136231) (lf 116557561462868)) (node (node (lf 46732801187861) (lf 6272631650169745866760) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 792724800862027814) (lf 57729259987013) (lf 57729259987013)) (lf 135255098540210) (lf 117654187327516)) (node (node (lf 12819112095) (lf 666609717644263436) (lf 12819112095) (lf 12819112095)) (lf 53331750395977) (lf 3195179) (lf 116556688949300)) (node (node (lf 90067113590792198824411146) (lf 6789167512429386874900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66526963769417) (lf 3506547) (lf 9150503904843137646664)))) (node (node (node (node (lf 1335429) (lf 8486466156383682871372) (lf 1335429) (lf 1335429)) (node (lf 12819243183) (lf 8191048005539336503318) (lf 12819243183) (lf 12819243183)) (lf 999919527894007962) (lf 9060139060)) (node (node (lf 1695889) (lf 5460866824533992112136) (lf 1695889) (lf 1695889)) (node (lf 13624729795) (lf 7231916398394055458848) (lf 13624729795) (lf 13624729795)) (lf 7584161893) (lf 126452897923174)) (node (node (lf 5972877333) (lf 7305703361494888349704) (lf 5972877333) (lf 5972877333)) (node (lf 119310502125705) (lf 855780693203468336) (lf 119310502125705) (lf 119310502125705)) (lf 16712122552) (lf 117653515976748)) (node (node (lf 1351717) (lf 7969759128750899150860) (lf 1351717) (lf 1351717)) (lf 1531272257522516036) (lf 3227973) (lf 136347898544180))) (node (node (node (lf 9463472261) (lf 1080980466318442580) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 7305658333195195957270) (lf 3959873587) (lf 3959873587)) (lf 53332690018337) (lf 109960491499574)) (node (node (lf 3288473609) (lf 7969660047360073564168) (lf 3288473609) (lf 3288473609)) (node (lf 125907840344261) (lf 7453232293481722200100) (lf 125907840344261) (lf 125907840344261)) (lf 69826438291503) (lf 119852807651356)) (node (node (lf 10330573028833030733832) (lf 882780300735184904) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1679437) (lf 7969885257028256448574) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 119855223881772)) (node (node (lf 95668720124038) (lf 6051225691885624573972) (lf 95668720124038) (lf 95668720124038)) (lf 103367511432038939215151126) (lf 3375445) (lf 1080981565829988406))) (node (node (node (lf 1237127) (lf 8855464093750886432854) (lf 1237127) (lf 1237127)) (node (lf 3825655861) (lf 7969849206241004863510) (lf 3825655861) (lf 3825655861)) (lf 1603338648727093284) (lf 9329000506)) (node (node (lf 12013707411) (lf 7969687068957837836296) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821735768226848774) (lf 7969885242734605287460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974931) (lf 131948912001052)) (node (node (lf 1279039888305586188) (lf 6051198665889813790732) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5302214727) (lf 111057654382666) (lf 5302214727) (lf 5302214727)) (lf 3195163) (lf 954873077803057204)) (node (node (lf 3288637449) (lf 7010501419716539875348) (lf 3288637449) (lf 3288637449)) (lf 9076798001593970114710) (lf 3457381) (lf 116554675683386))) (node (node (node (lf 1269899) (lf 1080989262411497568) (lf 1269899) (lf 1269899)) (node (lf 12819308721) (lf 7969714100451206758426) (lf 12819308721) (lf 12819308721)) (lf 135805726941383) (lf 117656804655190)) (node (node (lf 116558232961156) (lf 7453223270889304653832) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535120453641) (lf 7453313359374526644262) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 117656200593436)) (node (node (lf 14966579355) (lf 6272568601973985820684) (lf 14966579355) (lf 14966579355)) (lf 101553310987325458780586000) (lf 3375413) (lf 1035945568885194804)) (node (node (lf 11476942986) (lf 792714905257377812) (lf 11476942986) (lf 11476942986)) (lf 119311441764553) (lf 3187075) (lf 954873080621727816)))) (node (node (node (node (lf 1597575) (lf 112158642536524) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 720658409120333846) (lf 16040452267) (lf 16040452267)) (lf 69825498701911) (lf 109960491499572)) (node (node (lf 1302663) (lf 6272523563778688778248) (lf 1302663) (lf 1302663)) (node (lf 1613893) (lf 792721502327144480) (lf 1613893) (lf 1613893)) (lf 8121032777) (lf 3490021404)) (node (node (lf 3825393673) (lf 792708308187611144) (lf 3825393673) (lf 3825393673)) (node (lf 110514207752328) (lf 972874283515314224) (lf 110514207752328) (lf 110514207752328)) (lf 1040505) (lf 8456159276)) (node (node (lf 55528894341157) (lf 5682272796012252938260) (lf 55528894341157) (lf 55528894341157)) (lf 119311307530437) (lf 3227975) (lf 1117002666804314166))) (node (node (node (lf 10000375941) (lf 1080980467258097748) (lf 10000375941) (lf 10000375941)) (node (lf 11363446580124630417428) (lf 747680008495218710) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1859683) (lf 119856096297014)) (node (node (lf 5436219409) (lf 6051207670890045292552) (lf 5436219409) (lf 5436219409)) (node (lf 125908377182341) (lf 747687705076613156) (lf 125908377182341) (lf 125908377182341)) (lf 1080995317645164718) (lf 131948911951900)) (node (node (lf 85232590831888008332066826) (lf 891787499989942280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388872717) (lf 7969885260326791331908) (lf 44535388872717) (lf 44535388872717)) (lf 3211535) (lf 1117018059967332396)) (node (node (lf 1035923583015338118) (lf 7969687075554907602964) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 135804250415303) (lf 3359063) (lf 125351037239350))) (node (node (node (lf 73733) (lf 1080981566769725526) (lf 73733) (lf 73733)) (node (lf 466997) (lf 882787995705966614) (lf 466997) (lf 466997)) (lf 125909249589412) (lf 963880280480464968)) (node (node (lf 14161207443) (lf 6493974564656153624584) (lf 14161207443) (lf 14161207443)) (node (lf 7896134315035445444742) (lf 8191327236412815376420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 679987) (lf 1080976068271767580)) (node (node (lf 6375612447) (lf 6789068428839538032652) (lf 6375612447) (lf 6375612447)) (node (lf 7449731143) (lf 122052770775120) (lf 7449731143) (lf 7449731143)) (lf 3490077) (lf 112156629106740)) (node (node (lf 7046733833) (lf 7969732111551181389844) (lf 7046733833) (lf 7046733833)) (lf 6510288983) (lf 3457383) (lf 7114326074))) (node (node (node (lf 42334217805837) (lf 1117019159478976608) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515681) (lf 882790194729222170) (lf 1515681) (lf 1515681)) (lf 1108016365720846502) (lf 117656804900950)) (node (node (lf 5838659603) (lf 738665112659066888) (lf 5838659603) (lf 5838659603)) (node (lf 48933703852101) (lf 828753597881057318) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 8456503324)) (node (node (lf 6509830173) (lf 7010456379322219577356) (lf 6509830173) (lf 6509830173)) (lf 101553901350691461164236816) (lf 3506485) (lf 119855223881780)) (node (node (lf 26941055082509) (lf 8191183112428646236180) (lf 26941055082509) (lf 26941055082509)) (lf 119311374647496) (lf 9060139019) (lf 981894678385999944))))) (node (node (node (node (node (lf 548875) (lf 109959619280968) (lf 548875) (lf 548875)) (node (lf 4228259887) (lf 909808493958610964) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 109960491499548)) (node (node (lf 112159850864778) (lf 1117024657037197408) (lf 112159850864778) (lf 112159850864778)) (node (lf 4765294659) (lf 7969732118148251156512) (lf 4765294659) (lf 4765294659)) (lf 57731273498697) (lf 126452897726560)) (node (node (lf 86871553228934) (lf 747672310303211528) (lf 86871553228934) (lf 86871553228934)) (node (lf 57729259970569) (lf 891803992664358950) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 3624304684)) (node (node (lf 11208532131) (lf 7010483400919983849484) (lf 11208532131) (lf 11208532131)) (lf 14698586323) (lf 3440955) (lf 136347495694388))) (node (node (node (lf 1597603) (lf 963886874932985940) (lf 1597603) (lf 1597603)) (node (lf 3288719405) (lf 6272631657866327261206) (lf 3288719405) (lf 3288719405)) (lf 122610177982670) (lf 9060483124)) (node (node (lf 7600842271574581133446) (lf 6051198663690790535176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97926090784102505085681668) (lf 891800694129475616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129856929895) (lf 131948911886364)) (node (node (lf 3825377289) (lf 828737105206640648) (lf 3825377289) (lf 3825377289)) (node (lf 99739700883462732043010058) (lf 891813886658396216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 925793) (lf 963886874261880876)) (node (node (lf 125355399856260) (lf 6493929535256949604372) (lf 125355399856260) (lf 125355399856260)) (lf 117112082825364) (lf 3342667) (lf 1080980466318344246))) (node (node (node (lf 13221798021) (lf 981902374967394390) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 792716003158392854) (lf 31339772698647) (lf 31339772698647)) (lf 15369789635) (lf 9329164342)) (node (node (lf 11879456905) (lf 675614716265152520) (lf 11879456905) (lf 11879456905)) (node (lf 8412670172895966150788) (lf 7969786163542802956324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856716849) (lf 6442893340)) (node (node (lf 119857170497674) (lf 74773770665992) (lf 119857170497674) (lf 119857170497674)) (node (lf 112713499443340) (lf 999906875724660804) (lf 112713499443340) (lf 112713499443340)) (lf 3227927) (lf 6442893364)) (node (node (lf 3825606695) (lf 7010483405318030360596) (lf 3825606695) (lf 3825606695)) (lf 122609976533143) (lf 3277151) (lf 8456503350))) (node (node (node (lf 109960827576454) (lf 1117012562409160794) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638576050203) (lf 82470352060438) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616103) (lf 1035937874518523976)) (node (node (lf 3557007381) (lf 8191075019440519381000) (lf 3557007381) (lf 3557007381)) (node (lf 1646665) (lf 7010555472807673069606) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 1080980466318344220)) (node (node (lf 6375596055) (lf 666609716033650700) (lf 6375596055) (lf 6375596055)) (lf 14966972615) (lf 3408169) (lf 1026937269984591924)) (node (node (lf 10920940896786848202788) (lf 8191102047635353419796) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 6510288981) (lf 3482023) (lf 136347898544186)))) (node (node (node (node (lf 1106053) (lf 1080973870188331080) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 972858890352525332) (lf 4228243495) (lf 4228243495)) (lf 122060489244874) (lf 119856096296988)) (node (node (lf 1187975) (lf 1117019159881777254) (lf 1187975) (lf 1187975)) (node (lf 13624713411) (lf 6789149504627947126816) (lf 13624713411) (lf 13624713411)) (lf 7584161895) (lf 9060728928)) (node (node (lf 2214780949) (lf 6494019600652427411464) (lf 2214780949) (lf 2214780949)) (node (lf 57730333745161) (lf 7969786166841337839658) (lf 57730333745161) (lf 57730333745161)) (lf 13872496543862660726840) (lf 6442876972)) (node (node (lf 11476983971) (lf 7969732107153134878732) (lf 11476983971) (lf 11476983971)) (lf 14430134419) (lf 3547567) (lf 8456585268))) (node (node (node (lf 2483134469) (lf 1026937269984690260) (lf 2483134469) (lf 2483134469)) (node (lf 131953275027600) (lf 6494001593950499291158) (lf 131953275027600) (lf 131953275027600)) (lf 122609909481630) (lf 9060728884)) (node (node (lf 3288473613) (lf 7010429355525432049672) (lf 3288473613) (lf 3288473613)) (node (lf 117111747289283) (lf 6789149506826970382372) (lf 117111747289283) (lf 117111747289283)) (lf 69826572574767) (lf 109955995041820)) (node (node (lf 5973155849) (lf 882780299124572168) (lf 5973155849) (lf 5973155849)) (node (lf 927853687049044106) (lf 101162049732664) (lf 927853687049044106) (lf 927853687049044106)) (lf 3449251) (lf 1026938369496236076)) (node (node (lf 6912598055) (lf 675621313334919188) (lf 6912598055) (lf 6912598055)) (lf 52232775720983) (lf 3244369) (lf 117654187327542))) (node (node (node (lf 319495) (lf 1117010363385905238) (lf 319495) (lf 319495)) (node (lf 93696104703966975552176150) (lf 8191183113528157863958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1603338648727339076) (lf 119856096297018)) (node (node (lf 1812127763) (lf 5903651732698609958920) (lf 1812127763) (lf 1812127763)) (node (lf 56630687883331) (lf 855774096133701668) (lf 56630687883331) (lf 56630687883331)) (lf 16175186096) (lf 116553870163996)) (node (node (lf 15944730714125) (lf 5534689831825006821388) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436465223) (lf 972886377069412422) (lf 5436465223) (lf 5436465223)) (lf 3490073) (lf 116553870164020)) (node (node (lf 7046897703) (lf 6125057704176870785044) (lf 7046897703) (lf 7046897703)) (lf 9076798002144061571222) (lf 3375461) (lf 109957605818426))) (node (node (node (lf 352267) (lf 119855224012890) (lf 352267) (lf 352267)) (node (lf 12819218590) (lf 6051252716781923729434) (lf 12819218590) (lf 12819218590)) (lf 108203214782563847118798886) (lf 1035944471588290644)) (node (node (lf 10000416900) (lf 6493992579054663139336) (lf 10000416900) (lf 10000416900)) (node (lf 40136939708425) (lf 7010591501604692099110) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 1026938369496236060)) (node (node (lf 14966595743) (lf 8781316788803793485836) (lf 14966595743) (lf 14966595743)) (lf 62127843418185) (lf 3260715) (lf 981902372551442484)) (node (node (lf 90068884532267569981440010) (lf 6789194534027151147028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6510288969) (lf 3252619) (lf 918844283602698312)))) (node (node (node (node (lf 1597573) (lf 8855401037858544992332) (lf 1597573) (lf 1597573)) (node (lf 16040468655) (lf 6051252714582900473878) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 9328574516)) (node (node (lf 1302667) (lf 5682227753418909384712) (lf 1302667) (lf 1302667)) (node (lf 14161600707) (lf 7305703374689027883040) (lf 14161600707) (lf 14161600707)) (lf 8121032805) (lf 126452293746699)) (node (node (lf 2214780937) (lf 7453277314084833198088) (lf 2214780937) (lf 2214780937)) (node (lf 119310502109321) (lf 8191246178216592326704) (lf 119310502109321) (lf 119310502109321)) (lf 136905708208312) (lf 6442893356)) (node (node (lf 3557138469) (lf 8191120057635816423436) (lf 3557138469) (lf 3557138469)) (lf 1531272257522515988) (lf 3342661) (lf 6442926134))) (node (node (node (lf 10000343173) (lf 1117009263874277460) (lf 10000343173) (lf 10000343173)) (node (lf 12013813906) (lf 747680006884605974) (lf 12013813906) (lf 12013813906)) (lf 53332689952801) (lf 116557292929078)) (node (node (lf 5435957257) (lf 666607518621007880) (lf 5435957257) (lf 5435957257)) (node (lf 125908377215173) (lf 747687703466000420) (lf 125908377215173) (lf 125908377215173)) (lf 110620845065368920025317422) (lf 6442876956)) (node (node (lf 1269787) (lf 891787498379329544) (lf 1269787) (lf 1269787)) (node (lf 44535388921925) (lf 8191246185913173721150) (lf 44535388921925) (lf 44535388921925)) (lf 3244301) (lf 125351037239340)) (node (node (lf 1035923583015338118) (lf 6125012668180596998164) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311441748167) (lf 3391829) (lf 117656200593462))) (node (node (node (lf 1368199) (lf 1026938371241181270) (lf 1368199) (lf 1368199)) (node (lf 466999) (lf 8191210135125922136086) (lf 466999) (lf 466999)) (lf 125909316706469) (lf 136348770959418)) (node (node (lf 14161191059) (lf 693629116385280008) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768159698950) (lf 891802893152731172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974899) (lf 954873077803057180)) (node (node (lf 2214846491) (lf 6124985642184786214924) (lf 2214846491) (lf 2214846491)) (node (lf 6375989323) (lf 999910174930747466) (lf 6375989323) (lf 6375989323)) (lf 3277083) (lf 109957605818420)) (node (node (lf 7046832165) (lf 7231862348601457147924) (lf 7046832165) (lf 7046832165)) (lf 1777753) (lf 3506533) (lf 117654187327546))) (node (node (node (lf 1400971) (lf 1117018059967332448) (lf 1400971) (lf 1400971)) (node (lf 12819308705) (lf 6789149501329412243482) (lf 12819308705) (lf 12819308705)) (lf 131407143297191) (lf 117657073090646)) (node (node (lf 116558232961156) (lf 738665111048454152) (lf 116558232961156) (lf 116558232961156)) (node (lf 57730333745223) (lf 828753596270444582) (lf 57730333745223) (lf 57730333745223)) (lf 8523800663) (lf 119853210615836)) (node (node (lf 12819095703) (lf 6493929530858903093260) (lf 12819095703) (lf 12819095703)) (lf 101553901283135817486237712) (lf 3391797) (lf 1080981565829988404)) (node (node (lf 26941055131685) (lf 7231952420594004721684) (lf 26941055131685) (lf 26941055131685)) (lf 136903762043093) (lf 3219847) (lf 963880277863219272)))) (node (node (node (node (lf 1204363) (lf 1117004865827848268) (lf 1204363) (lf 1204363)) (node (lf 12819226791) (lf 7969714098252183502870) (lf 12819226791) (lf 12819226791)) (lf 69825364451415) (lf 116557292929076)) (node (node (lf 1695879) (lf 6493884492663606050824) (lf 1695879) (lf 1695879)) (node (lf 46734412161093) (lf 7305793446681575456800) (lf 46734412161093) (lf 46734412161093)) (lf 61030076604459) (lf 3624239132)) (node (node (lf 5972877321) (lf 7231952413996934955016) (lf 5972877321) (lf 5972877321)) (node (lf 118760746303624) (lf 8781623053369664536624) (lf 118760746303624) (lf 118760746303624)) (lf 1040497) (lf 6442926124)) (node (node (lf 11074289796) (lf 5903633724897170210836) (lf 11074289796) (lf 11074289796)) (lf 119311307415701) (lf 3260743) (lf 109959619084342))) (node (node (node (lf 11074117765) (lf 1117009264277127252) (lf 11074117765) (lf 11074117765)) (node (lf 1387137825643986964) (lf 8781397859094644441110) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6913040483) (lf 9060483126)) (node (node (lf 9731940489) (lf 6124994647185017716744) (lf 9731940489) (lf 9731940489)) (node (lf 8412670172896167502018) (lf 7969759141945038684196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407076245678) (lf 8456142876)) (node (node (lf 85232590957989897410068490) (lf 909801896888844296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1495239061920055308) (lf 891820485338775620) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3244303) (lf 125352782102572)) (node (node (lf 3288653861) (lf 6051252713483388846100) (lf 3288653861) (lf 3288653861)) (lf 119311441649815) (lf 3424599) (lf 126450683084854))) (node (node (node (lf 598025) (lf 1117010363788755030) (lf 598025) (lf 598025)) (node (lf 8120639541) (lf 882787997316579350) (lf 8120639541) (lf 8120639541)) (lf 125909249589412) (lf 981894678989979720)) (node (node (lf 12013756563) (lf 6789122469836043321352) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 999889284209819684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1666396739890462770) (lf 963886874261880860)) (node (node (lf 2080595991) (lf 7010429357724455305228) (lf 2080595991) (lf 2080595991)) (node (lf 7449862223) (lf 999917871512141912) (lf 7449862223) (lf 7449862223)) (lf 3277089) (lf 112158642372660)) (node (node (lf 3825606665) (lf 738671709728833556) (lf 3825606665) (lf 3825606665)) (lf 5973401673) (lf 3457387) (lf 131948912312378))) (node (node (node (lf 81000833945388945089052676) (lf 126452293746784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450145) (lf 882790196339834906) (lf 1450145) (lf 1450145)) (lf 1071983720075411622) (lf 117657073336406)) (node (node (lf 5838725143) (lf 6494001586253917896712) (lf 5838725143) (lf 5838725143)) (node (lf 57729796874309) (lf 8781478932684030279718) (lf 57729796874309) (lf 57729796874309)) (lf 7986667575) (lf 1080989262411497500)) (node (node (lf 10625756950164884652048) (lf 7969687071156861091852) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5839167571) (lf 3522869) (lf 125351037239348)) (node (node (lf 1351106279510458404) (lf 828743702276407316) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 136354006221012) (lf 9060122652) (lf 1026930672914923592))))))
set_option maxRecDepth 524288 in
private def p17684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311621f845087b30dfc1ec839698870e3420840f981a60502079c0f9002603ca34bc2b307511a261c383a085931a5c2908688857f0afc00b82c89883144c270845a987f15fc11c4c3d870e0e8a61dc387074d30e615d83a6986f0adc1c283a4986b0e141d14c338576117a618c2b708b130be2c985ac985b1124223802898570e1c2074c29843a309e0c481f0894711042514c258026067a611c28d06220b72610c0410109307e0b88b6b81b20502205c40b16d530760a0814501c2103a213c405084d306e238847509d90a66124826c852f0a6414b84ec827701bc106813a9833153c2e08408982f0d4429d4c15803e041a609c02301dd30460bc8106981f004c5ba4bfd80aa2ff2606c3f5070a064a605c43906e92fae14382d097d30cf403f4bc98a762fa25c5c28d05c92e1e1d5846305c917ee23485f7850e0b4a149c5ab06e90a46149829109d917d60b1853a8be716042ba45ed806e2dd22f4c03916e907b603781ec8a530d44294432b80e20caa2f3c043171517960358bea8bc7010c0cf45d386162e1a040c06b010104f6036813c827f01b409f42d380a20b4a194c07106510b4602882d085af014416b42d580a20b520d9c04f0365040e0268102864f01c4193407f80d601fa0f7c06f03dd173602a8bc88a9f17cc2a745bf8be616fa2d1c5f30ba514ee2fa853a8b1f17d42d1457f8b1e15fa2b5c58f0ad515462c785508b7317342dc455d8b9a15722efc5e70bbd17762f385dc8b53179c2d445d58bce17522f0c5fb0bd1176e2fd85da8b1b16342f245cb8b1a172a2d9c58d0b65165e2c685968b9317242f145c78bc2171a2afc5e10abd164e2fb859289bf17b426f45e98bd2137a136c26702c2083413641b580ae06d2604c50117552e6603b8b98865b01e4196408980e60222197c079065d0cc603c83308373015c0dc41b780ae06da0f8c07703e107ce03b81f283eb01dc0fa42df80b20b7a083c055020d043602a810c80cf014c033408580e60212041c0730105021e039808682170154085410980aa0422031c05300c52dae03a8b6a828701d40a1414180ea05020a3c075028d0b8602c82e085c7016417142dd80b20b72603c5010a252e0614a8b8096e300e45b841bd80ae06f25ddc0551775080610085738af6179c2b94c0587f2300e281851285cb0164172458b8b92162a2d3c58d0b4d154e2fa8552980300941634bff84422f025fec16b014d0186063805700c206d25e6c2f317991506029803900c5022e2a0808a97f700e45bb4bf980722e42030c01500c101a601d806897ef01bc5e34bf5875610c2195c28b06552fce2cd85a58bee16925f8c0770422029a5f7c0c903010cce03c833297db015c10980a68377015c0dd4beb805602025f4c5ab06ed15162a2808a88070e7c201432b893e0caa5e7c4370855158e5e782d48a7714ec0454529886e0dea006c00d0116158c2944be7842e12fa2f7c05502f20eec08445958bde16522d0c58d0b412ea65d48bd6977b06240cf453d8a7a022a09dc26701162ef409d442b81160dec215853a97cb085c26541ed84ce07b25f1c525100d2ec620c88788bf3015c5d845778bf215da5ecc05317b12f862d9858d0a712f4e03980c317a514b629685b2836b084c0da4bdf8af615a62f3856897bb024404e8bc89763084c5d847838a421e0a2a1c543011516de2fc85b697b708cc11d4bd9818e2f225ebc23304712f160608bc497ab0dac2164bd1817e2f425dbc091012e2eda2b0c5ef0ac12f1e026808b178e040a2c2c5fb0b0915de2bb82388a6b17dc29a4b7f89be2dfc2e74bd3807e020a2b6c5f70ad92f46039803501052f3e2d0852d811614b42a2453f8a7e022a5e6c08b05a614fc2cec5ef0b392f2e1d58426979300dc03045478bde151a5e3c5470bde14fa5e2c073176d2f0e10f8bc180ae06d22abc5e10aad2efe050809d176115562fb85548b3317d42cc4bbd8aaa158e2fb853c828b01d40a245498a9217842b14b7f8bf617a22b2c07916fd14ae29585649777034408341a98aca022c29585428343068400a81a897730c5c032414980ea03640a44bb7807a020a5dac091012609ba5d9c057043e2ec60c381b480cb014c0324baf802e009c0cf419385660e820c8c191032613b25d6c1b114712eae1fd8512975317c45d3c5f90aed2e96052842e97472e0c01445818bf616025d0c381072d17ae080824c8a9f17ac26f45318a62153a5cfc05f07be2322297c5bf081214bc2e045bd8b6a17ec2de455b8ab615e62f98578973b13fc1ee8b9b82020ed25ccc21903e12e5e1bf8394972b004c01282c0843701dc0c4821b03e12e4e1e383c301c52e4602980c700c10f4e14a83d2971f01e41b0829506652e365c6894305e624e25c6cb87128e0bdc49b4b8b81de008c0d24b89812a028c0c04b8786120bc449e4b8580b20b7c28282dc9707062c0c684ec970301641b082dc96ff0d8c1994b7d8a06109a5bdc0590a26140428182e496f3132c269821706d6029a1e7c4e109ce0f3a5bbc0c516eb014c03045c38bea170a5b9c0d101e12dc602980c700c52dbe1ba8b6d8b3210ae2fa85aa87a701e41b0832c879b0f4c27183cc884f10ac05184268ba317e42e84b6b81c2050a5b4c4e709c6120423d822103692d9e1c4838b005106f60c7821903792d9620c838308112d8e1b783731035) (ReplayFast.packedGroup 6 0x4544554a1b935e144a50aca39022e2a42509c231033610fc62284fd16fd282e08f8a2493cf279c33a83ef0cb9279e1ee83df0cc526ee02c8055070a0f424d7c09f013a140c21749ab961607445af46878c7e06c434349a58cf206c431d48c382322282095c10f1185049e093812b022e04844d44127824e271408e899e824f04440938a1a8a9306cc2a48102933b231c08788b2930f0274047818092fb11a4321491b80a625340e5891a91ef015c02a80530032003c4858a3b022203d44f348d58cfa148433a48b9974e08ea371c117024226ba348c2fb14cd1a3617d8a0a8d0b03ac45b4655801e006c0cf86548d03072c477467f93a2277c0f188a68cef015c0298c748cdb27d445581d113c116f66368bda876b0ed42de83948caf003c00d819e8cab015c02986550cae196655b81d111ed195e02b8053038a0774483465580ae014c4a38b0903862b6a329c1c903862b02328c1c3128d193e02c80570c9b1114240464b81d60f62324c0151781191e14382eb05a1187e01a861e8c8300ec5dc463986d20b7a31ac095012612fa196c28f065918c60c88bc08c57101c09f4625841606ca311c1650205187e05f80628c13182407380eb0dc5182635c80e90ecd17fe30f85ff01d6182230fc0e901ce187a310c03700c918761fd819289ab135426b8c7088a3066c11e857b0afa17542dc845109b20e5a302c44508b10ab615682b90051145e0098c00882b0104044413992022bc41778af2813311042288c3f0bb101d609c80751376195a03ac13900ee188c03a85150c621a6c04d8099012e140c280841516fa1934329826f0cb218e432a84bf096218f41228b3280eb01dc31181390c621a6c04d8099012e01d428b85010ca609bc32c8655097e12c430e4075827201dc03a86190c9901d61d581390ca218c403b869b0136025c046801100ea18841fd864f0852060403184190c6901d609c869b0c96181404b808d00e6007c0088075030203c4074899c8c3b29645288243147d181e0748c788273181c34680770c3204e2309c19908a904e609c86770a4219fa0a9c5010a2904e61d5815300ee1a6c04d8099012e008403a861d0852189428081b704de18e4315863d04d6261c09c86128c7b2c8452b8247160118e631c8681083a1a1231cc419083e1a4231ac101149e288409588ca8c5729ec50a824714f1189603b85148c4702640108bc08c3b0eac03b8515082b026c04b807900ea138c21784148c33140c28a44df89be16e41ca461788a218462ea857a8c1f08c4073823a8c1b08c411d460b937e05344aa407780ee1a34303c5250a3a1a42300c49508a11026192840882a71904290864680ef02640108bc10d36182c03b81530c02039c30b4601802202345ba86008c070fdc60146018c4201d407386190c4a04e43008101022a044431183f711a9180603a8a13117206c402f862b181218720a9c621002202345ba86030c0e300c30681010c1a183c04d80970c2210a41ee841914d101de305801f002203bc0468b7504a21a6c03b807502a6180c3028601046a08ec2ba85810c0e18d4601860c8c6b08d463e46078c42183c04d809707f60fdc303860d0852184402f81010832232a310c07900ea30520a9c153003e0044077809900422f040468b750d36188404b808d0ca206040be89c68c4325f40a9c60b003e004407782510d3601cc03b80750c62185c3108233047615f4298855d0c72054c0be864082a7054c09a813900be18f431a83fb187918e61eb811b187a054c09c863c8c17007c00880ef04a2182c32486310c06185c31c8233047615f42988c7b013200845e08c730c8118864d2899d04ee26aa305c60b01d2039c310460b8c0203ac30546498c92007c00880ef013200845e0869b012e023430581810cd931f627f8101134a0932336c08d00222dd44e3817d0cd9192600f801101de02640108bc1011a2dd4128869b012e01dc03a86490c0a180411a823b0aea15f42c085b918f6271c63e88a91142092413788ae98fb08d408b812d134a093426a8396938f2704452899f049207244e38275138531ee04680970301192600f801101de09444be8619046208ec2be85310b72025c046865103020f9c0be83d9026a272c326805f07f2192263bc17d139526764ce894f029a267a4d2c9a504ce26722f5c4ff0bd525f600f801101de025c046818118ee25f263cc37f07b60e5a4bec099012e09bc4be869098ef02640108bc118ed25f6135897c98e709441f3817d026a31cc4e04c77811a00445ba817d18eb27044528c7383a227321c0c38107ce03ac638c39718df08ec636c57f0b7530561c384128d37025c60a468d8d1a148434d45898bbe1622539c1991889261e342826b0c7925f6039807512fa31b44e3814f130d25f64be8a7293771494328497d937605444be4c6d829605344af4989829e2622635c06f040a150a634c187036d319e23682d498cb01c41ab853a98c7078c0ef8afc98c310cc212416d819205b40534c5f819205bc0534c5d86d20b8a0efc1df123a073457641df83c2071c0ef890c879b01541e64c5b8882114a62cc339066e258262bc969023e253a1e6c05907993156203832698a7010c07a4c5188ee06da066c0cd019e2542627c35d08ca0b4a626c0a5012a06dc00a806298970efc624c17101b20422623c0c30109)) (q (ReplayFast.packedGroup 6 0x231e02d8c628277058409d4653818a019a296c35118c100be017852c8c570734329416382c618aa459c35d18cd22c60588be882db08540b648a382de10ba0f6c20d03d914a605d852886570d541954655869a1952216c175085902b601680ac8bcb05ac08440ab81561792314c3f70c51102e0ba840a9133226447a81c9158922660df81c3122d225e1b383b918451a960c38bc08d2703ac63c460183361802348c4e30a251a362448a728d0b084c0dd4679891206640f48c450ba2159a33bc02300260692337c187037118960c286248bff0a9462d45d38bfe262453a42f985f22e321dac2f9128e174c4a542f985f20ed2333c8e9119a043c45b4665806e2dca32bc387082119561448337064d063e0c78b98890726ec0e48482885b0d8c206842c8b37166c34e819b0d49166e0cb81990d7110ae10380bd099210aa2c9c0410105023e17e833d006202c41a78287011e191c2cd859d0b2616bc15383e706e9023e17e833d006202c41ed83dd054e30bc1ba404980ce019404a801705b9007602a8053003a195c04788c7003a0122047c05505ea1a4200ec01d011e014c32a8111130e238a32ac10f011d0076047810f003a195a327c90d123a06fc47e401d85ea261c00e4643881a050a2ffc151029625fa241c1c3158502b60a880ad00fd100e28984e3074506be22c84e7074d023e04781af00b2014c20184831255100e201893505d2251a241c93705fe24f2201c2f309050dce28283d4835f100c1838301035e0dca296c1fd0101100e0d7808f00b217fc59d41af85f60bd41778b49011f023c00c800f035e0e7c07a41af880606bc34680531165100e0d7805305ea0bcc45b43798a5a0de20d7c05900a6100c0d78a008807100c04746158b7615fc120408f811e193c30a805900a6105c1e68055126e24e446284330c85193e17c80590769185602c805305f21852321c3af0ce918de308845485f30be417d82f516b118565c6894b00b2014c5c682f1128d100e1cf84028bff0c3459f408f811e003434585fd8a3a1a3a1dac3b506160c345a943b5969e0c3c5a841af91620c34502408f80a6023c0d788b3035e023c1da805300b224da241c2ed125d0ed60d783b488ff111422d443b89ce13841e844038032003c07a43b5811e014c1da83ef12850ed6029808f05ce0034201892f05da251a167c5210d3106be0d7808f05ce01641678373061e0c1c5a7800d00b2100c59d437380b22d42167c08f05de0bec5a482f905f606bc04782e7001a100c5ac41af811e1a340478059140103fe24184e108fd023e0478301061603fc173800d00b201540d7898714c2100c52d8117153d06be047830d01fe016402a81af022229920d7c0ff011e0c3402c8a04835b0e1461c408f80b203fc029809d011e10ec0c088e081ff003402982f305e20bd44a582e9126a0b9c0248403116e261c087801c81fb0a2c193409f813e229444a814d1145027e04f8899029e233a04fc1510296225a02ec19d08a9012602c805500a6233417988c4803b016402988e905e6238200dc05f09260b3449e400d9356195402c805700aa014c00c800f003a0fe41fd831d053a0dcc28880f50036012402e81e3001a28f202ec05700aa01744d18a2f02420a0450c405d80ae045c088867705022782024c05700a6006400780f50bfe22a200dc9ab003a0fe41fd805900a6195418e829d06e61444024805d0396071400c800f01ea0164029801b01fa027c45588b1114e09d423481a5115e193c1248642813f03f404f809d021e03fc217891a81ff027c04e8053050210bc47340fd8032003c07a805500a617fc450405d80aa014c00688cc8093006400780f500aa07440e4800d149a26cc14081211445003600c800f01ea01640298049001a2814088893c8093015c02989e902222432006c019001e03d4029801b001a193c0d28049116e23f408781bf11d20a0448e40498222070c4ef400d869e006400780f500a601244d28615020203fc07e85fd0c6e190c07581af035a0b3c45b80b700ba00321b9c9ab07ae015428a84ef0a0226bc33388f706e60ed42348a6d023a2cc21dac6430cde19e41bf810107690dce02a8053124a232c4a6824712f900764d586550cca24ec02a865705ea014c17988cd05d224d402b890d0a220074007801b06e6193c0d282c511fa0e7c0df88b7123a043c14088e886e7014c32b82f300ae0bd44868019001e1a1c30a83730d2606c4166863b07ee03d434286368d27015402988cd00ae243434986430492134c13a89288caf016402b805300be241449e81c50cae23ca49dc65500a614544d7866705ea0bcc4a6466780b201540298b29127604745314665935618cc02a8053138e015c30d82550cca28c451e88bf03c609ec51746658c360154029800f003606c433385010c9e19940d2819b145a074445e49c780ae01540298019001e040432e850307ee145432d861b01ea03ac50d89e91152078c08b89e10502271a50dc61b00a6003c00d81b10cce193c33281a50336229c0e889de93cf03ac1cd49ab943629e44f38057135529e64f3805314362522530c05900aa0bd453081171549279e02c80530a26140c18f89e6944b0ec451249bb9566075457446298a0626ea30ac615036218a252cc1bf03862462528ca2b11f2045c5434a3f839204a44e84a219182) (ReplayFast.packedGroup 6 0x22f245ccbd701dd1a6608b89b28d2b10140a1468b80be22da343c1790219048e091817b024e230c09541a7808e00a415881a68cfb115c0d3467b804e009411b82908233043c08c895c8b2f165c29c46758072067a339c0d117ba041a338c10d0216024400980628cd30d8414a82e48cc70774454465d85e2302a325c28f17311916068810a8c7f08840dd463b82ee0432317c0eb117118b6076860c8bc30d341bb41a7808e069a2daca5b073506460c881b888d70b9401381b888370d3c1d8864687b30d5414582d0859f0a1c1758393054d091608b8a2a81eb2f6c02bcc6d07b1003e2fe852511aa17f4007841b0c59003e007862f013a17f402c805700aa03d427f823102020074331800d083a19741fd867106fe03ac32589ad134616d42f0843d08d6120434a40f58bfa0b3c2fe82450019003e31785fd0032003c07a863b0c8a0fec00e865c8c5f0274317863f0a261a62317c5210bf902762fe85250139106e006841d0c5d02763318675001a26bc20d84e3013a104220dc5fd0cfa107420d86728cbb197420e86688c8b1a6420e867a8c7717f400682ce813b027400c8140848b18ec20e8644848709141218a3a8ceb140c335c63f0cc70b3c2fe463f8a4a17f2313c111021e23a21e6c3f9079917f631f85fd0d1600743318c050cea003402c805700aa04043138c0917561a1c55f83ad1469189e2fe868b003a198c60286750c7e040402b805500a60064007866b0c4e03d407589b3134607444504abf957e17f4345805700aa14043438a310a2228e255fc2570c7d02be15b8604805f02bc0174a3f838628fa530c21718bd0d1e53084ca80e701cc03c83469333138c27280e2810b02fc0424683888e0ac422c43e38d060f8a4cac04501e9237e224845a83ff07ac0ff412b824e237c09588ac931f263c587899903f62b1a4c7c98f03ee07f44ca498f931e07e455f4c7b80760192458c031116107d60c481f497cf13a40c58be698f3095c3e24bd7804630925afc04708b12cc659889cb116a045c4d84b3b836220c2598c8e51192048450f48e5821e0444472468396be0fb43414b1581222cc2448cb3b08251e761b382de8e8322443a047999732104a341c7990f360f943ce462b8d0623c43158aae83cf065c0f34b03832e2f5a494c0dd09d9224644881eb0fcd2446179830d12411fc631a84ce8d071a0c48844bf897e1342347cb1512520724581468383aa06fc480467d8d1e1a0c20c867c8f53249c58981c915f90f8e1f187a887cf0f9c3f8491195ca18ac48841df83be07940f081cf11fd035606a80d709d9184e3098ae503a22442608c23304621e5a309c1cb03c624021f5c3eb0ff914be27f8383064a107c297861287970f4460883ca97370a341704613883e0e0c5cd425f85461264309425b84be096c3a44c7589ba2ba262dcc5b047131ce15983408bff0a942eb85fe98e32f841ba4c6f905a319e11882550d25318e4c385fe98b7184462d4c61854a0a8c3f44b9f8116171c21044a989522e7c444423b84620954075823a88a312542284c4583361c4a61fc1111491211620d841d108930e60d88678985f2e9c2a644a7888613f4253846f836211ba243c487188930560ce8a6c98030fdc6034381846209541c04be981d629ca5f3c459008e067a3f8c3ef07ba1fc25f2c3eb07b61fda5dcc095085d2d9606e810a958b2b145b248f78a2a23dc28c4a758462065c53a4b9d870610645ce469381d61a4a5cfc4a710fd2e661b1832e971b14745bfc52510d12df6222845c93570b6c4d542c1802a009c1604b73845207fa1f1c7c507c61e725afc7a507d21e6a59dc363085d186e00e861a8f9313c427a84f30f912cce599877d08321de2599c41d08361dba598c09508512ca60528095045d2c86147832e9603138c1ce851295d3065c11c447d890211f41b482dc958b16fc2e04ab78c223112421c41b1085219e433852110e52ace012801701dd2a9620f841b109d2a7e02f813485ef0c2418182f71675212620f884894f714142764a79846229d61298238902320442908804937722344dd4a7398de0e6a41fc52510f1175e41f85d68cb7007432d4a6d846208e2531cbe509a529865f384d28e0b208c382469398de1a4a52dc5bb0aa204d2526c1010b76154409848e784a21452467c2530c291ce63a085210e71223629288ce8d6f1afc29086b690471494473423f846208fa3c7c81b0a42208a3c1c88d0a4221da3afc7830f1d1d763af85210eb9286e3c685210efd23d647a81f094131294265483f8b720e6a41bc8370a42149441f4a018a4a1d924e3c9c71122148444149c78a4a147444247058e0a148437d49bb8f2a14843c349ab8a0a11ea4d2c29506c20cba4c4c31900760c7a421c41d108520f606980ee906b20f428f8521106920f641e852710711e4e3c989890a3e147444349898f262224291888a8f271484293852511251e163c987850a3e1e223c9c5210a4e1e4a0d2c0170349261e2dc85d692ff0ad4302414982e205224bec5f112772e9c2db823b09ba0e5a49cc4450a0211ea254c4a9096221ea1dac101173d0be617c83b4924b148429287e691eb084447a491b8fc614743f046158c2a0e6a48bc5210ed923de28183fc91eb087426640f781a603da41bc8370a3a20e2473c51d0df9233e28e87889197272c50484371419))) (q (q (ReplayFast.packedGroup 6 0x22cc4b082e718f6323444a41ef875603644a88161078e0efc4b589690a3614b20f6c4b70219068e06d80d906be0d741ac896b12c625945c98668830b12dc0c28505021906164b780d912a205846498957009e01b406e80db0406032c0128013004613b422281f112b20614133853d03da07bc24f896517be022c2ab813f034610144aa8565033225ac28d87e48a7b01b410180cb0ade15b42ab853d027e0d741ac840512c62e3c4b2426d8a86162c1364479816e259a239c47308f213b2105cc9912a5080e10582031927008c5e04c7d85ea302c44a4a0783e22562105c95704162564101802303e123ae13a895a85130d4c4b28a07193e127c14488ea979f05745e74bf19906325405349a5848e0924649443192c610c4232896c8863258c143834f05ce0b4c2ce85af086214a2106c96112c60a1c1a7805100f20b9c05b84b706c626944b78c7d12a60c7402980c719062fb45f8821512ae25644af846d02b623b41064c7d896e076c064889517da255c0e68c7c934b0d8c25b821719060c72323c5a112c226944b1834f0836191c4a783ab075a1a1c4b54ca1989e25b24d2c2e7087202dc4b684c906fa0cd44d24c9f816e2594503834d06e932761b484b7042e01d46414c97896e080c1048c8312b531ae08d8952896f31ac4ab84b717d502de05b80bb192d2fae44a81d112d917ee1748bea81730b9c18b896d0bf6258205ac0b9016a325e4a981db112931ae04880a1178200540c38b75112a25540ee896c97fb0ecc16a4a8996ea22522fcc36905c905de0bb81088b1b0d8c4b545558bf225522a4c0c917f910c6261896c83b725b42a4895d03b610c22a4c96d17f625540eb828112b514b62968966896f255c4b68bcd1512256a218cbfb12a90336231821912b2084c4ad822112de01341018c6b0b92033425c84c512d9033605280a10a36325a004c21912b201bc109895b044225bc0268203014a028405e8353098e151429e858d0aaa12dc25c849f0a3625944b58431080a10344a880cd04ce04fa002c165009a0924001853f178e158400481b28007000c00285488ac70eac23182e705b6258c0288562993713244b349298212036c4944c99822e225264bc42f12d5325644a80c9022e254a649c95d192309d44af4c8f85aa323617d896c979f0d445e74c8b84ea2572644c0c5190f254c18a811b12d13216537895a9907014c06380a6954b1474552420d80de083429f4bdd869e0d341a8835312c625944b5896f00f219a43278bdd12b505e60bc810898170ba44b0803b181532061a9896e98ff031c4ad81d712d931f6140895c989f02f4264837a98170b9c0324bdf86a6259a5eec47717b7255c5e6c1cb12d92f261898062976725b4215c209098e02f41a7805105e6078c0e581d7112a255c4aa8bfb1766254c4af815b17b6313c1428007051610ac5e48965086e0cd45e64bdb83ae25540f1889517f6254c0e589571766257c0ad80bd04120d3c028859d0a7e01bc0c78958979b2e644b54b4f869e259a587c27712bd2bb64b68a89838a2fe44aa42d788da0a1c1ae82d6886710e42198a88933f20dc1dec9bb01da1c121dbc3bd076e13b24b8c11f025204b44cf470b8e721a8628e85250e7507ee0488b7483ef1a840fd81f712ed1a864b881f914511a7638586a101d61a72385c0e701d21c2a503caed140e0cec4b34aed867a0cdc4b24ac9869e10e4178837a957b005c16f4983808e0b1a478c3370bc2127c475c5ad0b4a0ca22f0c3370bc107960f28acb15fa070c49341e583ca07440e288f083cb2abc0ee890083b3076455e81e511d507660ec81db1219090e12882430c791ea637280eb0d75077e0ef86130f5123fe07580e90d7d1a065f381a0833b1d1c38b819d0f7919b654181d111b115ce0ee81c511b5049e3368127116e07244f4417f81be0502093c983039622a2091c17f024615cc340412382fe075c0ee81c511fd044e093812b0246229408988ba955b0bfc5a74a6f818e019a462c10f118926d600a8027058923561c28a7a8ba7174c46a431985ca0c62039c2bb00e5260e0e881e313c1239e28088e6930307ec0fc89d091df1394274847a867f01f419f460b8c1626d244fc98114de053c4df457383a2078c0ee8aac83ff2c0c2b981fe913b053c4c1489b913a23bc44d81f7113d23be0fc81fb11dd2b064aa844d12c11a0634088ea921f01440588bcc91db1674169489d913a23b40fe890e846f009c0128236957f14943a34a618efe066438747378336065c39b45778aee160a52dc5990b210b3e0838023036d00ce01982ce88df13f42374a3b8c7e1a1426641e797be079a2edc5db0ae9272e0cd8253046202624e0c03d011126f60628180936f0aec1d0464f86d629820bfc64f02fe07240e18ac882ff2af40ea8aec810b10dc0bf4035806a02124d7c045074125ee135823504d110261c1840883c3034c06b841083a705440a5897a838f074c0f081c7162606fc57e41e183c2075c0e28ae483c32b040e58aae83a7074c0f081db039e2ab20e9c1c70382074c576462b83be18aa0e3cac9157a071c565478b8f16255a4d6c01700c523564b489bd029a272a3c5c9b7029a270238cc19703321e2a383c7070e92065c38c47078336066438348c3918604b408b8a48918723544604245918604b412248d582362462461c8f90236) (ReplayFast.packedGroup 6 0xe40324019869e0ba42fb400b83b6254c1a7836b12d6302c21b8ca08013256c0db818703ae2552002c15d18c9000e004896301ba2544001835b06aa25ac2168964800700144b780b512ae000c4b58019003e002c4a981db0c9e22540e4895a801701bc0818479016a255c0048963009e253c02682030026056408b853f112a046c2ce80b8800b013c4a7801300e2256c0028953022e2e4444a400580e2256c005804f129e02d44ab8479040600244b1846d000a0462038c0b517b501be00580b512ae00244b1804f129e080c23c806f12de11b4002895f042a0362037c00b016a255c027894f0406032c111821d12be25640b2824917ed002e23c804f129e02d44ab800b02b205944a9895f03b622540e4827912b5002e027894f016a255c005824712ba01bc4af8bcd11d5002e1d58003001625aa037c04f129e0eac05a8957000625ac124800b80de002c4b7836b016a058a005c06f016a255c0048963009e253c026820308da01c429f859d0ac2002a038c00312d603744a88019003e12dc038896506c6103458a80a680df01bc4ad8093016a255c00981a280df02d44ab800912c6013c4a7804d0406085c108896f12b211b403781a90c4902d6001896b009e253c0268203096e324c0528219043e084c110895912be256c4b7806f02ca02d42a285a701c62fd4066895303b6225413b8463009e253c0268c930426256c05a820304322564037821f12be059429f859d0012323c4b140cd992609dc10c895900de080c109895b016a013c4a7821f12be05940098117019a22542b1806481c703744a8800912c61014206832b12c903861b1840d0851000e011800312ae2f0c4af800312ae07bc4ad80b5009e253c0b38009082e03744a880e1004606e45e083730199000e027894f0006092409b895e800700244b180e312de11b4027894f02ce0ecc10180cb08f2000c5e34137979a256c027894f048e322a071cbcd12b6013c4a781670012258c1d982030196085c23c8103178e038c1248953023309e44af4103804601bc50340e3979a256c23c804f129e059c00489630766080c0658bc702da046205cc9690172019206ec0e312be03744ad8137096e09ba071c0dd12b6038c4ab804f129e092408140dd81ba25bc027894f0032007c25b821708f22fc406e896f009e253c0af806d0012258c026820306960d941b5854512ca25ac4b385a105160ecc63e82d0820704dc05a8023027e040c503413f80122d3c4b14137816a03744b780e312ae013c4a7815f0012258c06584b7044608744af89590492099c0f68103027e0d6c2028bd512d5036606c895a81bb11e4071895701ba013c4a780e312ae269409b416d8492324209bc00912c60d74027894f02be080c036804d0a8a16842a1852b01c6255c236800b83662f34005818312b60b4c4aa82e700be2dc444a40e381c609da081c04f129e01b40af8203009a09b2071c04f001204dc07182211925038e4cc88ef08f6139c071400982da255c027894f0206091c4ae824912be0024105416d8012225401181b5030900260b684630206013c4a7802303b6254c0ac833312be09244ab829917820b6c004896686670a64027894f02da006400f84b705b232244b680a7042a087c4ad82d78396255a14cc01300c905b6012816d05be013c4a7829905ae225214cc103009e253c08e811712ba254c13b895704922c3a13bc023037105b6081804f129e004c01180a5012a06dc4ab8249048e257c4ae816d00c6082e13b820a82db253c16b8bea8207013c4a7804d0406032c012810306960d9c1b0836912d625944b3896f02ce01c405b8545178e16cc1d583af12d205b417082e7062225844b684c30bc105b6081836712d6013c4a7834b02ce259c05b80cb04060d844b28071178e01342a285b30a8617241b4896f012a004c23182d900c622544b6830d09860dec20e84b88207259c012810305ba013c4a7816d12d60ee44b482990666225214cc1db18d505b605b802502060b7c23182dd071e0eac027894f0406032c0b38351178e01b4001895112ae037c239410382da22541ac8957020606160c2895a8207008c081821305310d665f5816d82da152c2d982e703b60c4c18a895312ce25844b48439193e191c4ad8103193a3202199c04f0772315a0b6c35912be013c4a78019003e0b5c44a811712a625b40b6833286b3013c4a780cb0032188c1d582d7112a045c4a9896712da2f74081833383c6256a16bc1db190d040e027894f009a080c065802505ae084c10a821112ae257c4ac816500de040c23c853e85af013c4a78019003e12dc5f8429997be31444b741ef8426324a081c5470ac2040c5c3862483db15642c582988347072454440dd979a256a027c04f01ba256c109895715da2faa06ec0dd112a06160f1896c81bb013c0498c0e81b32ecc4b3404f809e257c6498957179a256c5768895039a322a027c0d912a2032c0118185009e155c0d1836b06ca03744b541a39926058e4ab801f12da058625b81cb03a2256c641889481bb25940b18267140d022e2088332809f061423c80d912a205846498957009e01b406e80db0406022c0d1896b12ce0d3c1a6896312ca0f1c60d866883470d444b3418588f225bc06c895102c2324c4ab804f00da080c0c281a3011614fc2e3859d03da0eac0f7896305ae)) (q (ReplayFast.packedGroup 6 0x226c4c7811f00f5033e06784050279152e1d98a388a8f040450f447988f2295a2a1c1d51211150623c8a548a7f08d41198746835f0aec0d7453d8362124c486452d8a2614ae270845c8a37138461844f1897206e2262c5f3049d12e6224818708b512de28e883e89531cdc53044a5894a182a253c4c309922c7a252c89f02a2052c4bc4431966610c43bd44a18a3a1aa224fc51d0e75125e1768aac89172d2c5a982e916b10d7619e803105d20a1c00c8a5b0551001621b800485ab0d7416a4081869a0ce41ba8be1010111ee1d883af162d11e623c83b3075e2cd223ccb3707622ce21bdc353098e0dea23bc11f152111ce254888088db0d94197406d80da17d2002c34d01760014149444f82e605fa21dc79b0f7e0b343d744318f12107c3b8442d909221e21e7cba90a1d0dde1bb83ce8857066462244299302000a212cb5b098a2c62206c0fd17e60f6209fc2a50bae04fa1a2c3ad075e294a1a0c3450b260d021c5c38b01dd0f9e4db84e718650f461f78a9e87971bf41f286e88737046c450438f91fe1ba4073876c86ef1e7421d437381ce03a43a743618b7a2e821afc7df09161f6a1acc9cd114a078c4e14357939a189c5114099846602621aac3bb183e310a0bbc0db02ed0d2e0a384128667148442f432b8a421fea18dc35b17f90b5e0e482d681fb0d5407e4079869e17ea038c07900e106360c6867c85b30fd461b42d7844a231a169c11511c90b260218ba2853303bc07980450d11060e27084e90305087e10f81ba852f18742718baa851308b426942858a0224e4326847f04421a9213bc32117160c7a066c16f019909b611a85ea84d30aec3024247892606c4583422381da0e6a10ec2b508b107de1f38be50fe60f7c413407b80f607dc4ba421997ae314a10bc44514f508561e880d10795084e39085210e450836080824e82630404098420b891e129a101c19b09122adc12041fd951e28c408b890083df159c0f441ed869e0dda0b2c031054e165c03f416382ca058a0f2c3bb1891076e283879283b30eec34341cf856a11820a3c141028e05d4207407b80f607dc51381fd1481073614b82dc83831ea407480e70ed106ce076861483530f4c18d41a386ae31520c2c4a10b1209a20a1c0d3028504c60738255026230bc3064183852e0b820b6c525103905960f281cf03b1058e0f281d9039a070447e415f82be058c46e81c31519058e0ea81bf11b5057e54288d903922a0a09bc525026e143a0abc15702be19b40b084370cb1058655d81d111f5057e2b981dd038a242c21b890682af055c5458adf086e2b6a0abc15702be070c54984371619057e47484371299055e3288b08827f0a94227413789e221a204cc19b013104ae16d864c8233046407480eb0d79046637380e70ed5040e08186e101ce1d8a081c0e901d61ad2071c70101ce1e42070c41910b90376432884510e103660b489bc819b2e2421740b983d625ea05bcbf909a5029e24b887880df03cc09540538176305a005c4370849002614682dc8007000c44a896d03c6256c4b68003112a07440ee855512ad000e03784630172000c05b895a8007259c05c806f08c600244b1800312de25b403a8053096e0d3c1798bdb0442029c1b2800b12ca16bc14588ec817325b404980c712b602e44ab81d70d4a255205cc96d012a024c03a816080df25b403a806f12ae02e4049809502c102e6004896312da01bc4ab8469000625bc03a81db12a6014c25b80b917b6256c10b807112ce029c4b2834f05e60dac145896b05a62db429440b98012258c4b6806f12ae11a405b8c9b12b502de0048963000625bc4b6807503b6254c02984b7042e01c44b380a712ca02dc1a782f306d60a2c4b582d3086e16742d7837518b202d601d8b7480df000c31f896e801300240378c7f12a901be037896d000625bc64e895b0012024c63482d680df25b4001896f193a256c23b82d68013000c4b78c9d12b60da44b6807500a612dc053822105ad000e4b6807500a6000c004846308ce11944ab8963037a25644b380b706a6130c05a89550072061c634802901260a14146829500de25844b282e711e102d663f896d0012118c232896312ce119c4ab81bd12b201d40ed8953096e01bc1738313062a25844b4843905120d845f681d712b501be0318c4d157900264b3800912c625b4215895b14de01bc4b4800912c625b4215895b05e6130c05b81db12a60c5c4b08019086216744b585af041a02e2037c0b5059200244b1896d05e6130c05b835d00a201d40ed8953159216bc2d9859d05a60b5414583ab075a25944b5806f06c6325c2a240b58012258c4b6842b12b6031c17984c3016e0d74252807503b6254c25b80ff17da02d40668961062e25a456485af0b3a0b4c16a828b075a16344b240cd8012258c25280ff016a25b403a84b70856256c0638bed05e6130c05b81db12a60064218859d12d616bc1b180b98bc2259205ac96d08563212004c96d016a02541b0896712ca00244ad80b905b22dc40348961068631645be8ac105fe1faa05cc0b512da259c26181db12a60d9c4b58437141221ea004c0b5044a0254052896d0396075c4ab895500120b642a040b592da02d44ad81cb03ae255c4aa81870ce902d603a84b7018e2fb4576895680e30d9410b8c8280df254c25b815d02ae25ac0708950809f) (ReplayFast.packedGroup 6 0x2b621e5c3870c8d0e2e0c9838b0d2d069601381a4873313d42fd42938b1e0a4a182c0a706090e26152839880e70aec039436584a6183a14dc365053504261c48108872b146c5d5438181762f3a19fc34f0b150a6614c8c3c86170fa41ca43058a3a14943c487c71396221202ec61100b90a2615282a10fe9020605880808447277c4fa81d5116d021e1318305044612f418281db08fe237c0dc82230512147404388130dd21cb4185883a85130c14500822384460f941eb8381060a0a2405385070a3a0f8c01a833f07950e56076839484470e04144847f014e088c14e8460872b13544be850e8447088c2f8850f09ae13cc30d86c884472e9c2db8223072a31d434f4381957e0a2644684f503b6029c144850f0be22e9c316882285130f94053828908c23084411833f8a3a1cec40e807d032e2642185c1b1032e01f44c5430589220c14130c26104b22afa182c3810a4a0c141f98720860b0e04053847f111a14242928197060a20043cd81b114ea08c42bd85770ad2093c08f81e8860b1474292881d07022234053851d0a4a141c2fe819714ea15ec2b485a90e0a11fc18281e9036221fa182c30506160cfa1c0c6a108fe029c44685250702143c2f88ba714ea17f21c0c4f309ea1efa197cab3065d021e0438635070119ee0b18b91038d05860b081dd038a242a33ac64117a20d22336c483120a06fc48a44bd8a4a1e9218cc0370631125e0d881eb15c5122e371899c85fb0acc1a441b7814a06da17bcc5d09950bc6049809509790bae17e82f705d62d241788b3e85fb122c24b8b4505e62cf2175c2fd05d62d421b8cb6306e119ae5d8886a82db1e3c28e816c8ccf148443e4647912210421f0c51d07c10b161628302894f31843f942c58c8e0b12187ca0f094e252a0e9c30f0ccd027e0e9809e8cbb29440e18a148ca324640e5890886af101c4a0430f86ae048434c43038cba19441878303061224ba32cc6591199197e45381bf11511976328865d060a0bf44a3465d926a0c2c5a4465b94d2044450646518ca2196c17f83011295196e4a1830716b10dc640687ed06e220120e9c4a50386074a32cca670602297a20bc659120101ce1d08073082d0be65cd82f8825f18a4141411d823a2be408f8a30823b04bc08e8a3888cf147c414446588ca119c2348b2c88cb2bcc2328afe8cb32bcc17a8af68caf1fbc29087e88ca32d2c5a2830d1261150e2a18a5911f20724563454395d6150c55c464f808a0b12326cadd163607544a445618c9a07242b0464d93ca044451c463d822e28c22c4c5891011090e121863d149e092457d4647851a0be2319c025002e03c2314c09301420602313c60b0a3e149c40344c78c4e131c18682ff123d131e4938301164910962128b61163a131c5ac460b8c52200a070c60b124e2cbc17a8b2a81bb038406e436d86da208206ec84d1112107c06e40e1908a038406e46298a42203a313cb2f12460c1c591461d870e187414784128a1730f42858c3a8c4b13641cc461d870e1e6432b460f833629b22f5c44511a916f60dc801500c912de073824086f703a407586ae86ef11141bb40bd817a0dea005c35100150a6e273829a869702ec1a540858176021212ac4b70f0505ce12a860e828b05cc0a2458b80d6243a029c15d00a5002e0ae800a85370a6c045434b869e1972042c15d01090cbe1a5832f014603e42de450d808a0b1a285c2b30801129e0888a6a884b129c21244a18462186a248c2b708c110b6421842c83a71e2c0e9889d14e10c765c7831c807f00fc2f540a7814e124215cc0430051029e2c580a7015e181423f829d057206540cf81870256142c28682590942147438944a18942147439644a1894208c430e450d8a3a1c72285c5070a1a096428e850b137629d42be85b90c4a1ba45cb86f48c4b06cc41b450d8a3a143428587ab0d9a06cc3a6412b8a0a04aa311c0f313a51876285861b81da29ca305c91112460bec593458b893a162a2fec51d0bf714943e345f78a421e6a0bcc0d102f1175e22b85d686332dd404a83188beb1114326828d08f917ce15d8458845f0284048822e8bc317842cb44918a3a1494248887e8bd7020c5e987f08bc317e426545d7873a13b22e3c4e90b8d17260278c7b08c1171e5f3845a86ef111c1bb4035882a00d419043d5870a0f52216c42d10c116f632b836306970e1c1a580d30825169e29284a88b4302445dc40a78a3a14940534597863e164e4c48b7487e326bc1d143e187c20fc4428458d9022162e28e8be28b1314843ff413182fa0f74098429983c20a62251c1eb094515ce0b5810c8adf0914206c40d150e047c50b440d848a2362161c407081908de33d82c2839b08dc0e642c9836227a2006c00d059115b60068c2c834f00340d34567801a193a156c00d055915960068c5e899f00345bc4029801a00a220bc00d16cd0f360068b688703021c06184ce84db160413642af8c221a32153cb4d1686101c53f40898112105401e83a682130abc1d0409d81a2042202acc6d00a9016614382a680ab08c411e401d95ba25240e18b0a801f278445581c313a100363358565003a016402a85fd001a003c04e8417079a0f5432d86330c360e341c0865e8acb18a400745638912284a2b0cc3f13e5156645f81bf1179155e0af88c3025a046c12281bf117d15560e18a2e827b)))) (q (q (q (ReplayFast.packedGroup 6 0x24040648666800b2bec0238af3000e264c0178a8f018a0324002802b15e90016062890101922b940028af706a20c24054804d06ea16b43158535015607e4338404d95ee025419a833d16422bc2017c06b00a22bdc184802f0702013448080c700962b92017c00515ee0d44184804d1202031c572820515c20ebc2d785ad0b3a169429a802f15ea0a2c19c83d903460c9c1d98a77080a0524518402f95ee024c029802f184e2aba029c335067a11b41478af0809b016c005c17b01221942002c05115ee0d4418480a915fe013457280c9018e2a3c480800b15ea0a2c19c8375000a16bc2d6806d0b4a0ca2005caff009a2b94063890101922a3c028830915ee024402980bd0a5216bc2d5806d0b8612d400581fd02420eac33540bd809a2b940648a8f02ba031c4808af706a20c240548095095a12bc00c8af100da16bc2e2837508460cd4202832c80db0c24048859d05aa0c6c1d58a31024219aa029ca8f15fe01ac57b83090702130c57e404d80d6014457b8351061202a40488209017a16ac29d806d02ce29dc5b58a30800f011c579800715f5012e2648afc800f030c5728af706a20c2433980c1151e02fc0288af706a20c2405485af0b561674026805300da001c0fe8a7705a20eac62440478096011c4c9804d817e030c5728209040a2bfc5708c290c55011e57d8af706a2011c29c85b3075e2b9406480c7151e0134480404795f6012c0238af5052a02341038901018e03145728a8f0412081457f8ae108da0cd45c7802f015a2abc4f181e103120ae2103c04715ea081c57280c9151e0136026812113c5081e14a820915fe11b419a8227015505160968af8809b2a3c02d80910289011e57b8351012201342d685a50a6a011c57280c30192031c4c98a8f12020ce405689e3028b04b40fe8af9077e0272023caf7040e08241028aef15fe2b8410d8993067200bc5578189028a2bc402382d7120203141e98659151d051632a8405080e051453b43d3812a0234146831300520b7c5c2847101a9086e57080bf12022bf40ee821b155d01361848af701520dd419c8993018619cc572404b95ee2bec1a88309009a264c05f80c301822b94339890100962a3c57b8351015216ac036812d03fa29dc6258af8875f0c243398af6809b2bdc57d8351061202a404a806b0a9228c402681670a7615142d585cb06ea0cd419e833915e22bd41e9840508420eac1d78c2315f1152604a8093011a198454780c50a920202339cc4f15f902063338900805724040158ae515ee0c24049808103f218ac6138ae08cc301ac57b8afb06a219841d5867300a6012c0fd89008ce70c2457b80a9012a16ac1ba833d06722bc457a8c2317022be4189812d1201198657d815d00d62bdc1a883090152198429d8b9f0b5610141ba833506721a3a330c30900962404330831506f32be4092867313c50c2657b837915f20c2457e464393c6034c57a437995ee02543218afd061a0bfc4808af1018e02fc0628c23112e2b944c98a8f07560efc57d84c9086e0574518804d0cfa2bdc1a8806b01520de45cf833506721014347c3d315e919f61038bb515dd190e1738af7082e2bcc1748c7b15e1034e0a68a7701a6190a338cc2915c119b604e8a3082f307f409083bb02f2278a335c09d13c5199e16b8ae48cb302b44f14651951e24040fe81211776278a312c4b917fd096e182825a897b039c0b9817d0979150622985b90c490dee1bd86af01d21d521bdc37b01ce1b5a23cc4790a850d161a28540898b0e7c4ca402582020b9c262858b17360b84012810b0cb1131653285730c8a19c45538a05024224f2259c01518250ca62598328883f107c38c819b0e21107e38c873c87070e0c20f8c1888fb08c40d884c514e90886222850108fa1a94052822105ba24e20f3c48f045206c40f38a74830b09ac0c2464781d617fa2bcc6470ff115c60cd8b730ae215e42d18ae909b61802323c5210fed07fe0cb81fe8c7317f43e6462d81e6044a308cb650821183e58283af146917ee34785fb03c6074457345fb9226072c48145db818e0a0a282c1fb07f2019c03280910026041a241c3bf021511ee39581970ecd10b623d842d10ad0b6e31c84ca839b073416e420b8416176c306421585b6141410a4019867a2dbc00c41ed85d207b223dc42d0cd507ee085810d002607ea1d6cb1b08f6292c1d68a4488f311e424185fb037e19b41d888be8bf723cc1d888bc8907120c0ea81c914490e6e0948a3f023e268a169cb3112e20e6c169812511750e6e4b8839b114915562aa8a45148e25dc0478a428b532b7458d81bf1615155608d85fa88f316a41d88a290aaa23021a2c34508f117ee54c8985152a023c54b45578aae150a2b0cc4702450be617c830282c3058456f894d03862c32144c80905121fba187c127061e158408a81291182072c45f45618ac21942187c30f022a04a446645d18d220e922d4c66d1585163e4e488e3022228722c5c2e305c202544d64577810e0aec230435b95e60d6c57d451b89262d4a279c4f30a35156e15e84608a37098c63c44f38a421494279450997ae15b227acc790a4213ce12e87948307060c5cd845889af14843c644bd8ab60552243c19b03321c22219c521071d0fce3ef851f0fc50fa62e8848686e3318c1c4436d86e2221c1b6880c87cb199c44743e38866) (ReplayFast.packedGroup 6 0x30c443b40a987ea0fec290885f07f61064290878f081217042df8b9d0f99027646288e0804b0b34012408d808622e2045cb5f08b50216223845e8103062447a407f88561cfc0cb878c80f3107c565407191322ad2036c25700da09743a3406d8a4209743a6406b8a3e1eda02cc0e901ce1d0a029c51f0eed01460d88000809b16d409f81dd0bfd01162738457074d00ce0198728803f110c258801e806720dc3d28033105e01143f984990eca272c41940458eca00cc41781991072301441387a509fe095c0808a79046215d42c0824d04d61f52019c765106e00cc02288370fe6124c0258830808b20dc02588370f4a29d42bd856904a6065c4188b3b008a07a402f87f280971404603844508fe011c1428baf0d020edc110403988ee236a019cc05104e00cc277850110621e9401c876480673014413851504a2011c41884fb0065011e289860506220a12019c76500661e92022cc05104e13fc01cc2530067040423e4031983e1a1c3084019869e0062017c1990e1900b62d3841e803f07ac11a8184801b134c5b8845a8017132c1b58153068d001e5e883428003000457b400581e603bc06b83a08003001c5e88005151e00040c0816b1462001c4808111178a278a003c00b15e2001c518800d014600b4480811d0222278c1cf801f051a0c443278b8505be111406a84c4803f264c0028a8f001a05a453b816f15f62bcc0168417000e28c41d9801f15ea002c5788901023a04444f1839f008a028c078863301ae022a016c00b15e2000405a401f86720b0a006c005151e00040c04007800a2a3c2b98005151e05ac0058af10002041c5dd801313c6001c1df8af902522f24480400793260014547816b001a041c00f800701622bcc0288005151e05ac5dd89e3183e29dc0a781070196008c13c8aef02762b8410881f0801b2bf4000800b15e202d4309400b8002002c173830100ce2402005c00b000a09fc547400b8102264c0068011002600e401b8aaf13c62bf4226800b038e0cf4018802d005e2bcc2ca831505560e4c57c402f800a2a3c29b88b1029e036453b402d867a00c40028a8f05960a1c1ae82a908ca16442b3859915f601e41d983ab0bca28c2015c54d0269001e1a9835115fe159c57d40058002001448080071462043c2f689e2801b00045ba400795fa001c00289010056003457b402b800a0de4480400d817631241d58171189619040f28af315e22bec1ad82ed00f210dc2ce85af189e14a41ba8ae509860cdc57f807115e9001e00289010002001c4f1812515f2303c3208af114ee278c2f78afb00160c5457b8af30216052c1d580790b3e157c042400b8002019a003c005120200042e6400582f6016c090812d03fa278c57c80d10906016c0bd812d15f204844f181fd01a202cc579800514ee03cc1c8839f15e204e414380ef007a264c0a68165067a2bda002c05b02f6307c0fe40018122002c0008993017e1942000c00515f6002c5478af7086e0d4418480a9001a0dd42d8855f010a001c4f1800b151e0004048814d0065003657b833d001a2bc2003caf7000a2bec0058a8f086e0d4418480a9005a05440038af1001a31c403f400d80022bdc04a833506720cb457a400b818a03240ef4001800a000427584110002037c0488140800f0cf463888b0800b002c0038a8f0002024405f8993000a05340bf8a76800b00345788af7017e264c0008005000e2a3c01788b10a66154c0158177089e2c5451880cf14ed00ae0638007050500360038a8f001a240401d80bf132600ac57c8047062e225c00084e909ca0c2457e84810db218d42324047829a054453b89e3073e03da017c15b02b22bbc0bb8a308057001c5478005000213a42728091023624a4518400d80b6002e0038005000213a42728091125207f2003c005012a228a002cbb5012a024c0468005151e03142b28080800b05ec00285db1201001601781448003001c57c8001120200144c980c1025a2a3a002c0011202001c57c800515ee02440058af1023a04a404789e315e60f1c04e400b811a0254002809300162a3c2b280011202001c57c8091023a04a44f1809d01a20f241e28291001a18aa005c00b0003001c57c800506122bdc0548091017e03144c98a8f08720004578833d005605440a689e314ee034c0a18af5080a0d341498654805702fc4c98af700022bc419e800715f203145478439018e2b9418480a9116214e42d9804b06f900060008af3018e2b94002830915ee025414683130f3a0b741e18afd183613240354001817e264c0038af9000a2bdc0158af100020cd419c864b15e9000657b834f018a2a3c05f8993000e2be4002830901220d2c2d785ad0b3a169429a80ad13c6011c00082d107560ec43364047817e264c0628a8f015a278c054809100fe01340a684050067050c53b402b818a2a3c05f899306122bdc19e8031069616bc2ce8595083601640198a31072219944f14007800a2bdc054800715e6011c4c9802b018e03145728a8f00a62bc419e803115fa13240f685af0b5a16742d2853500f201341d58405162901ae268860a80a71904015c005012a024c046890100562a3c2b28666805705ec015404d81520244056807f01fa190a023c005017e0304015402f877618f2015ca8f02f22402003c00507721684002c00515f62bdc21b8a8f018a)) (q (ReplayFast.packedGroup 6 0x2dc04f82d300b6020c28c825102be00d405b809f05a6016c06c816501ce06c437786790d4503660948166813f18ec6248645021615cc0fd80230372027c36886b30d8a1bc437786f50362066c1358ab0816f144c270845b01520e54079800f006a057c5eb810b016e037c5fd805302760364073816b02b2123c40b40d98d8a1a8c06c86f282d7039c001815900fa123c39940df8a32057c5eb810b0cde02a41ca80f301bd02de28c815f17ae042c33780a9072a03cc05b80df81be044614082d281bf03cc187400f8152003c01ec0df0a25003e0d0803502be02a428c8251001e016c041814d0d2e044414084d3007a01ac42c8853038210a42b841118152003c088814d81e600dc1c541118152057c28c8251001e016c041812903f61a5c088806b09a6031c0a641118382059a041c7450eea1c3461c8772801f146412880a902be00d4041800f050204440b882b30641044662486450d0e027c0ab86ec801f1464128815f006a020c08886450ae6003a088c51904a2057c01a808304fa155a041c63f037a06e433781bb0d0a132c00a80230126042c5ba813d007b1cc4088870c806b02a401a803d037206ec00a8093010500d628984e1043a00d201ecbd1007a179c33b8bd302be0106085830e807b2f440af80a9008205ac0b88697007a0e2a0b8c51901e604561698281022905ae085810d00260244041404197a205ac020856082d72f4419080a882d30a04091415f980a02a202cc0590d8603ac355400f801e057a0b3c9bf13ba046c4d041658e8a039c362415d98f618841d4412583360a9411e857b0afa17542a0400f8a8604940074115822a150a094c19b025102a6601857905f231ec2c582ea80d7044403587b501522152035c0d900d5044639987150e5e123c0884159941e26cc08d89cc822306c411884fd087e066c30085cf0bb216042b5857f049e07a4088823e82a306944c18320829f024c04a822d097d05362318b75002e17820a5cb7504ed04be10f81bb0d0a04ba0a4c1b104a600020a2c52100fd050e17082e3004e06da09fc52110b504ee42d851f10b1014e02987788273148400f4129832e1cba08ac00f073604a408a8558801f003c32f81d50392273a094c39b144104762aa8a9b1492043c4f940398072286207ec0fd023a2a340eb8a92823b07140df8a9c81fb2a1454181cb151500863d0811d0f7a00843cd819b01f904761ca879b0a26180c27085010f5e10ec22c87bf07be2e6c28d40fd854203f424c84890f361efc0108c0700660f5c32387c081fb11542ec857f0d8e097425b4021803e112c38b819d060a1f14604825d0f7e1a342ec857f0482039c3634011804200440cf40f9857606bc1f38043000903de292801a81e3148400d40ef887e0d940cd84890c2d001600283a88097111402540ed8a4e00ca06fc4e10439036612981e681af036c08540d580b61972069c2e70589033e2fb879e819314843cf40c38fe614843fa40c1861600ca025c5010bea117200fc01f0f0222343c38c070e8e012c0198c0118121dc402387570efe12a40d0805f0932040447e85051459012e00d853f0e8e1d7c00f87810e1e07ac446878700961dc41bf84ff008e1dfc220854f0b0e25ec3c440478a0211fc02380bf975e0302025c7470ebe007c3c0870f003622343c38c050eae1e2405c85870b46097c025877e803f1d7c38787890e8e007c00d40b385ce124c02f85c91219015612981fe804b187c63d834880370fcc48d80250ea2006c602805518121f5c3ee87d9006603240cd80eb06fe0dc43e8402580361f6c48d8c0501661f5c019837f0f2e1d4448d8563019e1f6200dc91b0196006c02a87da80371f3c249846307e6030c06580250f9e017c00d85c9017e23f2061c751032a030c06587cf08fe124c3ed40c3804a00cc36980ed01961f3c06185c90d15030e07980259236009406586030d060304059402581961f7c01287510186301c3ed40258f9e1f7c24d80cb07ee1f5c02f8025088a17cc3cb87d102020dbc4a3850514cd00963e783f70049032e06580c90fb1032e3a887970f9e1f643e882a10932066c31b83648187030c06580cf8f2e094c0d884fd08c630443eb8101049e160c3178033072a00943e740cb8f2e180c01980eb04a6082c3ee40258166032c3ed8797004a1f5a059c7970fb6033c05987d8819f1f6c3cb83950c061f3c0c187d7059a28ec12340cb8fb61f7c1af8485091a1f843ec83950f9d0326064875080a301b402840c98f2e0c143f08c1104a6032c3e784990191032e60282970fae1a4c01940c98f2e272c3ee40c38a461f8202acc0708fe1814142819506220a34060860300a90306110847e80371f6c3eb87cf0b920bdc00d40bf980a1f3c02f804f032a1e5c02a87db0cde14f202ac79700da300c1eb80330c0a0a743a880eb00aa279a05ec19b07d102ce3a8871f01530abc1b2408987f602a443383fb0e0a0fec1fa808905fa142c055cbb701f20f2a044c9bb01ce1ce41c380890f1e01f4197800281530fec05480bd0f0e0fd41fd80a9017a31cc44180ab109e0c8c44584f701660e0a05ecc7306460fd41fd8521017a217c5628b9c817b14841fd87cc81530fec05489c6817701f425e40ad81ce1bea054c3f507f60f5c054881b109e02b43e240b384661f82056c52f111502ae1fd843d0882) (ReplayFast.packedGroup 6 0x13c4059404181d624ea01dc3ef10d100de1f58be8806b019c0638b13012601940278015159606fc5e08000800f007c60880068063015c1204021832e080200ec48b0b1d003e1828254800f08e400f4005980e003c00383ab004200740638b75002e001459482e4800b003c0028007010600740638593006100760078005000e020c018803516ea007400b807313110076003803516ea00540dc8017001e001404185e9016a17b401085a9075607ec5e8801d0bf200da00ec5a9013e016c50183b3003900de1d586690a261094271840f01b900d60078007000a020c01083ab018a168417880f3084a046450888cb08e500c61d581fb17a231ec032862100ce013c5378653009200542d0811d00e206e404f81bf0a96183a010c0070042019c53787f08043001c0a78b75002e003c1d585e0800f146400783ab000e00140108037006200d40a88041063e0c84146850d022900d61d581f7057e0c0c2c4860b092a00d45a540318d0a18fc01881b9002a034c18f860b03ee109201bc00f075600ec01b8031063d00de00783ab004200ec0358037024501ae59482768083003c1d5810d014609da01dc0370a32003c1d58007000a14b45ca82c1132a042c0dc8114806f001400783ab0cde2f5c085803a8043003c002802118820eac0138a3b01e600da013cbd7021500860028007001e0eac0108517021626540358027008101ae00380050042003c1d58517132a042c1638015008306e401b403b98a600da010c321000a001c007830303420eac0fb8589090e2b441448521094d00160108b01000a02341d14037811e1462010c0050a26174427084590bcd001601085d1004200ec01b800480770084230806b001e0eac3228041053200ec06a856e80d714642598ab3001e0eac32282810c522e245e08c0705ca11e201dc00f0756007c21883dd14d20404355817d155601ac05440218a3209ec0108513160214040dc84b3074500c660380308043048c00783ab17a207ec63d8313007602d4603839516ee024c04880c7037603f40dd8041000e003c137834503e602dc04f80df003e006c010826b020201ec39d40df886a0f8a05bc4a902fa166a04fc5a914560ecc56a40418d22027c00383a10c3a010204fc40b07e220f41d1408f85a60a04187405b80b207040d88101147228d45198973011e28da01ec1c50cc500c60dd80a508d500764d381bf1345001e018809f00622f4400783ab003a1a1c01e801f07ba02dc003809102ea17a405a8b750ba60054603852d0d5606e435d805b1759001e00e8031001e0eac2d0842f016a0d8c00340b782de26f2018c00f0756146400e8687006209f41694031806203e40794031807a007c00783ab003a1a1c01e80310a421c4a018c1a1001e0f7401881450add00c628c8281178a150c0c7813c803b007400783ab006200f400f829901e602da06cc69d0332182205bc00f0a320f7413e8071083a0e3c63b86be8153003c28c801f07ba0eac14084310c9900760078519007a007c1ee83ab003a191407984b30bc60f9c04f80a9050218a45e0854281530f742b7859b0e0e05f42a3409f829a188200ec00f007a007c1ee83ab003a07ec035843100e32834534810f155501ae0078519003e0f741d582810c522fec5bb84310c9216a200ec00f0a3200f400f83dd0756007403582d302121a5c1d4828117120b7415d8431075a06844a481d515b90076085810d00462f5c050843117820072035c0f3001e007c1ee83ab0862196c04f40419796003a01ec04100d600f40d0406b8082301c038806b001e0eac62080a9016e132c11685970bc20da400b814a816f14643428275001e03541d5822f021a020c4ee8acd157228ac1248058815301c403584d3001e020c05b81970d3a27cc0eb8a0e808301c4035800f075607dc02080a9180e03644ee805903820dec16681b115aa050c55c40d9832e1a744f981d5037e22d42de89e481ab166c38381310e6d02de4ee8ac70d3a08a408c40a984f61462020c00f075614645eb804f0216044400783ab180e19bc0278bd70081027e45a88c902020162041c3db07ba00ca039c36716f501c6079806b880612cc035807300860f9a035c4030966003c1d5864500d6057408485e700e215bc0cb8707076a084a038c00f07561464140862917122f0416e847880d71a440c9405d8262319c019405b820203ec3838a51150e17b408781a11362277408087068073017460a400f980e003a01ac51f0511003e05b81a1016e003c01a815f0a32094404f80d901ca00e437887750f662054429860d033615f42ae805b092a21640a787310bda01f4122815480b71464128815f00721ecc3ba80d901ca1bc4306857d0aba15ec2ea80b710a6066c0078815096606e40798ab3015200d404f8455053a1a2418c8245035210340aa8281067601c201cc0d901ca02dc0af851904a2020c01c82030f6100e6041851901b202dc0af8251007217b45ec8093012a12fc03540398362146406c84b30372057c01a80b7013e016c0b4803880b7091402d8909023622fa041c15f0a3200d412880b7013e036425981b90e8a06c4041405b80b6075406f85430502035206fc11f025a28641408a2e81071dcc017808314162ae206cc51904fa057c01a80b7013e0364378877510a6039c0cd816681b31464128815f006a))) (q (q (ReplayFast.packedGroup 6 0x139c1d280450052003a04fc045056e043a04bc0450966178c248810e80f30044060405581422e92022c0d50089009e013805500f2006a022c045016a025a03ec70b0e0a01f40b64097813e08644cf806d0e16271c0fa809713d9027e4dd809f032e1c2a04fc06d106e0ef43114097818a07ac07840218042034a047c14701bd01a603481110242248a034c125124d00de06f8b99006d013606e8216806b1104152804c8053180c0148255013e042430182650c0600a404780290c0600d2023ca8116ba101c5aa40298c06099404f860309e603440d680290192011c4fd4029813e1a0c01484610c0a11641a384e10892026c04a80a305b6133c1ea8c25020d00a604f860301a200a403484d318f609945f7811280d303bc1e08029020e036c2eb847f057a298c26982cf04f619ea014c0ef057a1a0c068809f0c060e1404b8069078204142b6802908b6062c2764069812201a4269826504fe044a077cc3501a30234068809f08c20e7c1bb845a81a31a6c068855b0ada116a021c0f10085027e07782d91862027c24840ef87ea30d4096860301cb032c12a89bb01ca14840778054825b0fd41c28214818f24fc2038944808f011c29380c681070c9404140e581de18e203dc0e50d3a08a403d8a9c825725341ab88d6819f033c5518aa90222238a067c0cf023a048447440cf91c20454553409d822a048404e408796020ac415b82850c06140416e85f5014a18c2022c0870a420112053c0cf014d049608e8b2e807f2a940138419007d001e174800682430bcc003411f85de001a08ec2f5000d046e1808006822b0c34003411185f6001a087c493000d042624c800682070bfc00340f985da001a07bc307000d039e166800681c7126c00340e1880a0cc201bc411006d037e209803681bb0e3401b40d589821e4a007c00f07fd0266036809880330ba400c40d380da2c0a058c25d08a1006605880188113229c0e889ce801f003c04440cf801e0cca01ac00f0069011e00780468107003c04140cb801e0f92064c00f06d9031e00780e2818b003c3a040a7801e213a043c00f110d015600787c4808b003c4494043801e1f9a01fc00f10bd009e007888a80230e1c01b400f801e004402a8073010e0adc03a8459008a0adc22c80430a11004628e85070f26003c01f84450022181414e8027135618940954027814e098c28383e1004e17c429288370b6e2e5c428403f818a003c283803f0f25031600780870cde07d4292801b018a147443f40c5814e141c24f85fd092e271a01fc03f0021030e61d80368183103c01b40bf970230ac21640bd853e001a05cc0e90c0e0f6c526408981121002059c8d1080e24b2056c3730d9e03ac35640ab89fe0832047c25b09e901ce159807318760bf460680aa80e701cc159831d18e501ce5e882fc80df066c23d405f898e001a02dc4b9033d01560ed801184c2001c00880a70a0e14944dd80c11045009e28e83990a1d004600782610b8e015423f8605014e00445eb81a7030e17ac2fa84cb08ea001c269827b004d01560078577014e06543e48261000e134c112808f07da006c00f851d0f8e1cec02a8884801f141c007405780be001a01dc2a3000d00de5c688670076001c00283d700ae0fdc01b806f003e1bdc3dc8033020608ec118806d0af615f430d85dd0b720a74151839710c2136400588650c0a126c02d886280df148401b405b895611ba02bc05b00ae00da02dc03b000e1dbc3d688410dd605cc0be80e700da15f429883d080af148401d8007000a0f5c00f86f70f72039c0368173020215f4298805f026500ee00283fb07f201cc02b803b00b601ba039c139007501be290884080b7148402d403f839e25fc15a803f0691014601980eb003d001e2c6800701661622012c0eb119d001e2c68005000e0fdc03780510336112c056837b01e601cc32b80b906aa00940d088a713a6268413d827d022e0d6205cc06f015a16340cd82410afa16e400283d701862e84195803a80e701cc061400780a2066c225857900de02b405c88070f36001c065857504d609b205cc0c90262148436d40ad91ce1632037c06f0b1a02b4059c00b0c4d02b6028858901de033a03cc06d160615d42c280b880df202c290880080a304e43ac4047815a007a01ac1a100f1009e01a80e0801702d40058051180a01bc013804680df134c028839504fe011c5fc806d04f601ba023c4d300a20e5422d84e10a2a0a04128800508c20c5c14e8c05008e28ec1eb8157003e00cc6088be880a3134c13d84d304e602cc06785c9045614540a981bb02c6014428180270152202c400841d048502ce05a80b30b9201b400283f7008e0bdc07040b584f6134a059c4d304f623da054c13f109502161588084813f11242f1408f911a0f3c07b4083903e1c940f587d280f727d4090891c80e70a940cd806d024a136c26e8453130e0e22038c5210d7d01ae293874a80b7319c3dc40578f461b8402e882480772dfc4398037800a1df43dd8b7f10e600dc3fe83f907f631bc42340378f7600dc439849d0076015c09b85f1174e1df453a873480af00dc43982590f7500de03682e70efa016c02b87bb04620014302847f053a02fc1fb80371059016e43584990efa1eec4e5886e80af017c02b886b10da1eec3be82530362124c05e819b03dd015e3dd886d0362) (ReplayFast.packedGroup 6 0x24079802313f200140078007002e0eac07d83b313fa168406689c50c5a0c5c2f4802900590006006806d000a002407980270002007400b837f07ae0e5c2dd8551075626a4099810b03862f5c4e94027801e04ba011c00d000a003c00480f300da001c18a88ad13fe078c0e889ef0d0a000200ec01700da0024079801f006600744fe841d0dd204c43d5401d8012003c079806d0066005c1d58055019a06ec4e2817d0069005e00680170012008c415801d00da03cc00f8727032e274c0d0800b08cd005e00f80eb001a00dc00b800f004e3014054806d001203cc00f802b0a2a27fc270848f043a1ed442687330176205a015c00d004e3014036800901e600ac00f4037801a009c602806d001203cc00f800b0057068409489d2802f00340078027180a02a4036800901e6005c379800b0dde12244ff4017801a009c602851f0de9001e0158c7b00ce01944fb89fb012a005c00382df13f100d6007801f00121b0c0a486e4805f003400f8231001200141eb8a73106900b605b89d28057015c4564029801a14ac28a4027801a002447b401f80561d74006801f0052009c3c24029803e002448b800d0ebe1104014800507ae0dfc15281390e9a13fc26f82350ea500a6006806d003e00240158029000a0f5c3b0875b005a002c3b9875f0d6603a40be8034805b00a4029402b801a00a4004802f005603cc0168a1b0016073c33780370ec21acc3bb80a90e8a03a424782c8806f007c0148009006e1ac43b4876b0e8605f4247810103622a4c2b98a3c806f007c038806d003e05f405c806a805b00ac036801f005e00a4004897f0ee61d9c35c802d0e9100be3c2800909a6007c079806d122e01c422581a1005205f40748037005e274c14089be806f05f429080b90e9900b60be80b880570034014800907fa0012014c029001a01b4002801f001230141eb805702721db435f838f007605f42da4029801a1e140058a1a804f002c26b40238c320032010c03d01110076004801580a200242194013801209c413d827d0026005402c80ad0036007403d8118803b0034005838f034203641358ace8037003407181090232002c304401584e209ec13e8013001203cc1ac801d099a005400d805702fa22dc07186d4802b003413d800901e609f400e84cd04e2001400983fd04a20f5c010802300ae005445b801f0066075c08780e302120d84453887b10ea1a04026402380ae22dc45780e30d9609ac381401582fa273445281151391004e006800901e6301400980150046006c0be83588047005403a800901e6049c01080230446078c0eb88a6804719bc0d08bd7030e0ab43024021824e063c4fa88ab13e227ac0ee826713a226e45eb8bbf028100761ac81270c4a068405b867e802b00241288014802709440048013002b0164056869d046a0e3c27c826b0bf606ac1258583174e034c09c40138012094400986b7001203cc12882310c1a15d42c080150dbe02ac0d58126802b0034128860d0afa16e42ba858104620024079800507ae13541cb837f0da2049c0d5824b04d61bd2009c6c30d561b0436380f50d890026006802b000a00842888015073a0fec014801d1892076406b810b021a008c0098bd7014202440518bc10096002427680ff046e0a6c1a0401d801a005400283fb004231ec288839d003a0a043148075005a009a00ec00d0056005400280210a2200341fd8c7b073e0e74014801d1846225c04d80a5006e074c0848087017d00de016863102c100760068c7b050a033c0d080b700ae074c00e809d114d00ae0068021000a0fec00a8c7b0a220e7403b81910056048c016cbd71706069a015c27b00430034002801507f601b463d800d002a00141fd802902a601a45cd8020802b003400283fb005200ac30f862100ca019c53786530092013c06180150026024c04880950d2a2f041d384e7079a117425f80fd016e129401680e302121bfa016cad315b6001c56b402b801a00141fd802b0a2201b402f402b801a00141fd851504fa00fc01480370056028c5c0836700f23074016403f805219145b283a6806f0734015c02b006e00fc5a44037806e03dc07c8936805700ac08a8103024224aa015c02b126a001c49e403f96a2047c4a34037925e297408b8aa0805b00b401b803f008203dc06388d280832d042038a7c807f045408180b2806f00dc08a8103126500de4a280f7168d00b609582a70236011a015c11b023a2cfa013c63102450086490806916560454593401181d60104015400f82a600363c9800d008a003c1348073138e095408489bb0132010a007c00f005a0954385816d137601b44e38027124a034c11981eb0af6316c01085df0676128a007c00d008a11fc05780290102181420a84450116016c5eb85f50996138c25d8b21011e00fc213800e801b003404680e5008a00a4248801108020f9a008c0e5008a1244014808505c2003406589c1014e039c38589bb032e01f44c6400f80fa271c4cb80831335003600680e50f260114007809f056e0af422d8449029e23d40318010801b1e4c0728045001e027c15b82bd031a2ef400680118f26039400784d3008a06bc3418097002200dc13f827b183e044a04bc9c7008a00a404b409f808a06bc341802908c2030c04089c7012f038401f842716ae020c588400f8196011404b809f08b2)) (q (ReplayFast.packedGroup 4 0x213402e87c2802300340078c05000e007c00487030f96017442e400f801a001c00f800507ae0044005800f0036007435386cb032e009200ec00d000e0004128801f000a0f5c30d81b30462065c38d401b801a0024003800102320014128801f07ae1b9c3d3817300ae15f4298801c801f00340038011001600240008119000a094400f83d7003609042be8531001e1b9c02b801d826a05f4019400f80ae00340048007000200440058119003e094400d82410afa02f4298800d0012001c000800b0232094400283d7001e206409a817d0db9006e14e8011032a1182008c00d0002094400f800507ae006c00e8057016e004200dc0210342002407980150036040c4ed401583420024079801513bd0086006800103420024079800504a2007c01180290c8226d401089df00b2182401c869c8043009c00480f3003600840f181b513a100a600480f313ae006c5694027801203cc453801b11f9008e006800104a2007c00283d70e0e0074250859a800f002400380ec803b007c004806e800f0034000800901e6149c28f84c1000a094400f83d700a21f1c6338231005e2144058829d180a21e4003804f08c1003e0068005001e000200bc0eb003d003e33a8012800f038c02b88b68003003c00480010382007c02c802702910006000800d00da) (q (ReplayFast.packedGroup 3 0x60068001001201640018251003e00141eb8615004d000e00180210031000e0068019000e006c0058001002601845fc82750502003c002831517a2301400480f3003e004400b8129000627544ed89cf13b200544df815b041e11a4143833e80330034003801b0016004c0308bf9001e001418a8bd1001203cc00f80510e6e000c4ed89cf13b2005423480188023003400d800b0a420072003c0070a420042003c4d3000d00462698010804f00cc010c521001a003c0048033180a007c3d586e9026220aa009c013000100760008251003e00241c7807f0061006e00385210021001e006800f180a001c00f80090df2) (ReplayFast.packedGroup 1 0x48027001a006c003801f0002000c00283d700490006000801b000f0034001800b0045))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17684 : (runProg 6 (evenMask 217) (s17684,get4 s17684 0) p17684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h94 h96 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s17684 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5688 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7153 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2293 u76 76) u112 112),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z270,(R (R Z5847 u112 112) u117 117),Z270,Z270⟩,⟨(R u96 Z1649 96),(R (R Z7390 u104 104) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2663 u116 116),(R Z4624 u112 112)⟩,⟨⟨(R u12 Z503 12),Z6808,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1831,Z7602,Z1831,Z1831⟩,(R u121 Z3046 121),(R Z5054 u78 78)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z6932,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,(R u57 Z2089 57),Z3572,(R (R Z5398 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1174 71),Z7199,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2423,(R Z4276 u90 90)⟩,⟨⟨(R u71 Z330 71),Z6731,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1724,(R Z7463 u104 104),Z1724,Z1724⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R u12 Z557 12),Z6841,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1870 u104 104) u116 116),Z7738,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5251 u86 86) u112 112)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z7039,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,(R (R Z2183 u110 110) u122 122),Z3651,(R (R Z5457 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5789 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7227,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u57 Z2512 57),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u71 Z362 71),Z6753,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1760,Z7512,Z1760,Z1760⟩,Z2878,(R (R (R Z4952 u78 78) u91 91) u93 93)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z6872 u116 116),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7803 u104 104),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3386,(R (R Z5312 u86 86) u127 127)⟩,⟨⟨(R u20 Z972 20),Z7069,(R u20 Z972 20),(R u20 Z972 20)⟩,Z2225,Z3737,(R (R (R Z5490 u91 91) u112 112) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5817 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u12 Z1410 12),Z7274,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4485 u112 112)⟩,⟨⟨(R u65 Z431 65),Z6786,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,Z7568,Z1815,Z1815⟩,(R u121 Z2955 121),(R Z5013 u78 78)⟩,⟨⟨(R u7 Z719 7),Z6893,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2016 71),(R Z7851 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501,(R Z5373 u90 90)⟩,⟨⟨(R u20 Z988 20),Z7096,(R u20 Z988 20),(R u20 Z988 20)⟩,(R u12 Z2252 12),Z3823,(R (R Z5570 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5697 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R Z7163 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2316 u46 46) u61 61),(R Z4082 u78 78)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5851 u112 112) u127 127),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u1 Z1666 1),Z7408,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2670 20),(R Z4655 u112 112)⟩,⟨⟨(R Z541 u76 76),Z6814,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1835,(R (R Z7625 u104 104) u116 116),Z1835,Z1835⟩,(R u64 Z3077 64),(R (R Z5196 u86 86) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6942,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2117 121),Z3594,(R (R (R Z5402 u90 90) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1195 20),Z7204,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R Z2449 u112 112),(R Z4294 u90 90)⟩,⟨⟨Z334,Z6735,Z334,Z334⟩,⟨Z1735,(R (R Z7481 u104 104) u116 116),Z1735,Z1735⟩,Z2827,(R (R (R Z4936 u78 78) u86 86) u127 127)⟩,⟨⟨(R u12 Z561 12),(R Z6854 u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1894,Z7751,Z1894,Z1894⟩,Z3319,(R (R Z5270 u86 86) u112 112)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z7043,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,(R (R Z2188 u110 110) u122 122),Z3675,(R Z5471 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5796 u112 112),Z88,Z88⟩,⟨Z1358,Z7244,Z1358,Z1358⟩,(R u121 Z2542 121),(R Z4376 u93 93)⟩,⟨⟨(R u71 Z368 71),Z6760,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1764,(R Z7520 u116 116),Z1764,Z1764⟩,Z2897,(R (R Z4961 u78 78) u91 91)⟩,⟨⟨(R Z651 u93 93),Z6878,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z7810 u104 104) u116 116),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3427,(R (R Z5321 u90 90) u91 91)⟩,⟨⟨(R u20 Z976 20),(R Z7077 u104 104),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2234,Z3756,(R (R Z5502 u91 91) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5822 u112 112) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7287,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2623,(R Z4510 u127 127)⟩,⟨⟨(R u12 Z453 12),(R Z6791 u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1819,Z7581,Z1819,Z1819⟩,(R u121 Z2962 121),(R (R Z5020 u78 78) u127 127)⟩,⟨⟨(R u71 Z733 71),Z6897,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2022 71),Z3512,(R Z5377 u90 90)⟩,⟨⟨(R u20 Z994 20),(R Z7105 u116 116),(R u20 Z994 20),(R u20 Z994 20)⟩,Z2256,Z3833,(R Z5656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5707 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1158 71),Z7169,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u71 Z320 71),(R (R Z5871 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),Z7419,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u20 Z2675 20),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u12 Z548 12),Z6829,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1846,(R Z7685 u116 116),Z1846,Z1846⟩,Z3107,(R (R Z5206 u86 86) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z6957 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2136,Z3632,(R Z5415 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5769 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),Z7217,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2453 u127 127),(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R u7 Z338 7),Z6741,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1746,Z7492,Z1746,Z1746⟩,Z2836,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨(R u12 Z569 12),Z6859,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1922 u117 117),(R Z7766 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3337,(R Z5280 u86 86)⟩,⟨⟨(R u20 Z926 20),Z7049,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2198,Z3692,(R Z5475 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5801 u112 112) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1394,Z7256,Z1394,Z1394⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u65 Z415 65),Z6771,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,Z7542,Z1787,Z1787⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4970 u78 78) u93 93)⟩,⟨⟨Z663,Z6885,Z663,Z663⟩,⟨(R u7 Z1986 7),(R (R Z7825 u104 104) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3439,(R (R (R Z5333 u90 90) u93 93) u112 112)⟩,⟨⟨(R u20 Z980 20),Z7084,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2239,Z3776,(R (R Z5535 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5836 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z7294,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,Z2651,(R Z4586 u127 127)⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z6796,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1823,Z7589,Z1823,Z1823⟩,(R u57 Z3019 57),(R Z5024 u78 78)⟩,⟨⟨(R u71 Z742 71),Z6903,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2044,Z3530,(R (R Z5383 u90 90) u112 112)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),Z7119,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R u12 Z2261 12),Z3859,Z5663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5735 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1167 71),Z7189,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2402,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u71 Z325 71),Z6716,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1701 65),(R Z7439 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u20 Z2682 20),(R Z4730 u127 127)⟩,⟨⟨(R u12 Z552 12),Z6835,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7723 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z5216 u86 86) u91 91)⟩,⟨⟨(R u20 Z877 20),Z6988,(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z2161 u46 46) u58 58),Z3642,(R Z5444 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5773 u112 112) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7223,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2472,(R Z4332 u91 91)⟩,⟨⟨(R u7 Z342 7),Z6748,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1754,Z7497,Z1754,Z1754⟩,Z2850,(R (R Z4946 u78 78) u90 90)⟩,⟨⟨Z609,Z6865,Z609,Z609⟩,⟨Z1928,Z7791,Z1928,Z1928⟩,Z3380,(R (R Z5296 u86 86) u112 112)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z7057,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2220,Z3713,(R (R Z5481 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1403 20),Z7264,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u65 Z424 65),Z6779,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1797,(R Z7558 u104 104),Z1797,Z1797⟩,(R u57 Z2945 57),(R Z4997 u78 78)⟩,⟨⟨(R u7 Z710 7),Z6889,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1993 7),(R (R Z7844 u104 104) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3447,(R (R Z5362 u90 90) u127 127)⟩,⟨⟨(R u20 Z984 20),Z7088,(R u20 Z984 20),(R u20 Z984 20)⟩,Z2243,Z3783,(R (R Z5566 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5842 u112 112) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1640 96),Z7329,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2659,Z4602⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z6802,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1827,Z7593,Z1827,Z1827⟩,(R u57 Z3031 57),(R (R Z5039 u78 78) u112 112)⟩,⟨⟨(R u71 Z749 71),Z6918,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2054,Z3566,(R (R Z5389 u90 90) u127 127)⟩,⟨⟨Z1079,Z7130,Z1079,Z1079⟩,Z2276,Z3875,(R Z5679 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5690 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,Z7154,Z1129,Z1129⟩,(R (R Z2294 u76 76) u112 112),(R (R Z4064 u78 78) u91 91)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5848 u112 112) u117 117),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7398,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R Z2664 u116 116),(R Z4646 u127 127)⟩,⟨⟨Z519,Z6809,Z519,Z519⟩,⟨Z1832,(R Z7603 u116 116),Z1832,Z1832⟩,(R u121 Z3047 121),(R (R Z5055 u78 78) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6933,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2095 57),Z3574,(R (R (R Z5399 u90 90) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5752 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z7200 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2425,(R Z4280 u90 90)⟩,⟨⟨(R u71 Z331 71),Z6732,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1726,(R Z7469 u104 104),Z1726,Z1726⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4928 u78 78) u86 86)⟩,⟨⟨(R u12 Z558 12),(R Z6843 u104 104),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1871,(R Z7743 u104 104),Z1871,Z1871⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z5257 u86 86) u127 127)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z7040,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R (R Z2185 u110 110) u122 122),Z3661,(R Z5465 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5790,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1346,Z7240,Z1346,Z1346⟩,(R u57 Z2518 57),(R Z4350 u91 91)⟩,⟨⟨(R u71 Z363 71),Z6754,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1761,Z7515,Z1761,Z1761⟩,Z2884,(R (R Z4956 u78 78) u91 91)⟩,⟨⟨(R Z647 u78 78),(R Z6874 u104 104),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7806 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3388,(R (R Z5317 u90 90) u91 91)⟩,⟨⟨(R u20 Z973 20),Z7071,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2226,Z3750,(R (R Z5491 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5818 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z7275,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,Z2613,(R Z4486 u112 112)⟩,⟨⟨Z436,(R Z6788 u104 104),Z436,Z436⟩,⟨Z1816,(R Z7576 u116 116),Z1816,Z1816⟩,(R u121 Z2956 121),(R Z5015 u78 78)⟩,⟨⟨(R u7 Z720 7),Z6894,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2018 71),Z3503,(R Z5374 u90 90)⟩,⟨⟨(R u20 Z989 20),Z7097,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2253,Z3824,(R (R (R Z5571 u93 93) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5701 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R (R Z7165 u104 104) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2334,(R Z4084 u78 78)⟩,⟨⟨(R u7 Z317 7),(R (R Z5852 u112 112) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1672 1),(R Z7409 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2671,(R Z4666 u112 112)⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z6815,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1836,Z7627,Z1836,Z1836⟩,(R u64 Z3088 64),(R (R Z5198 u86 86) u90 90)⟩,⟨⟨(R u65 Z845 65),Z6946,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2119 121),Z3611,(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5760 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1217 96),Z7211,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R Z2450 u112 112) u127 127),(R Z4296 u90 90)⟩,⟨⟨(R u7 Z335 7),Z6737,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1738,Z7483,Z1738,Z1738⟩,Z2830,(R (R (R Z4937 u78 78) u90 90) u91 91)⟩,⟨⟨(R u12 Z563 12),Z6856,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1897,(R Z7752 u116 116),Z1897,Z1897⟩,Z3326,(R Z5271 u86 86)⟩,⟨⟨Z917,Z7044,Z917,Z917⟩,Z2189,Z3689,(R (R Z5472 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5797 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1363,Z7245,Z1363,Z1363⟩,Z2560,(R Z4384 u93 93)⟩,⟨⟨Z387,Z6761,Z387,Z387⟩,⟨Z1765,(R Z7529 u116 116),Z1765,Z1765⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R Z4963 u78 78) u91 91)⟩,⟨⟨Z653,(R Z6879 u116 116),Z653,Z653⟩,⟨Z1977,(R Z7813 u116 116),Z1977,Z1977⟩,Z3430,(R (R Z5324 u90 90) u91 91)⟩,⟨⟨(R u20 Z977 20),Z7078,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2236,Z3757,(R (R Z5507 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5827 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1566,(R Z7288 u116 116),Z1566,Z1566⟩,Z2629,(R Z4562 u112 112)⟩,⟨⟨(R u12 Z456 12),Z6793,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1820,Z7584,Z1820,Z1820⟩,(R u121 Z2963 121),(R Z5021 u78 78)⟩,⟨⟨(R u71 Z736 71),Z6898,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2023 71),Z3515,(R Z5379 u90 90)⟩,⟨⟨Z1032,Z7107,Z1032,Z1032⟩,(R u12 Z2257 12),Z3837,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5716 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1161 71),Z7175,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z5872 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1695 65),(R Z7421 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u20 Z2676 20),Z4698⟩,⟨⟨(R u12 Z549 12),Z6830,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1848,(R Z7695 u116 116),Z1848,Z1848⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5207 u86 86) u90 90) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6961,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2151,Z3633,(R (R Z5416 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5770 u112 112) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1242 57),Z7219,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2459,(R Z4322 u91 91)⟩,⟨⟨(R u7 Z339 7),(R Z6743 u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1749,Z7494,Z1749,Z1749⟩,Z2838,(R (R Z4943 u78 78) u90 90)⟩,⟨⟨(R u12 Z570 12),Z6860,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R Z1923 u117 117),Z7767,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3372,(R Z5282 u86 86)⟩,⟨⟨Z943,(R Z7051 u116 116),Z943,Z943⟩,Z2207,Z3696,(R Z5476 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5802,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1396 20),Z7258,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R (R Z2585 u54 54) u58 58),(R Z4404 u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z6774 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1788,(R Z7544 u116 116),Z1788,Z1788⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R Z4972 u78 78) u93 93) u112 112)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6886,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1987 7),(R Z7828 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3441,(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨(R u20 Z981 20),Z7085,(R u20 Z981 20),(R u20 Z981 20)⟩,Z2240,Z3778,(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5837 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7298,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2655,Z4590⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z6799,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1824,Z7590,Z1824,Z1824⟩,(R u57 Z3020 57),(R Z5026 u78 78)⟩,⟨⟨(R u71 Z745 71),Z6904,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2047,Z3531,(R Z5384 u90 90)⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z7124,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,(R u12 Z2262 12),Z3861,(R Z5665 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5736 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1169 71),Z7192,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2404,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z326 71),Z6717,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1704 65),Z7440,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u20 Z2685 20),(R Z4732 u127 127)⟩,⟨⟨(R u12 Z553 12),Z6836,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1866 u104 104),Z7727,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3231,(R (R Z5219 u86 86) u91 91)⟩,⟨⟨(R u20 Z879 20),Z7024,(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R Z2162 u46 46) u58 58),Z3644,(R (R Z5447 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5782 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7224,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u64 Z2474 64),(R Z4334 u91 91)⟩,⟨⟨(R u7 Z343 7),Z6749,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1755,Z7498,Z1755,Z1755⟩,Z2857,(R (R Z4947 u78 78) u90 90)⟩,⟨⟨Z620,Z6866,Z620,Z620⟩,⟨Z1931,(R Z7798 u104 104),Z1931,Z1931⟩,Z3382,(R (R (R Z5297 u86 86) u112 112) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z7059,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2222,Z3715,(R (R Z5487 u91 91) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5810 u127 127),Z141,Z141⟩,⟨(R u12 Z1404 12),Z7265,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4474⟩,⟨⟨(R u65 Z427 65),Z6780,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1799,(R (R Z7559 u104 104) u116 116),Z1799,Z1799⟩,(R u57 Z2946 57),(R (R Z5001 u78 78) u127 127)⟩,⟨⟨(R u7 Z713 7),Z6890,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1995 7),(R Z7845 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3454,(R Z5364 u90 90)⟩,⟨⟨(R u20 Z985 20),(R Z7090 u104 104),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u12 Z2246 12),Z3784,(R (R Z5567 u93 93) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5844 u112 112),Z247,Z247⟩,⟨(R u96 (R u94 Z1643 94) 96),Z7359,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R Z2660 u116 116),Z4614⟩,⟨⟨Z493,Z6803,Z493,Z493⟩,⟨Z1828,Z7594,Z1828,Z1828⟩,(R u57 Z3032 57),(R (R Z5040 u78 78) u112 112)⟩,⟨⟨Z758,Z6919,Z758,Z758⟩,Z2055,Z3568,(R (R Z5390 u90 90) u112 112)⟩,⟨⟨Z1082,(R Z7132 u104 104),Z1082,Z1082⟩,Z2282,Z3881,(R Z5680 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5691 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),(R Z7156 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5849 u112 112) u117 117) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1659,Z7400,Z1659,Z1659⟩,Z2667,(R Z4648 u127 127)⟩,⟨⟨Z532,Z6811,Z532,Z532⟩,⟨Z1833,Z7614,Z1833,Z1833⟩,(R u121 Z3058 121),(R (R Z5056 u78 78) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6935,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2112 121),Z3589,(R (R Z5400 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z7202,Z1182,Z1182⟩,Z2426,(R Z4284 u90 90)⟩,⟨⟨(R u71 Z332 71),Z6733,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1729,Z7470,Z1729,Z1729⟩,Z2825,(R (R Z4931 u78 78) u86 86)⟩,⟨⟨(R u12 Z559 12),Z6845,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1879,(R Z7746 u116 116),Z1879,Z1879⟩,(R u64 (R u62 Z3276 62) 64),(R Z5266 u86 86)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7041,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2186 u122 122),Z3663,(R (R Z5466 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1347,Z7241,Z1347,Z1347⟩,(R u121 Z2535 121),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u71 Z365 71),Z6757,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1762,Z7516,Z1762,Z1762⟩,Z2885,(R (R Z4957 u78 78) u91 91)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z6875 u104 104),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z7808 u104 104),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3390,(R (R Z5318 u90 90) u91 91)⟩,⟨⟨(R u20 Z974 20),Z7072,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2228,Z3753,(R (R Z5492 u91 91) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5820 u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z7276 u116 116),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2619,Z4490⟩,⟨⟨Z440,Z6789,Z440,Z440⟩,⟨Z1817,Z7578,Z1817,Z1817⟩,(R u121 Z2957 121),(R Z5016 u78 78)⟩,⟨⟨(R u7 Z722 7),Z6895,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2019 71),Z3505,(R (R Z5375 u90 90) u112 112)⟩,⟨⟨(R u20 Z990 20),Z7103,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2254,Z3825,(R (R Z5576 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5705,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),Z7167,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2336,(R Z4088 u78 78)⟩,⟨⟨(R u71 Z318 71),(R Z5862 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1689 65),Z7412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2672,(R Z4668 u112 112)⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z6816 u116 116),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1837,(R Z7630 u116 116),Z1837,Z1837⟩,(R u64 Z3089 64),(R (R Z5199 u86 86) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6952,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2121 121),Z3613,(R (R Z5407 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5767 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1228 96),(R Z7213 u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2451 u112 112) u127 127),(R Z4306 u90 90)⟩,⟨⟨(R u7 Z336 7),Z6738,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1741,Z7490,Z1741,Z1741⟩,Z2832,(R (R (R Z4938 u78 78) u90 90) u93 93)⟩,⟨⟨(R u12 Z564 12),Z6857,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1919,Z7753,Z1919,Z1919⟩,Z3328,(R (R Z5276 u86 86) u127 127)⟩,⟨⟨(R u20 Z921 20),Z7046,(R u20 Z921 20),(R u20 Z921 20)⟩,Z2194,Z3690,(R Z5473 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5799 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1364,(R Z7246 u116 116),Z1364,Z1364⟩,Z2576,(R Z4388 u93 93)⟩,⟨⟨(R u1 Z389 1),(R Z6762 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1773,Z7535,Z1773,Z1773⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z4965 u78 78) u91 91) u127 127)⟩,⟨⟨Z654,(R Z6881 u116 116),Z654,Z654⟩,⟨(R u7 Z1981 7),(R Z7815 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3433,(R (R (R Z5326 u90 90) u91 91) u127 127)⟩,⟨⟨(R u20 Z978 20),(R Z7080 u116 116),(R u20 Z978 20),(R u20 Z978 20)⟩,Z2237,Z3763,(R (R Z5508 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5831 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1574 u32 32),(R Z7290 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2632,(R Z4564 u112 112)⟩,⟨⟨Z459,Z6794,Z459,Z459⟩,⟨Z1821,(R Z7586 u116 116),Z1821,Z1821⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5022 u78 78) u112 112)⟩,⟨⟨(R u71 Z739 71),(R Z6899 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2041,Z3519,(R (R Z5381 u90 90) u127 127)⟩,⟨⟨Z1044,Z7108,Z1044,Z1044⟩,Z2259,Z3840,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5720,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1163 71),Z7185,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2347 u125 125),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u71 Z322 71),Z6713,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1698 65),Z7436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u20 Z2679 20),(R Z4706 u127 127)⟩,⟨⟨(R u12 Z550 12),Z6832,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1853,(R Z7703 u116 116),Z1853,Z1853⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5213 u86 86) u91 91)⟩,⟨⟨Z864,Z6978,Z864,Z864⟩,(R (R Z2157 u46 46) u58 58),Z3635,(R (R Z5417 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5771 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),Z7220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2461,(R Z4324 u91 91)⟩,⟨⟨(R u7 Z340 7),Z6744,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1750,Z7495,Z1750,Z1750⟩,Z2843,(R (R Z4944 u78 78) u90 90)⟩,⟨⟨(R u12 Z572 12),(R Z6861 u116 116),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1924,Z7778,Z1924,Z1924⟩,Z3373,(R (R Z5291 u86 86) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7054,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2212,Z3707,(R Z5478 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5804,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u12 Z1397 12),Z7261,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z421 65),Z6775,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1790,Z7548,Z1790,Z1790⟩,(R u57 Z2940 57),(R (R Z4976 u78 78) u93 93)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6887,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1990 7),(R (R Z7835 u104 104) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443,(R Z5353 u90 90)⟩,⟨⟨(R u20 Z982 20),Z7086,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2241,Z3780,(R (R Z5544 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5840 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1637 96),Z7303,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2656,(R Z4594 u112 112)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6800,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1825,Z7591,Z1825,Z1825⟩,(R u57 Z3022 57),(R (R Z5028 u78 78) u127 127)⟩,⟨⟨(R u71 Z746 71),Z6905,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2052,Z3563,(R Z5385 u90 90)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z7126 u116 116),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2270,Z3866,(R Z5671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5737 u112 112) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1171 71),(R Z7197 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2407,(R Z4268 u90 90)⟩,⟨⟨(R u71 Z327 71),Z6719,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1712,(R Z7442 u116 116),Z1712,Z1712⟩,(R u20 Z2686 20),(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R u12 Z554 12),(R Z6837 u116 116),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7728 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u64 (R u62 Z3265 62) 64),(R (R (R Z5221 u86 86) u91 91) u127 127)⟩,⟨⟨Z882,Z7037,Z882,Z882⟩,Z2164,Z3645,(R Z5452 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5787 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1312 u58 58),(R Z7225 u116 116),(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2507,(R Z4340 u91 91)⟩,⟨⟨(R u7 Z344 7),Z6750,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1758,(R Z7499 u116 116),Z1758,Z1758⟩,(R Z2876 u127 127),(R (R Z4949 u78 78) u90 90)⟩,⟨⟨Z621,(R Z6867 u116 116),Z621,Z621⟩,⟨Z1937,Z7799,Z1937,Z1937⟩,Z3384,(R Z5301 u86 86)⟩,⟨⟨(R Z969 u91 91),Z7064,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2223,Z3716,(R (R Z5488 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z5815 u127 127),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z7267 u104 104),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,(R (R Z2610 u116 116) u122 122),Z4478⟩,⟨⟨(R u65 Z428 65),Z6782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1813,Z7561,Z1813,Z1813⟩,(R u57 Z2947 57),(R Z5009 u78 78)⟩,⟨⟨(R u7 Z714 7),Z6891,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1996 7),(R (R Z7846 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456,(R (R Z5366 u90 90) u112 112)⟩,⟨⟨(R u20 Z986 20),Z7091,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u12 Z2249 12),Z3789,(R (R (R Z5568 u93 93) u112 112) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5845 u112 112),Z267,Z267⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z7372 u104 104),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R Z2661 u116 116),(R Z4618 u127 127)⟩,⟨⟨(R u12 Z497 12),(R Z6804 u116 116),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1829,(R Z7595 u116 116),Z1829,Z1829⟩,(R u57 Z3033 57),(R (R (R Z5041 u78 78) u112 112) u127 127)⟩,⟨⟨(R u12 Z771 12),Z6923,(R u12 Z771 12),(R u12 Z771 12)⟩,Z2056,Z3569,(R (R Z5396 u90 90) u127 127)⟩,⟨⟨Z1088,Z7134,Z1088,Z1088⟩,(R (R Z2290 u76 76) u112 112),(R Z3915 u91 91),(R Z5686 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5692 u112 112) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1137 7),(R Z7158 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,(R Z4076 u78 78)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5850 u112 112),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u1 Z1663 1),Z7407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2669,(R Z4654 u112 112)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z6813 u104 104),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1834,(R Z7616 u116 116),Z1834,Z1834⟩,Z3071,(R (R (R Z5193 u86 86) u90 90) u91 91)⟩,⟨⟨(R u65 Z840 65),Z6937,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2115 121),Z3593,(R (R Z5401 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5754 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1183 20),Z7203,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R (R Z2448 u112 112) u127 127),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u71 Z333 71),Z6734,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1734,(R Z7472 u116 116),Z1734,Z1734⟩,Z2826,(R (R Z4934 u78 78) u86 86)⟩,⟨⟨(R u12 Z560 12),(R Z6846 u116 116),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1893,(R Z7749 u104 104),Z1893,Z1893⟩,(R u64 (R u62 Z3278 62) 64),(R Z5268 u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z7042,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R (R Z2187 u110 110) u122 122),Z3670,(R Z5470 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5795 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1349,(R Z7243 u104 104),Z1349,Z1349⟩,(R u121 Z2541 121),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z6759 u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1763,Z7518,Z1763,Z1763⟩,Z2888,(R (R (R Z4959 u78 78) u91 91) u112 112)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z6876 u104 104) u116 116),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7809 u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3425,(R (R (R Z5320 u90 90) u91 91) u112 112)⟩,⟨⟨(R u20 Z975 20),Z7073,(R u20 Z975 20),(R u20 Z975 20)⟩,Z2233,Z3754,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5821 u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1461,(R (R Z7285 u104 104) u116 116),Z1461,Z1461⟩,Z2620,Z4494⟩,⟨⟨(R u12 Z452 12),Z6790,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1818,Z7579,Z1818,Z1818⟩,(R u121 Z2961 121),(R Z5018 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z6896 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2021 71),Z3509,(R Z5376 u90 90)⟩,⟨⟨(R u20 Z992 20),Z7104,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u12 Z2255 12),Z3830,(R (R Z5586 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5706 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R Z7168 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2342 u110 110) u125 125),(R Z4092 u78 78)⟩,⟨⟨(R u71 Z319 71),(R Z5868 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1692 65),Z7413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2673 20),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u12 Z547 12),Z6818,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1838,Z7639,Z1838,Z1838⟩,(R Z3095 u58 58),(R (R (R Z5201 u86 86) u90 90) u112 112)⟩,⟨⟨(R u65 Z849 65),Z6955,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2125 121),Z3620,(R (R (R Z5414 u90 90) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5768 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1231 u84 84) u86 86),Z7216,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R (R Z2452 u112 112) u127 127),(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R u7 Z337 7),Z6739,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1743,Z7491,Z1743,Z1743⟩,Z2834,(R (R Z4940 u78 78) u90 90)⟩,⟨⟨(R u12 Z566 12),(R Z6858 u104 104),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1920 u117 117),(R (R Z7761 u104 104) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3333,(R Z5279 u86 86)⟩,⟨⟨(R u20 Z924 20),(R Z7048 u104 104),(R u20 Z924 20),(R u20 Z924 20)⟩,Z2196,Z3691,(R (R Z5474 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5800 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1365,Z7254,Z1365,Z1365⟩,(R (R Z2581 u54 54) u58 58),(R Z4392 u93 93)⟩,⟨⟨(R u1 Z398 1),Z6764,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1779,(R Z7537 u116 116),Z1779,Z1779⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z4969 u78 78) u93 93)⟩,⟨⟨Z657,Z6884,Z657,Z657⟩,⟨(R u7 Z1984 7),(R Z7823 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3437,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u20 Z979 20),Z7082,(R u20 Z979 20),(R u20 Z979 20)⟩,Z2238,Z3775,(R (R Z5525 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5834 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z7293,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z2635,Z4570⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z6795,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1822,Z7588,Z1822,Z1822⟩,Z3018,(R Z5023 u78 78)⟩,⟨⟨(R u71 Z740 71),Z6900,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2042,Z3522,(R Z5382 u90 90)⟩,⟨⟨Z1049,Z7118,Z1049,Z1049⟩,(R u12 Z2260 12),Z3854,(R Z5662 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1165 71),Z7188,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u71 Z324 71),Z6715,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1700 65),Z7437,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u20 Z2681 20),(R Z4707 u127 127)⟩,⟨⟨(R u12 Z551 12),Z6833,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1859,Z7715,Z1859,Z1859⟩,(R (R Z3120 u122 122) u128 128),(R (R (R Z5215 u86 86) u91 91) u112 112)⟩,⟨⟨(R u20 Z875 20),Z6979,(R u20 Z875 20),(R u20 Z875 20)⟩,(R (R Z2159 u46 46) u58 58),Z3641,(R (R (R Z5424 u91 91) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5772 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z7222 u104 104),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,Z2463,(R Z4330 u91 91)⟩,⟨⟨(R u7 Z341 7),(R Z6746 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1752,(R Z7496 u104 104),Z1752,Z1752⟩,Z2848,(R (R (R Z4945 u78 78) u90 90) u112 112)⟩,⟨⟨Z599,(R Z6864 u104 104),Z599,Z599⟩,⟨Z1925,Z7779,Z1925,Z1925⟩,Z3375,(R (R Z5292 u86 86) u112 112)⟩,⟨⟨(R Z966 u84 84),Z7055,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2217,Z3708,(R (R Z5480 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5806 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z7262,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,Z2596,(R Z4416 u93 93)⟩,⟨⟨(R u65 Z422 65),(R Z6777 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1791,(R Z7550 u116 116),Z1791,Z1791⟩,(R u57 Z2941 57),(R Z4992 u78 78)⟩,⟨⟨(R u7 Z707 7),Z6888,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1992 7),(R Z7840 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3446,(R (R Z5356 u90 90) u112 112)⟩,⟨⟨(R u20 Z983 20),Z7087,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2242,Z3782,(R (R Z5552 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5841 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1638 96),Z7322,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2658,(R Z4596 u112 112)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6801 u104 104),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1826,(R Z7592 u104 104),Z1826,Z1826⟩,(R u57 Z3030 57),(R (R Z5029 u78 78) u112 112)⟩,⟨⟨(R u71 Z748 71),Z6906,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2053,Z3564,(R Z5387 u90 90)⟩,⟨⟨Z1077,Z7129,Z1077,Z1077⟩,Z2271,Z3868,(R Z5673 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5748 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1172 71),Z7198,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2413,(R Z4274 u90 90)⟩,⟨⟨(R u71 Z329 71),Z6720,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1723,Z7461,Z1723,Z1723⟩,Z2735,(R (R (R Z4922 u78 78) u86 86) u91 91)⟩,⟨⟨(R u12 Z555 12),Z6840,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1869 u104 104) u116 116),Z7729,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u64 (R u62 Z3266 62) 64),(R (R (R Z5228 u86 86) u93 93) u112 112)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z7038,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2177,Z3647,(R (R Z5453 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5788 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7226,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u57 Z2509 57),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u71 Z361 71),Z6751,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1759,Z7508,Z1759,Z1759⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z4951 u78 78) u90 90) u127 127)⟩,⟨⟨Z625,(R Z6869 u104 104),Z625,Z625⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7801 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3385,(R (R Z5302 u86 86) u127 127)⟩,⟨⟨(R u20 Z971 20),Z7068,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2224,Z3719,(R (R Z5489 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5816 u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1409 20),(R Z7270 u116 116),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R (R Z2611 u118 118) u122 122),Z4482⟩,⟨⟨(R u65 Z430 65),Z6783,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1814,(R Z7564 u116 116),Z1814,Z1814⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5012 u78 78)⟩,⟨⟨(R u7 Z716 7),Z6892,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1997 7),(R Z7849 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3472,(R (R Z5372 u90 90) u127 127)⟩,⟨⟨(R u20 Z987 20),(R Z7093 u116 116),(R u20 Z987 20),(R u20 Z987 20)⟩,(R u12 Z2251 12),Z3806,(R (R Z5569 u93 93) u112 112)⟩⟩,⟨⟨⟨Z269,(R (R Z5846 u112 112) u127 127),Z269,Z269⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z7375 u116 116),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R Z2662 u116 116),(R Z4620 u127 127)⟩,⟨⟨(R u12 Z500 12),Z6807,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1830,Z7596,Z1830,Z1830⟩,(R u57 Z3034 57),(R Z5044 u78 78)⟩,⟨⟨(R Z782 u32 32),Z6928,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u57 Z2086 57),Z3570,(R (R Z5397 u90 90) u112 112)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7135 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2291 u76 76) u112 112),(R (R Z4058 u78 78) u90 90),(R Z5687 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17684 ok17684)
