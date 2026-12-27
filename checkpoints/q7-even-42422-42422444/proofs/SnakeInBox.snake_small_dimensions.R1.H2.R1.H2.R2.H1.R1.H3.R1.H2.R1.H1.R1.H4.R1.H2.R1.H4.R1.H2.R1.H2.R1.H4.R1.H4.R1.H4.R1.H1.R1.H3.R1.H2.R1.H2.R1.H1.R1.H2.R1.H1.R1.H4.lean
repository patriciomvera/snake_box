import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s20488 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116978477951549468) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 117656200593466) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 747672307484590088) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178761)) (node (node (lf 42334217805837) (lf 1026937269984591912) (lf 42334217805837) (lf 42334217805837)) (node (lf 169328347856932) (lf 8265105227498765598796) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120967257) (lf 7969732107153134878732) (lf 8120967257) (lf 8120967257)) (lf 3277119)) (node (node (lf 116560313417874) (lf 9150593961442522431532) (lf 116560313417874) (lf 116560313417874)) (node (lf 14161633475) (lf 125352782151780) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 891802890870751264) (lf 15504007331) (lf 15504007331)) (lf 85770967695388)) (node (node (lf 11476967587) (lf 7527136373262611120182) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1103496269055787046) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 7969876238833885413418) (lf 974931) (lf 974931)) (lf 112157300195339))) (node (node (node (lf 1335443) (lf 864790088797028392) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 918839885556187200) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 186922882998340) (lf 6272640657369000624136) (lf 186922882998340) (lf 186922882998340)) (lf 3424537)) (node (node (lf 1187979) (lf 1117018059967332392) (lf 1187979) (lf 1187979)) (node (lf 12819292327) (lf 963886875604074580) (lf 12819292327) (lf 12819292327)) (node (lf 14966939803) (lf 693636808134836246) (lf 14966939803) (lf 14966939803)) (lf 3178833)) (node (node (lf 963870386419851398) (lf 864790092018352180) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125908377215173) (lf 1103473177297993736) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 999906875724562464) (lf 1892455) (lf 1892455)) (lf 136348770959400)) (node (node (lf 55528894341157) (lf 7822338321638029361206) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1103512762401538096) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 7969930293024530235454) (lf 2040053) (lf 2040053)) (lf 1035951068658057312))) (node (node (node (lf 11074117765) (lf 1008906378532012072) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 105561572900928) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 8191147077034557440008) (lf 122610110882003) (lf 122610110882003)) (lf 3260711)) (node (node (lf 3288473613) (lf 819749694074175532) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 1117009263874408532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321431) (lf 7969732112650693017622) (lf 15101321431) (lf 15101321431)) (lf 3457381)) (node (node (lf 18143888236557) (lf 954862084565925940) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 134700240994326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711999689) (lf 7969786163542802956324) (lf 16711999689) (lf 16711999689)) (lf 963869285632622644)) (node (node (lf 56628540153895) (lf 8412724203990356328502) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 1103512764146368586) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 126452897923174))) (node (node (node (lf 4899086345) (lf 918844280247222312) (lf 4899086345) (lf 4899086345)) (node (lf 105564995960976) (lf 8486511190180933402696) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106603593) (lf 7674755336560062316552) (lf 48934106603593) (lf 48934106603593)) (lf 3309873)) (node (node (lf 1812127763) (lf 900814490990870572) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 1035945570495938646) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 7674728322658879438870) (lf 123710025212113) (lf 123710025212113)) (lf 3359091)) (node (node (lf 14966579355) (lf 1035926877858742324) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 134705073340448) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 7305703377987562766374) (lf 62129856929895) (lf 62129856929895)) (lf 136348502523962)) (node (node (lf 1333088032240467976) (lf 918839882200645690) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750395977) (lf 6051207670890045292552) (lf 53331750395977) (lf 53331750395977)) (lf 1040481) (lf 85769423487004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351104630041640972) (lf 125351842578490) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1745107) (lf 891787497707929608) (lf 1745107) (lf 1745107)) (lf 3326217)) (node (node (lf 95118293049477) (lf 116556688949288) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170917) (lf 963882478899740748) (lf 12148170917) (lf 12148170917)) (node (lf 136903762043093) (lf 7969759128750899150860) (lf 136903762043093) (lf 136903762043093)) (lf 3195205)) (node (node (lf 3691175955) (lf 1035922479812231212) (lf 3691175955) (lf 3691175955)) (node (lf 46734412161093) (lf 126451354255462) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542244) (lf 792724797103849504) (lf 195719848542244) (lf 195719848542244)) (lf 98965106622504)) (node (node (lf 12013854883) (lf 8412580088802280210486) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 1103478677137915946) (lf 14564270217) (lf 14564270217)) (node (lf 679987) (lf 7674728336952530599984) (lf 679987) (lf 679987)) (lf 112158642372619))) (node (node (node (lf 1089541) (lf 963869282075574312) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 963875880890449984) (lf 7449485359) (lf 7449485359)) (node (lf 14832836821) (lf 7969741112153366380552) (lf 14832836821) (lf 14832836821)) (lf 3277083)) (node (node (lf 1695889) (lf 136347898544168) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 8412724220483030745172) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960373571738) (lf 747680004065984534) (lf 120960373571738) (lf 120960373571738)) (lf 3391829)) (node (node (lf 5972877321) (lf 8265042163909842763828) (lf 5972877321) (lf 5972877321)) (node (lf 8412670172896167502018) (lf 1103490769484300296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911075) (lf 999907975236206624) (lf 16040911075) (lf 16040911075)) (lf 918828887084204043)) (node (node (lf 99517413499043) (lf 9150503894947532996662) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301387) (lf 1103500668712976446) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523817079) (lf 8781650082664010203198) (lf 8523817079) (lf 8523817079)) (lf 1117015860944044043))) (node (node (node (lf 13221798021) (lf 100063074762792) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 918844283602698312) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 7674701293364533772296) (lf 135804250415303) (lf 135804250415303)) (lf 3408169)) (node (node (lf 5435957257) (lf 819749697698054188) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244535) (lf 8486511197877514797142) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 6494019608349008805910) (lf 123710025162911) (lf 123710025162911)) (lf 3408231)) (node (node (lf 120956816408716) (lf 8486466143189543338036) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 1103490770423824406) (lf 127008023044291) (lf 127008023044291)) (node (lf 15436906696) (lf 7969876235535350530084) (lf 15436906696) (lf 15436906696)) (lf 1116991672695062580)) (node (node (lf 88859811120685952352403462) (lf 9150593966940080570422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 5534653800828964536328) (lf 6375989319) (lf 6375989319)) (lf 1117028512710705334) (lf 8456585227))) (node (node (node (lf 900799099506311300) (lf 1026930672914726952) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 1008916276150272072) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 8191291192222633558024) (lf 6510288983) (lf 6510288983)) (lf 3473717)) (node (node (lf 1728659) (lf 7896161321232462676012) (lf 1728659) (lf 1728659)) (node (lf 4765294659) (lf 8486529217773582450784) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 7674737329858134196246) (lf 123709958095064) (lf 123709958095064)) (lf 3375481)) (node (node (lf 2214846493) (lf 98964503134260) (lf 2214846493) (lf 2214846493)) (node (lf 48933166948361) (lf 1103486373316771876) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 7305793449980110340134) (lf 69826438324327) (lf 69826438324327)) (lf 105560632983563)) (node (node (lf 58826892337187) (lf 1026926274868150330) (lf 58826892337187) (lf 58826892337187)) (node (lf 101553310987325458780586000) (lf 7010438362724686807048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 991297) (lf 7896026204447548293148)))) (node (node (node (node (lf 1335429) (lf 1008900880973791272) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 126452293746746) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 6125057697579801018376) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 7526974222789667537028) (lf 117656200593448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 1026932873683042380) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 8781442889593360089100) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 5838921751) (lf 1116987274044571692) (lf 5838921751) (lf 5838921751)) (node (lf 97926090784102505085681668) (lf 1117019159881777254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676963) (lf 891809487940616224) (lf 15906676963) (lf 15906676963)) (lf 112155286634507)) (node (node (lf 8338730055520019054755) (lf 9150449851752004452406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 1103503965905731626) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 8781541988576371720240) (lf 2007251) (lf 2007251)) (lf 1008923973335646294))) (node (node (node (lf 2483134469) (lf 98963563118632) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1008911878103760960) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 7231889363602151653384) (lf 1761367) (lf 1761367)) (lf 3178785)) (node (node (lf 1433735) (lf 7379508371979579588652) (lf 1433735) (lf 1433735)) (node (lf 16711688375) (lf 9150611997831264501844) (lf 16711688375) (lf 16711688375)) (node (lf 1810589) (lf 936831191234117654) (lf 1810589) (lf 1810589)) (lf 3539285)) (node (node (lf 153937533730824) (lf 900818889976905780) (lf 153937533730824) (lf 153937533730824)) (node (lf 8412670172895966150788) (lf 1103503963624030216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 7969741127546529169444) (lf 16040911047) (lf 16040911047)) (lf 1116987274916986924)) (node (node (lf 125905692565637) (lf 954863185017077814) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 1103500669115629636) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800679) (lf 7969903274725300846660) (lf 8523800679) (lf 8523800679)) (lf 125351439925259))) (node (node (node (lf 319495) (lf 7516667944) (lf 319495) (lf 319495)) (node (lf 62126769446957) (lf 954873079682203720) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 7453367386077380771848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195179)) (node (node (lf 9731940489) (lf 94566456180780) (lf 9731940489) (lf 9731940489)) (node (lf 96114251527134608588390430) (lf 1008923972731666518) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018385) (lf 7305703369191469744150) (lf 53332690018385) (lf 53332690018385)) (lf 3391851)) (node (node (lf 6375612447) (lf 8412724202890844700724) (lf 6375612447) (lf 6375612447)) (node (lf 8486466154191170060422) (lf 134701180551200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630363545429098538) (lf 8781541981979301953572) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98965375664180)) (node (node (lf 1035927981061849222) (lf 1026920779055136822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 7231754255613330292744) (lf 14027448519) (lf 14027448519)) (lf 2040025) (lf 9060728944))) (node (node (node (lf 221195) (lf 1008918473160097832) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 1035937872975020104) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 6051207673089068548108) (lf 53332287332425) (lf 53332287332425)) (lf 3408183)) (node (node (lf 14295474323) (lf 8265105209906579554348) (lf 14295474323) (lf 14295474323)) (node (lf 6644359235) (lf 1035951066711900256) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 7969930271034297679894) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 6509830161) (lf 954863182198292534) (lf 6509830161) (lf 6509830161)) (node (lf 114912455614661) (lf 1103496268921569316) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040902830) (lf 7969885243834116915238) (lf 16040902830) (lf 16040902830)) (lf 963880280480464968)) (node (node (lf 90068884532267569981440010) (lf 1116998268757737530) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573321) (lf 7674521149379438624776) (lf 123709085573321) (lf 123709085573321)) (lf 3162371) (lf 864776898818342940)))) (node (node (node (node (lf 1597575) (lf 94565516541992) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 8265042170506912530496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 7305649318299359805448) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 647185) (lf 1117015860944044072) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 112158642667596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454570696) (lf 7969885229540465754124) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3342667)) (node (node (lf 118209782210711) (lf 819754096684089396) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289283) (lf 136347898544240) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676933) (lf 999903577189629984) (lf 15906676933) (lf 15906676933)) (lf 125351036780555)) (node (node (lf 55528894275619) (lf 8486403093894271664182) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1103490772168654896) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7969876249829001691198) (lf 1859795) (lf 1859795)) (lf 117655261069323))) (node (node (node (lf 1122437) (lf 864791188308672552) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 1035933475868033088) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 8781415865796572561416) (lf 48934106488855) (lf 48934106488855)) (lf 3309861)) (node (node (lf 1695919) (lf 8486313016404165951532) (lf 1695919) (lf 1695919)) (node (lf 16644489396) (lf 1035944470984310868) (lf 16644489396) (lf 16644489396)) (node (lf 14832804045) (lf 6272631657866327261206) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 10671595675) (lf 7896161325630509187124) (lf 10671595675) (lf 10671595675)) (node (lf 56630151028807) (lf 1103486371706159116) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 8781415881189735350308) (lf 15503777959) (lf 15503777959)) (lf 864790093830291508)) (node (node (lf 1026919682161262724) (lf 963870382929657910) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 1103500669249847366) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 8191291226307494019142) (lf 7986798647) (lf 7986798647)) (lf 126452897759334))) (node (node (node (lf 1368199) (lf 1035933474257109032) (lf 1368199) (lf 1368199)) (node (lf 106114751783085) (lf 963880278534307912) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061472918) (lf 8781532959386884407304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506477)) (node (node (lf 14026940553) (lf 9150449846254446313516) (lf 14026940553) (lf 14026940553)) (node (lf 105565935550622) (lf 9150611998930776129622) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 7674701301061115166742) (lf 53332689952801) (lf 53332689952801)) (lf 3539307)) (node (node (lf 6375596055) (lf 8486529193584326639668) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 134703328296992) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 8781623046772594769956) (lf 15906676909) (lf 15906676909)) (lf 1116992772206690358)) (node (node (lf 22542605918217) (lf 1116992771199991862) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 7969624018563054534664) (lf 14966972619) (lf 14966972619)) (lf 16376496348) (lf 136347898544139))) (node (node (node (lf 1269899) (lf 112157702848552) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 1117002666804641864) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 7969669056758351577100) (lf 5973385289) (lf 5973385289)) (lf 3440955)) (node (node (lf 14295670941) (lf 963864885774172204) (lf 14295670941) (lf 14295670941)) (node (lf 15235326147) (lf 1117015861346893920) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 747687700647411744) (lf 15504023779) (lf 15504023779)) (lf 85770966892555)) (node (node (lf 2617548835) (lf 1035927976698921014) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 1103478676869480486) (lf 13490512009) (lf 13490512009)) (node (lf 7584210993) (lf 7969786166841337839658) (lf 7584210993) (lf 7584210993)) (lf 109958679560203)) (node (node (lf 95668988559498) (lf 116555749425210) (lf 95668988559498) (lf 95668988559498)) (node (lf 8265082710607389065360) (lf 7231817306008113594376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3318163) (lf 1008892086894460956))))) (node (node (node (node (node (lf 548869) (lf 810742494416699432) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 1026943867054456890) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 792708304429383688) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 1035944469373550632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669964324) (lf 8486466156383682871372) (lf 20669964324) (lf 20669964324)) (node (lf 8120901705) (lf 8781388846397831544844) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 116560313335940) (lf 1026915280557473836) (lf 116560313335940) (lf 116560313335940)) (node (lf 15235375299) (lf 1117018059967430756) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 972867685371379744) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 85770362912779)) (node (node (lf 12013838499) (lf 7822284278442500816950) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 1103500667102363686) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 7674737340853250474026) (lf 974899) (lf 974899)) (lf 112157702848523))) (node (node (node (lf 1597587) (lf 900818886352863272) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 954868681635692608) (lf 3288719403) (lf 3288719403)) (node (lf 14564368595) (lf 7231871349203642138632) (lf 14564368595) (lf 14564368595)) (lf 3490073)) (node (node (lf 1187975) (lf 125352782102568) (lf 1187975) (lf 1187975)) (node (lf 12819292311) (lf 963886876006727764) (lf 12819292311) (lf 12819292311)) (node (lf 122060556353738) (lf 7010456384819777716246) (lf 122060556353738) (lf 122060556353738)) (lf 3211601)) (node (node (lf 7896026205551422750854) (lf 864790092957876276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 1103478674856214536) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 1071964470836232224) (lf 61029808136231) (lf 61029808136231)) (lf 8456044555)) (node (node (lf 55528894275589) (lf 8412634131997808754742) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920104460) (lf 1103489673596534846) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007269) (lf 8191291221909447508030) (lf 2007269) (lf 2007269)) (lf 123154362925152))) (node (node (node (lf 13221601413) (lf 1026920777309929512) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 1116998269160849472) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 8781442887394336833544) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 5435957261) (lf 7084369473998944649260) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 116556689178708) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321423) (lf 8781388851895389683734) (lf 15101321423) (lf 15101321423)) (lf 3506533)) (node (node (lf 156132597514252) (lf 9150539922645040398388) (lf 156132597514252) (lf 156132597514252)) (node (lf 98531217821735768226848774) (lf 1103472078725873686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711983305) (lf 8781442902787499622436) (lf 16711983305) (lf 16711983305)) (lf 1035926879402246196)) (node (node (lf 88858040197222780681601030) (lf 8486511180285328752694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1103500669920936016) (lf 7449747535) (lf 7449747535)) (lf 16577781975) (lf 126452293746699))) (node (node (node (lf 4899282953) (lf 954873077803057192) (lf 4899282953) (lf 4899282953)) (node (lf 105564995944592) (lf 1008916274808094792) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 7969903241739952013320) (lf 66526426882133) (lf 66526426882133)) (lf 3375413)) (node (node (lf 1237139) (lf 900814491930394668) (lf 1237139) (lf 1237139)) (node (lf 12953575601) (lf 1117010363386036310) (lf 12953575601) (lf 12953575601)) (node (lf 123710025179345) (lf 7969876227838769135638) (lf 123710025179345) (lf 123710025179345)) (lf 3391859)) (node (node (lf 12819095703) (lf 98963563561012) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 134706147213344) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 7969786164642314584102) (lf 69826572574827) (lf 69826572574827)) (lf 136348770959418)) (node (node (lf 1333091880732508168) (lf 954868679756480570) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 62127843418185) (lf 6124994647185017716744) (lf 62127843418185) (lf 62127843418185)) (lf 1040449) (lf 85770363011100)))) (node (node (node (node (lf 1106053) (lf 900814488306286632) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 1117018059967332410) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 936823494652723208) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 112711552835717) (lf 1008923970718318632) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482917) (lf 8486511192379956658252) (lf 1482917) (lf 1482917)) (node (lf 123709622509769) (lf 7010555458514021908492) (lf 123709622509769) (lf 123709622509769)) (lf 3227973)) (node (node (lf 5838659603) (lf 1035922480751755308) (lf 5838659603) (lf 5838659603)) (node (lf 55530505183301) (lf 1117019159479009382) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 972868784883023904) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 98959536488459)) (node (node (lf 15235080355) (lf 8486367065097252634678) (lf 15235080355) (lf 15235080355)) (node (lf 7969930299079227113608) (lf 1103489672254357546) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1666396739890462770) (lf 7969876242132420296752) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963886877550231636))) (node (node (node (lf 872488965) (lf 1008905279020367912) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 963875881829974080) (lf 3154468903) (lf 3154468903)) (node (lf 14564368581) (lf 8191102041038283653128) (lf 14564368581) (lf 14564368581)) (lf 3391773)) (node (node (lf 1433739) (lf 6715425585324827770924) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1008922872280514644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 855766396733489174) (lf 1843421) (lf 1843421)) (lf 3424597)) (node (node (lf 5972959241) (lf 8412616116499787612212) (lf 5972959241) (lf 5972959241)) (node (lf 7822338331541218279556) (lf 1103492968507588616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007367) (lf 972891874627551264) (lf 15504007367) (lf 15504007367)) (lf 963864887317676076)) (node (node (lf 125905692565667) (lf 918834387998048310) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 1103490773510832196) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495)) (lf 1117015862219309152))) (node (node (node (lf 1105927) (lf 100064014286888) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 7896161336625625464904) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 7969849198544423469064) (lf 119311441649815) (lf 119311441649815)) (lf 3457321)) (node (node (lf 3288604689) (lf 819749698637578284) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956091) (lf 1008923971389489238) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967038111) (lf 7305676347593705472022) (lf 14967038111) (lf 14967038111)) (lf 3424615)) (node (node (lf 2214846491) (lf 963869283820683316) (lf 2214846491) (lf 2214846491)) (node (lf 127008023109831) (lf 1103496267982045206) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644882632) (lf 8781532974780047196196) (lf 16644882632) (lf 16644882632)) (lf 1116991672963498036)) (node (node (lf 127005875298467) (lf 1008906380545622070) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 6051162634893771505672) (lf 7449731143) (lf 7449731143)) (lf 2039929) (lf 136348502524016))) (node (node (node (lf 109960357789828) (lf 109958679560232) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 1026930673720262728) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 8781587002582412951560) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 10403111059) (lf 8412670155297269645356) (lf 10403111059) (lf 10403111059)) (node (lf 5033730115) (lf 1026943867859796064) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 7969885235038023893014) (lf 123709958095056) (lf 123709958095056)) (lf 3408249)) (node (node (lf 4362346525) (lf 1116991672091082804) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852041) (lf 1103489671851704356) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 7674728331454972461094) (lf 69826438291535) (lf 69826438291535)) (lf 1116998269764829248)) (node (node (lf 58827831877675) (lf 1035933474257109050) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 7231799291609604079624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 925793) (lf 819740902544556060)))) (node (node (node (node (lf 1597573) (lf 1026915279751708712) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 136347495825466) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 6272631650169745866760) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 7527046280383705464964) (lf 1026943867054456872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 1035940071998275660) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762026697) (lf 8781505939988143390732) (lf 136903762026697) (lf 136903762026697)) (lf 3293511)) (node (node (lf 84023517546408279781031942) (lf 7896026217641687826484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926681079912863791333380) (lf 136347495825514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 972874282441244704) (lf 15369789637) (lf 15369789637)) (lf 117656804573224)) (node (node (lf 1351717) (lf 864791192469504054) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 1103512761998884906) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 7969930285327948841008) (lf 2007219) (lf 2007219)) (lf 1026938371845161046))) (node (node (node (lf 4630618117) (lf 1116991671687872552) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1026926275673751616) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587207) (lf 7674611221371986198536) (lf 48934106587207) (lf 48934106587207)) (lf 3211553)) (node (node (lf 1695879) (lf 7896017206044386557996) (lf 1695879) (lf 1695879)) (node (lf 16711688373) (lf 1026937271729553492) (lf 16711688373) (lf 16711688373)) (node (lf 15101305045) (lf 972859988789952534) (lf 15101305045) (lf 15101305045)) (lf 3359063)) (node (node (lf 1269787) (lf 7822338320538517733428) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 1103512759717183496) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911015) (lf 7010528450110397169700) (lf 16040911015) (lf 16040911015)) (lf 94566456066059)) (node (node (lf 125906229436549) (lf 8265105215404137693238) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301381) (lf 1103503967650562116) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 7969930296323065118788) (lf 8523800663) (lf 8523800663)) (lf 125351842578443))) (node (node (node (lf 581639) (lf 900825483422728232) (lf 581639) (lf 581639)) (node (lf 62126769446953) (lf 9150539933640156676168) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 7674728314962298044424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375405)) (node (node (lf 11879456909) (lf 8412580083304722071596) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372719) (lf 8486529212276024311894) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338137) (lf 7969786155846221561878) (lf 6510338137) (lf 6510338137)) (lf 3441003)) (node (node (lf 2080595991) (lf 1008905280094470196) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489772093574) (lf 134701314785312) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545428901930) (lf 7969930278730879074340) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1026920779659116598)) (node (node (lf 1035927981531652230) (lf 1035927977370370102) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (lf 2007277) (lf 8456634379))) (node (node (node (lf 352267) (lf 1026932871938015272) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 1035937873914544200) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 6272568601973985820684) (lf 66526963769429) (lf 66526963769429)) (lf 3424567)) (node (node (lf 14295670931) (lf 8412679162496524402732) (lf 14295670931) (lf 14295670931)) (node (lf 13356277955) (lf 123153758896224) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 8191327228716233981974) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 6510092321) (lf 963870381587251254) (lf 6510092321) (lf 6510092321)) (node (lf 13490512069) (lf 1103500666968145956) (lf 13490512069) (lf 13490512069)) (node (lf 16040706222) (lf 7969930279830390702118) (lf 16040706222) (lf 16040706222)) (lf 1008916276754251848)) (node (node (lf 783720904639398026) (lf 109959619084346) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556937) (lf 7969669054559328321544) (lf 123709085556937) (lf 123709085556937)) (lf 3187075) (lf 9150485866255372320796)))) (node (node (node (node (lf 1204363) (lf 1116987273641295912) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907620) (lf 900825486107148352) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522516036) (lf 7674584199774221926408) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326223)) (node (node (lf 647179) (lf 123153758814248) (lf 647179) (lf 647179)) (node (lf 12819292339) (lf 1117004866230616140) (lf 12819292339) (lf 12819292339)) (node (lf 1117015867454554312) (lf 8781541968785162420236) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375437)) (node (node (lf 819742003734659206) (lf 1035926877187293236) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311491) (lf 1103464381204840456) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676901) (lf 891820483057057824) (lf 15906676901) (lf 15906676901)) (lf 126452897726504)) (node (node (lf 29140078370853) (lf 900819988549009462) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 1103492971191943216) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 7969885257028256448574) (lf 1859763) (lf 1859763)) (lf 1117010364392734806))) (node (node (node (lf 11074084997) (lf 900819985864507432) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 105560633327680) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 7305703361494888349704) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 7600842271574581133446) (lf 810742498443296812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571318) (lf 116555749605460) (lf 16644571318) (lf 16644571318)) (node (lf 14832803997) (lf 6493992586751244533782) (lf 14832803997) (lf 14832803997)) (lf 3375461)) (node (node (lf 10537361555) (lf 8265096207105371308084) (lf 10537361555) (lf 10537361555)) (node (lf 56630687899719) (lf 1103490769752735756) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 7010555471708161441828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954862082686615563)) (node (node (lf 8412526040113556504708) (lf 963870383332311094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 1103503967784779846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 8191327255104513048646) (lf 7986667575) (lf 7986667575)) (lf 126452897808486))) (node (node (node (lf 1630343) (lf 105560632983592) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 963880278936961096) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 7674737322161552801800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522861)) (node (node (lf 14027202705) (lf 864785694911365164) (lf 14027202705) (lf 14027202705)) (node (lf 105565935485086) (lf 1026938371241181270) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332287299617) (lf 7969849206241004863510) (lf 53332287299617) (lf 53332287299617)) (lf 3285391)) (node (node (lf 6375858207) (lf 1026919678603984948) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 134703462531104) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 8781650068370359042084) (lf 15906480301) (lf 15906480301)) (lf 1116992772475125814)) (node (node (lf 26940786663433) (lf 100064014762038) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 8190984947447971807240) (lf 14966972615) (lf 14966972615)) (lf 69826438225983) (lf 136348771008632))) (node (node (node (lf 1400971) (lf 1117004865827602472) (lf 1400971) (lf 1400971)) (node (lf 169328347856932) (lf 109959619412040) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901717) (lf 8781325796003048243212) (lf 8120901717) (lf 8120901717)) (lf 3473723)) (node (node (lf 14295670917) (lf 963864886713696300) (lf 14295670917) (lf 14295670917)) (node (lf 13624729795) (lf 1035953266137808996) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 792723697592205344) (lf 15369789635) (lf 15369789635)) (lf 126452897726475)) (node (node (lf 2885984291) (lf 100063074795574) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 1103489671985922086) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 7969849217236121141290) (lf 62129856716849) (lf 62129856716849)) (lf 109960223506504)) (node (node (lf 1417261) (lf 1117009263874179130) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 7674539163777948139528) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326211) (lf 1026906485403975708))))) (node (node (node (node (node (lf 548883) (lf 819749693805658152) (lf 548883) (lf 548883)) (node (lf 1351106279510458404) (lf 123152819290170) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 855758700152094728) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 81000834017446539126980612) (lf 116555749425192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170917) (lf 963882477960216652) (lf 12148170917) (lf 12148170917)) (node (lf 123709622509781) (lf 7969741114352389636108) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 116560313417860) (lf 9150611975841031946284) (lf 116560313417860) (lf 116560313417860)) (node (lf 8338874188302428700867) (lf 125352782200932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 999889283538255904) (lf 1876069) (lf 1876069)) (lf 94560953106443)) (node (node (lf 15235063971) (lf 7896071254737473241142) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013001) (lf 1103503965637296166) (lf 119311039013001) (lf 119311039013001)) (node (lf 811091) (lf 7969849220534656024624) (lf 811091) (lf 811091)) (lf 1117004866834595916))) (node (node (node (lf 1597603) (lf 918833285130780712) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 954868682575216704) (lf 3288719399) (lf 3288719399)) (node (lf 14295916741) (lf 7305658325498614562824) (lf 14295916741) (lf 14295916741)) (lf 3522841)) (node (node (lf 1302673) (lf 136347495825448) (lf 1302673) (lf 1302673)) (node (lf 12282290327) (lf 9150548947436481200212) (lf 12282290327) (lf 12282290327)) (node (lf 122060556353690) (lf 7969687076654419230742) (lf 122060556353690) (lf 122060556353690)) (lf 3244369)) (node (node (lf 2214780937) (lf 7527172400960118521908) (lf 2214780937) (lf 2214780937)) (node (lf 125907840311429) (lf 1103486371437723656) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 936857579513495584) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 810742500255236140)) (node (node (lf 88253503491431971867082756) (lf 8486421108292781178934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495237412451287052) (lf 1103490773108179006) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007253) (lf 8191327250706466537534) (lf 2007253) (lf 2007253)) (lf 123152819290123))) (node (node (node (lf 1351813) (lf 1035927976698888232) (lf 1351813) (lf 1351813)) (node (lf 12819226791) (lf 918844282663174216) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 7231979435594699227144) (lf 135804653084887) (lf 135804653084887)) (lf 3326247)) (node (node (lf 2214731785) (lf 7896026213243641315372) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 1117009264277127252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321375) (lf 6494001593950499291158) (lf 15101321375) (lf 15101321375)) (lf 3539301)) (node (node (lf 10537361549) (lf 8265105214304626065460) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768159698950) (lf 1103478675795738646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750920) (lf 7969849213937586257956) (lf 136354878750920) (lf 136354878750920)) (lf 1035926879670681652)) (node (node (lf 88859811084653856798556166) (lf 1008906379203444790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1103512764549021776) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 7517061131))) (node (node (node (lf 79791760605864921497911300) (lf 963880277192015912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1008916275210747976) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 8191264170624869285896) (lf 5973401685) (lf 5973401685)) (lf 3391797)) (node (node (lf 1269907) (lf 7896125292435443646508) (lf 1269907) (lf 1269907)) (node (lf 12953567408) (lf 117656200806486) (lf 12953567408) (lf 12953567408)) (node (lf 123709890961617) (lf 8191237156723686408214) (lf 123709890961617) (lf 123709890961617)) (lf 3506547)) (node (node (lf 14966579351) (lf 98964503085108) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 1103473179177041956) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 7969849215037097885734) (lf 69826572574823) (lf 69826572574823)) (lf 1026926277485690944)) (node (node (lf 1333091880732491784) (lf 963875879145439290) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62128917192781) (lf 6272568599774962565128) (lf 62128917192781) (lf 62128917192781)) (lf 991345) (lf 819740897981153308)))) (node (node (node (node (lf 1138821) (lf 954857684640038952) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 125352782102586) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 972852292208558088) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 112711552966797) (lf 117655261069352) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 1008918474234003532) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 7674638245168773726220) (lf 136904298930391) (lf 136904298930391)) (lf 3162439)) (node (node (lf 3691241495) (lf 1116987273641852972) (lf 3691241495) (lf 3691241495)) (node (lf 55531042054213) (lf 1117019159479058534) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 1071947978161569824) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 100064618266664)) (node (node (lf 12013887651) (lf 864791191127326774) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1103490771766001706) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 7674737344151785357360) (lf 2023669) (lf 2023669)) (lf 116555749425163))) (node (node (node (lf 2483101701) (lf 1026919677798285352) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 8412724209487914467392) (lf 4228243499) (lf 4228243499)) (node (lf 14832804037) (lf 8781397851398063046664) (lf 14832804037) (lf 14832804037)) (lf 3440925)) (node (node (lf 1695883) (lf 810742494819418156) (lf 1695883) (lf 1695883)) (node (lf 12953510069) (lf 9150593983432754987092) (lf 12953510069) (lf 12953510069)) (node (lf 1810645) (lf 882787994900365334) (lf 1810645) (lf 1810645)) (lf 3473749)) (node (node (lf 153937533730838) (lf 8486403092794760036404) (lf 153937533730838) (lf 153937533730838)) (node (lf 8412634141899923931268) (lf 1103496267042521096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007335) (lf 999917870841004064) (lf 15504007335) (lf 15504007335)) (lf 1026915279751708683)) (node (node (lf 125906229436579) (lf 8486457137089800208438) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871749) (lf 1103492972534120516) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479)) (lf 123154363039840))) (node (node (node (lf 73735) (lf 105557411708968) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 8265096218100487585864) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 8781505937789120135176) (lf 118211661586583) (lf 118211661586583)) (lf 3522857)) (node (node (lf 5436088337) (lf 864785690750566444) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956087) (lf 1008923971792142422) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926440472734) (lf 7969759134248457289750) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457383)) (node (node (lf 2214846487) (lf 9150548929844295155764) (lf 2214846487) (lf 2214846487)) (node (lf 7896134315035445444742) (lf 1103500666028621846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16644866248) (lf 7674737337554715590692) (lf 16644866248) (lf 16644866248)) (lf 98965107228724)) (node (node (lf 819750800901554310) (lf 8486529194683838267446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (lf 206716307161176) (lf 136347495825419))) (node (node (node (lf 109960827576454) (lf 109959619084328) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282405043) (lf 1026930674659786824) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 8191327221019652587528) (lf 5973401673) (lf 5973401673)) (lf 3522869)) (node (node (lf 12013723795) (lf 954857686519414828) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 8191246163922941165590) (lf 123709958062288) (lf 123709958062288)) (lf 3449251)) (node (node (lf 6509830173) (lf 900819985864540214) (lf 6509830173) (lf 6509830173)) (node (lf 12101460473106039095364) (lf 1103490771363348516) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110621361578709332299202606) (lf 7969876236634862157862) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 105562176995392)) (node (node (lf 90067113590792198824411146) (lf 105560230330426) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298454544) (lf 7305586267904576503816) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 925761) (lf 864776894657544220)))) (node (node (node (node (lf 1204359) (lf 1035922479140667432) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 8456634426) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 7527046286980976582794) (lf 1035951066443415592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503578662) (lf 1035940072937799756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 7969876222341210996748) (lf 136904298930377) (lf 136904298930377)) (lf 3342663)) (node (node (lf 100615985488019) (lf 8412535051706494795828) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681115941660810297348) (lf 8456634474) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789605) (lf 936853181466918944) (lf 15369789605) (lf 15369789605)) (lf 123154362794024)) (node (node (lf 29140078338083) (lf 7527172402059630149686) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893198019) (lf 1103486374122078256) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 8781623053369664536624) (lf 2023651) (lf 2023651)) (lf 1035945571368353878))) (node (node (node (lf 4630814725) (lf 98964502642728) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 1026926276613275712) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 7969759126551875895304) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 1433759) (lf 8264952087519248678956) (lf 1433759) (lf 1433759)) (node (lf 12886393012) (lf 1035944469642133588) (lf 12886393012) (lf 12886393012)) (node (lf 15101305037) (lf 999881586956828694) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 8412634130898297126964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 1103473177566429196) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7674611236765148987428) (lf 16577781959) (lf 16577781959)) (lf 819754097288069172)) (node (node (lf 810742502000967812) (lf 8412679167994082541622) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 1103512763743715396) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 8191327254005001420868) (lf 8523800631) (lf 8523800631)) (lf 125352782102539))) (node (node (node (lf 1122439) (lf 1008911876090232872) (lf 1122439) (lf 1122439)) (node (lf 91880723694654925561987088) (lf 954873080621727816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 7969876220142187741192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440941)) (node (node (lf 14026940557) (lf 8486367059599694495788) (lf 14026940557) (lf 14026940557)) (node (lf 106115691372703) (lf 1026938369899003990) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 7231979443291280621590) (lf 53332690018337) (lf 53332690018337)) (lf 3457387)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 134701985955872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 8781587017975575740452) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035927978913873974)) (node (node (lf 8486322024707295297670) (lf 1035927978309894198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 7453115184498247565320) (lf 16040730831) (lf 16040730831)) (lf 2007261) (lf 9329164400))) (node (node (node (lf 614411) (lf 1035940071326973992) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 109958679838792) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 6493929530858903093260) (lf 6510288981) (lf 6510288981)) (lf 3359035)) (node (node (lf 12147990661) (lf 8486466138791496826924) (lf 12147990661) (lf 12147990661)) (node (lf 13624713411) (lf 1117015860944175200) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 8781623039076013375510) (lf 7181475939) (lf 7181475939)) (lf 3416479)) (node (node (lf 87046201075363972919820304) (lf 1008906378532044854) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027399367) (lf 1103503965503078436) (lf 14027399367) (lf 14027399367)) (node (lf 131407076245678) (lf 8781623047872106397734) (lf 131407076245678) (lf 131407076245678)) (lf 1008916277022687304)) (node (node (lf 95669055742090) (lf 112158642372666) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085524113) (lf 8191029983444245594120) (lf 123709085524113) (lf 123709085524113)) (lf 3195139) (lf 918820093407363100)))) (node (node (node (node (lf 1335435) (lf 94566456066088) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 900825487046672448) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 186922882998354) (lf 7969732104954111623176) (lf 186922882998354) (lf 186922882998354)) (lf 3227927)) (node (node (lf 647215) (lf 1035953265466703912) (lf 647215) (lf 647215)) (node (lf 12282388647) (lf 8265105231896812109908) (lf 12282388647) (lf 12282388647)) (node (lf 14967005387) (lf 7969930265536739541004) (lf 14967005387) (lf 14967005387)) (lf 3457357)) (node (node (lf 963857191810515078) (lf 8265006135112823734324) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182403) (lf 134699301470216) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369543845) (lf 936856480001851424) (lf 15369543845) (lf 15369543845)) (lf 9060614184)) (node (node (lf 55528357437477) (lf 9150485880549023481910) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 1103496269726875696) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 8191246185913173721150) (lf 1728691) (lf 1728691)) (lf 1117010364661170262))) (node (node (node (lf 13221568645) (lf 918834384642424872) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 105561572851776) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 7674638242969750470664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211559)) (node (node (lf 1140957193) (lf 9150395803058917769260) (lf 1140957193) (lf 1140957193)) (node (lf 16644571316) (lf 1117009263874359380) (lf 16644571316) (lf 16644571316)) (node (lf 14832738461) (lf 7231862349700968775702) (lf 14832738461) (lf 14832738461)) (lf 3391845)) (node (node (lf 711654513434574986) (lf 8412670159695316156468) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98530627489893313900199942) (lf 1103496267310956556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 7305703376888051138596) (lf 16711999717) (lf 16711999717)) (lf 963869285364187188)) (node (node (lf 1026919682631049348) (lf 9150548930943806783542) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854109071898083468) (lf 1103512763877933126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130791) (lf 8781623070961850581072) (lf 16712130791) (lf 16712130791)) (lf 126451354222603))) (node (node (node (lf 1122313) (lf 1116998268757737512) (lf 1122313) (lf 1122313)) (node (lf 105564995961004) (lf 9150548940839411433544) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 936845489248239752) (lf 7822320301741961707564) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864796144030826654) (lf 1035945569153761366) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738332016672) (lf 8191210135125922136086) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309935)) (node (node (lf 10671579287) (lf 9150611980239078457396) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 134704133701664) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307430383788) (lf 7010528451209908797478) (lf 130307430383788) (lf 130307430383788)) (lf 100064618856502)) (node (node (lf 26940786647049) (lf 1116992771602710582) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8781280757807751200776) (lf 16040845519) (lf 16040845519)) (lf 1040505) (lf 864776894657396764))) (node (node (node (lf 1663115) (lf 963886874261880872) (lf 1663115) (lf 1663115)) (node (lf 20669964338) (lf 1117002667207360584) (lf 20669964338) (lf 20669964338)) (node (lf 66526963769417) (lf 972854491231813644) (lf 66526963769417) (lf 66526963769417)) (lf 3506491)) (node (node (lf 98966516678788) (lf 8412724198492798189612) (lf 98966516678788) (lf 98966516678788)) (node (lf 14161600707) (lf 1035953267077333092) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 855774093314916384) (lf 15369789603) (lf 15369789603)) (lf 85765799510027)) (node (node (lf 2886000675) (lf 1116992771199549494) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 1103490771497566246) (lf 114912455598217) (lf 114912455598217)) (node (lf 7583965233) (lf 8781505956480817807402) (lf 7583965233) (lf 7583965233)) (lf 963882479503720524)) (node (node (lf 26941055131685) (lf 116556688949306) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 7969687068957837836296) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3350935) (lf 1116978477548830748))))) (node (node (node (node (node (lf 548899) (lf 94561892663336) (lf 548899) (lf 548899)) (node (lf 1351106279510458380) (lf 123153758814266) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430150867) (lf 882780298318970888) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 95118293082253) (lf 1117009263874179112) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 9150548943038434689100) (lf 1482931) (lf 1482931)) (node (lf 119311441764553) (lf 7010528436916257636364) (lf 119311441764553) (lf 119311441764553)) (lf 3178821)) (node (node (lf 1237015) (lf 1026915281496997932) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1117018060370149476) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 1071946878649925664) (lf 195719848542276) (lf 195719848542276)) (lf 94567328481320)) (node (node (lf 11476983971) (lf 8265006136212335362102) (lf 11476983971) (lf 11476983971)) (node (lf 14027399305) (lf 1103512761730449446) (lf 14027399305) (lf 14027399305)) (node (lf 811059) (lf 8781505959779352690736) (lf 811059) (lf 811059)) (lf 112159246762060))) (node (node (node (lf 7158066364012550996100) (lf 954862082686615592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 8265105220901695832128) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 7674593206973476683784) (lf 121510599237829) (lf 121510599237829)) (lf 3195163)) (node (node (lf 1433745) (lf 8456634408) (lf 1433745) (lf 1433745)) (node (lf 16577388711) (lf 963886876946251860) (lf 16577388711) (lf 16577388711)) (node (lf 122060556288154) (lf 738672804677025814) (lf 122060556288154) (lf 122060556288154)) (lf 3375445)) (node (node (lf 5972959255) (lf 7822320306140008218676) (lf 5972959255) (lf 5972959255)) (node (lf 125908377182341) (lf 1103489669972656136) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238163494748198) (lf 972886377069330464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 900814492802809900)) (node (node (lf 88255274378863047984037892) (lf 918834387058524214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082885) (lf 1103496270666399806) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007221) (lf 8781623061066245931070) (lf 2007221) (lf 2007221)) (lf 1117015861950873696))) (node (node (node (lf 1613957) (lf 100062672109608) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 9150503904843137646664) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 7305766411889671651336) (lf 122610110881943) (lf 122610110881943)) (lf 3375401)) (node (node (lf 3288473609) (lf 8412535047308448284716) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 8412724221582542372950) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 7969741119849947774998) (lf 123710025162959) (lf 123710025162959)) (lf 3359079)) (node (node (lf 14832345229) (lf 8412679166894570913844) (lf 14832345229) (lf 14832345229)) (node (lf 127008023060679) (lf 1103486372377247766) (lf 127008023060679) (lf 127008023060679)) (node (lf 16644882660) (lf 8781505953182282924068) (lf 16644882660) (lf 16644882660)) (lf 98963563118603)) (node (node (lf 88859811120682653817520134) (lf 1008906379606097974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1103512765085892696) (lf 7449731147) (lf 7449731147)) (lf 16577650871) (lf 136348770959466))) (node (node (node (lf 79174032212100) (lf 1008916274136809512) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 9150593976835685220424) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 7969930263337716285448) (lf 66526963769431) (lf 66526963769431)) (lf 3424565)) (node (node (lf 1466515) (lf 9150503889449974857772) (lf 1466515) (lf 1466515)) (node (lf 1597507) (lf 1117010363788755030) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 8781532967083465801750) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619)) (node (node (lf 14966841503) (lf 1116991671688364084) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 1103478676735262756) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 8191210143922015158310) (lf 69826572574767) (lf 69826572574767)) (lf 105562176880704)) (node (node (lf 1400875) (lf 1008911876090232890) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 6493929528659879837704) (lf 62128917192777) (lf 62128917192777)) (lf 991329) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204357) (lf 963864884028997672) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 1117019159478976570) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761491) (lf 999873890375434248) (lf 1761491) (lf 1761491)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 1117010363385823272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 9150593979034708475980) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 7969786150348663422988) (lf 123709622493385) (lf 123709622493385)) (lf 3211591)) (node (node (lf 5838725143) (lf 94566456623148) (lf 5838725143) (lf 5838725143)) (node (lf 55531042086981) (lf 126452293828710) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848296484) (lf 891806189405683744) (lf 195719848296484) (lf 195719848296484)) (lf 109960491499560)) (node (node (lf 15235113123) (lf 864791191529979958) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 1103492970789290026) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007267) (lf 7969885249331675054128) (lf 2007267) (lf 2007267)) (lf 1117009265149542484))) (node (node (node (lf 4630585349) (lf 1035926877187244072) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 1008911877164236864) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 6494019600652427411464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490077)) (node (node (lf 1302663) (lf 7084360466799689891884) (lf 1302663) (lf 1302663)) (node (lf 16711606453) (lf 1008922873220038740) (lf 16711606453) (lf 16711606453)) (node (lf 1810637) (lf 891795194289324054) (lf 1810637) (lf 1810637)) (lf 3490133)) (node (node (lf 153937533648904) (lf 900818889037381684) (lf 153937533648904) (lf 153937533648904)) (node (lf 8412670170696942895236) (lf 1103500665089097736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 7305658340891777351716) (lf 16577847527) (lf 16577847527)) (lf 94565113888779)) (node (node (lf 125906229502117) (lf 954863184077553718) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 1103496271069052996) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 8191246189211708604484) (lf 8121147447) (lf 8121147447)) (lf 1035953267681312868))) (node (node (node (lf 188423) (lf 112155286781992) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 954873079279550536) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (lf 3162411)) (node (node (lf 5436219409) (lf 1026915279751823404) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705591) (lf 9150593984532266614870) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 8781415873493153955862) (lf 1843297) (lf 1843297)) (lf 3359083)) (node (node (lf 4228128799) (lf 963869284760207412) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 1103512760656707606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 7969885242734605287460) (lf 61030076604459) (lf 61030076604459)) (lf 98964502642699)) (node (node (lf 1035923583015338118) (lf 1026920778115612726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 6493884492663606050824) (lf 14027448523) (lf 14027448523)) (lf 2040055) (lf 136348770959472))) (node (node (node (lf 106507) (lf 954875276826345512) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 1035937872572366920) (lf 12148170915) (lf 12148170915)) (node (lf 8120901719) (lf 8781623031379431981064) (lf 8120901719) (lf 8120901719)) (lf 3359031)) (node (node (lf 12147990675) (lf 954857687458938924) (lf 12147990675) (lf 12147990675)) (node (lf 5570617411) (lf 1026943868799320160) (lf 5570617411) (lf 5570617411)) (node (lf 123709823844560) (lf 7969903249436533407766) (lf 123709823844560) (lf 123709823844560)) (lf 3506553)) (node (node (lf 4362346513) (lf 918834384642457654) (lf 4362346513) (lf 4362346513)) (node (lf 12101460473106039078920) (lf 1103492970386636836) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040902862) (lf 7674737338654227218470) (lf 16040902862) (lf 16040902862)) (lf 105561572507659)) (node (node (lf 90068884478223274941366282) (lf 105560632983610) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 7453160220494521352200) (lf 123709085573325) (lf 123709085573325)) (lf 794689) (lf 85770363158556)))) (node (node (node (node (lf 1335431) (lf 94565113888808) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 136347898544186) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 7231862342004387381256) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 7527046286980775231620) (lf 123152819290152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 1117004865827897420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117012018962530504) (lf 8781532961585907662860) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3408201)) (node (node (lf 118209782145171) (lf 819754095744565300) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853827) (lf 136347898544234) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 972881979022753824) (lf 125909316706469) (lf 125909316706469)) (lf 125353386082344)) (node (node (lf 55528357404707) (lf 8265042165009354391606) (lf 55528357404707) (lf 55528357404707)) (node (lf 927853687049044106) (lf 1103489672657010736) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7305793463174249873470) (lf 2023635) (lf 2023635)) (lf 117655261069319))) (node (node (node (lf 9463472261) (lf 100059450884136) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 1035933474928508992) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 8191120055436793167880) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 1695903) (lf 8412526040109193527340) (lf 1695903) (lf 1695903)) (node (lf 136352328237236) (lf 1035944470044786772) (lf 136352328237236) (lf 136352328237236)) (node (lf 15101304989) (lf 6125057705276382412822) (lf 15101304989) (lf 15101304989)) (lf 3440993)) (node (node (lf 10404098780955983101962) (lf 8486421107193269551156) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 47834058006599) (lf 1103478675124649996) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 7969759141945038684196) (lf 16577781927) (lf 16577781927)) (lf 98965375107124)) (node (node (lf 1026919682631049378) (lf 8486466144289054965814) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306155323533) (lf 1103496271203270726) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 7969930297422576746566) (lf 7986798679) (lf 7986798679)) (lf 125353654730852))) (node (node (node (lf 1237127) (lf 1026926274868150312) (lf 1237127) (lf 1237127)) (node (lf 91882494649641645491191824) (lf 8265105225299742343240) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076770979996205891734) (lf 8191237149027105013768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457325)) (node (node (lf 11879456905) (lf 864785693971841068) (lf 11879456905) (lf 11879456905)) (node (lf 105565935550638) (lf 1026938370301657174) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338129) (lf 7305766419586253045782) (lf 6510338129) (lf 6510338129)) (lf 3506539)) (node (node (lf 4228112407) (lf 1008905281033994292) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 134702925594656) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 8191327236412815376420) (lf 15906676941) (lf 15906676941)) (lf 100064618741814)) (node (node (lf 26940786663461) (lf 100064014712886) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 7674476113383164837896) (lf 13893198023) (lf 13893198023)) (lf 1941725) (lf 136348502573176))) (node (node (node (lf 1155211) (lf 112157300195368) (lf 1155211) (lf 1155211)) (node (lf 819754100241744018) (lf 109959619362888) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426865737) (lf 7010438364923710062604) (lf 66526426865737) (lf 66526426865737)) (lf 3391803)) (node (node (lf 14295474309) (lf 963864885371519020) (lf 14295474309) (lf 14295474309)) (node (lf 14161584323) (lf 123153758945376) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 855768595756744730) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 1335331) (lf 1026920777309962294) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1103512761596231716) (lf 14564270279) (lf 14564270279)) (node (lf 7584211025) (lf 7010555475006696325162) (lf 7584211025) (lf 7584211025)) (lf 109960223391816)) (node (node (lf 94569476931722) (lf 1035944469373550650) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322191048) (lf 8781325793804024987656) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260675) (lf 8486466129995403804700)))) (node (node (node (node (lf 1597579) (lf 819754091852234792) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 918839884616663104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 186922681647172) (lf 8781388844198808289288) (lf 186922681647172) (lf 186922681647172)) (lf 3408153)) (node (node (lf 81605370723245044590002182) (lf 125351842578472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388631) (lf 8412679184486756958292) (lf 12282388631) (lf 12282388631)) (node (lf 14967005339) (lf 8781650055176219508748) (lf 14967005339) (lf 14967005339)) (lf 3490125)) (node (node (lf 963870385950048390) (lf 8412580087702768582708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747322053) (lf 1103472077786349576) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 972885277557686304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136348502523944)) (node (node (lf 55528894308389) (lf 900819989488533558) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1103500667773452336) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 7969903271426765963326) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 117656804900950))) (node (node (node (lf 1155205) (lf 954863182198259752) (lf 1155205) (lf 1155205)) (node (lf 11745452199) (lf 1116998268758130752) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7969786148149640167432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 2214731789) (lf 810742499382820908) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 116556689129556) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 7305649325995941199894) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 1286173) (lf 8486457135990288580660) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1103512759985618956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 7674638258362913259556) (lf 15504023753) (lf 15504023753)) (lf 963869282075574283)) (node (node (lf 1368103) (lf 963870384271835190) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1103496271471706186) (lf 5436465227) (lf 5436465227)) (lf 16712130775) (lf 1117019160485757030))) (node (node (node (lf 2751602697) (lf 105561572507688) (lf 2751602697) (lf 2751602697)) (node (lf 97318457409680) (lf 963880279876485192) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348821) (lf 8191246156226359771144) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 1204243) (lf 7896107278036934131756) (lf 1204243) (lf 1204243)) (node (lf 105015575691422) (lf 1035945569556414550) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025212121) (lf 7305793441184017317910) (lf 123710025212121) (lf 123710025212121)) (lf 3482023)) (node (node (lf 12819095707) (lf 1026919679543509044) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 134704670638112) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 8781415882289246978086) (lf 1957999) (lf 1957999)) (lf 116553870163979)) (node (node (lf 1333091880732508196) (lf 900825483422728250) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1712209) (lf 675614713043927048) (lf 1712209) (lf 1712209)) (lf 1040497) (lf 1008892084880736284))) (node (node (node (lf 1155085) (lf 1008922871206674472) (lf 1155085) (lf 1155085)) (node (lf 169328347856932) (lf 954875278705459276) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288969) (lf 7010501415318493364236) (lf 6510288969) (lf 6510288969)) (lf 3162431)) (node (node (lf 116558702723204) (lf 1008900881645305900) (lf 116558702723204) (lf 116558702723204)) (node (lf 15235342531) (lf 125351842627684) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 882795691481792544) (lf 15504007363) (lf 15504007363)) (lf 1116978478555529244)) (node (node (lf 11208532131) (lf 7379562420672666271798) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1103492970520854566) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 7674728333653995716650) (lf 974947) (lf 974947)) (lf 1026932871938015243)) (node (node (lf 26941055131661) (lf 1117010363385823290) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 738665108095631368) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3514795) (lf 85770363600924))))))
set_option maxRecDepth 524288 in
private def p20488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb26f0c5a10bb1185e30986169bbf0ba419f4dd7899e126a327c07303fa05ec32742f785f20bdc2cf47ed8cde198a37bc2170bb11bce11281d70de51bd608184bb02911bce060803104061b7a378c03b1ba51bb62ef82d08dcb038c6eb46e19c460cfa327c2230c9d1b7e0378e208bf301bc2fc46dd80a2382a36dc05b1bbd17ce1e285f28007014c001445388a61152365c0451bc11afe02d87ec8d430f043504065809a019209ac0710269070e02881c2810b01bc04241ef80e607ba09bc071026d0d060298340867f014c19f408380de020a19ec05306790d1602983448687014c1a141c780a2071a0e4c0510391071602881c4871f01d41c746b98dda1b2a339c6ed0ce5188637686208d0b1bb435f462b8dea18aa309c6f10c2517c637885f08cdb1a14336465b8d0a196a326c6850c99189634286248d5f1ae4357469f8d721a7a317c6b90c5d1b5636f86d48d9b1b7c366469d8dbe1a72360c6df0d8117ee37b85fa8d9f1bdc36746c78dee1b1a35ac6b50db918e635a86388c6b1b6c31a45f58de617d2344c6f30d1118de37986368b171b942c545fb8dc2162a004c5fb001117de2fb80088beb17d400445f18be20022723c0591c8d100603d84009bcf01146f3409780ee025a049c0770125073602c81cc872f01f41cb41d180b207420e7c059039d074e02c81d283f301ec0fc41f380f607ca0fac07b03e907de03d81f6869f016c1a7411b80ae046a090c0570241048e02b812280db0154036409180ee0242047c077011d025603b8094823f015c08f411d80ae047228fc5a30a3d10be2d2842e80d30154034413d80f204f21a8c05b06a10d4e02d8352869b016c1a64e4b80f6392a6ecc2fb1bb1075602c81d48c9f193c0f74e678412387e33486578dbe195a34cc55b0435194670f865086ab016c1aa46838d061a62033c05500cd38a61a3845683e338a40f84dc780f6371a068c3db0a7500de01b805501a11fb606d83d1017517e62fc80848fcb1f9416687ec9ccb08f41304e638d1a18022f9c04d00ea17cc3024e6186ae0ffa72fc07b046e02ea72ec2a905bd396e05480b904bd396605482608c0b0efc02682ed0c091a86026860586c20cfa04fc605013d185e35083ea8487090c2b946058c2e1814032461b8c36027a72bc42b0935395605280b504bd184e309809e9c17382c0e246e38dea1b8c2c54e53859620da6ebc0451bad394605b80b50ae538ae0228e2a8d031b6c34046158012027c30a85f48dcf0a2c15c468b8dce1a2a34ac6830d2917e62fc809e9c9301ec7244e1782fe385a727c5dd160939362e582b88ceb016433a415f82be08ec16d41ed80e607b2725c23703f119de37a86768cbb015432e4a3d8bbe28f2724c187047e07e2723c23903993916334864b8dbe192a703c0a5015e019a33ac2391c0d0b0e13482c30cea1bdc721c66304f9258e2ef89629c830dd41fd4e399c722c5a30cc619013d1aa637a86a89c7f09a413e4e3d84d20b0a32ec0d700cd193e327865d04a926364f6898d05920b3c51e498d93ae0b2c4c64e3b8bda2c5271cc5e5162938de134827a9c6b057c16f4e3387aa15ca718c3d5017538b61248e2d05bd38be12485729c5b02dc2b94e2b851606d2707c2691c1d38a604f86150ca1384e02a80d9070e01b231fc6e70c7d181637386048c3b015c70942a380ae0a8a089c04f013e18740894e0f84f61aac16146438dee19d2306c6f30c1918ee2c58e0f0d7517f6379865082fb01440be45f98c261bc430545f38d2a027c2fe861a800718ec32185f30bf2180434980029c4f185c04f400380060192712c09f067e185c348c6e70d21388e32186b50d2505f60be81c49c37386c04f4e21810609543068e1f8de6197a033c03900cd387603e83cf0175187630e86e70c2d386e30c82570cc317e4330400380060cfa70bc24500b2385a314c6db0c5138660cf8ac69c2f0a840e64e119c2218ea70ac6f10c75189e37986268d1b1bc434646158de61852068c0d100cd384e071811a9c231bc43004e0f8dee1b820dec07b037938362fc86428da31bd436842a382c6038c151811a9c17190c04f85f90c3106f612081f4836f06dc00881bc9c1301641228e0782fe0732035c05500d5381670089111c07177c4864e018bba179448742d987b6139a16bc2d9016a0b5a6ffc5a5063e12e421746ab8d5619d20c5c1890316167a6fec6eb0ccb1bd43324dfb8306009a6fcc253120519be37b866e9bef07046b946ab8dee198a14bc111052d188e37686aa8bff17fc3114df580c611b45f94df3896e05226f8c6a70d671bdc35946678dda199a6f7c5df120d100611f81f287ef0fdc05484009bdb1184202841a9bd7003c011832a9bd3015406b80669bcf0a2407380fc9bcb038c07e4de38a56167a6f0c0fd004206e232ec6f10cb919fe378867e9bbf0d3c6eec52b0a6a167a6edc0ad0166009a0c1c183030a167a229c5c308a6016c1eb834e9bb3016c1eb834c9baf0a2c07e4dd58b2a166422a4dd380aa019a6e8c4b50779373e2ad85d89b9b08f42ba445988b2165c2294dcb89c217626e4c4bd0bb1371e12181f49b8b1bac35ec6f50d79370e25a85d887e30fc41fa80ba9b8337045558463159937062338473154536a6205840d004d359e6d48d9d0a46359a0eac187047e07526dfc1c103bd2a3e1f183e7151d) (ReplayFast.packedGroup 6 0x17342fd86e8813717743cf4007899e11f4003809b00aa016c26783571e36316a04dc47f01351376334864b03c1026e23e800701360d5c05980b1014601541ff857318d5026e2af80af000e11f404d83570166028c02d805900aa002c00b83ff18d2306c633828b093206e42a584450a2a14ea04dc47d000e026c23f84dd0d6e188409846f9897210a231ec5990b2a115a04dc3570166028c23e83ff013510a600a800b1e3a040a0e1c5a71b91026e0038055013611fc633409b80aa001c6348b2d06ae02bc72b8c5309360ba401a84290386026c61e8619821217622fac54d0a9613e428f41098162028c2a6855904bd026e02b805517e2053402c8c2702f2075c065809b0211070e02a806f00e22f5c5fd816d028a1be2084c2250096186470681090385026e02c8055184e089402b8bf10096026c19c83c5038a318431e85f501c212845fd447d800e0d5c057805708fa395c7a6835d1ea23d4e78d812519c13d460578e571e9f02cc05183ff1a393d3605980a300b63d341ff8d249e9b02cc051805b00ae0ffc0928ce888fb179c23e836306ba001c1ab80af0166028c02c801707fe35cc6d98f491aa6076438f4f4b99e204946954f498a3a3a9223ec0af1e9211f42f087d69e93001c1ab80b30146016c1ff8db6996b170c65a45838cca0a0a21ec5890b0610f27a3c1251a353d1628c85d89d43156c04683bc800f0f9c05785e70f95000600380011d413d0e2578ee08213043408486149e8300640058519065d3cfe2ac85d89e7b1abc2104f3b80b6015c1b08f3999d604946934f3780b2015c79ac129025632a2799cc15025232ea6b0c12717fd32de21c8cb69a5f34bc0ee8d609e6316fc65a477380b6016402a835f06d630923b8c77308be11c43b847738ee611843c84f2f83ae076461f4f2d9df23b1a795ccc1183a04946814f29998e04946854f2784ce067c2798ec70b7218ea792c129196d34b6696879108fe1dc2696c46908da1dca65ac05b00ae101c22b40af996a174405980af099a015c02d85bf19e7103c22b4cb58ba232d402b8cf31e4a3c9c0928d2c996b17447928f291e4e015c0958cb49e53174479281291e4f016c02b805518da2fd421c8c5e9e4b015c2e8805b08b21e7c2f087909e47002c00b85570ab606ea790c4b10bb13c7e71f866b0d5e1d6a78ecee1097a03fa78dc0b301460ffa78cc38900d93c5e11286dc8007000c0e24f158b3216740c84f1385d20d6c19e4f1184660712787c10301fa3c3625d842e813b0cfc04e81c49e17376c1a74e5d848a3972181c3030b3d3c260a281049e0f101c2e3859e9e0b00e40354f03892637fa780c58704fd3bb627a85068b0316042c18eec9dff12dc2754efd8bae052401f80929df713d42848ef98f861b123eac07700f615640d7821e8f1f0fcc277458b8d5e162a253c78f094e17942ee87d49def123c2174ef58a123bce36086689c53099c13e4df180ee01e46f94d3b8b8638a2645c56d0d6a186263fc20103fa322a3d5cc7f03fe34ea3cec19d1dc91bbe20e86af0dde17323c7c2b30dea1e3a36ac07d00f212b436a478f8036003415980fc852f16ec14b475b880a119420e44a78f56129c2568ef0894f1d6c03e80791dbe129c254879d097e100c204878f0b760444232843f1be21072778c01b001a03fa3d5ceef096e1eaa777c07700f20522776c41d1dd709f473dc66d0d611bd603b801b001a01e437a46d5881212a2294c5290b3d19ee36a867a8f5739ec3d54ee98d82141a773c19d1d8d3b9627a85089dc702ac050825e9dc3169c2ec4edf80fa01e420784a89dbb175c0a44edb910221bc1858862831f06340c7859e9db3133405283fc9daf135426d8c689dab07640bc81a49da717942ee8a7a9da33b3c76885df0bc628fa768cb190bda290a767c5e50bba17a4520468380ae3b3a286c4f50a19002634180089d9f016c22c4e9f87820d8474f83429d9b0dac1b38ce29d970114081424180f6090405d4bef97ee153c5f7465189fe17142cf41ed8446095432881ec9d930f6c1a9433387ae0cca131c21501a6024a12ec263014e0972763c4f30a113b16202845f08391aee36386ba9d8712cc2174ec1881e1292082c0e502790406082800f02013afe2048dfe9d7b1024217433385f60d3a194c32900260cca75dc0d501251f0e336827a8f7b1f0c2ef87bc88371aa435e85070b0a106a75cc3230a3d1aae3558e3e9d6f158c2a946a38d121a8a75ac4fd09f6009a759c40909453ac613482c49d5f01d40398ead89ea155271ac2411c693aae00781b49d5312bc2544ea780860242752c28b1d4701140dc4c8d8c1a1a3a05ec0c9017a031c6464ea1867e3a7e73180649d3b169c2d181b89b170d741b18d8a9d370574075813c9d33156c1dd4e978152029c2b94e9582ba046a749c40f095613042514e91818600cc1d080849d1f097c746c0b907f50e161c2806c9d1700b40324e898a06167a743c4b90b4a176217fc4bb0bb10bf617f82fd0b3d3a161da85d883e301cc11682bf03e13a0e17b832a9d0338440e14e239c46071a73fc0db04c139f61ed83549cf717ac3e7423b847639e606982609cef008407e4e7582ca046a739c23d04bd39c606d83fa826b0afc0aa81349cdf121c2038dfe9cdb0ba419e4e6b85ee0cba711ce23068539a61ed834c9c430f441a64e0b804a)) (q (ReplayFast.packedGroup 6 0xd7400480570ae5002600b83570032002c004842b065500261ab8009002d04de02b805502a205645ef410b86ae1532042c6b10cda0a0a00bc10b002a002c09b810b0bae0d5c00b80b301461be41fc40178216001c25f868300b6005c1c78339010a0d142148db71a4e0d9c26c828f1b5910a61ab805b00ae1dc41b4836b1b5633a421684370f150ce625f838f0d060d5c02a83390ee20d8c1af843506b61e2c2168c52867312fc341805900ae005c19c835d06c236cc6b98cf11e9210ec6a981d90e250e3e00a800b026f12dc25980fe8217001c25f84e906ae3c6c25f8683021604dc6968339897e1a0c02b8055181a319c5f984d908761e4209bc05706c20d8c7a5410b86ae3c6c25f868300b602146968f3b1b6d021625f868300b6015c02a8c0918ba3b5c5f684370f21001e1ab847d000e0ce409b836106ba0d8c1c7808509de0d5c1b0835d06c60e3c08580b30162028c12f83fa871f0e3c6da84e11b65021619c8137000e02121d9c1a10506024e779850e810b0d5c1ae83630216024c042410b87662ec2049c36306ba0d5c05980b10146016402b804b002e17640858ce31ada362c5fd80c7044a347c1fd8db1029a0e642ad83b7078a07cc64a80931b0102161b1835d06c20d5c02c80570096006400580171ae62f0c6d98cf11b2617647a480c703b614647a08d53065a10a401683990ab60ee464e82030c32021209bc47d000e0ce402d8057026e133c1b5812919d1133e02d83571b6e0d9c2678dac82fb08ac0be41378672001c02b805b026e3ce2085c0b30146042a09bc33906d2016c09b839f873e346a12fcdcf04bd0e7e02d8057024a337a049c02b012504de051835701660fec23e8007067204dc27083b31d0904de1ab80b30146016c6dd8bbb06d20dac6d78db9073e04da19cc00708fa0d5c02d80550672137c62e8c5b06ca133c62744df80aa0d5c26f8c6706b2133c62a4619821e1caa26fc05506ae0d7c1ad8c53099f13bc1c7c019001610b425a832a86730ce41c744458c6e197a1c7c0a306ae02cc1fd433988fa001c1c784cf09be1112042c22502f2080c2fc80850672183c31f81c489bf016c02a8b2f16520d6c59344458c320e6427083570162028c02d805700aa012c00b863318ba2fcc6068c1d18aa053401a85d917f6156c1db8c6304be07cc5ec83c5187e137c05f84450bf118ce02d805700aa18cc5f68127181118ce02b805506b62fac0938c068c4f075c78b46198016005c1458f231d3a372a2afcbe11ac230722a2c12717c5137e02c8055044a088c61044cf86ae0ecc1da847d000e372c1c7444583fe080c6094429996a3cc42a243b38032002c2d285a3065d0e3e1ab805b00aa31b462f835f06b631a462b838f073f006400583b3085a0caa1c7c05500b6317c636835b18ae0d7c6348b3106ae02cc05181378bb2042e1da83fa800f11f41ab80550abe001c27184e5181e015459885d102161864620410b80ae01545fa814d019602cc05183fb00aa2cc40048c570bb20e6402a80591856089402d8c5f0162012c00b8bfb0ab60edc63281f317b60f1461b8033012707fc2fc40098856042a003c55f06ae015400c800b000e00246348359099e315a004c47d0abe001c1ab84df00120d64049805900aa006400584cf1845042e0858428812704dc08480a300aa002c08585d10a9a155c2ac851b0126305c0188bd0826f015c02a810902162fac603814d019a17441e08055009604dc61880730456184c305854d0166028c02a80190016155c2ac851b01260e5c60b8bd118a208041ce8084826f02c400b81f30ab21532085c42b1e81026e2d3809a82133b8400a800b0bb2026e2d28102801311f426f855f00aa2cb42ec85d106ae1adc003855f00aa11f404d842b18a6108c24285d100ae2fc402c8c2709be02cc05180190016042407c828b0122306c5eb803502f200241cb8c60801301bc174804b078a0e7c3be838f02160022084c055002a002c07e8109026e12840a2843d98c20e7c5eb4137816600641cb84a882131e142ee8786813701542e88b2d09be0d5c00a800b0206125c2ec8287088a110404d40078abe016c02a800718b5026e2cf85110a99001e2af805500b6174423e8c5f0982026c02a855f00b6015c5f6847d18be302406685d109820d5c24b84df000e042c088843d0eb204243b5816b0dfe03e415e410980aa016c02b8bed029a01646128b29002a002c17082ad0e3e1d2407e813f02ea176431981090c4e30ec172813703ae0b1c7078760887b01542af805b00ae2fb422e847d18be30242e884c102220d5c24b85ad0b9a1bac37486650d6610f42ee827d0eba1d3407c82ad0e0205ac3b6455f88fa1e9c2af4bfb8166028c1d583fa8f4f0d741b3805b00ae1e7c2718ced024a34a23cfc05b00ae33a43cdc1251a49157e2af847c8ee7346c1b08d1c899f10ac267471587f61ade2ab854c8abf0d5c00c80150016157c215832f065603fc310c5a30aae37222afc05b00ae157c1b08f4719bd157e2af857399c2049468e455f89c633940928d20899f0cbc1958557085111f600380af05270a4c3d342ef81463982147cf49051e0bba1a2c05b00b235c43b98d6e85df353c1b58d4c852717943d1428f83b21c52089c0b301460fea04dc09b0f35001629182331c4e1a441a2800505e20bbc0898293051e) (q (ReplayFast.packedGroup 6 0x3026127820488e33024238848101622a92604cc0f18163022607ca9d155a11ac5264c0b88c611dc52b4c0994ce11845674bfb8b5216bc2d589d497eb0f941f3892489b7168c7a244d588de120c52b44d189a2368c26d8d1889a313542688d1489b3345c6d084d91b492fc611b81f297b70bd41cb4bc3833609ea5ddc4fd09f23c2a57cc403085d2bce2038489085d2ad601f808e8f6306843d84aaf8046004c07e4a738b8a14042cf4a6f80c604c251ec5990b2e072c29d4a2385ea25ae023832c92d3170c2cf49579dea0a0a00bc0cb002d11f623e81de910306840cd888092a706840cf8808929b179c577441b861e106a48ec8cb022223ea433ceeb08411b0e79e86c290c3067c40e47d7861e141a3e5c6690d823b1a3e4c2670b7217ea3e2c26704f51efe77982828f7b3bac3ad47b58d62189409847b382221ac4312812c8607170c1a3845086030c0418147b1833e20423d5c46308e62b1a3d3cb070bc22bb23d2c40308391e8614a87ed1c511e7e1e784e68f230354048478d833e3b1a3c5c3cf072d1e2617d83d7072d1e1e25c83a71d791e162de853a8f03170c29d477f81e2009a3bec0e501f91de643385ef10a51dce3b985eb0bca2ab23b9caab0bce2b023b8c76f0bbe1774560476f95861794562476b8ed6177c2f08aaa8ed72b0c2f58aae8ec31d843b585df0bba2bd23b5c76115ee179457c47618bc217ac2f38b188ebb177c57947598eb2254c2ef89568eb317842f589688e9f008c00981028e9b004c0dc45e98bd228ea3a4c411004d1d1e25a8de08e67170c228472f883e1cb635786c28e571bac33286a90e5309f42c4841c8e4713d4284471f9576159455a47158ac615a45384713822237d2388c5630ad22ada380c4130b3d185e06786168dff1bfc51285df14451bfe2f185ed15851bee2b08ab88d0b1bec2f685ef0d091bee37d85e10bbe28ba37dca410bd628c237cc6f90bda17bc4a946f9923a17ac49046e98a7615041a646df8dbe178c71d43e987d229d236fca3d147506c60d8851e8daf38e42ef85dd16251b3e36785df0bca1f5a367c7d10bba1f2a35bc6b70bbe17b449146b792d2178c49046a38bba17944b4469f8cbe177c2f2896a8d372bbc2ef8aea8d0b2bdc2f18a2e8d070dd429d85468cbf25a42ee896688e311c4239845f14b919664b0856912d11956239845f129907c60aa81f08ca7030436f463f98fe1eaa319c3d31db1189e0648e9e8be703242f946198b4a3c1a2fcc02d1da910a62598ef683130624214457d897a3a822bcc1631cb915ce0758e948aa7122479843df9b0635fc1ae8c32874701c4037814284131e942f087d280e701c40398eb080eb154c3e284e10aa608242b983990bae157403a80730af21f341d1869b0d9e155427b853d0f790e8e2bc87cd00ea01bc1d283a307be15f42fc84ef0f4917e61f085f88afb15f43c683090bf3150c3bc457d892612443bc83e10f4915e62ee87d28ae7175c03a806f0ab21ecc75786d70d3e0e94183830f06161e343bc8409085e123c24987a50bce1f322a9c4e10aa6177c3e4456f8bbe17b43b745538412154c03a80730ade3abc75b85728aef05fc0e645738e6615643da456f8412154c36986850bbe1ccc2ac87b509ea1424391455380ea01bc03985730aa61b6436b865b0d3e15bc103457380de01cc2b98579040d15ce03a806f0cb21a7c2bb83a2841301d403982090ab2155c3c087830e5215cc75b87888ae701bc03986d90cb6081c12787108413082403780730efe156c39687b30f6215cc103824f0e3115ce03a80730ca61b3c75b87b48a13067c2844209841215cc2ad87811d5e13d436986850a12067c38845738e5e3abc27a86d30d0a14240cf8704841301bc03981a10412195433386850ae33c0428444e189c21d1a2b7c57d07451396243842e89c3177c3a744df8472074a267c19d03c23b1c23ec6bd0c91116e010800f037110a614e81d0868305fc0e84001818e000204ac2e90681000e06a809480030004001440187d229cc2b08a7687d315942b18a6e873f0c3c1868860871f018c45443458812129219cc16102090bbe2cf82f705271404013428f85e638820b8c1870801001e69781db000d04de071829f0235043e2b780b90ae104261b283a10066030c1e082e902123c4c34786910d121a94188847507d104261b283a10066030c232846906221a8c1f440b188ca11a42378aac80b70ba41e083a100663a442fc860f021e1a4419e404b81ae3c6200cc5231e21005e0bc8626801338340e2400783b234f2002c0b30212028c1ab83ff001200640848017000e016c02a85d105de001462d84d9052500160048019002e17441ab8007097e016c02b81090932126c211845b0b8602c41778431026e117402c805507920a3c002835909b2308c62c85230f41001602c80550096309c63585230f421efc37d8171000902c605980b10ae90bbe02d80550227301c60583591811042600b8007097e0e3c08483570ba2044a147c05700aa2fac0acc35917e1044e2eb815909d5006600b828f0032044c2728108822702cc177801982260d9c00c879e851f005c089836700320d5c2e8879f02b302cc051871482a304943b941138012006402d839e8033005c0898019096a0d5c2e886b70211044e1b0835d00120d5c02b8f531e9d00661ab811306c2) (ReplayFast.packedGroup 6 0x71e0bc81d9038d22d6558819f110d20ae4158951033a22d23d8c7b111fa066c4494e199c32222a7b7c211036d220644085a30b4a3dbc40648818b4616944404f6f833e23aa7b6c5a30b4a169c554887f033e24ea7b5ceeb05c918ee31d850680131a4c0bc822500113da6119822517413d9e0bc822503892bbe3468686875f0ebc1984a0394062bba7b2c5c505550b1613481eb05893d8e1a3854c993b16e464e4f619c8a395a7afc6c70cc50bfe2d282fe9ebb067c1338efa9e2737140134e0b9d520ce42514d918022382a4f6c03f012d233e01f802701e2025a456c4b9064610ba403c04d009e014c5f6444587820f0c6c841a5818e088c0bd802d03fa077412a844503490f1e2d284ad0bb10afe25d8f1283e3233c456819f100d05be15f83c70a9e07c40b789ec9eb7101c21780471bc93d6625984851eaf011c2174e2f859e09ac1604db587ba38ba4f5c0e51b69139620384e4931728e44f582cf13153d5612281cc9ea7053c066861a922b0f441a94069802601a2419c8a11066068440d48c7833606744ae48ab915624540cd88c69157067c0ce88aa9ea30a2c3654f4f9e9e04ac0928cd29e9f3d445f34f019e9e04ac7804f51824e30fa7a7cc1d024e2f827a6ce5301f93d2e00f832c9e8f0dec2774f459b8a03f27a0c1831d493cf60c781f29bfb11ac2d685cd1bfa2f0a79dc2df014e0fea651c14f19450f16196802301f90dc62ec83b51ce10a3e1b8828e85db0bb41e2833e9e73029405b83fa89b3003c26c413d82c204f2798c16502413c8e43a80811029333e0248027063a333a730c17b03fa07b226cc02306591346012802304ee0bda1c2c0d9070908fe26884d8830f061c11f81cc9c0f038c703811a81d703ac7304f1d8072040a1ebc3d705f60d5278dc40708a91fe63fc8a3102da1fc23fcc17302d61fe26e6c23d1cb2373278cc0e3023d091e12381d29e2f058c090479f89861e7c2514ccf809206ea63dcccf040231ea501ca03059e2702789cda9085d3c46209845680030894000409f809a027a383c18b03a10a9e03d807704321c1a0c4c18906aa31fc01282a703a13c1e1e48f12868b12b41a246978d521a5a780c12519813be671f8e7b1d893bde063806480330f2c0bc80188f5b1694211859e8f471e8c2ef87ac9d7b0c843704dbf811a36fa690c4b51a413ae62ab8eb89af312ac6bc413b896204ea370c4ad1d79016e027805a8033148c37080189dd7096c12c80ba9db3011c6f580fe9daf123c2744ed5824a33aa195c04706553ade110821f04b207e21ddc07700fa0eea757c11708ae383422a47758902120c3ba4d579a8a355c6ac4eab829203947654d89808e040a521cd8914853a8620883049d3f07ac1024d7989823b02647c0450369322626084e88e03170c3804c878c7e35dc64382031a6532066408d79191e08046a04c81990207f41018c88990332040ff8d369d330b3416588c09aaf176c6ab4e9587a6133209dc13b1b693a1611b81f4807b00f403543f9814a0fe2730c15d0239394e0108eaa83df153c0f74e0d87b60d3a6c6ce0d1221362650b82c913b930f661e8d8906ba363220bc4b1082e04ec7298e5d8d3a12a2729c4b11b7612941cb813b1bb5373e09c84a493231714605859e92db373c4c8484d859625b241cc84d1ca620e226ac48109a9395e0cd81de9c77066c71b4e39814e029416d4e0d962e07ac50b4c5781de009a138c26f04e2009a605c273181530de2078dba981709d4013484d859a0b3c42641cf848e073a4f8c47b090229324c8c9f1059e2642556cc0b186e2ab24b9c2cb059a25ca4f1c47518ad260e4f182cf1305373e16682cb12f9372e25b8de09b8b039c074859e8b6b16a42da4dbf897a3a626ddc4b1094536e64ed82c9142936d620b84a494b3177450a48e3896e1762470c8e30bbe2382527ca59149d368e1578ed092cb368c23c846514b923a6560846515c5237e00d896491bb237423b846311bd2376474846b11b936c61d585d895432a842f185df11ad2a8648785ed11b5296623c846514b1293e550846d149d36be37f847908ca297e52d85df14bd368e552846d14a53386049827a99bf33845f5836119bd368622b8e7508a1364e2d485ad15c9362e2d485af13b536062e5854c8bd317942f4455583ce0e342aa42dd814e029416e4d7f8342067c40d4d61896e13a26a9c2f306a134be2e586d69a37067468d85cc9a5b1bac2e6478f89161e3a4b2c00d0205258e4b189649a5329ec2f18a1a92cf24340d0896694fb29f42ef8a789a4b12dc27749bd833a22a22dac5b30b6a26f2690c4950f1d2a7e2338a9e8a1b068477c850c9a3b170c2cf829389fe0a4a57cc30715f118561df86149a373714772469b8d3634662f085eb1609271e4e585df138d21860d08860948b0c3c1868a449a2b099c3de464d8d8a19346df458b8b16107a430c861117d33b625d8af2899f07042674ce58cca187a65ac4f70b72158464ec1c10a49325620f872d1dd931fe17e835498d71cb42874c6980220084081486784ce0c244334a27944e31962f68acc98c3052462fc03f0205315e23f84691495295e23c846514ad310605484cc986f11fc52943f9816e0fe2619c479125130ae1f3806318cd30861338bc28d3b0f641cb46298d3a1ab22fbc6290bed303e00880250655302e23a847914cd)))) (q (q (ReplayFast.packedGroup 6 0x36761748cf6886f367421d84371b3536766ce84391b49370658385df160533de02983cb1c49328e2ee85e5153132862ad8dd090bb118c239888a9037229440d825110b90fb61e1857b07d932366e08af515c6117c56047ef885604020aac1291a15054e0aa8153029a055c67b41558fde052c0aa8caa8fdf328c65047e7941a3234748400186c200023f2c7e50fce1fba3f5c7eb1ba9218602a80391e2520d64308835033a067c45f4aed8bbe2b9a30bc3c30c2d2a9e5768aa69bdb0a0c361ce4503c9118618786c30fad10d621a843719ad0db62308ded0d2e0db2619cf870a75103620680fc915b22b42cc8eb8924f249c619893a924f11fc23a892694df11fc5374f4b909a27ca6e7c00d1e951fc62648dce8fd7383431e47e58fca1f9e3f587f1059e1f9a7acc4071d853c1e2c085cc8fd70b2c16487ea954b09a4552429f853e115a73dce930982139c1f9840f1d823a6c22948cd9cf60a02465c8cb11992b362f385e515993ace09e84a88b5316bc2d489be9bf716d42dd89dc9b5716947bc4415872610523cfc4ab0f3d105e0108416941b0f04506439189560e42645c4351e0d316e2568eb29497101c7ac46838d06153202dc35900b51ba62de86e8882f003c20b486184f221824b2ca4b12c91e3e25a878e977713ec5dd4a7384e629ca629c0451bf5313e07e8101008e1b8258bc4b509dd06ee022802701fa3b2c0dd831d057d25e60ad85db19150d7e58b897906c60d7c1ad8c52962f2c5c627836906ca316a627cdab06d6313a58bcb171b593e9e07b80f105253e9612281d29f47122409b4fa185923e627cfc4bb09c93e7604380dc9f37124c75f41cb839606427ccc26b052d3e5e1d8869c9f2b038c08e4f6d891e3af2736c4f91d7136de2798c9c962f39b46db4b0b830a14547524aed95da2c342b48b1295db158c2b28b0a954f2c4458c8561162d2a762e184568997132c5764a57833606744ad4a4d88f62a9a525c48308de11ec52549e393c6295c526846d153932e625c842e9827011c6094c7399723db46394f9389f225a27c8c45701c6368253fc1c10f97044414c412d822204b2228c19f0f960a0a17cc5190a91059627987d6826f101c2178047065a008c17c82f308a2115c0b2811b026e1862528c40f0e0d1b8e13586e2866b0cd422b43eb87820faa522ca4514a20c2c53f4f8f8bba229a7c6c5e51f17177c4544f898b961d82628c38307ed21a6092812717b1091e2998246873b314c1ce8c50873f0e7c43488729993011c3a7832e997301fc7b68cb904063322018c02b006200cc60b4f8785fa0d327c2c011004203fa6f9c0e51be53b6e187892690d33b6c1cf830910d13e0e07a80ef052539ae0238e6a9f030a2c765439f873e3b6a2fbc2c9059e287209ac07102f617dc09a4c95807e05223a4c30f192919ee07487488583154433d82c09eff3ad40d78e108f2300fc3c84ce5807e0242096c12d19ca38a2684c2fd06a1255e0cf895699f312cc3b0498592e62612601c4c515d9142e0cf850b05052ffe5ff8cf9180607646844cf983ba075c6004bff99f62ffc0ed8cf89df717446d9450b9de6142a552c19f1df502c60588aa508f6120454e4aa581622a945674dd187e63742552c0b108ea2a9274cc5a31e7d39b64bc836718b938c62ad83fa9c5f101c4564e118ab2147a6efc1eb1c5d18e60b384cc8a5f0bcc1a641a783b205e4016852f034e18e430341c7838e27a601689e8807700ec0354aad87820d646ef43ff87f60ffc12fc0db04bd0ffe1fd84b507fd08be06d822e94870dd47104a3d84e628f45394a1183b63bda117c23d1c6107be11781ee941b0d6473649f1831e07e21fcc3a707f1027e064809e8247058c09146178af6185a4f4ce1100c9279e02a80d70175262e0b2811c807b0e0401e452f81920192294c52f0a51262629f85590be925e64bc8c5506c236ca4bcc35906ba319a4bbcaad090627c2468c98b14220b244ea48cd93a228d41648a0c9197232c4c482cf13d1232e16682cb12ed11264c582cd059625e2221c4490886167a461c8cb1186233416788da91973a6446582c911a125b64b68a42930f261c16789e69edb3db410081fd18e93db663881ff1975373e08c85c708a92bb62588dce944b2c9c1d78b2a92eb168c2d3817f03710ebe02185a30b4a0bd41d748b58b4216942d388b512ea117c233894292eb22d42d085a712ea3db245ac5a30b4222d47b6846315da067c44c48b58b4616842d2845f08ce22d24bac46312a921562d085a705791f7e16582cd12e91f763ef817302da1f723efc85502d61f7a06cc0d900d92136166884c93fb26c44fe82c91449280650089bf059228aa7bec82112a6215a50cca19143a17bc5344a198bc6178450c4f7b81ae01b27bcc40712d1310e1658c42883b1014231841c9eef155c25c832307753dd619084e49ee7003400e81b89c3f15dc10c4dc98ab63722643c02b0ca52f3e71d8e1f1d3d2f365e68c87179607f45e74c8783fe080460a4c4380ee01ec6434bef895612a25f2cbef17c930be203848508ad304e215832e979b2f346098203185d2f765ee8c430406307a26ec4dd04fd3aa6012802304ed105601184151d5204f609e84a287230e4426184a28363156419381b09ee3087c069c0d301213dbe2d185a71edd25462d185a10a9923f606480c71739) (q (ReplayFast.packedGroup 6 0x114a4cec5df13a11fce36386a68f6b0ab415987b513c629743f98a5314ce26740b687b30eb51ed615987b513c61dcc76982b3055a17ac44c89c90eb6018c3588625025d3b4e2f58ace8f6b278c4528a7915ea1ff45718ac100c605b43da875a8e2b1c5453d49c982222722719cdb51c6613b275ac3e1152d3ace53185eb14e91b7e36f8a7785661b5a1b7c3e306dd1d762f5875c87d30fa453b4eaf8966125420385bf15e60dcc7c8469789e611821b7c30906de1a5c2104e4b8ba230321b6c30906760db264ec7530e3a18623aac4091c960bd425446518ca20a4c3aa45858b0a107a49dc07b00ee087a49cc4f70ad23272239c5590b463c82233c4731272119c49d4af989ea141c57c85fa9cbb155c2fa4e4b881239741a24e0b89663dd250eca1b0bbe28724a9c30712a537ee0cf87c49b5713e46d54953880610a2457c9531efa06744574da1880632e243fceb91eee21fa4a6c0f301f615523f5c4f90fd50fb606783ec8b5b16b46fd47a7929a1e9a20ac4af0829105e01184168fab0884725821e8c2f16fc7d140c38452185a02dc0c300b5071e0ec81c68eff12bc705474380ee1d0a2aac7d50efd135e26b85551b7d07b60bd81ec9a2f165c3264abb9a260e5c05b81051a2d25e64bc8a2086630bdc023833087ab0f541fd4ab38b860d1c20384871b412a7e54f842893430c344d049f993f226ba208cedf081e1dea1a4c02306921042551c45d09de02c254fc31714f92a261a385c313e91e963d2859e8607122c18144598ae611624fccabb158623b46ef89f88f3f123c3708ebf08121e7c6898317072d0c0e20784c106052516237847b154511ce23984631289234673182ec877b099c4bd431f863e0ef2224c44911a11eae3d58a9e8c5316ac314478988f62aca22cc78908b127d62038f9092f32a247d089f4882310446d0416385ca059c0b18458879b0f344bc46298b5a16bc4db43a58c520e92269c4c109a53a1e2ad8e869d530c741378a7c9d1b1324269492b8b4a24aa72fc5571e85390e2f18a329c4b038c4c54e1d9b8a03fa6b5c4131ac92aae18e8d6a858b04cc162448188f612045554df789de0fd40334da98bca3e3a051c559014521fe27d84fd14f9217642e887e9ad713e41938aa88fe3101c24287f089cb12b42724d658b8e3aba3f5c4fb0fd534b618b872c9a3b12ac2ec4d17868a0f6468944cb881e132a689c409095a340e75980e509512a463fd890701022a42620c0a51881333e2d284090b3d2aa62d287170ea92a7e54f8aa890ff21f4233887e94fb03ec53e4ca7899a0584254421d8436010410e432d94960cb262bca4b090a0cb61968f58949b11bc5264c5387a23e1a57ec3f109dd29f6079802693bf12ac27784e9098a0fc24b4c40b1cf91e2e2ef8afc872b179472743918986128c1c88eff072a1e2a16ac2d5017519ee33d896889a712cc269499f890a3d62269c48509d1114e0ce84d2866711642298349066525fe04684bd02911c3625a870c909b3b4c53e45f7909a25fc42685f713bd00666d38d991aca351400c8d9a909b3d2c164884d133d30ce66d8c4b024a345a020c0410371302e0c781f697ab099c796412d82da11a4096499198e604a45e6492b880e1dea467c9eb189d208e0538e8c887b3c042af8d030252329a1cdc19b033a24aa188c311087a0e6c1d08bd48f771eec411480b9d7613ba3e0c26104311eee0d0880a8f733d3c68947af9d523e1a326c5990b3a30ca212c19d1dce09343264005800a10923d1c00518a51e4e0028fa6837700140dd477f800a3dfa33dc0050cf50a4e00282928ef7001468e4777800a3e0a3b3c0051c3908be002822e8eaf00147b54755800a26423a9c0051d691d0e00288ce8e7b001466742bf800a0afa39ac0051dd51cb6002877e84e30014138471d800a302a177c00505dd1c6e0028e5e8483001412040bb800a02ea1f8c00507e1009e00280268e2f00146d4470d8ab63b8220dc41b1a591c262ad8de08d9f3bcc77345538e5a1d6a269c4d31dc9135e2ad808d043d134e71286c487fb0a840c3439d800a03d462b4311873a2f42059c35d1ad502be174831080330ba400c40a3835e088202cc55700af12d4770405583ae2c8200ac47b08c1002e5f9829118950016367800500161d9c00a82b30205001600285430ece0ac42a082b300aa1d5438d87af0e863d743dc40558ece0acc00285430562028c02a87170e1a1c2427982670f92390a02ac767056600142a184930562028c2a980550ea6114439a4055838201543c98f270e79015602c80570222331c02c805700aa044479b8be2800b00143bb40a3800a028c3bb85410f76177c3e040a3880600143b380b3014601643bb84931e060ac43bd87a3015e0ff42f584d309ae1c746fb87568ef7100c0028777085212cc2498f468eef1ddc2ef877a9e272ffc7a7812b024e3c0474fc1d717c533160ec8cc499bb2f34640812918e51f4621b8cdc8edb15646e547678ece178c3b385ed0fa11d9e3b3876c9c8b07746144a65886e336a3b3c5df0ecd179e2f38a64884b16946e2842518a51fb63f68298929b17744a6482b8f6220aa712c65b1d3d233646684209bab177453c4dd1874200cc1ac82e9155a2bbc189456d921e093452043c3878608a42bd856c9b4b0934129890c8b5316b42d44c8d8bca32324f7c2cf13dd) (ReplayFast.packedGroup 6 0x2ea2a7c94511d114de573811113b9044e0898f2b04061ee21b3cd1f1a560d9c606453587ea13ba288c9eb0d3a340a1aac0fb06a90c1629a8511060914d66cb8c4506c6366209ac13509d114461b4835b188d128625082cf059a2782250c96f05962602220c4410e221c7a164ca0714620b244e5449b814e02a42ba4499843e051c770444394022614167897313c9110656186fb157d108e5608563158910467b8821a8803177c72143d993fa260c16582cd12e10e3e39881eb0ec5025e547809686ab1c5c54f432d8bda178c53d432593b20444571431b9b3e35ec2a78da68623166c2ce8ea902810c16625835d1b350bf62878ec7061e2a4a168c35507150a161878ac081673c14059427193e20862115c3e7134d0566242899f05e60cb20a9c5eb108102f6706834f02b21152059c0bd016618840a941ed89de13a40e4c0db026b0f4c1fd40bd8392054c059838f056602f407c8c0f1bd6169c07a82870ea604d20e4c0b302a60e3c15980bd0b4e03bc07a828b050e1d4c28f854b0bae1042059c38f056602f42d380b3050a07b2059c153071e0acc05e828704563e14059805909360722059c0bd056602cc0a982870456169c76c82710936152c2fa85c3131213e42eb83df0b3e11042754271817a0acc14382ad0b4e152c120c40f035908ae6d5854a83673cac0ec8f28835b170c6f18f90816702cc0a981ad036602f4142838f0566169c2a584f90cf507b60a981b3035a145409ac67b0a9502ce09a815300b2054c15981350166152c27c80bd090a3e1415685a7050e110c1728a531c5a1e02059c135055a054c05982b30a9613e476c851f13122b3a059c0bd0166267a09ac38f056602f409a815310fe126c7c281c98b4e397418d832504e2009c07187eb0e02152a0acc0b70c39054e159854c82a305441f083e710f1054644b83e310e1050621785d70a3d04d61598141093603ec07980bd080e0a1c1c7813482830b9415681411f0a294c15989771db20a8c14380bd0b4e05443f5854b0b86103c2cf415193520e7c6718c55024a347a0a0c0fb01e602f42038287071e0acc09ac5a70ef6152a05ec2b3000602f407c8496817b0acc05e412199e23b345f9411398f221a463e40bd800602f4692876081bb3e1c17e80b903ea064205ec54d000602f425b82ad00b23a6425b8a86817b000c1fb84bd0a9a155c770409794f2291c1f28a6680073c1400182b3012e06b42a640978242025c21682b3062102ce1598422812f048437082b30a9a0484001854b131217d4288826f0f5a14dc0c880319d0a06f417240038242000c1c782b308021532001c2b3109a0acc2a585a702420e3c2a6828b0bea175c143851101f61c5c2cf8537085e1264079853514fa0c1429482e710fe262404b85210a0a0ab408f80030dbe00c408f815905c20b9427580dd02ce0f642ee8241123a2f3405e815106ba0d9c0f68d83000e30f46a681eb0c9d00c60ac80b3100e0b841718bf109d608ac25081530062044c4738179026a0a440e486410d0217741684135988e0d64624411386ba0d9c3cd403182a21ff46228bf91862239c089803101c2050409a46df9e72138c297c105094907b61ae80070a5e04946398cbf199607b4668452f9a2234047308d0e8007000c36f415999be14bc0ac8bec97af32e47bb871688030c7453e43e988020fa25e9cc5517b20e846334bd18a4631ba576cc2506b6308a534cda913473e2c45249a19342268a529ce471eaa0b924d4c9a91e5e30740ed8d409353358c7228d3090db011c70e432f808e0cba119ca53185108ae1158233046235f2059c0b310d9004e011801301fd048609082ad1b0226a402c828b0b4e29a4576851909563b82576c5cb092e17d4567c5d7150f13bc27483df1e720f4c79d82e494d3156468e47a58b4e0a1c3d24a539ada0d746b849a99f12048229ac53505fb0bf46ed8f8691cf306460f8bcb1822306c60b85231ba121b64368c2690f7177c2f58a6890db308c1ac8c24816702cc1b383611ad102ce0598d6e8ffb2f445eb835917a51c5643585df10d9100620087148a5f0d9c1ae8ce889ff0f4c27443db87b614ba211c4b30623294c2a6400382420acc27f800306210e3e15684a680073c1415685a70a961534567828b01e6253472e811f00060a1c3fe83df0812000c294838e87bf036c747438f91ce177c454880115ce27744888111049e020463a431182420acc782854b0a9a13e427f8acf062214d425985a7050e1eb416cc2d91f0d0c461af82ad0966169c02c8e9901e6047c07d8423050e025c29487fd07be13ac34e831110f62a1c4d48a9b00c604442b18bf686230e3c18843df804a07dc1ef83e314bb177c54d43df94ba0f7a473c87b11ce2a6c031856317b91ff63fe8ae3114a24344ec8a9700c602040888bc8959f12cc529c5191dc113fe27f847f08da2b3a27fcf05093213fc2a5854d09f2294c1fb8a8f18ce0e3e2ef838e94a70a2c75c496586460fda3dac3f706bd13fe57a87fd114a05b40318c0c87ff13fc2808a7c82430484159896482430acc42687b50566125c2d38a53055a04845768ed3022237d2090c1211e2e3cc405a80a5016e0b941ff84ec9beb3e347828df49da7177c4ee4a5d8bbe3632529c2b315c62b043ad86b10c4a0ab44ec88a50222018c097483f907e044443e49c9849e))) (q (ReplayFast.packedGroup 6 0xed447145738ae611523f9c0e51b111e9e3a687a28afb0dfc1c1857c8f4b038c630474d804a1d323cdc6f71d551dd62048390892f06dc07f4415882a12bc73d40579d9e172c3b08775092e156c02b8e4c892f3e2472680b30eea34bc3cf84970f351e7e1f984b5091e13ba3cdc5cb0ee238046d4847b1a351e262f088968eeb1dd414587568eeb17743ba86a2877b09a41de47758bca172c6d489db1eba1b5a0e4c1c90fa91d8e187841e8eaf172c07f8ed08eab17742f2885c8e5b123c259862b0dc10f167ab83c5085d1cae2598ed68d530c8c5eb464d895a1d522f3c0231ad500060ed80008b5b10c42d643cd81421d5a1e0c235079900061e080008aeb12b446744fb84ce09a441b40ff81fe13ec27fcda90b961b5c27a8956872337c425b83910ae903fe7c486a3055a13fc07c80ff09f514be71a8edc89ff1a8c059879f0d4613ec15680ff8b9617946c580fe89f7006c1ca44d5833e22ea24bc5e51b1511be187830b14a90c060cf8bd4853711dc3b8420b834220520fcc0a91d2e19320fac98b09d1072e27f84ee839300fc0fc401b80363b3a0dec321037a1d8200dcf890392117400d8ebd0602072600d8f6d0d5106f624786e082830724172401b8396117429785cb0282006c0e481f50ab217d44bb8327063a0a6c03b820b0e5a00840de41c99a4a07246b0441d880e0c746b2841a83eb072c0fa84fa88370c9c18e8c9c83eb106c0a084b3039611741ef84ee8283106c29785cb03ea152a00dc41b0396117429785cb00361dd426a84070a9613e43b181408037072c001852f083611bc525899f0e5603f400d8762883710740e541bd8bce009c0de854a85370a6c2a541cb8b961d8420d84970976168c79f81ca892f172c20d84970ec21dee2ac85a311c5125e2e587610ef6172c20d83df096e13bc77f84c1092d106e3bd852f083613e43c4825b1c223a9c354829b8ab2087c03d84f91c2217140d8829a8f13172c3b081cb8d5214bc20d84f90ef63a140de80031dc6072c555899e85370c7414d477b8a5e106c0fa86a88ec70c9c18e85c509f20a6e38e8cce83eb171427c82e50536333a0e5c5cb0bba179434f8e01109a36a45728a1504d237f20dec273039506362e281bd02e207dc0fa8dc71816063405c8a3d1eca113432646ef880e3d5c377472b9496101c24286ef955e359407e46a9800619de2e5869f0b921dc2315c37f1e8d13ee2f284fa8bcf156427e875301123ada235c86308d621f22e4c5810e5617322d7c4ab1911165606b82208aff0f8c5fa89288a5f000c72644fb8906179a237c5e5090611bc52d41f98822339405381f88007000c2e585590b4634743b043018bba11ec180448181663b3a1e3cd6107063bfa00ac0b31da1000e43885cb064a000c07c8015073a12041e3439d89f613f41ce4511891634921e3c3c70a3e3b3c05985cb0a22172429787608a23000c07c8bfb0b9a1bac35486770f4a1442297c5d7091632221e3c3c7000603e42978481890212c422e85cb19121dea297c00317f60c1c07c85cd0dd619dc35484210a2317944fc441d8bba120c23d8a548837172c2a5400380060f1e2e58325855a3b42180c5e51585000e00a85cb000601643b04015894e3b3a001c003060217942ee832515320f1c2ee841d1362005423d857f083510762d780ff8bba1dc423d80fe878f17743d389d115221fec2d787890b9a1bac3158143026635e2192c00306023b4405987630a8d0c0676885e50bba276c2f285dd1532000c1808da90ffa02cc7c281d113da17942ee87710ec22c3c48787ff091611ec3cd43018166101c19080f3090e1d8c0a083110b2a21e207fc5e51586106c6514003850e000c01185110ec1000e18083c70a5e27b408f80ff008e000c20e85df13462c0c4868325050a067465e452f878e0c0476880b30a7e17742d48a4d0ee21794651841b1c9d10764008a9b122214dc20e852e878f0c041e380038a7e000c15d452f810231c220ecb07137a2442180c5c90602206c07f80391f0a07dc0e8841d14ee2a9c08789a30fe614bc6c681eb1c0514be6af8d3903b230e220ec0130b521074255852f080617743b88a4d0ddd206e16b8ecf12da206a180c5a70601239e6bb8d3303ae357240dc25d021e206c5538d8690f3169c07d82bb0ea6167c3ef871700623c5242ec46f15c9206e42e881a85ef0bdc43c481180ee26a4408485390a617b4435463d8a5618f2408cc81054d202640885ef1011145628a86188f8301ec03b80a101561f0246cc0b7072d22662f68808911f384c277487f800e30940eb8c3a90bb369451f8da510b921e60c18e8890e31ff47674869830e331a240c5e509011aee6db86bb1dcd217612788d88ffb14fc05947f3941e25f44ff89fb142632d43f9875a8c531a9c3378298883b18a464685cd0dd61aa4566841d0ee50f1e2ae83c68fbf137c0e9824505c914d629a8dd28f5b217444c888f08be221a3cdc081038232123bdc5e50a9d1d8e0798ab28e5f17b4582452f9a060e5c34e80b70a5d0a161428a968e3f1c7c2f685ef15d51c7e51685eb14650c0655d83011a251c463c884ee85a333943c880a905a1144607484ab0a211bee27a84608dbf0e0421742c985921f7c4c342cd85960b344bd4681861e1cbc3eb464f8c9e04ac0938be88c9f30140948caa8c8325e44d545759806) (q (ReplayFast.packedGroup 6 0x6fc0e981dd0d9a02d405c8bf30a4e133421d8c6c82a315042a180ef0b4e12dc27484ef06ea201c0bb81350e0e12740a8417785ae02840b7c64f1865054608782d70b4e04d40a8818703a21c1c0bb849f04763cac3dc81dd181a312c6378bfd18c605bc61a423b85ae193c232844283f310d43e841f78bbe22420a8c10f05ae11041ec82dc81df0b5c1ab85a709be373412e87911b9231fc19880ef0892232c22183d9014213cc2328461036612844d5800b185104d678989a882273bc47c280131e320a2c2e885cf00d6150c2a082b30b4e044c281886082273e1400985a70226140c43641138d0a004c0898e7d148613b2089c2d71f0a07441c583f302261124465844307b213cc232875b08c21a9c250866f0c81044e1ab810f01df193c257801881bb29ac2ef8a6c81471f5411d821a814320e403dc85f0bda229a03bcf3109d101ae05982bb0ba202cc15d806b00ee03e47828f1905160a1c2de85a70a7a39ac03d80a10146061c29c835f01ba0fdc6e486df038503762d385bd1e0a03e4735835f030e02cc6e581131b920edc0c3897a8147028407c85bd0b4e14f473580f501de3c1405980a313c626a409a84bd1b92070c777877701ba0d7c29d83b71b8e3204404413587ee05441cf8efa814703e42de85a71cd63c140598dcb096e04d462980a307de0edc6e481f903ee25ea051c5a70b7a3c1407c8e6b096e04d462980a2826b0b641af40a18a7a03e478280b30142061c09a89e30ef217dc16b8d851a8a077462541358b4e3c146e581131b92238458b83b719b9044e692855d096e08640438134814303e478280b30142278c4d487788143169c0598dcb0142372458b83ef076e07e4089885283f30094280819104861ba2089c8e103ee17dc16b863f11cd028607c85bd0b4e39ac050842c8147372c2ae85bd0166169c3e087770b3e14ec0fc83d4814302cc78289a901f236ba03dc07701f202cc15d806b0b7a0a1c2d3853d1cd63c1412e87911b923e1c03d8e7106bd01ee03b806b01660a2c05187770576169c12e8dc90f2203e4143807b030e391c1238499004a17dc16b85d7072e07b44f1831b1d6501ee2d385bd0b3e02cc3c88f870f0a07e473240779e0a3c6414580b305760d9c2e8801d01560734050807700f61f0413088110a3e01dc38781130e4d0d9e05982bb0ba202cc15d806b050e16f41b380f301f60a4c667436781660aec0358f1905160a1c29e85bd0b4e39ac0098f05016616544f18a1906ce38842aa82d7060a1f940b682c886cf0d7c1b38539069a1f744d48791817239622cac53d0b7a16541ce46df876e25ea2cac5a71cd6004c78280b305ae12ac27484c3069a0c1422188cb07b211b4186855519c6049462a439d816607ce1968a1c80d702cc15d85d100d5028e05580a104c101ae05180b30576165414580f90156007c1a8800d00d600740e880ad014201ec130854910220e7431089e307f612dc0f9459581461b5477845559a3e349c1ae8c0c8a3f25b42368991101d12be32781b3189511be536846f149110b6431883b10ca0e7c088846519c5044e5ff86df0225028e051854887d32104088888a843f00dc2ca806c8147087c07c80a301660aec1cec047050e169c2e786211d050b766a38d8703ba313210fc0a3008e02cc15d85a7043e173c2898e1c843f169c21682f90bb1028e05982bb0b4e0a1c1458f05014603e431080ef01ea0e742e785d10aaa147c684825d0bae07cc75d821f05ae0c14461844907b2110c19d84791932353c1018d8e843f097408783e911c20b5c2fb8d871a8e080c64941f3821e3c141af83e909de278c16b85f71b4d028e05982bb0ba2169c05181f307ee155c25785d883e7028c1458f05050e141405982bb0b4e173c684810f06be0fa40f981fb129a06ac4f181d11b7a31bc6ac81a71ae907ce78280b30dc23e144f181d10f8d028e78c828b050e02cc15d85a70b9e25c44b981f30f221564051821f046e39fa0f9c5a712e602cc3708f851a123c1412e89ed12de12ac27483d307f6029c16e81f312f125ee16b8979860a3374461496f92e6043c1f4896f11c125ce2ab8dc292df3e144f684ab09d20f4c1fd80a705ba07cc4b74971895613ba4b7c5f70c7e35f23e3c25d0f8e26a43ee47c784ba1f1a4b6cbff00c6049c7808e9f1e9d1f1e5ff88528dbf04ac0938f011e9e080c5e4435390fe34f2034c35306a202a4034438987121b7a35fc6bf0a7503461ee80d0871f0e3c3e3489f913e09346fc489f9026094444f44fd8676020464c44298356255421441ab8ab213f40d5851e92ab16640d88716928b12bc3844943864210a248ec4851c5d22ee52e8a9688ef14142a34285850a177c23b485b914e178c42d48899112221244dc19f033a22c2444c5df1111225e44d889690f3247443c481984a6093445d47e392c6067c3f144d59286135440c4943833a0684418459d8b3a09cc13a8f57057e03f2494c5eb0bc2229a3f1c9630342205a3f0c7e10bbe1f8a48ec5eb1137177c44d48e9942e177c50948cf8bbe2ae2457c48701ee0afa32ac9550caa250a23bca9b061e2b1204bc09715ea3ad453c4411831e1042235c46b08c611dc432487d8a0a22ba057caef015d21e63c488a6857f34b415f440d881a37fa438c6651c7d1fce04684bd0fe6052242ec3f3162d206e1bb853a8ff7) (ReplayFast.packedGroup 6 0x14bc10c41df9ada35cc64287e71ae1017e29a82b10b420b842a1856b0cb216c43cc8dc900be04360cf8bd5135d017e0cf84f300be269c7638ef30f41017e0fd81c104ce16e40cf84f30b061f1426e86490ce21b24334804d00be077c14c82951b6e149c3608227021a0f2c3eb87831c351e6615889cf160a2bfc49c86c90cca38fc50445b18ad6150c29a85b10602177c0848b008f2f16846e445b18b6213046b045b1856220222b5c2e1056214d40fd85430fe6177c2d889bb0f321e5c56b8267038213cc0cf858309ba192433886c900be077c14a82990a4a089c0ab856b1c351fce15887f3137d20262f589c68fe714d41808ada8fbb0acc17187c3135119662df87f28a6b0acc4b182b30cb2148408787e505621f7429a8d748fbb0acc32c8521021e1f9415887591a4a384c40485358a6a07043ee48099a1a04ac61647f399da0dcc4fa46598a42158432c47e585621f7a2aac2b30aa91f762ef89188fa304443e3c33b08da01a478c8cea8f87116c76547bb8f7620aa3e0c19f0f7d1eee2f0858a846708cc576836906c635a23dccae10bbe2b7a30ac30f18d61d8a2aac555129d0efe557834c85d7066c479415599ce31640928d22815b02b414980d08297273c77389d281c30554654409f8256049c5f5404f829601c40278cf117e633bc1df809e809f052c038804f024a03846338c6305d618523d7cd1f180e04a465647a79e0a319a3d0c27f0b121a023cdcee512c51e4613387a08f13007400681b48887067c141850b088619aa3c2c8ad00351de623c876a8bef22b42a4449d808e2abc07e849d12d50fae410882f05620cec1f5881e8b57150c38a4297914e0a5c3c443598b22345a057c359015d10a61908428883b16ac2fb43cd864210720d9c05d036507d607181f486230924719428985120c42052c0a507990a5e14b885a8c1f124427484ef1d923ce462e8d271f2a3b5214bc8a7052e17744524297852e124424a88850166183c4184297852e0acc418860f110a18fe2048dcb0b9e349415982b10b4212dc21787fb0c56146431f42978eee0a5c1598830852f1ddc15888491c52198c33782670ef2223414b88a7059e21423bcc27909a60402307c7770562212413387bd111a0e7c3bb4159896e16944cf8e8d0c1e18743fd82b90b7e3abc6f08c2f0a3205623bbcda911490e0625b848d07011c9e7bd82e4890b101c2428a4b1ac2379422a470f9f4a3004614812705462f8a383c5eb0d151ba62b688a68dbf093c128885e8d9f093c361c19b0d862f0a358c54314c11ab60cf8ce08d17281c2ef8a048cf30c2c049c19f012637ea339c6cf1bf519562d284ad0bb20b1c204842f058604cc1a284a902920bd47cb464f891e124c3b046419d72006a31fc4d112d5189678b82e48c2f01147a6460f8966121427745f78b6216dc57345af8b463e4a2cac8ab103e20140d088428b1720d445189070336257a2c2c5b3080a162a115c3e1045515562ef894a895f052464a80d5095d0b7e0b382de8a6b245c0e088308a3f00fc072814501f914364ed89d50ac2275a10fc9ef148100ee01d821e858313dc2b482c082ab0554600450386e6354a280c829033a22ca276c9c511fe118457842c183d609ac16044af876e38c475d41ef82f607ba1e8c3d11c81119e23386548943150473e449d8a263712057ca0d00660e840574499820203f4074842e88fb3dcc3d3447780c60c7a089c70d011a156c25a81130fe63282230c24f033a070423e8ee6835706ac2a18c0e88bf168c6e444438d5e1612220c26b1bbe0b3c33c8673052d10de36282670f8510d658685df162110b63cd81b680db126c03643ef800e26a20fcc1f914c90fae14681110ba201a478c83d480d30d5c0348d5306a22454011811f02410f562e88cea8753004473b43a5818a032465843318b46151a196c833065a231c6bf88bc865b22844638904863f29ec6ea832d143602cc497833113360c7c5358a751eba21aa050c4b71d26130405084e6873f12342d7439789ea0684140850d0cc60c1c6d085fa870307b417243538976185a18fc31f0a7a29c41a9892f133629ec4358e290cd21b3449c8a74817b101c24485bf19da0c7405e8f9086cf099c0e087ed18410d4e0598d288663213418fc32d0562286a001c1af00050c6e12781c11ec23082160c2cf05810b7612782d983362f3a15dc89f1466215c12788d284c30ad42e082bc84870e94210423f857602cc15c423b87420d64307868b0d220ba455683130a4211da0bbc14901ca3c720b9c87d1efa247c0cd88d282a3226c3dd41318f5e0d32097c5a312e5044e1f9831e821332d47af8e2881eb0d1c2e18f9081df2ab4347860d1d2206746e840b586b20faa050c3a91b61001e0508007016a075c43f843917c502d660c843917c1001e00381dd03b632da050c353087232ec6628be68033044c07a8f1905160a1c2e885cf00d6150c2a082b306ae169c05a805d00ce00dc1c383790702029c24d81d301de310408482d70142006411f8895111610d46b3410985ae042422488cb08860f6416484f308be3b1423086ad0d621b043128ee7026204bc4618173022237244c04109847e289c21b8cd719b631dc66c810919a903be25b8534816b0b5c2a1854101de05440b784491196110c1ec80a1059213cc2db84651d8a04d479587b90d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x30443ac88ad1c31027e04f8a5f00c60ac401d82b31226070400580a11166252c12781e30c8e1b1c65a896281430acc08084b31d32152204fc00b0566040452f806300760ac404f80a102962312050c4b3056226e405e82830cd21b0477280a0817b12cc158819f01433a644da409f8966297c031803b0382099c71484dd0cd2067c366809f1d322b5465a8ad6813f099c52f8063038213740cd88f9021223da01dca5f00160acc15887f7129226dc714866b0bfe040402e8ac909663c1401d405d82da29ba01dca5f0566002c02e81010566252400582b1136e2a0c33c8ad304ce018c01d804701fa3a6454189490fee27b447a8e53033602045e5403b80c61e544a48499085e00444aa803b15bd0176159800b020212e402e8499008a17da02ec4b905662524183832315a60ecc38488f480170174005809f017a03b415982b1094e16840738161002202846768102814316fc1a485410a7a16841978407125609940508f0f060e1ab434d41618b42039c13b82408237177c2c540e78826039c0d640ed8b7e0acc2d086f501da046c010800f1e2214ac073867a823714f42d0811b0aba3c8208dc5410a7a046c15983530562317c1718f81044d046e2a08381023612c412382b1056616fc2a0853d06a61c9c172838102ee1bd46f0855d02c2103c7c84161849614f42a0834b0a621cd40b08236848f0acc2a0853d06a63b2a0bbc4b118c1046e29e825e81db14f42a0835306520ac42d0817705461c9c172838101da092c08d83f71cea091c29c867506be08dc0cf80dc82370ac40bb85bf0a7a15041a982b30b42092c1718f7b070203b408d8e751ca214ec226825f08fa08da12fc19f0d3508de11b877904be04ac6f6425f865233f46838cff1a0a176c2374237865230746ab8d4900c611ba0bbc2b10b4216642cd81ac8283307c60d857b182903b607687008263067c2af40bd80ba002c04f82b1026205042a480bd02ee0c7c4e98ab7152611e4433417780ba002c0a082b10a9202f4098839f0bd6152454586b107ee0f8c03187790f4d0506098809f0562150c32c814102ee1e2a0f0c5eb028105de1588659033e05dc4d689a5061e06ae30a85890d5905de1588659119e099c356830f0bbe2a520a0c9d315f62adc0cf843705f904c604f82b10282150c09889d315f63d745844159806e05da0a0c6210a9104c615885a10a86348409885eb15d104c66e485eb13863d74276409f85660ac42d0813112c205042a18959013e258c48d89c91b9222e204fc2b302620ac40a08659127e150c4ac8745126e0c3c0ac8759096e35843158df70992187404f87ae82b30ac432c854302621f9415981590fba1d6425b8d611a4a378417284c907e209642ae415985660e1c12f414192c224b42a48063017a24fc23c862106de24da098c2b30a8214f4098831f12b6018c0a0835306522504522847903c10506159895b063e0ac42d0814108f205644a041419e0a37240db84d5183904c629e8541056604c406e8063028208dc0d5825f9a4a1d6211bc2b3056211e449e815982b21d620d5c4bd1e0a0acc06e80630b4237246f081b7116e0edc60e824f17b230fc100825f046e30d20a0c53d0a8203741a98935065224f41f18479061231547098efa826314f42a082b3056216840d58353028204c425b8d611a4a131c21683fb01b6035417285d9044e1572098c53d0a820d4c19483f7124e15fc0988edb1b65050629e854103560d4c19482b3124a05040318479061a07867828c5483571684050816385661d620a0c353126504c629e854107320c2c1a983f7065236ca005c00b00ba15043dc403b8d9e23d2005ca5f05660ac401d8f050016024c2ad8557036e018c098847f183a050428089468283067c17541318eb226cc5658f5d158d024e2d08f20801700ec3a3803b0b4234943fd84bd039635841588f191e0a173c52f82b30ab6155c25783b7075606dc2a48df3093e1b847878131181600445298277046614a404982e3060a018c2af88ab0522002c5f28a4e812706dc09a403b856200ec25b8d611a4a072c02fc1ed07f60b9405382de8077017415982b1007614f478283f714be0acc158806300be1d645638a810616024c4d9405f88fe319c1f383e1150900ee1fb8a5f12922b7c4db8a830a922b24031826707c611fc3678c6711ea156401d405d8a42017402f8a5f0a92018c0a0805d00be297c29082b10b42117c2ac82ff0076238c4f181ab07ee07446338c29038208ac4d9414180ba017c52f82b10a6a018c2908f050296231413381c10e1e13740cf88f30c42050447c8a5f11ca0f8c47883f708fe1e9a0a5c19b050619a432581e103ca070412789ba80bf017429082b3056216fc2a480bd00be103c3a78f910296383430e8454829702dc72a834f02c5017e29084730a91017629a82b30562017c2e78543036e0a5402e814b1192240c0e084f309aa1f141808662829714d42a1805f056606dc158829500ba052c6f7430184ce16e433786c70f920a642938403020e0cd20a5c4f3033e142418086c50cda38dc460405d8b9e0ac42d0819b00ba0a0c33486c11dce0c6c4ce405d8336148402e87bf029501760cd85210b72070461083670cd2192c72b81e1049601740948a5113510a5614a852f137619cc56b452f8636177c4df4295918a0c0447942278442) (ReplayFast.packedGroup 6 0x31e2043c2b300562abc55d8030810700ac3f040699a2a1daa018c2b3020200ae005802b08ca2224005802b097611a4018888f112d00c6005802b08da1c542a08469006218fc44a403180d200c4158800b08623c6407b802b08da1c542a080870a8611a415986f5057e009431f87590106100c219809307ae39f46dd40839126099c279808f010618ea049ccaf02562fb2047c4f308061f243318e3f0d15020e1838f0c80d3002c0158469056218fc4204031801600ac2348431056218fc1f4402b801610c41588031005614f404184bb0a863c64782871505fe0a5c0348111108a0cec2f5860f108101a65f9806919d60d7428c8ce2810700ac29e803100160acc1588083011e207c41788270222150c2188715061201a419d8dad19d637ac08f408f856200ac29e808f1106002c218883f0f8e16aa047c00b056213ec3de40878b6e16ec4224083805614f4018800b08620ac441e88750fa216aa015c08f00620acc015882510e6002c04186e1060e21dc27a85070d8a19b471f884e8107209413387bd10dd013e21887d107d600ee105889c8057002c21882b11e32023c01d813f00160ac41708cb301060b1c1718cd30196027c0158cc1014200dc5f98093041e333473081a51f3221c4338402b85c20ac401d82e319a600ac0fd813f1c121bc46638bf30126089410b804e805707ec669813f014e021c63c80a1198215dc66382250ca600cc0158ce3007a2fca050cc7919a6064c37988690431027e01d82b3036e33043dd80310b421574471408380760b9414b80831caa0acc37a80a1045e33d401883df1cb6150406d81b71982024c04f88150aca2072050c2b3036e33046928cf107ca20aa04fc71b1dfa33340a2820118f1020e172825b00ce00ec172825b013e07ec6598cdb029e04fc1708bf3018a024c10a8c790106184431a85eb02e9027e0148dd317e600b40158cc1042231e2047c03b001610c415982b1103e210c047809f017e0b9405e82970346028466082131bc102fe01d82b10016027c49488410622211c42582970ac633d205ec03b0562002c159809f196610c404781fb027e0b841728cdb052e053c0508de1042a083463c8ccd017e020c116860b0cfe1bb2050c4b702a5027e2188f18811f06dc2ca8f19198100ee159803b08b606dc0c982b10016044440f85a11f0212ec17f86f71dba084c09982e5058e383c41b403b80160acc37a8031056200ec25b8d250396027c04780a105ca09644ef83fa81430acc158800b0222207c1718227106e022420b86550205027e6928d610562029c06d82df05c900ee00582b10075023e08881070b2a019c795404f990e31e201dc43112520fa2018c5a1056618846e4803b036e12f46f082b1001610c478c8031011e16ec0888cc1199a013c401880d1026205c27d8e290cd2198c3608af8809f05ec65982b303fa08046698c7905c619741db851f07720ec40b78bf302423294671822d074a00b4027408f836e211c41b88050b2a07ac69b403b8832023c2d08dc90566002c14b8621036e0ac42188f190075023e25e82b302b1002e0058297001607dc02ec00b073e21e201dc11b1e55002e005803b011e017415885bd0566168408089f502c614ac0808a4b1e890176047803b001601742de82b30b42027c31e8dc5189d027e15981010a7a0acc7ad84b30d350176158803b0b7a023c29e854100160acc2d0809f00ba04040cf8f0513ea3d442c185310a5619246e281e501fa092c05e8a4b07ee050202ec09f056216f429e854105661684048831f033e0d242c1861f017a315c050830b0fea017454640bd880e12e44fa8f570a563d12050cf051ea2127460b409f8a8211dc15885bd0a820acc2d0819f069204044fa8407069614ac36d8dc504ca03f413f8a4b0cd21b04391875c811f155401d854114be14f400582b305622abc047896b00c6027c4da8ad704ce1b3c4a288f2813f0ac401d853d0aaa150452f800b00c63d447828f190261023e005803b0a7a3d442a08f0505662abc52f809f00c6023a04fc03b0aaa14f40cf8ad70bbe2b6a047cc1d182e0d6c1b28c191c42306a01dc09f056600ec00586ca80770ac4050803b136e0acc4a4809f15a63d7456e403b813e0284158803b011e11444da408f807616e40e0808f0cba0b941638790811f070415882b300160ea40e880a11e320384021c0bd0a8a30a201dc2b10566002c1d481d100760284021809f1e32244c0e0808f03f602f406980e717c6049c07040e781420acc02182b1013e002c78c803b0752074448981c1011e1d0408080390cba1c5c11085d70711034e614803d070e0de40ef40bd9e6a06ca047c9470a02023c7928d30813f150c01d408f9226252445984cf128d010e01d800b0562150c02181d503a20d040e984df0022029c047404380160acc365803b00160acc021809f007e1032021c0a100160ac40738037001602f402180d3026902f601b80a10076002c15980bc81cf047c312800f01a502f655782d0814300ec04f85bf056227d41b986e0813f002c048c2b30201023e0478699012100ee01d85bf00160acc158809f13ea040204fcaaf069e383405b81010c3a3c6a01dca5f00c600ec00582b30562027c7828aaf06a20ea40e880a103821fa44d9847f02da3032050c3a90202297c2d082331852173c7a4847f093a)) (q (ReplayFast.packedGroup 6 0x1062e3842b080e011c13982750082009c179829e808309b413a80470dea03f201ec55b011601143ea403b880e3d5c2eb84bb1bce0722011c4d51205003e08b85c7001e008c1b98f1080470dfc007c023001e0cbc26c8c130b4a045c2e38f1101e612e4377841304ea3772007c5a3001e045c2e380150fde1fac7a24015855e0052018c5c3069100ae2da85ad15cd008611d8e90802f05fc020400b801610c40218005007615044f1853d009e005c15982b102023c143e1802b028e317c01f8de10042098c52989a8805700ac1598005007614f43e18541001610c402189e31e0a013c1fb83290b7a005c15885a1030e0184296835f1b8a037401881031136004410c8259039900ae1598005007614f43e185411e0a002c21882b11e32013c02183f70652278c00b81b300562f4c62a89a1132900ee01d80670086002c2188c4100760acc002810102763c7201dc0050086013c00b800b05660ac401e85430eb201a43b5875b0d4e19bc041899700762982041c4310e9e0cac04840698566002c02180050eb201a4158800b002e013c0218005007a150c1fb843113c6020c4cc8c2b13a5020e027800500160ac42f5831f135e269c115836c807b0acc01e80430eb100f600580170126028401e82b30016010c00282b1002e013c0418093014217ac08640a185620acc0058017009e010c0028d190105024e15882b30016005c0278043000a0784041c7590ed610140418ae91516067c30a40838b6e00f44e0875b04ce04440e08628807b154c3c640058dc2020c002851905fd00161588005007a15043ef403d856200140278d9114a500160418005009e14f42a08dcf0f2613646c885cf05620acc13b8cce800b00f400280830562002c2188f190086005c159850307de0bfc1718519087a043c3ac819f02de280c234802b036631746148bd11399001600280830a360bfa002c6e105663dcc3a68049037206142e78004812314f41a887b48107020c159857480c3168429c8060810712b42048082811f1284734408786e639a2041c2b30106013c326842e8107127c7ab877c80bf12cc274404380be12cc274808300be12cc021800b08620ac402782b309de072c0f683fb014e021c06a80a51d3236d41e2854906b2061c70f408780be12cc27780430396013c1fd80a7001610c41588f191e0a020c15983bf03da005c043853d03a6185c1f7408780be12cc021804f01060acc20483c4810718fc02fc043012212dc0e582b11a4a3584027805e80870acc02184b3096e0402021c2b30a86010c22d872d1f01010e4478543010613a4005843103960ac403b8541002e18ac3f283ef094e010c262873480870b8c3708087087a005c00582b3056222ac2c5804302de00ac0e082cf08ca27da043c01700160acc158843d1156038408881d917bd020e27783f5009e0f42030c1d301720622027c087096a223c158800b0862021c25a807701060184159804f002e348421e812f11561c4c1cd88b0810f0acc027875881070acc02787590ab61d1a027c04f096a1c24158800b0862013c25a807700c2020c6908f05002e0acc0434083825e013a030c2b3025e06da027c2b300c2040400580170c421e5c049808f01060ac42a0804f08d2271a047c2b300c2040425e809f0c42005c005808f0e12024a04fc1590201023e2d082b3011e00c2049c19b033e1ec40f88ef911d5020e03082b3020218842d0808f097a002c21882b11e32005c4f18f050e1200c47828082811f04047658dc91ca5018615980610752023c35480451159023e1598061001610c41588f1909723afc78280171ea21c24043c43d0107066c455871311c1018625c800b0c423afc03085bb04ce020c23680dd08d2298c384839711c1020e03082b1001610c478c86211d7e3c1400b8e870e260acc0db80dd02a200c2030c6211d7e3c1400b800b05660ac40308e87036e22ac018406188da11a44cb404f8f8a19a433186c10cde00ec0278ee508d22bc2027c46915d100ee13385bb14fd00c6005843105623c64795402b822206cc5f94017801600c400b846d0e2a3afc04340178062005c7438086802f020c018802b001610c415982b105c23c641d48aaf1c56023c04985bb0222330401d87151e0a013c5f9852100c2027c40187051026099c0968e290f62066433184b30cde005c14c409f85c20ac4159800b0062020c2188f1900560ea45578e2b011e024c0888cc100761c540278f0517e6018429085bb196605b404f882b105a1c6425982671c52065400b87ec813f1c54030803105660ac417081a1032e1c2c3ac84b3002e331c0c38e47199a069466940178e2a020c00584311966072c0b4834d07aa0cdc36e80170462334c1718cda80770ea471584311e3204446608aaf011e150404f803b105d027e2188f1902220ea42a081d1198e38ac6608aaf011e027c4018813025a38a43d884f30cc612cc3e4862b08063b0a04fc11108622abc2a083a91c56330404f83d50a4633d424d8ab51ce631e41018cd2813f0f5c73e8c5a81270ac40058031010610c478c82b300560ea45578e2b011e207c4218595050619a436080930a823b1c422409385660ac4015800b0062020c2188f1907522abc715808f0b2a3c14795408f886214f42a188ad0e2a0d443a1808f107a201427e8844811f10c408887d11e46) (q (ReplayFast.packedGroup 6 0x25d2025c5a30b4216942d384670f5a22d40cf87ab15b100362ea85a50b4e01cc0ac8073013200340388b1f16a20144025407180e601c42d385a1001a02c434f85a1033e29a2058c5a30b4216942d38ad91562257478f8a0a80e3003404c85a10b4e0af42d180ff00e216842d2845d10ba02c2038c1070afa2d7c5978071024a2d3204cc5d50b4a169c7b78eaa80e716942d3810080e317542d285a701d61e92028cb510b42169c15c85d50b4a04bc0ae811500e1012e7ca812e801b047c29084310b4616842d285a7024e0a3406580cd022e04b4006804b0896111c2a6835706fe0e0c03980c500a2071c0168b7d16f62e0431380ef18be2cd2039c04d16a62d6c5ab8b6116ba2d64118815b0792032404a869501a5014602585a3024e032c2c6812d0b42047c066844b0a9a0e0c1bf8357088e003402681170a4210c42d3859100a23dcc3a6807280a32d945ba8b6d16d22dac5b883c90462036c04a404b801a215409380cb0b1a04b40668119051a047c29084310b46163c2d0859100961ccc068854d06ae014406b809902562d4204cc09902562d4a04cc17903b2071c04c80c51c462d6a06bcb5f17062ea45b980c50462046a028c5a30b4e3dcc39a81b68097047c2d185a11ec50036066811f0baa16842d2804b001a0d1c2278f7b09d225dc597400d8096049c065858d019a046408f85a30b1e16842c887810e6608f4068854d00a2035c6e9800d13cd0146065858f023e1e0411e8127019a045c08c85a50b4e362446f81210715012e065812d019a047c29084310b461684225844700962cc45908b1d16522c941e48051046215341ab838306862cb406dc69501b504b61718854819b032c0938855023e164c1718f6481972154170811f0a4210c42c885330a7204b454e804b100e0b8c06680cb16b62d8c5a08b57046a055c4a8835706fe0e0c5ac8b5d0192013a065c5a10b4a169c062812516922d3c5a38101079608d40a7813f017e032c3488631068605d41ab8dd6819b047c2c88a9d009614842d185a116362c745998b29164a053411a854d06ae0dfc1c18b27165a0334027412f8b4616942d381250f862d0a096c2a5024f16842d382b88243163c2c6822f0d7d047e2d08330823705e40ec8e811d1504462d085a70cbe067c14b410d863e21ec42681f300160e7418f85df091a124452f89f312623c7c52a40e781ce152a060c0c10406095201ec5cd0dd619942f285cb007a1a8a084c8a9033a2c1a083c5dd0b15039e08380ed0dd61994073801b03260a0a073c0e70a7e041c2e58109021a11c4235819b02262372086c10701ce042408681110bca22140cd88ed022712d474c41118b9604340738772821b17240834109820e03b42c186ea81cf041c27c864101da1bac33281931c6e039a083c6a30a7e0052076cecf0b961d842f280ed0bba179408382ad0d4604242e6858109a62b0a084c5e50b9611ec2418ac3109a382c7378496820f17942e582ad0d4603b4002877108f63c1a076cd930eaa1732073c5e514b1013e0278d9c81c3013c67b40dd809e0f02061c04f0185036e0278f5281ab013c2f840d3809e186a065c04f0c2502fe0278e26817b0f7431c40a58dd21b7c46d825310390286525800e81270c3c0cf81aa8123122400582b48107174400540758ba230fa039cf810b4a1e8a038cc61020100f61de803c80df284c037865f078e02ca037cd611dfe12dc13487cf00de122c18f8c3709963b041e7813305860b1c172824b0e6a229448680630d8501be71f866b0d5e198c321807100e601bc3bb4073858e38f4099834480df0b94125807300de2c4c75882d9026625fc48640739dfe0b9406d872b07be09643ba406f962607ac037890c80e32b8c3ad8ac080df117c089854c80d3066c604404f809e17742f287d280cf066c733406183360a5a027c061009e15bc3e940618bc6013c3b4856f009f013c033800b092a02cc24880690e7601843af40698016125405984e1001611742468495016601a403086fd00ea372a034c3a30c5a199c31187290eb61cfa033c7d90bbe1f32027c04f0566082438382090b4201d4790875900e201bc039867d0c5e050c2ef870280c31aac039404f8fb217843d440418bbe28da01dc2d305a90016030803b0082001427284870b8e101c2d282f71a76045c02780f908f9013e00285a50076010403084e50b8e101c24382f70dca34ea002c04f008200142a3404f80c2121c2038d3b022e39bc01d85c70b4a29cc36a88af0ca23d5c2eb804f0391018602080050a99010602080610ab224ec03481170836019a034c03b0c3201043f58069084e3a62034c04100c21564033c0050be9018601d851480830c842724005800a156402084890076101c30c85af0a2e24ec1e6400589a600ec0208489055e001430c84f1060e01843ac868b1c7e19a4774871e80c30c1c2f785eb0e3e24842858296801f003c07e404f80221042020c4890076101c5798ced1972175c157861907522c2c0e4403b8b3609b413a8041007606c40278ced01f9013e0208043933e1d8201ec27b0cbd00ee01e804104ea09cc13680430a9a121c7cf803b01f9010e01e804104ea09cc1368407091200ec787403d808209d4139826d008612e42ad83bb007a009c07e82fb1b7d010e020827504e6166c25c855b077600f401383931d41) (ReplayFast.packedGroup 6 0x1484010802d00022c8c5c48b7911fa05f470a8601021600342d185a50b4e3a2c0328b670052116c0814001804200342d185d30b4e00040db821d0022116c04d402d802e02640174021804206040228e9c804300340008b67002e2de40bc8b23005a002447e8b9d0b4200bc3bb811f0a42168c2d2854d00420d5c0fd8e8b038e069c30086030d1a385431b81c50bf23da42f282670a62221c5cc8627155a1a842dd840505e218ea000c5a1002e00bc3bb811f0a42002400685a30ba600040248b2d164215ec7b38b330c8a153401085310d2a0d5c1108b2905da2ab45124049823e168400b802f0eee00042908009001a168c2e988fd00922e042bd8b870a9a0084298835704422df474586010d1a18145568b7f075e2dea024c11f0b42005c0178777000200b42908f671c2a18040258a108003148400b8009163e2d945b880010af62db42988b76805f00bc0248b1f03b62d92024c1dd00a900be0068b2316ce07645bc4021823e14842d185a10a9a0d5c0108017001a169c3bb802f16ce1794196402f8a4215ec0178b1f16ca2ddc000853116d900be2d185a10b4e01c2010c017001200345968b81173a2dc447e81db13d23d9a00bc5a30b42151c01080090b4616842d38539002e06dc0178b2d163e14cc599857b0cbe0a5c26a819b120500be29c804b002e00840048049005d012e2d185a102150126299810d0b42168c2d38ed105c206dc290837f0092012c2bd8b77178e0774016832d009a2ef42318626809b16942d38881104d012e2c685a10b4e164414b81dd16e6012c22b82a50571012e2d085a50a9d01265e28bb716e208a40ee802d018e1804303868d0cc20bb40608bbf075e2cf2017c5a10b46169c29c8017036e008429080090a6615340178357012a2eda017c0730a42168c2d0854d06ae00bc5de8bb516ee2ab473180c6805f15ec14b81dd16da2dac55686930d221ad435283c30bc20fb200bc1fb00421484004800d0b4616842e98591002e2cb4299854d166615ec017804906fe2c7c10d8b2f0222061c58182a51a761d52017cb2d0af608a459480cf164e2ab434986610d6a095c2f183c2802f008400485a30b42169c026802f176e14cc2a68bbd06ae15ec14b81dd16da012400b8e1701622eac59d8ba516920e840ab80c2805f14cc0fd80210a4200242d185a10b4e15341ab804b012a013c5da802f155a1a3c34a860d0c123a440638b3f002e2dda027c00d001223f401085210af60a5c0ee81fb0b42169c15c82a1054a013c0288b42809f08a42d185a7009e2da45d1801700b62ce2027c57b045201340ab80dd0186038402785f317660e64173869d1759025600688fd0b42169c5e28baf0452013c15c82a1054a2e9c0ab8b4a809700342e980490442086c1d7804b16e22efc01688d1018d012e0258b77178200b40638e630c09012e0c382290af60a5c0ee8b6f0be60ff41528b6902ae2d0a010c521001200342e98b9d164614e429980c917322e841b08021012a2cdc04e821b030e0ff41528b95168a08d40ab804f0be6012c5cb409d801a00242908b230a722e642998ba1173a025459b802116ce11142d185a10b4e3b4419680ff0b160e6404e80b5172e0ebc5cd860502e21a3c5c485fd03dd02d602680c9001a16842d38aad0d221a9415c80b505420a942b38b95168a055c05f409d801a2c8c0168009173a2e641b0810d0192148404e837f172e0ba4556868f0d2a1a243048313033a019204ec00d1646034c5cf4095801a2e740108b670b4616842e985a700fe08840384021801a168c2d085a7009225d400b81b7172e00a459b81fb0041012e1d78b9a809301244ba400992a20e0c4a880990b4616840048b7306ea03442a340098012254406b8099009603341bd8073017a0d5c06d86010d1a38540838357001a02545cc8b79172e0ba40ec809c812b0d5c0ee8f6701de2dec17482ed012a322c19f8b7f08622e141e5807d018a2e1a05ec09912a2035c004804b019a0dec03983fd0179036e006812b16aa031c5a840bd86ae02f430080db06ae034c063c1dd1ded02f6122837b06ae1a3408380c717162e3404a8c8b05d20bb42188b91067e2e3c0b383cb00fa0fc405e8b92820f0d5c5b68b6b05d20bb404a8c8b067e2dbc2188b75079601f40628b76818f1a340268357001a05ec0638b99172e0ba404a80d5086210e406f8b450552048a063c3570b420774063822303fa0194303866104aa0b84768404b8a42047a004c5a10b4600242908546801325441ba8b2906f62c9c04c8b1f165e003459180d70b46163c2c685a100962c843418249020e075c004410786ae02541768c8b116a2cac59883f502ce1d9a025c95101322c7c06b800d0b4616842e985a700960fcc1fe82a104360adc24b832c8097035c2d085a30a8e254404c8b1f165e164402585791a7503be0068b991ece2df206dc00d16ce16842d38a1116ca04a415c82a51685035e00685a105ca3b42069c00d02562d52068c3570a4200345978b9f17720dec01681dd018e2ec403282e90c021a3470a833f07962f1c2998b83013b05e404e40cd8b4616841ba854c8197108c55e407380e62c9c01a8b1e818b1754124816715fa02f2058c00d0b46174c2d3817f054a061c10e81b68133168c2d385a50f850036006895080e700bc0168b6a80e3041c1964051808a)))) (q (q (ReplayFast.packedGroup 6 0x21624584c11ac20402033c65f1da21d84051877100ce161406884c100de0402033c589010a107a02eced10ec2000c067877114d2024c32f80030a8e02cc02e87630d4e028c18180d10b661b5c27a85fb055a00b4135803880bb101418180d080a31b5c16e869e8087103c25284a31d360cca018c0671c7500be0058760803f12a434e84a4803b25ac2174011826a029a006c0e5027a23640824005800a0044006823e802300340088e0b0a8e121c0028a88802300343b0400f9a7e045460a400d800a024424480050b7e27d4006837309c90036007800d0a91003e24480050b7e27d420380f500620d2c1438050801b003429e85430b7e1224002840701f603cc4fa8bbb009609bc144801f1e150036244805d056a0016002848900ba00344cf8684801b001424480110a8614f42f38407064e0c742898c9d003a3c2c01740058022001420380ab0086025c0088043001a003c0788df10835025e191831d0642003409280970a9613e403580b1155206d406d80b501da032c0cd8d348157292c3b0401180220ab46d18010808f03fc05d40118022011c259848900ba1a12023ccf9002304e4244805d0022011c3b285e30f6d011e09c80470022122402e871e808f04e4579800f008e1e4c0028dcb0a9200f42ae4047827212245798047080e171c060401182722bcc18380050022161c27a896304fa19a436080aa8183012c01782f30e3902ae3f1850e8023004409c848900ba1be409c8af301560c1c28540ab95e60c1c244805d000a0a5c1d98898802304e457984890b8e004431581368023001409c8489036e00440788af30b8e1fc4023830700ba101c01e854904ba04ec05582db01821c9439c873718861d42060c50b01820a9a09dc3190e3a019209cc5c70ec2130424241358bc2028a03ec07d095104ce204834509523b0c2618bda8017151c2ac854b026624ec21485470226002c2ac8f85039104ce2a58547001606bc0848100826312ac026412f857212ac27584e9070602ca096c4ab0982103c24584a308b21292060c1a11dea0302095c119006e108206bc5df01ad04a63a9855c824f066c534412586422592091c357062904861ab833c821b0d74086411f86c6043208dc3690219046623c810c822f0d6c086411586d60432088c46d0219042e19d810c80330abc00c400f808e003a043c2f3010d04262a181bc80bb10c402e410784da1672081c04f1d45000e0018dc081ff000c084406f800601ba015c003005503be001843481db000c1c740e9800623a2073c00312cd025e001809681c7000c29b40e180062a9a06ec0031b19036e001874a81af000c3e740d380061f6a068c00315c5033e0018a96819b000c45440cb80061c82064c0031219031e00189008177000c48840b580061cc2053c00315e9028e0018b18811b000c54d408b8006285a044c00315cd015e00189dc8073000c509402d8006276200dc0031001004e009890904a62352009c24d049e28da001cf890006004c31080030026172c00d803d123a039c016401b8006004c72f867708ba10543aa40038026172c01c80030572004c00d80390326004c07686eb0cca000c2e5803b85061a7a01cc5cb007600e4702403b8026006c2e586e6807336a400985dd003603b437586650b96179450a8e3b0516197a009c3950072015c07686eb0d7a004c3ab81931dca17a201cc057055a015c07686eb0d7a004c3ab81930cca00e2013c00b0ec1004e27f803b0a0a1a8c2408027002600947524013804a00f42ad8013011a1f52013c0570d460224240803d007603b437586d10d7a156c2e58d2f09ea3bb477283070326135c7c287d50116009c074877f04da038c2ad84f509ae00f47c287d5055a14141c68ead03ce1a640518e7904723d942a34089890200f401d855b03863bc201dce0100ae03b437586bd0bba179414b879d162900e62b8879a806f0c24086400b896e3a6425b80c7001600dc6f9888f0072123c1c28de91ba6040c77f82e5014e0ab416f400b81920b940668167018e002c15180291be21cb404480ff0076138c1f88245026a268a044c4b7051602d201dc0cd0986031c288800b096e033406482e50e5a2a8c7ce8d250c56151c0b38db500520a8c6f8803b0176105c15c82450516089c07f807f01123704149881b0b2e3c245f7838d050a05540658243117503361e380c6819312dc0268215018e096c12c81491be204e41c883f1093e3bfa005c4950015031e041854c818b1d6c23287b28187156c25a804c80c7018c08640c183420a0a05fc513009502f651485df14550006000849c816b000421640b180020632050c00104e1027e0008c0a813b0004735409b80023d0204cc00109a10256000837080e7000479e40718002238a035c00114e5019600082ee80b700040c540558002063a028c0010db5013e0008182809b00042ec404b8002167a01ecf9b007901260058684808b16ec3e5403d8f3e1d82017c0010b8e0a7c2cf402d805a12046c08f89032614744cf87550b5200f2016cd81003612042e5802d0f0a39b422e8bfb0b9a1bac33285dd0bca1a7c71489da805b120408685cb053619da014c0011b91008623f810c802b00540354017861a0432008c4b301422bca006c1bd0029000600085d50b4a169c04f400989e6142a000c017001200342d185a1023e) (q (ReplayFast.packedGroup 6 0x2a8203fc5cf000501f62e0800280f716fc0014079806e288203bc037017901be01b8a1e80d700dc4904069806e28ea033c037146d019601b898e80c300dc12e405f806e0ad202ec03710b1016e01b88da80b300dc46b4057806e28ba02ac0371325014e01b8a4080a300dc51a4047806e28e2020c037146100c62488002804b178c58740218a86000a00ec03705ad006e00d84090039003e01b8040800f0a5c2ef804e8003001c0078000802302dc05480b907a600c2007c4ad08120094217800f062e00f455d400f806e00140278f0500221fe4010800e804b000c01b84931e0a12443fc845d008e013a007c0470005002e00283db001500060078007095a102400180010ba210ba000c037000600142a1801504c20c8c000400f800e003c0018051006603cc2568409007a3d5c0068de102520092028c037006612b42048f570b1606dc6f2842f00a6029412e8f3300a1014e01b837d09de19743fc80a519f5003e0038033095a10247ab80051e0a00541e280fd01ca12a43c38037036e162c052825d001e0142019c5d10005001e00180070ba2007e01b8409095a10bc01980f901e203dc0068e9905fe00a402982bf062e007c0a28261006e001407584ad0812003404d805500b60ad410c810702be0aaa029c003095a1024217800d000a0be44b58a230b7a019404c8c5b194e0a740564033800612b407c840909223b0c3b68de1005204cc0a284ef0c5607b441182f912d616f43a680a0800f00dc00180f9081212b4002804f0092124402f8ec3111e07d404383070012014c4918007049e15b2004c003092210247618307009e22fc01985410a86242c0048906806700dc001800511f612b4204800d009e04440318c5d04c2042c019890b183a14f42c5405380061244183804f049a0114003c003006e001402783b303360a0c334864b03ca395c03181bf0a8606dc56d825d000e014601b81b70b16029412e8d40809f00dc03d404b8232312a010c11100422b42024c0370d09011e0318e4a808b00dc35b40438a82000a01fc2af000500ee1cf800280731bfc01bc083000500d600b84428067394c027873c80631d9c62d402f81660b5a016c1c10a1900ae29e8002804f009c0158c470236366a015c117021a312a013cd99188a047c6cb402580060a1c2e7804a803712cc02480028023000c248801108123b0a008c4b31d3200540088e870001004600184b30922165c74383c4801b01e403e400380063b42005cdd918b5000e00584090ec200440068003004e1b5c00d85c500d6027c064865f00720a5c01282d903d6250c125803100c601fc6478f051799009e00680031c0a29a402880e88007002c3b084b3001a1a7c74c86d7000613d44ab8a68804b000c14b8aa50071006e00682b8802300bc070810f0a96002c0088761007a12cc247803f10150046005854b0a8e006c008837506ee1d8400284b3128625a4273401b8016151c28d876109660132008c00b0a96151c00d80bb0812250c008401b81de002c2a386d709ee152c002841d001a006c2a886d30db21ae432d8525004a009c34f81270409009e36b80ef09ee15443698667001a080c01d40258dae154436c865b1906009464881d714d10096125820680370c8428280050832079c0f4801b1906325c64d803503fa014c174812319221a1c72a8e5b0d1a035406f8025193e0f24090843b023a31ea012c0050049006e1908505000a106410081ff1a9635446a1803300a60ba472a8e5b02461a1c34680d501be006c6ac8c8b1ab600967b684cc803700f40028419091e3144266811d1aaa356c661843b015d0036156800d001602cc0848546801b1d8400580b3007a03e4259848f0036035c1aa802508120034099401b80160014059848f096601dc07c802b0212000c01e80d3019a038c02b835507fe09bc00d81a9111e1c44770843d0dae002c0028089011609ac013802d0ce201140df81d9032208345f3402d89ea1af437189531dd9009e12581d703ba08647248be28037002c07c801b016600f4046810913da02ec0238081051631c2005c761006e1dbc005808908ca101402e80e300563b443ad86a70d6610fc25f812e8017009c02e8ed101661d84005854700b204b2005ced10016009c016803701760334045824f016614fc021800280bb3b4415680268087114c36b4027804e1a7a016c00b0bbe010c01687610ede023476880270d3e1ff400180b300ba1d2436b405d880a0c0c0444043805e3b4201bc5df001500b60618760804f009c13c8100804f3b44013800b1f1a177c702819b050619a432b80dd00d100462f080c6801700440058037005a197c3b880390226032425a8e3f0cc6190c78f80d1081e130436b82c5094900de005802d0ee200dc01c80d11e3e197a01bced1006e13040374037805a197c3b884b5007209a42a380030606130406180170086039c22e88cc805b3b44059878f0dae030c0688ed1006e0ab401640378192028c220803880173b443b0805d006e002c01c806101de03240518325005a0b0436b40619da200dc059853f00b9002e3fe800a806f01743b080370ab204c201bc65f0ec21dc406780370b0e1ef413e80d10cd61abc042812a806f032432f80610cbe00dc1348038806f033c3b88067006e197c3b080a30502198c048808501a1024620285b30bf5) (ReplayFast.packedGroup 5 0x6c08c80331e0a043c03a856118dd000600f8f05007e009400d8119000e018c04d802b002e00040114025803e00bc7828033000e012c00540118016007c0178f05007e001c00880a4804700cc62a401f8006007c0158023004a019a011c01f0056000c2f6809c803f0014003800b006a0112000c0010121005e0008016803b00047c2401b8002022200cc0011585000e001801b0009000e000800300ba0122001c0010006001c00d8061013e006448388ef00420464782800c8033006c00280450006001c04f819b003219a414140198042018c32581e48007000c003401382320062001c01d001601a4000803300c20084290801f032604640318003002631bc4d48c69039d007e00080330042148408c80630006004c60e8c691ca61e240dd401d8126006e02280070f1a01143e080068033018c001c003010e3dec63740039b2a01b400140138002027c03f80331e0a0de4009803f0032381c67940139e0a010c0098021000e177c0114015800200e42328076802301941668db8801b018c001400b800200e2004c07b0ae61292002c0a301260142000c0490e5a000405080d900fa00fc00284ad081200440198015085e389401b800b00be003425483390a3e007c02684db012a0ed41fd88230036020c039843d02de33740f882cb0011006e2568409006610bc000803f00fa00dc0028e25003a10f2006c4ad081200cc7ab842f001a01f417a83a70e3a02fc00d401d881212b4019842f000200fc19c801f09b6022a00ac4ad081200cc2178c5b05ea136c02683ad0035000600a85e10001005601880150e5a025a00ac005002a00140138077003a0264632401d8c9e001400e83871e3205ba013c01d000a028401380311e3200f4327800506ea18cc0fc405f87a63a541fc8ca6804f0014013837b002900c60028015802a017a013c03109660074274808f000a3c64013838702dd009e06c8026811f00c4002828f011e102c76140a180920266259803109dd0196050806480d7177c2f180648047008c04c8ec70d8a19b4141881900d5015e2f08056814b018c08c8033189501a62f185690aca01a2025c063009500be01f802e8147178c397405d8ef60402011ca570045004e009881500ba094414b4047808e17b4587409d8bbe011a04dc07b002a026a048ccc9050e027201bc51d0205005e04480170121004e01b801280eb00dc4c6400380ea000a050c037043d023e0478002813f00dc052409b806e098204cc0370575006600c8002812f00dc1644093806e1002048c0371195023601b8448811700dc0b94089806e0f62043c0371b99021601b87f8810700dc71c4081806e))) (q (ReplayFast.packedGroup 3 0x5401d80408023000c027803f00aa118402d81c10066002c34b80790e1a02146854009808e000c027803f002200242f6800b00aa118402d80290d2e01e2004c00b001217b400a4009809200cc001804f09e600fc25b807100121a042f6807900aa156c230805a801300fc20184c10011004600080470006013c01f801100a600644ed842508ea11944878af715ca00a4096401180a6011c001804f007e00644ed8425010200a458a86fb153100360108001803e00fc7828011000e00cc012801b0232018c000802b002e0234129800d0026137c034802d185100060008548802f00ac00f803f004a0234008800700c6) (q (ReplayFast.packedGroup 2 0xc01f806a800f00140048003000e178c00580691b6e1aec36486bd02ca177c02c806f0e1a015a004c00d01260016004800d0009002600880530022011c0018009007e00740e889db009e07043ff800b02d60314572801308ea00ec57b40138066342a008c009008e17b4001800b007e00740e8801108ea) (ReplayFast.packedGroup 0 0x10086000c002800f0bc60012001c005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20488 : (runProg 6 (evenMask 217) (s20488,get4 s20488 0) p20488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h92 h93 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u28 := (R u92 Z1394 92)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s20488 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5056 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R (R Z5558 u93 93) u127 127),Z1082,Z1082⟩,⟨(R Z2082 u120 120),(R Z6780 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3351⟩,⟨⟨Z267,(R Z5151 u84 84),Z267,Z267⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5718,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z6955,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3610⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z5296,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5859 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z7404 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5432,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1860 116),Z6430,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2940 57),Z7663,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5075 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),(R Z5607 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6806,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3434⟩,⟨⟨(R u71 Z318 71),(R Z5181 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1372 92),(R Z5757 u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u109 Z2336 109),(R Z7173 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3689⟩,⟨⟨(R Z544 u76 76),(R Z5349 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1752,Z5978,Z1752,Z1752⟩,⟨Z2613,(R Z7465 u80 80),Z2613,Z2613⟩,(R Z4184 u84 84)⟩,⟨⟨Z882,Z5454,Z882,Z882⟩,⟨Z1937,Z6530,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7787,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5095 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R (R Z5651 u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,Z6836,Z2216,Z2216⟩,Z3503⟩,⟨⟨(R u7 Z337 7),(R Z5208 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5786 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2428 109),Z7211,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3780⟩,⟨⟨Z654,(R Z5379 u120 120),Z654,Z654⟩,⟨Z1789,(R Z6174 u80 80),Z1789,Z1789⟩,⟨(R u116 Z2700 116),Z7518,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4280⟩,⟨⟨Z926,Z5488,Z926,Z926⟩,⟨(R u7 Z1984 7),Z6670,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5127 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5688,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2244,Z6869,Z2244,Z2244⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R Z5255 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z5810 u127 127),Z1606,Z1606⟩,⟨Z2482,Z7267,Z2482,Z2482⟩,Z3833⟩,⟨⟨(R u71 Z746 71),(R Z5409 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z6338 u80 80),Z1825,Z1825⟩,⟨Z2826,Z7581,Z2826,Z2826⟩,(R Z4414 u93 93)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5510 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2041,Z6750,Z2041,Z2041⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4918 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5060 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5574 u93 93) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6786 u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3359⟩,⟨⟨Z290,(R (R Z5156 u84 84) u127 127),Z290,Z290⟩,⟨(R u74 Z1322 74),(R Z5724 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2271,Z6978,Z2271,Z2271⟩,Z3633⟩,⟨⟨(R u12 Z496 12),(R Z5304 u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1723,(R (R Z5863 u117 117) u120 120),Z1723,Z1723⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7412 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4126 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5437,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1864 116),Z6450,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2947 57),Z7707,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5079 u84 84),Z35,Z35⟩,⟨(R u7 Z1139 7),(R Z5622 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u74 Z2175 74),Z6814,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3446⟩,⟨⟨(R u71 Z322 71),(R (R Z5192 u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z5768,Z1384,Z1384⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7189 u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3708⟩,⟨⟨(R u12 Z555 12),Z5356,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1759,Z6002,Z1759,Z1759⟩,⟨(R u116 Z2640 116),(R Z7471 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4211⟩,⟨⟨Z895,Z5462,Z895,Z895⟩,⟨Z1952,Z6586,Z1952,Z1952⟩,⟨(R u57 Z3019 57),Z7795,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5099 u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5662 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,Z6851,Z2223,Z2223⟩,Z3509⟩,⟨⟨(R u7 Z341 7),(R Z5219 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1554,Z5797,Z1554,Z1554⟩,⟨Z2434,Z7227,Z2434,Z2434⟩,Z3786⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5385,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,Z6206,Z1805,Z1805⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7542,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,Z4306⟩,⟨⟨Z943,Z5492,Z943,Z943⟩,⟨(R u7 Z1995 7),Z6714,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3069 u127 127),(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5132 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1242 57),(R Z5692 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2249 12),Z6875,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3568⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5268,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u1 Z1663 1),Z5838,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7273,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3858⟩,⟨⟨(R u12 Z759 12),(R (R Z5416 u120 120) u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨Z2836,Z7605,Z2836,Z2836⟩,(R Z4459 u120 120)⟩,⟨⟨Z1030,(R Z5515 u93 93),Z1030,Z1030⟩,⟨Z2052,Z6755,Z2052,Z2052⟩,(R u64 (R u62 Z3277 62) 64),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5580 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z6793,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨Z295,(R (R Z5164 u84 84) u127 127),Z295,Z295⟩,⟨Z1358,(R Z5742 u127 127),Z1358,Z1358⟩,⟨Z2280,Z6991,Z2280,Z2280⟩,Z3645⟩,⟨⟨(R u12 Z503 12),(R Z5312 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1734,(R Z5868 u127 127),Z1734,Z1734⟩,⟨(R u116 Z2587 116),(R Z7437 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,(R Z4147 u84 84)⟩,⟨⟨Z859,Z5441,Z859,Z859⟩,⟨(R u109 Z1899 109),Z6482,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 Z2952 121),Z7717,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4594⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5085 u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5637 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,Z3469⟩,⟨⟨(R u71 Z328 71),Z5196,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1427 92),Z5777,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7197 u80 80),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3715⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R Z5362 u127 127),(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨Z1763,Z6018,Z1763,Z1763⟩,⟨(R u116 Z2645 116),Z7497,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4248⟩,⟨⟨Z909,(R Z5472 u127 127),Z909,Z909⟩,⟨Z1960,Z6614,Z1960,Z1960⟩,⟨(R u57 Z3029 57),Z7804,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,(R Z5669 u120 120),Z1197,Z1197⟩,⟨Z2236,Z6857,Z2236,Z2236⟩,Z3519⟩,⟨⟨(R u71 Z361 71),(R (R Z5234 u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1578,(R Z5801 u127 127),Z1578,Z1578⟩,⟨Z2459,Z7241,Z2459,Z2459⟩,Z3803⟩,⟨⟨(R u7 Z714 7),Z5397,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1815,(R Z6294 u80 80),Z1815,Z1815⟩,⟨(R (R Z2741 u54 54) u61 61),Z7551,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4312 u127 127)⟩,⟨⟨(R Z967 u84 84),(R Z5498 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),Z6723,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 (R u92 Z3117 92) 116),(R (R Z4726 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5141 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5699 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2253,Z6903,Z2253,Z2253⟩,Z3574⟩,⟨⟨(R u74 Z473 74),Z5278,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u1 Z1675 1),(R Z5843 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z7283,Z2507,Z2507⟩,Z3866⟩,⟨⟨(R u12 Z776 12),(R Z5421 u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1845,Z6382,Z1845,Z1845⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7614,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4478⟩,⟨⟨Z1049,(R Z5519 u93 93),Z1049,Z1049⟩,⟨Z2061,Z6759,Z2061,Z2061⟩,Z3317,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5070 u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u94 94),Z5591,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6799,Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u7 Z306 7),(R Z5176 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R (R Z5751 u120 120) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2293 u76 76),Z7018,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3670⟩,⟨⟨Z538,(R Z5326 u127 127),Z538,Z538⟩,⟨Z1743,(R (R Z5872 u120 120) u127 127),Z1743,Z1743⟩,⟨(R u116 Z2598 116),(R Z7458 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4167 u84 84)⟩,⟨⟨Z873,Z5449,Z873,Z873⟩,⟨Z1924,Z6506,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7772,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4611 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5089 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1161 71),(R Z5646 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6828,Z2198,Z2198⟩,Z3495⟩,⟨⟨(R u71 Z332 71),Z5203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z5782 u127 127),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨(R u126 Z2391 126),Z7203,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3763⟩,⟨⟨(R u109 Z629 109),Z5373,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1771,Z6066,Z1771,Z1771⟩,⟨(R u116 Z2649 116),Z7511,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4264⟩,⟨⟨(R Z914 u84 84),(R Z5477 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1969,Z6638,Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z7824,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5122 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,(R Z5676 u117 117),Z1210,Z1210⟩,⟨Z2240,Z6862,Z2240,Z2240⟩,Z3533⟩,⟨⟨(R u71 Z367 71),Z5245,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5805,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2463,Z7260,Z2463,Z2463⟩,Z3809⟩,⟨⟨(R u7 Z723 7),Z5403,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z6318 u80 80),Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z7563,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4362⟩,⟨⟨Z973,(R Z5506 u120 120),Z973,Z973⟩,⟨(R u71 Z2018 71),Z6727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5145 u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1288,(R Z5705 u120 120),Z1288,Z1288⟩,⟨(R u12 Z2257 12),Z6913,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3593⟩,⟨⟨(R u74 Z485 74),(R Z5282 u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u65 Z1695 65),(R Z5852 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z7398 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3899⟩,⟨⟨(R u1 Z814 1),(R Z5426 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1854 116),Z6406,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u64 Z2887 64),Z7639,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4503 u120 120)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5548 u93 93) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2078,Z6771,Z2078,Z2078⟩,Z3326,(R Z5041 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5057 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R Z5566 u93 93),Z1088,Z1088⟩,⟨Z2083,(R Z6782 u80 80),Z2083,Z2083⟩,Z3352⟩,⟨⟨Z268,(R Z5152 u84 84),Z268,Z268⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5720,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2262 12),Z6958,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3613⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5300 u120 120),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u65 Z1704 65),(R Z5860 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),(R Z7407 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z845 65),Z5433,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1861 116),Z6434,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z2941 57),Z7668,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5076 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R Z5614 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u74 Z2166 74),Z6810,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3437⟩,⟨⟨(R u71 Z319 71),(R (R Z5182 u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1373 92),(R Z5758 u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7179,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3690⟩,⟨⟨Z545,(R Z5351 u127 127),Z545,Z545⟩,⟨Z1755,Z5986,Z1755,Z1755⟩,⟨Z2632,(R Z7467 u80 80),Z2632,Z2632⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z884,Z5458,Z884,Z884⟩,⟨(R (R Z1948 u46 46) u54 54),Z6570,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7788,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5096 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z5652 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,Z6838,Z2217,Z2217⟩,Z3505⟩,⟨⟨(R u7 Z338 7),Z5209,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5787 u120 120) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 Z2429 109),Z7214,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3782⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5380,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1790,Z6178,Z1790,Z1790⟩,⟨(R u116 Z2706 116),Z7521,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4294⟩,⟨⟨Z938,Z5489,Z938,Z938⟩,⟨(R u7 Z1987 7),Z6674,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5128 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5689 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2245,Z6870,Z2245,Z2245⟩,Z3563⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5257 u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u92 Z1637 92),(R Z5814 u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2485,Z7268,Z2485,Z2485⟩,Z3835⟩,⟨⟨(R u71 Z748 71),(R (R Z5412 u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R Z6346 u80 80),Z1827,Z1827⟩,⟨Z2827,Z7584,Z2827,Z2827⟩,(R Z4416 u93 93)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5511 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2042,Z6751,Z2042,Z2042⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4920 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5061 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z5575 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z6788 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z292,(R Z5158 u84 84),Z292,Z292⟩,⟨(R u92 (R u74 Z1328 74) 92),Z5733,(R u92 (R u74 Z1328 74) 92),(R u92 (R u74 Z1328 74) 92)⟩,⟨Z2273,Z6983,Z2273,Z2273⟩,Z3635⟩,⟨⟨(R u12 Z497 12),(R Z5306 u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1724,(R Z5864 u117 117),Z1724,Z1724⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7419 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4127 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5438,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1866,Z6462,Z1866,Z1866⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7708,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4554⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5081 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z5624 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2177 74),Z6815,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3452⟩,⟨⟨(R u71 Z325 71),Z5193,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R Z5771 u120 120),Z1393,Z1393⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7193 u80 80),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3710⟩,⟨⟨(R u12 Z564 12),Z5357,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1760,Z6006,Z1760,Z1760⟩,⟨(R u116 Z2642 116),(R Z7479 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4218⟩,⟨⟨Z897,(R Z5463 u127 127),Z897,Z897⟩,⟨Z1953,Z6602,Z1953,Z1953⟩,⟨(R u57 Z3020 57),Z7798,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4668⟩⟩,⟨⟨⟨Z88,(R (R Z5101 u84 84) u127 127),Z88,Z88⟩,⟨Z1182,Z5663,Z1182,Z1182⟩,⟨Z2224,Z6852,Z2224,Z2224⟩,Z3512⟩,⟨⟨(R u7 Z342 7),(R Z5221 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1557,(R Z5798 u117 117),Z1557,Z1557⟩,⟨(R u109 Z2440 109),Z7231,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3787⟩,⟨⟨(R u7 Z707 7),(R Z5387 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1808,Z6214,Z1808,Z1808⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7545,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,Z4308⟩,⟨⟨Z958,(R Z5493 u127 127),Z958,Z958⟩,⟨(R u7 Z1996 7),Z6717,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5135 u84 84) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5695 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z6877,Z2250,Z2250⟩,Z3569⟩,⟨⟨(R u65 Z424 65),Z5271,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),(R Z5840 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7274,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3859⟩,⟨⟨(R u12 Z770 12),(R Z5417 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1836,Z6370,Z1836,Z1836⟩,⟨Z2842,Z7607,Z2842,Z2842⟩,Z4462⟩,⟨⟨Z1032,(R Z5516 u93 93),Z1032,Z1032⟩,⟨Z2053,Z6756,Z2053,Z2053⟩,(R u64 (R u62 Z3278 62) 64),(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5067 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R (R Z5584 u93 93) u120 120),Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z6794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z296,(R Z5172 u84 84),Z296,Z296⟩,⟨Z1361,(R Z5744 u120 120),Z1361,Z1361⟩,⟨Z2282,Z7008,Z2282,Z2282⟩,Z3649⟩,⟨⟨Z519,Z5318,Z519,Z519⟩,⟨Z1735,(R (R Z5869 u117 117) u120 120),Z1735,Z1735⟩,⟨(R u116 Z2589 116),(R Z7440 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4154 u84 84)⟩,⟨⟨Z864,(R Z5442 u127 127),Z864,Z864⟩,⟨(R u109 Z1902 109),Z6490,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2953 121),Z7723,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4598⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5086 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R Z5640 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2191,Z6824,Z2191,Z2191⟩,Z3470⟩,⟨⟨(R u71 Z329 71),Z5199,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1433 92),(R Z5778 u127 127),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u126 Z2386 126),(R Z7198 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3716⟩,⟨⟨Z599,Z5363,Z599,Z599⟩,⟨Z1764,Z6026,Z1764,Z1764⟩,⟨(R u116 Z2646 116),Z7503,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4251 u127 127)⟩,⟨⟨Z910,Z5474,Z910,Z910⟩,⟨Z1961,Z6618,Z1961,Z1961⟩,⟨(R u57 Z3030 57),Z7808,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5115 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1200,Z5670,Z1200,Z1200⟩,⟨Z2237,Z6858,Z2237,Z2237⟩,Z3527⟩,⟨⟨(R u71 Z363 71),Z5241,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1584,Z5802,Z1584,Z1584⟩,⟨(R u64 Z2460 64),Z7244,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3805⟩,⟨⟨(R u7 Z716 7),(R Z5400 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1816,(R Z6298 u80 80),Z1816,Z1816⟩,⟨(R (R Z2743 u54 54) u61 61),Z7557,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4346⟩,⟨⟨(R Z968 u84 84),(R Z5500 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3204 126),(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5701 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6905,Z2254,Z2254⟩,Z3575⟩,⟨⟨(R u74 Z476 74),Z5279,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u65 Z1689 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z7287,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨(R u12 Z777 12),(R Z5422 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u116 Z1847 116),Z6386,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7623,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4486⟩,⟨⟨(R Z1072 u117 117),(R (R Z5531 u93 93) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2067,Z6760,Z2067,Z2067⟩,Z3318,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5071 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u94 94),(R Z5595 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6801,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u7 Z310 7),(R (R Z5177 u84 84) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u92 Z1368 92),(R Z5752 u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2294 u76 76),Z7021,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3671⟩,⟨⟨(R Z540 u76 76),(R Z5335 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1744,Z5962,Z1744,Z1744⟩,⟨(R u116 Z2599 116),(R Z7461 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4170 u84 84)⟩,⟨⟨Z875,(R Z5451 u120 120),Z875,Z875⟩,⟨Z1925,Z6510,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7778,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5090 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R (R Z5647 u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6832,Z2207,Z2207⟩,Z3498⟩,⟨⟨(R u71 Z333 71),(R Z5205 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R Z5783 u117 117) u120 120),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R u126 Z2393 126),Z7204,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3775⟩,⟨⟨(R u109 Z632 109),Z5375,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1773,Z6074,Z1773,Z1773⟩,⟨Z2665,Z7513,Z2665,Z2665⟩,Z4275⟩,⟨⟨Z915,(R Z5478 u120 120),Z915,Z915⟩,⟨Z1975,Z6642,Z1975,Z1975⟩,⟨(R u57 Z3034 57),Z7827,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5124 u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R Z5677 u120 120),Z1222,Z1222⟩,⟨Z2241,Z6864,Z2241,Z2241⟩,Z3534⟩,⟨⟨(R u71 Z370 71),(R Z5246 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5806 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2472,Z7261,Z2472,Z2472⟩,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z5405 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z6322 u80 80),Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z7565,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4364⟩,⟨⟨Z976,(R (R Z5507 u120 120) u127 127),Z976,Z976⟩,⟨(R u71 Z2021 71),Z6728,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5146 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5706 u120 120) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2258 12),Z6916,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3594⟩,⟨⟨(R u74 Z486 74),(R Z5284 u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u65 Z1698 65),(R Z5854 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z7400 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3955⟩,⟨⟨(R u1 Z817 1),(R (R Z5428 u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1856 116),Z6418,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2888,Z7656,Z2888,Z2888⟩,(R Z4510 u127 127)⟩,⟨⟨Z1076,(R Z5549 u93 93),Z1076,Z1076⟩,⟨(R Z2079 u120 120),Z6774,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3327,(R Z5046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5058 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5569 u93 93) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6784 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨Z270,(R (R Z5154 u84 84) u120 120),Z270,Z270⟩,⟨(R u92 Z1316 92),(R Z5722 u120 120),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2269,Z6967,Z2269,Z2269⟩,Z3620⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5301,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1706,(R (R Z5861 u120 120) u127 127),Z1706,Z1706⟩,⟨Z2560,(R Z7408 u80 80),Z2560,Z2560⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5434,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1862,Z6438,Z1862,Z1862⟩,⟨(R u57 Z2945 57),Z7701,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5077 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R Z5616 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u74 Z2171 74),Z6811,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3439⟩,⟨⟨(R u71 Z320 71),(R (R Z5190 u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1375 92),Z5759,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7184,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3691⟩,⟨⟨(R u12 Z551 12),Z5352,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1757,Z5994,Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R Z7469 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4192⟩,⟨⟨Z885,Z5459,Z885,Z885⟩,⟨(R (R Z1949 u46 46) u54 54),Z6574,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7791,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5097 u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1172 71),(R Z5660 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,Z6848,Z2221,Z2221⟩,Z3506⟩,⟨⟨(R u7 Z339 7),Z5213,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5788 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2431 109),Z7216,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3783⟩,⟨⟨(R u74 Z683 74),Z5383,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1791,Z6190,Z1791,Z1791⟩,⟨(R (R u116 Z2713 116) u120 120),Z7535,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z4296⟩,⟨⟨Z940,(R Z5490 u117 117),Z940,Z940⟩,⟨(R u7 Z1990 7),Z6686,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121),(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5129 u84 84),Z164,Z164⟩,⟨Z1235,(R Z5690 u120 120),Z1235,Z1235⟩,⟨(R u12 Z2246 12),Z6871,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3564⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5259,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5815 u120 120) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2491,Z7269,Z2491,Z2491⟩,Z3840⟩,⟨⟨(R u71 Z749 71),(R (R Z5414 u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z6350,Z1829,Z1829⟩,⟨Z2830,Z7601,Z2830,Z2830⟩,Z4448⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5512 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2044,Z6752,Z2044,Z2044⟩,(R u64 (R u62 Z3275 62) 64),(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5063 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R (R Z5576 u93 93) u127 127),Z1106,Z1106⟩,⟨(R u121 Z2119 121),(R Z6789 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z293,(R (R Z5162 u84 84) u120 120),Z293,Z293⟩,⟨Z1341,(R Z5735 u120 120),Z1341,Z1341⟩,⟨Z2274,Z6987,Z2274,Z2274⟩,Z3642⟩,⟨⟨(R u12 Z499 12),(R Z5310 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1726,(R Z5866 u120 120),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7422 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5439 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6466,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z7713,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5082 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),Z5632,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u74 Z2180 74),Z6817,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3454⟩,⟨⟨(R u71 Z326 71),(R Z5194 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1421 92),Z5772,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7194 u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3712⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z5358,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1761,Z6010,Z1761,Z1761⟩,⟨(R u116 Z2643 116),(R Z7483 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4231⟩,⟨⟨Z899,Z5468,Z899,Z899⟩,⟨Z1956,Z6606,Z1956,Z1956⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5102 u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,Z5665,Z1193,Z1193⟩,⟨Z2230,Z6855,Z2230,Z2230⟩,Z3515⟩,⟨⟨(R u7 Z343 7),(R Z5222 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1560,(R Z5799 u120 120),Z1560,Z1560⟩,⟨(R Z2452 u127 127),Z7234,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3789⟩,⟨⟨(R u7 Z710 7),Z5388,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1813,Z6218,Z1813,Z1813⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7547,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R Z4310 u127 127)⟩,⟨⟨(R Z964 u84 84),Z5494,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3095 u28 28) u52 52) u58 58),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5137 u84 84) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1265 121),(R Z5697 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2251 12),Z6878,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3570⟩,⟨⟨(R u65 Z427 65),(R Z5274 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7275,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3861⟩,⟨⟨(R u12 Z771 12),(R Z5419 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1839 u52 52),Z6374,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2850,Z7608,Z2850,Z2850⟩,(R Z4466 u127 127)⟩,⟨⟨Z1044,(R (R Z5517 u93 93) u117 117),Z1044,Z1044⟩,⟨Z2055,Z6757,Z2055,Z2055⟩,(R u64 (R u62 Z3279 62) 64),(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5068 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1118,Z1118⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6795,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3384⟩,⟨⟨Z297,(R Z5173 u84 84),Z297,Z297⟩,⟨(R Z1363 u28 28),(R Z5746 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,Z7012,Z2285,Z2285⟩,Z3651⟩,⟨⟨Z531,Z5321,Z531,Z531⟩,⟨Z1736,(R (R (R Z5870 u117 117) u120 120) u127 127),Z1736,Z1736⟩,⟨(R u116 Z2590 116),(R Z7456 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4162 u84 84)⟩,⟨⟨Z869,Z5443,Z869,Z869⟩,⟨(R u109 Z1908 109),Z6498,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2955 121),Z7729,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4604⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5087 u84 84) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),(R Z5642 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6825,Z2194,Z2194⟩,Z3472⟩,⟨⟨(R u71 Z330 71),Z5201,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),(R Z5779 u117 117),(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨(R u126 Z2388 126),(R Z7199 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3756⟩,⟨⟨Z620,Z5367,Z620,Z620⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z7507,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4254⟩,⟨⟨(R Z911 u84 84),Z5475,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1962,Z6626,Z1962,Z1962⟩,⟨(R u57 Z3031 57),Z7812,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5120 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1203,(R Z5671 u127 127),Z1203,Z1203⟩,⟨Z2238,Z6859,Z2238,Z2238⟩,Z3530⟩,⟨⟨(R u71 Z364 71),Z5242,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1585,(R Z5803 u117 117),Z1585,Z1585⟩,⟨Z2461,Z7257,Z2461,Z2461⟩,Z3806⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,(R Z6306 u80 80),Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z7560,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4350⟩,⟨⟨Z969,(R Z5502 u127 127),Z969,Z969⟩,⟨(R u71 Z2013 71),Z6725,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3205 126),(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5143 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5702 u117 117) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2255 12),Z6906,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3589⟩,⟨⟨(R u74 Z483 74),Z5280,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u65 Z1692 65),(R Z5850 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z7289,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3875⟩,⟨⟨Z782,(R Z5424 u93 93),Z782,Z782⟩,⟨(R u116 Z1850 116),Z6390,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7629,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4488⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5541 u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2074,Z6761,Z2074,Z2074⟩,Z3319,(R Z5009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5072 u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),(R Z5597 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6802,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u7 Z316 7),(R Z5178 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 Z1369 92),Z5754,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u109 Z2332 109),Z7027,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3675⟩,⟨⟨(R Z541 u76 76),Z5345,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1746,(R Z5970 u80 80),Z1746,Z1746⟩,⟨(R u116 Z2602 116),(R Z7463 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨Z877,Z5452,Z877,Z877⟩,⟨Z1928,Z6514,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z7779,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5091 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R (R Z5649 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z6834,Z2210,Z2210⟩,Z3500⟩,⟨⟨(R u7 Z335 7),Z5206,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),(R Z5784 u117 117),(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨(R u126 Z2394 126),Z7207,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3776⟩,⟨⟨(R Z646 u93 93),Z5376,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1787,Z6082,Z1787,Z1787⟩,⟨(R u116 Z2694 116),Z7515,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4278⟩,⟨⟨(R Z916 u84 84),Z5479,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1976,Z6650,Z1976,Z1976⟩,⟨(R u121 Z3046 121),Z7845,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5125 u84 84),Z141,Z141⟩,⟨(R (R Z1230 u84 84) u120 120),Z5678,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3545⟩,⟨⟨(R Z386 u80 80),Z5248,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1604 u127 127),(R Z5807 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2476 u46 46),Z7262,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3824⟩,⟨⟨(R u71 Z742 71),Z5406,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z6330 u80 80),Z1822,Z1822⟩,⟨(R (R Z2821 u117 117) u120 120),Z7569,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4366 u127 127)⟩,⟨⟨Z982,(R Z5508 u127 127),Z982,Z982⟩,⟨(R u71 Z2023 71),Z6730,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u62 Z3265 62) 64),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5148 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5707 u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z6942 u80 80),Z2259,Z2259⟩,Z3595⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5292,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u65 Z1700 65),(R Z5856 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7402 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5429 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z6422,Z1857,Z1857⟩,⟨(R u64 Z2898 64),Z7659,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4518⟩,⟨⟨Z1077,(R (R Z5550 u93 93) u127 127),Z1077,Z1077⟩,⟨(R Z2080 u120 120),Z6775,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3328,(R Z5054 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5059 u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5571 u93 93) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z6785 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3357⟩,⟨⟨Z287,(R Z5155 u84 84),Z287,Z287⟩,⟨(R u92 (R u74 Z1317 74) 92),Z5723,(R u92 (R u74 Z1317 74) 92),(R u92 (R u74 Z1317 74) 92)⟩,⟨Z2270,Z6973,Z2270,Z2270⟩,Z3632⟩,⟨⟨Z493,(R Z5302 u127 127),Z493,Z493⟩,⟨Z1712,(R Z5862 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7410 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5436,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1863 116),Z6446,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2946 57),Z7704,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5078 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z5618,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6813,Z2173,Z2173⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1376 92),(R Z5760 u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7188 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3707⟩,⟨⟨(R u12 Z553 12),Z5353,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1758,Z5998,Z1758,Z1758⟩,⟨(R Z2637 u52 52),(R Z7470 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4208⟩,⟨⟨Z887,(R Z5461 u120 120),Z887,Z887⟩,⟨Z1951,Z6582,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7793,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5098 u84 84) u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1174 71),Z5661,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z6849,Z2222,Z2222⟩,Z3508⟩,⟨⟨(R u7 Z340 7),Z5216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,Z5796,Z1553,Z1553⟩,⟨Z2432,Z7223,Z2432,Z2432⟩,Z3784⟩,⟨⟨(R u74 Z696 74),Z5384,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1799,Z6198,Z1799,Z1799⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7538,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R Z4303 u120 120)⟩,⟨⟨Z941,(R Z5491 u120 120),Z941,Z941⟩,⟨(R u7 Z1993 7),Z6698,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5131 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),Z5691,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6874,Z2248,Z2248⟩,Z3566⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5266,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1659,(R Z5816 u127 127),Z1659,Z1659⟩,⟨(R Z2501 u128 128),Z7271,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3854⟩,⟨⟨(R u71 Z751 71),(R Z5415 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z6358,Z1831,Z1831⟩,⟨Z2834,Z7602,Z2834,Z2834⟩,(R Z4458 u120 120)⟩,⟨⟨Z1023,(R Z5514 u93 93),Z1023,Z1023⟩,⟨Z2047,Z6753,Z2047,Z2047⟩,(R u64 (R u62 Z3276 62) 64),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5064 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,(R Z5579 u93 93),Z1112,Z1112⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6790 u80 80),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3375⟩,⟨⟨Z294,(R Z5163 u84 84),Z294,Z294⟩,⟨Z1355,Z5736,Z1355,Z1355⟩,⟨Z2279,Z6988,Z2279,Z2279⟩,Z3644⟩,⟨⟨(R u12 Z500 12),(R (R Z5311 u120 120) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1729,(R (R Z5867 u120 120) u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7427 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4144 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5440 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),Z6470,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2951 121),Z7714,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5083 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R Z5635 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6818,Z2183,Z2183⟩,Z3456⟩,⟨⟨(R u71 Z327 71),Z5195,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 Z1424 92),(R Z5773 u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7195 u80 80),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3713⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R Z5360 u120 120),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1762,Z6014,Z1762,Z1762⟩,⟨(R u116 Z2644 116),Z7494,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4239 u117 117)⟩,⟨⟨Z908,(R Z5470 u120 120),Z908,Z908⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z7800,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4674⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5104 u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1195,(R Z5668 u117 117),Z1195,Z1195⟩,⟨Z2233,Z6856,Z2233,Z2233⟩,Z3517⟩,⟨⟨(R u7 Z344 7),(R Z5229 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1566,Z5800,Z1566,Z1566⟩,⟨Z2454,Z7237,Z2454,Z2454⟩,Z3801⟩,⟨⟨(R u7 Z713 7),(R Z5389 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z6230,Z1814,Z1814⟩,⟨Z2735,Z7548,Z2735,Z2735⟩,(R Z4311 u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5496 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z6720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 (R u92 Z3106 92) 116),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5698 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2252 12),Z6880,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3572⟩,⟨⟨(R u74 Z472 74),(R Z5276 u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u1 Z1674 1),(R Z5842 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7279,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3863⟩,⟨⟨(R u12 Z775 12),(R Z5420 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1844 u52 52),Z6378,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7613,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4467 u127 127)⟩,⟨⟨Z1046,(R (R Z5518 u93 93) u120 120),Z1046,Z1046⟩,⟨Z2058,Z6758,Z2058,Z2058⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z4978 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5069 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R (R Z5586 u93 93) u127 127),Z1121,Z1121⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6798,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3385⟩,⟨⟨Z298,(R (R Z5175 u84 84) u120 120),Z298,Z298⟩,⟨(R Z1364 u28 28),(R Z5750 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2292 u76 76),Z7015,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3653⟩,⟨⟨Z535,(R Z5324 u120 120),Z535,Z535⟩,⟨Z1740,(R (R Z5871 u117 117) u127 127),Z1740,Z1740⟩,⟨Z2596,(R Z7457 u80 80),Z2596,Z2596⟩,(R Z4166 u84 84)⟩,⟨⟨Z871,Z5447,Z871,Z871⟩,⟨(R Z1920 u117 117),Z6502,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z7769,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4609 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5088 u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R Z5644 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6826,Z2196,Z2196⟩,Z3489⟩,⟨⟨(R u71 Z331 71),Z5202,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5780 u120 120),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u126 Z2390 126),Z7202,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3760⟩,⟨⟨(R Z621 u45 45),Z5368,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1770,Z6058,Z1770,Z1770⟩,⟨(R u116 Z2648 116),Z7508,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4260 u93 93)⟩,⟨⟨(R Z912 u84 84),Z5476,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1966,Z6634,Z1966,Z1966⟩,⟨(R u57 Z3032 57),Z7823,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5121 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1206,Z5673,Z1206,Z1206⟩,⟨Z2239,Z6860,Z2239,Z2239⟩,Z3531⟩,⟨⟨(R u71 Z366 71),(R Z5244 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5804 u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u64 Z2462 64),Z7258,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3808⟩,⟨⟨(R u7 Z722 7),(R Z5402 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z6314 u80 80),Z1818,Z1818⟩,⟨(R u126 Z2815 126),Z7561,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4358 u120 120)⟩,⟨⟨Z971,(R (R Z5505 u117 117) u127 127),Z971,Z971⟩,⟨(R u71 Z2016 71),Z6726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3207 126),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5144 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u93 93),(R (R Z5704 u117 117) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2256,Z6908,Z2256,Z2256⟩,Z3591⟩,⟨⟨(R u74 Z484 74),(R Z5281 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u65 Z1694 65),(R (R Z5851 u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z7298 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z811,(R Z5425 u93 93),Z811,Z811⟩,⟨(R u116 Z1852 116),Z6398,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u64 Z2886 64),Z7634,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4502 u120 120)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5546 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),Z6763,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3323,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5073 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),(R Z5605 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6805,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3433⟩,⟨⟨(R u7 Z317 7),(R (R Z5180 u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 Z1370 92),Z5755,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u109 Z2334 109),Z7035,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3677⟩,⟨⟨(R Z543 u76 76),Z5346,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨Z2611,(R Z7464 u80 80),Z2611,Z2611⟩,(R Z4182 u84 84)⟩,⟨⟨Z879,(R Z5453 u127 127),Z879,Z879⟩,⟨Z1931,Z6518,Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),Z7783,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5092 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1167 71),(R Z5650 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6835,Z2212,Z2212⟩,Z3501⟩,⟨⟨(R u7 Z336 7),(R Z5207 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R (R Z5785 u117 117) u127 127),Z1461,Z1461⟩,⟨Z2401,Z7208,Z2401,Z2401⟩,Z3778⟩,⟨⟨Z652,Z5377,Z652,Z652⟩,⟨Z1788,Z6098,Z1788,Z1788⟩,⟨(R u116 Z2695 116),Z7517,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4279⟩,⟨⟨Z917,(R Z5480 u127 127),Z917,Z917⟩,⟨(R u7 Z1981 7),Z6654,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3047 121),Z4702⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5126 u84 84) u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5679 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,Z3546⟩,⟨⟨Z387,Z5249,Z387,Z387⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5808 u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2481,Z7265,Z2481,Z2481⟩,Z3830⟩,⟨⟨(R u71 Z745 71),(R Z5407 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z6334 u80 80),Z1823,Z1823⟩,⟨Z2825,Z7577,Z2825,Z2825⟩,(R Z4383 u93 93)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5509 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2030,(R Z6749 u80 80),Z2030,Z2030⟩,(R u64 (R u62 Z3266 62) 64),(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5150 u84 84),Z247,Z247⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5714 u120 120),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u12 Z2260 12),Z6950,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3606⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5294 u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5857 u117 117) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z7403 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4114⟩,⟨⟨(R u65 Z840 65),Z5431,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1858 116),Z6426,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2939 57),Z7662,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4531⟩,⟨⟨Z1079,(R Z5557 u93 93),Z1079,Z1079⟩,⟨(R Z2081 u120 120),(R Z6779 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3337,(R (R Z5055 u120 120) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20488 ok20488)
