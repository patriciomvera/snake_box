import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s39912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 10625756967207516225552) (lf 9150566931048665137180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503794371) (lf 7822320312737077985344) (lf 15503794371) (lf 15503794371)) (node (lf 128108474179749) (lf 1130534359494672422) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 1333088032240467976) (lf 1026943867054456872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1080987069898621072) (lf 117661971955796) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1941613) (lf 7969759126551875895304) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 475143) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 9150638997438796218412) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 811091) (lf 972878684648833046) (lf 811091) (lf 811091))) (node (node (lf 50029725442067) (lf 8043555121041219354652) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124083) (lf 8634103147273783115830) (lf 4094124083) (lf 4094124083)) (node (lf 105784551419033653416149022) (lf 1130485979774369812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249018081) (lf 127555698245674) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 100059450884136) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 8265096213702441074752) (lf 13490495625) (lf 13490495625)) (node (lf 16040927463) (lf 1130534360165761072) (lf 16040927463) (lf 16040927463))) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 1053936882281627786) (lf 11543199788) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 125358956118106) (lf 1744981) (lf 1744981)) (node (lf 62129856929871) (lf 6124985642184786214924) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220741) (lf 1053947873035026439) (lf 1220741) (lf 1220741)) (node (lf 132503030833297) (lf 7822284278442500816950) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885001) (lf 8634112177562782056544) (lf 16711885001) (lf 16711885001)) (node (lf 958549) (lf 936849887898239002) (lf 958549) (lf 958549))) (node (node (lf 18143888236565) (lf 864776894657544220) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362526767) (lf 1116998268757737530) (lf 4362526767) (lf 4362526767)) (node (lf 12986944728738600517664) (lf 1130496975025029142) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3514795) (lf 127556503666756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8855464081656258527296) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 1130522267685158992) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 8486367059599694495788) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573102740) (lf 136354877866086) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317913796782) (lf 7453250294686092181516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429708439) (lf 16643981323) (lf 14429708439) (lf 14429708439)) (node (lf 12013838485) (lf 117659958689846) (lf 12013838485) (lf 12013838485)) (node (lf 121510733373595) (lf 138003608412254) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 828753601907441700) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 8412580074508629049372) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027619828400288) (lf 16107044922) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005191888) (lf 1130514567479771162) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260687) (lf 1044953873959813188) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 15704342568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 8855392028460266979400) (lf 1712209) (lf 1712209)) (node (lf 61030076604459) (lf 5682272789415183171592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 136348770959400) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 8634085149367948017748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363505) (lf 828750302298767380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416458901) (lf 1117015862219309152) (lf 12416458901) (lf 12416458901)) (node (lf 828762948696850582) (lf 8265105215404137693238) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820701) (lf 1130525561388253192) (lf 6241820701) (lf 6241820701)) (node (lf 893021) (lf 828759099599880230) (lf 893021) (lf 893021))) (node (node (lf 778271) (lf 131951865233436) (lf 778271) (lf 778271)) (node (lf 97926681115941660810297348) (lf 1026940568519524410) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 1130494776941264932) (lf 15369789603) (lf 15369789603)) (lf 3244315)))) (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 8634103132980131954716) (lf 12953329823) (lf 12953329823)) (node (lf 15436677314) (lf 9150485886046581620800) (lf 15436677314) (lf 15436677314)) (node (lf 1062975421309026468) (lf 1130514568553513002) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32438613270563) (lf 1117018059967332392) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107619411) (lf 126458065109076) (lf 6107619411) (lf 6107619411)) (node (lf 7584194661) (lf 1044931879700398088) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243008891726479364) (lf 119852807700491) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737416572945) (lf 12214288438) (lf 35737416572945) (lf 35737416572945)) (node (lf 136903762043081) (lf 8855491115348650704982) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023651) (lf 8191327228716233981974) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 8855211860285916020764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959840795) (lf 8855491097756464660534) (lf 3959840795) (lf 3959840795)) (node (lf 123160269373654) (lf 1130494775867523092) (lf 123160269373654) (lf 123160269373654)) (node (lf 17248821441) (lf 936849889374634032) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 1026920777309929512) (lf 3422904355) (lf 3422904355)) (node (lf 15638143177) (lf 8265105220901695832128) (lf 15638143177) (lf 15638143177)) (node (lf 16040911075) (lf 138003608961118) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 33538393350187) (lf 1008900880973905964) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632852) (lf 136354072559706) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449960551) (lf 6125012663782550487052) (lf 7449960551) (lf 7449960551))) (node (node (lf 117108525670533) (lf 1053952271081603083) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961229026328720) (lf 8412580088802280210486) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52233044189211) (lf 9150666049822886068324) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 1044953871141240858) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 981870486714007580) (lf 18143888187405) (lf 18143888187405)) (node (lf 450607) (lf 981894675969933370) (lf 450607) (lf 450607)) (node (lf 123710025212113) (lf 1130517865746268182) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260681) (lf 127556906319946) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 1080969471201902632) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 8855491103254022799424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803273) (lf 1130525566756962392) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 8265105231896812109908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 909828289194442764) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 1026937269984591883) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101167016476820) (lf 126456051843126) (lf 101167016476820) (lf 101167016476820)) (node (lf 120410684874907) (lf 1130485978969063432) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693419988264583256) (lf 1044928583044513828) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990878240020267148) (lf 9150449837458353291292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1008922871206674490) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397715736690848) (lf 1130534358689366042) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195157) (lf 1044953874765119568) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205152083120300038) (lf 3244383) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 100617059360931) (lf 981901273039798312) (lf 100617059360931) (lf 100617059360931)) (node (lf 12396644407632502259728) (lf 8412679177889687191624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13355938164705535279146) (lf 6125039683181291503624) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 8855392013067104190508) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 8855464092651374805076) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507057660081) (lf 7674638249566820237332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139157) (lf 774704900767809564) (lf 14564139157) (lf 14564139157)) (node (lf 1107986675685179542) (lf 9150548930943806783542) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305045) (lf 1130485979237498892) (lf 15101305045) (lf 15101305045)) (node (lf 2105595) (lf 909828290939273254) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 8265096193911231774748) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1117012562409111610) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 1130514568150859812) (lf 15772442819) (lf 15772442819)) (lf 3178785)))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 12953329821) (lf 819749693805658152) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 65428391780391) (lf 1130534359763107882) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884532267570048622602) (lf 7379517379178834346028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 119861129461846) (lf 14295916739) (lf 14295916739)) (node (lf 15906726117) (lf 1071957875511640072) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220755) (lf 128649974464519) (lf 1220755) (lf 1220755)) (node (lf 91882494582086001678942224) (lf 1008906378532044854) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136904298930389) (lf 8855446081551400173658) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056403) (lf 828750302701420570) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 7379517370382741323804) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124077) (lf 954868679756480570) (lf 4094124077) (lf 4094124077)) (node (lf 122610177982622) (lf 1130517865612050452) (lf 122610177982622) (lf 122610177982622)) (node (lf 3219847) (lf 7969930285327948841008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 119852807700520) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 8412697187890150195264) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 138004682702958) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 1080958476085575724) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 131956428636256) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449927759) (lf 6125039685380314759180) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256632915856606773254) (lf 15301640199) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 137997837049864) (lf 52232909840411) (lf 52232909840411)) (node (lf 974903) (lf 7969759139746015428640) (lf 974903) (lf 974903))) (node (node (lf 85837127663781805736230924) (lf 1053928081825677340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362477601) (lf 1117002666804314170) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195149) (lf 1071971072872398928) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 963880277192015912) (lf 15369347237) (lf 15369347237)) (node (lf 128657491845258) (lf 123158724870216) (lf 128657491845258) (lf 128657491845258)) (node (lf 1117024664621465800) (lf 138004683096174) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14026940557) (lf 10470121500) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693858444) (lf 116559775957036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 8855401042256591503444) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792662171696) (lf 1044953870201716748) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14563860629) (lf 1026938369496236043) (lf 14563860629) (lf 14563860629)) (node (lf 3691405351) (lf 7896161326730020814902) (lf 3691405351) (lf 3691405351)) (node (lf 9224362949183415074970) (lf 1130494775062216712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153058410315186392) (lf 1044931881579446308) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214846487) (lf 8633977032190565351452) (lf 2214846487) (lf 2214846487)) (node (lf 1728707) (lf 1117009263874179130) (lf 1728707) (lf 1728707)) (node (lf 7181475939) (lf 1130500274231050272) (lf 7181475939) (lf 7181475939)) (node (lf 3162391) (lf 1071984269562069086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 126455515504802) (lf 981902372551442472) (lf 126455515504802) (lf 126455515504802)) (node (lf 132506252353737) (lf 8265123239698251857992) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407411962027) (lf 7969732104954111623176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403094675) (lf 100064886734902) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 8855401020266358947884) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 9150639019429028773972) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303419117745) (lf 5903651740395191353366) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14564139145) (lf 981870486713860124) (lf 14564139145) (lf 14564139145)) (node (lf 16711622839) (lf 8634058111277509328950) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 2105565) (lf 127555698212902) (lf 2105565) (lf 2105565))) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1053967664244621370) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426180) (lf 1130496976098770982) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3326241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 981879282806915112) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852041) (lf 131954281152576) (lf 48933703852041) (lf 48933703852041)) (node (lf 1612353545167495206) (lf 1130517867491098672) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 8633895976193365557292) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430134419) (lf 128657222615126) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 1044953869933281288) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408787) (lf 12885426187) (lf 14295408787) (lf 14295408787)) (node (lf 132503030849709) (lf 1080963973643714614) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885013) (lf 9150666044325327929434) (lf 16711885013) (lf 16711885013)) (node (lf 1728691) (lf 1044928582373425178) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615114) (lf 8043600157037493141532) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094009373) (lf 1026926274868150330) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 1130488178931875862) (lf 53332690018337) (lf 53332690018337)) (node (lf 3285391) (lf 1071984266475061296) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 136347495383080) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 9150566950839874437184) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835916005) (lf 1130522267282505802) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 90673421184014633310388236) (lf 7896071249239915102252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990910679573217476) (lf 131956697071716) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192058031) (lf 828753600296828940) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291965446) (lf 15704342539) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466515) (lf 8265042165009354391606) (lf 1466515) (lf 1466515)) (node (lf 12765570287955624935450) (lf 138000118751274) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16712130791) (lf 7674728328156437577760) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 7822284264148849655836) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 15033172026) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709890896033) (lf 1130496975293464602) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326221) (lf 127558248497246) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 14227767336) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 7896161336625625464904) (lf 7449747535) (lf 7449747535)) (node (lf 61030211084331) (lf 6124949611188743929864) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 11879587985) (lf 3892641803) (lf 11879587985) (lf 11879587985)) (node (lf 401455) (lf 125355869110316) (lf 401455) (lf 401455)) (node (lf 14430134423) (lf 8634058127770183745620) (lf 14430134423) (lf 14430134423)) (node (lf 141303419363561) (lf 7674539170375017906196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416376969) (lf 1026940568519524363) (lf 12416376969) (lf 12416376969)) (node (lf 7986405399) (lf 8486457137089800208438) (lf 7986405399) (lf 7986405399)) (node (lf 6241869909) (lf 1130511267736879112) (lf 6241869909) (lf 6241869909)) (node (lf 1153058409375531192) (lf 1071984265669754916) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 253979) (lf 123155772080156) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 1053959967663112250) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 1130522264463933472) (lf 6913024035) (lf 6913024035)) (lf 3293463))) (node (node (node (lf 1155211) (lf 3375461) (lf 1155211) (lf 1155211)) (node (lf 22542605918217) (lf 1008926169741606952) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430984) (lf 8634112164368642523208) (lf 131956429430984) (lf 131956429430984)) (node (lf 9224444023324234498218) (lf 7453232278088559411208) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12013723795) (lf 1026920777309929483) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 8634058105779951190060) (lf 26941189365801) (lf 26941189365801)) (node (lf 12691792317210438565960) (lf 8855419057754612645974) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445818464107209818288) (lf 1044928582104989718) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878684649324680) (lf 7084324429206577840156) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581241) (lf 8486511180285328752694) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 1130517865075179532) (lf 6510338127) (lf 6510338127)) (node (lf 974943) (lf 1044931881982099498) (lf 974943) (lf 974943))) (node (node (lf 53330676293661) (lf 8412697168098940895260) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 1080990361923141690) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382180388) (lf 1130517866820010022) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3211559))))) (node (node (node (node (node (lf 90117) (lf 3457321) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 8412724189696705167388) (lf 10805829789) (lf 10805829789)) (node (lf 15503909065) (lf 7896107289032050409536) (lf 15503909065) (lf 15503909065)) (node (lf 1062977070778040516) (lf 1130500274902138922) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 24740152582149) (lf 3359079) (lf 24740152582149) (lf 24740152582149)) (node (lf 1333091880732491784) (lf 1035951066443415592) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728595) (lf 119860995244116) (lf 1728595) (lf 1728595)) (node (lf 7584194667) (lf 8781415865796572561416) (lf 7584194667) (lf 7584194667))) (node (node (lf 1220629) (lf 475147) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 9150666019036560490540) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509769) (lf 9150593984532266614870) (lf 123709622509769) (lf 123709622509769)) (node (lf 811059) (lf 127555698081814) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 8412490002516081475612) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124075) (lf 8855464076158700388406) (lf 4094124075) (lf 4094124075)) (node (lf 123710025195735) (lf 1130488178797658132) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249018049) (lf 1071957877793341482) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 864791188308672552) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 8412670166292385923136) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 138002266783818) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (node (lf 1053937981793255562) (lf 954857684640153644) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 126458467762266) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856929839) (lf 828743704692031500) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 963880277192015879) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607889) (lf 7896071254737473241142) (lf 132504104607889) (lf 132504104607889)) (node (lf 9150593986187843240136) (lf 8855491120846208843872) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2023543) (lf 999900282681540634) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 10469457948) (lf 18143888236557) (lf 18143888236557)) (node (lf 532535) (lf 13422362682) (lf 532535) (lf 532535)) (node (lf 12986944728738600452128) (lf 1130500273559961622) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 1071964475802632260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969251) (lf 1026926274868150312) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979607107) (lf 9150611986836148224064) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905372803301) (lf 1130525566220091472) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 8633941012189639344172) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 131957099724906) (lf 1761367) (lf 1761367)) (node (lf 131957436268718) (lf 1044928581433901068) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14429905047) (lf 16644137080) (lf 14429905047) (lf 14429905047)) (node (lf 12416491669) (lf 119858981978166) (lf 12416491669) (lf 12416491669)) (node (lf 122610245066955) (lf 138004682154094) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577650871) (lf 7969741127546529169444) (lf 16577650871) (lf 16577650871))) (node (node (lf 720662262378037388) (lf 8486367050803601473564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 16643981370) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1130517866014703642) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293455) (lf 8191291228506517274698) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120682653817520134) (lf 16107044904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 9150539933640156676168) (lf 62128917192783) (lf 62128917192783)) (node (lf 58830516477995) (lf 5903633718300100444168) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1543675923) (lf 819749693805658123) (lf 1543675923) (lf 1543675923)) (node (lf 385063) (lf 7896161321232462676012) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 132507191877809) (lf 7674566191972782178324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563942549) (lf 1053967664244621323) (lf 14563942549) (lf 14563942549)) (node (lf 1107986675685277862) (lf 8486466144289054965814) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305051) (lf 138004279656456) (lf 15101305051) (lf 15101305051)) (node (lf 892989) (lf 7969786164642314584102) (lf 892989) (lf 892989))) (node (node (lf 10805829787) (lf 136349911810076) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910645915652) (lf 1035947767908483130) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772475619) (lf 1130496975964553252) (lf 15772475619) (lf 15772475619)) (lf 3277083)))) (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 8855464061865049227292) (lf 15100813471) (lf 15100813471)) (node (lf 126458200129730) (lf 116561118134336) (lf 126458200129730) (lf 126458200129730)) (node (lf 1062977070777794724) (lf 1130517867088445482) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 95118293049477) (lf 3359083) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 1117024657037197352) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 128657088397396) (lf 5839151123) (lf 5839151123)) (node (lf 7584194605) (lf 936849886690279432) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981046450943836164) (lf 119856096297018) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62126769446953) (lf 954863182198292534) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564384969) (lf 9150639020528540401750) (lf 14564384969) (lf 14564384969)) (node (lf 2023635) (lf 8781623039076013375510) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959775259) (lf 9150639002936354357302) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708973726) (lf 1130496974890811412) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1157561459784024256) (lf 972878686393663536) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 1116992771199516712) (lf 6644129827) (lf 6644129827)) (node (lf 14564270217) (lf 8412679173491640680512) (lf 14564270217) (lf 14564270217)) (node (lf 15504007335) (lf 15570763893) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 1026915279751823404) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 125359358771296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 61030076833871) (lf 828747003226963980) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295474325) (lf 14228217940) (lf 14295474325) (lf 14295474325)) (node (lf 8855301943827497320592) (lf 8486367065097252634678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51133398212635) (lf 9150639029324633423974) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 8781623041275036631066) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521677) (lf 1008892084880883740) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417493144888000542) (lf 1008916274136809530) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123710025212065) (lf 1130522263792844822) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293449) (lf 972891881070067792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1116998268757737512) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 9150666030031676768320) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621465828) (lf 1130534362850115672) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731940489) (lf 3473791) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907620) (lf 7822320301741961707564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564384979) (lf 8412679184486756958292) (lf 14564384979) (lf 14564384979)) (node (lf 62129856946257) (lf 936849886958714892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805764245) (lf 1026937272601968724) (lf 10805764245) (lf 10805764245)) (node (lf 11946721428) (lf 128655075131446) (lf 11946721428) (lf 11946721428)) (node (lf 9224371956933029675210) (lf 1130488177992351752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 206716307161204) (lf 8781415881189735350308) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489035404) (lf 109961632350236) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 1026937269984591930) (lf 14161584323) (lf 14161584323)) (node (lf 9445746396616225063072) (lf 1130493677161185312) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227925) (lf 1044957173300052048) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490069641) (lf 3277151) (lf 13490069641) (lf 13490069641)) (node (lf 127005875298467) (lf 1008922871206674472) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716465226540187664) (lf 8634040106774604464200) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13355938164155175485482) (lf 7674566185375712411656) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3422773267) (lf 1053936877918584843) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 9150611997831264501844) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419314385) (lf 936849887495585812) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416458889) (lf 85765799608348) (lf 12416458889) (lf 12416458889)) (node (lf 1107986125593821334) (lf 8265123229802647207990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 1130488178260787212) (lf 15101304989) (lf 15101304989)) (node (lf 2056429) (lf 936849888703545382) (lf 2056429) (lf 2056429))) (node (node (lf 14966579355) (lf 8412670146501176623132) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 1026943867054456890) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 1130525563267301412) (lf 15772442787) (lf 15772442787)) (lf 3211553)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 94561892663336) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 125357211287616) (lf 48933703852101) (lf 48933703852101)) (node (lf 1612353545167495266) (lf 101166881873968) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 774704907479523466) (lf 3375473) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 123159664394326) (lf 14295916691) (lf 14295916691)) (node (lf 15906726061) (lf 1044942874816839688) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 128652189450298) (lf 14295408787) (lf 14295408787)) (node (lf 91882494649641645491191824) (lf 1026920777309962294) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272277) (lf 9150612001129799385178) (lf 15101272277) (lf 15101272277)) (node (lf 2056371) (lf 7969714100451206758426) (lf 2056371) (lf 2056371))) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 963875879145439290) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 1130522263658627092) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1044949474571059248) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 123151745237032) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906181) (lf 8486484164185122619456) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1130514570298343492) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115996810) (lf 3219847) (lf 95668115996810) (lf 95668115996810)) (node (lf 59926672416805) (lf 1116987273641410604) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237829) (lf 136354475212896) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449927727) (lf 828750301761896460) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777031044682629126) (lf 15301959780) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 137998105485324) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798679) (lf 7969786161343779700768) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 1080949679992553500) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187618913386528) (lf 14227767354) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025113761) (lf 1130491477735243802) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244301) (lf 999917876880851032) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 1008916274136809512) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173196812426) (lf 125357748158536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621449416) (lf 5460866824533992112136) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10805715081) (lf 981870490002604060) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 16577667287) (lf 9150548947436481200212) (lf 16577667287) (lf 16577667287)) (node (lf 1657386792527724592) (lf 6051225691885624573972) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10805764233) (lf 1026938372113596502) (lf 10805764233) (lf 10805764233)) (node (lf 3691405335) (lf 8043735279319965663286) (lf 3691405335) (lf 3691405335)) (node (lf 9224371956382669815962) (lf 1130496974085505032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 127555698196516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270367) (lf 116558702215196) (lf 270367) (lf 270367)) (node (lf 1859779) (lf 981902372551442490) (lf 1859779) (lf 1859779)) (node (lf 6778806307) (lf 138001058627616) (lf 6778806307) (lf 6778806307)) (lf 3211543))) (node (node (node (lf 221195) (lf 3440993) (lf 221195) (lf 221195)) (node (lf 126456052375714) (lf 1008923970718318632) (lf 126456052375714) (lf 126456052375714)) (node (lf 123709085524113) (lf 8634085142770878251080) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407411765419) (lf 1044925282630533128) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 864791188308672523) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 9150666041026793046100) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445818464107210014928) (lf 1044919786011836438) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 828750302433935496) (lf 1008892084880736284) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 8855419040162426601526) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 1130496974353940492) (lf 53332690034775) (lf 53332690034775)) (node (lf 1941725) (lf 1071957877524906022) (lf 1941725) (lf 1941725))) (node (node (lf 53328528793629) (lf 8043744272225569259548) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276696404162) (lf 1080989262411497530) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13134604257418382426148) (lf 1130500274633703462) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 1008900880973791272) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 136352327729216) (lf 14027399365) (lf 14027399365)) (node (lf 15638257891) (lf 1130522265537675312) (lf 15638257891) (lf 15638257891))) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 783720904639398026) (lf 8855256905078282829868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 131955757547606) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 8781623031379431981064) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 1008911876090232839) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607919) (lf 1116992771199549494) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930377) (lf 8634103170363527299168) (lf 136904298930377) (lf 136904298930377)) (node (lf 1126035161941164210) (lf 7969786158045244817434) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981870491076804746) (lf 8412535038512355262492) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362559543) (lf 1035933474257109050) (lf 4362559543) (lf 4362559543)) (node (lf 53332689952801) (lf 1130491477466808342) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 12885426216) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906121) (lf 8486511185782886891584) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608659657) (lf 1130525565817438282) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238057828838834188) (lf 8043645201829859950636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573217428) (lf 136354743648356) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 131407411994799) (lf 7231871351402665394188) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 15704612970) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 8633977046484216512566) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 138000521404464) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16712130775) (lf 7969930276531855818784) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 7896071240443822080028) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441873584) (lf 15301640250) (lf 140750441873584) (lf 140750441873584)) (node (lf 141302345441489) (lf 1130500273828397082) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 1071978769453793374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3178841) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 14630469672) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 8265096218100487585864) (lf 6375989323) (lf 6375989323)) (node (lf 59930564976683) (lf 828739306377019400) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027071633) (lf 105557411561479) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 16577716439) (lf 8855419056655101018196) (lf 16577716439) (lf 16577716439)) (node (lf 132507192074449) (lf 7969687075554907602964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563860617) (lf 1026940571136852058) (lf 14563860617) (lf 14563860617)) (node (lf 101717107859607) (lf 8855392018564662329398) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 1130514566271811592) (lf 6241869853) (lf 6241869853)) (node (lf 2056427) (lf 828755801064947750) (lf 2056427) (lf 2056427))) (node (node (lf 6375596059) (lf 125354795368476) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1080981565829988410) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130525562998865952) (lf 15504023779) (lf 15504023779)) (lf 3326231))) (node (node (node (lf 1269899) (lf 3391845) (lf 1269899) (lf 1269899)) (node (lf 26940786663433) (lf 1035947767908483112) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329702032) (lf 8855473093253559795784) (lf 123159329702032) (lf 123159329702032)) (node (lf 9224444023324234301610) (lf 7969741112153366380552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 1053942377691824182) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 8855419034664868462636) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900407449987498056) (lf 9150566962934502342742) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445818464106941382832) (lf 1044931880639922198) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878685320429704) (lf 94568469331996) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711688377) (lf 8634085132875273601078) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 1130525561656688652) (lf 6510338079) (lf 6510338079)) (node (lf 909407) (lf 936849888971980842) (lf 909407) (lf 909407))) (node (node (lf 10625612834976808796176) (lf 8486484144393913319452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276495052932) (lf 1080992560946430010) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474425541) (lf 1130522264866586662) (lf 128108474425541) (lf 128108474425541)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 8634085118581622439964) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503909059) (lf 8265042170506912530496) (lf 15503909059) (lf 15503909059)) (node (lf 1062977070778040484) (lf 138001058709546) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 7315742821) (lf 828759097586614280) (lf 7315742821) (lf 7315742821))) (node (node (lf 46731190509587) (lf 1138746) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605713) (lf 864791188308705334) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930391) (lf 8634103164865969160278) (lf 136904298930391) (lf 136904298930391)) (node (lf 13651122103079349665842) (lf 1071957876451164182) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50031738740763) (lf 8486276978811053899804) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124059) (lf 9150611981338590085174) (lf 4094124059) (lf 4094124059)) (node (lf 123710025195679) (lf 1130491477332590612) (lf 123710025195679) (lf 123710025195679)) (node (lf 17248952545) (lf 7969930282029413957674) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 12214255656) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 9150539929242110165056) (lf 15638077641) (lf 15638077641)) (node (lf 16577798375) (lf 138002669437008) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 963864884029112364) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 128657491050586) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211047) (lf 7969660049559096819724) (lf 7584211047) (lf 7584211047))) (node (node (lf 1745045) (lf 1008916274136809479) (lf 1745045) (lf 1745045)) (node (lf 864788446912544912) (lf 8043645207327418089526) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 9150639026026098540640) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 127555698114586) (lf 991351) (lf 991351))) (node (node (lf 33537319477275) (lf 954848888547131420) (lf 33537319477275) (lf 33537319477275)) (node (lf 3959873583) (lf 954873077803057210) (lf 3959873583) (lf 3959873583)) (node (lf 12986944727638820388896) (lf 138001058545686) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211529) (lf 936859785516154954) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 1035933474257109032) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 8634112159970596012096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789388489) (lf 138004280246352) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 8855301941074556616748) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 136355146301546) (lf 52232775720983) (lf 52232775720983)) (node (lf 131957436235950) (lf 1044931879968833548) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782145171) (lf 963886877818667092) (lf 118209782145171) (lf 118209782145171)) (node (lf 12349489316) (lf 123157516910646) (lf 12349489316) (lf 12349489316)) (node (lf 122610245066907) (lf 1130480481410842632) (lf 122610245066907) (lf 122610245066907)) (node (lf 1117028512710705334) (lf 1044926384021225508) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990879889489084564) (lf 8633941003393546321948) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 963886874261880890) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 1130525562596212762) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326223) (lf 1044953874362466378) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 16643981352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192777) (lf 8043744296414825070664) (lf 62128917192777) (lf 62128917192777)) (node (lf 13355938164705535475786) (lf 5903651732698609958920) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1812111379) (lf 11543085067) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057856721) (lf 7969714097152671875092) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416360585) (lf 1117018061242564708) (lf 12416360585) (lf 12416360585)) (node (lf 1107986675685277846) (lf 8634040096878999814198) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832853205) (lf 1130534357481406472) (lf 14832853205) (lf 14832853205)) (node (lf 761917) (lf 1044931881713664038) (lf 761917) (lf 761917))) (node (node (lf 10805829783) (lf 7896161312436369653788) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 1053962166686400570) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1130500274499485732) (lf 15504007363) (lf 15504007363)) (lf 3293467)))) (node (node (node (node (lf 548871) (lf 3309867) (lf 548871) (lf 548871)) (node (lf 123708011454623) (lf 9150611967044938924060) (lf 123708011454623) (lf 123708011454623)) (node (lf 15436792008) (lf 117660629778496) (lf 15436792008) (lf 15436792008)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3391851) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 819749694074175532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 131955623329876) (lf 14430150867) (lf 14430150867)) (node (lf 7315693613) (lf 972878683709308936) (lf 7315693613) (lf 7315693613))) (node (node (lf 1243039678052057092) (lf 123154631229498) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 62125695639569) (lf 963870381587251254) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711885015) (lf 9150666042126304673878) (lf 16711885015) (lf 16711885015)) (node (lf 2023603) (lf 6051252716781923729434) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 819740897981153308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11584825526706189451290) (lf 900825483422728250) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160269373598) (lf 1130500273425743892) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162371) (lf 127555698294832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 105557411708968) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 9150548936441364922432) (lf 15638012041) (lf 15638012041)) (node (lf 16577847527) (lf 16846225592) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302667) (lf 3506553) (lf 1302667) (lf 1302667)) (node (lf 59926672416811) (lf 1035922479140782124) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400518164) (lf 126458870415456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449960527) (lf 7969687071156861091852) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408773) (lf 14630871130) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880016) (lf 8633941017687197483062) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232909905995) (lf 9150666050922397696102) (lf 52232909905995) (lf 52232909905995)) (node (lf 974951) (lf 828753601639006240) (lf 974951) (lf 974951))) (node (node (lf 85837127663781805736280084) (lf 1026906483658801180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1053952271081603130) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 1130525562327777302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 999913478834339920) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 13422362664) (lf 15369281699) (lf 15369281699)) (node (lf 119860392116362) (lf 116561655005256) (lf 119860392116362) (lf 119860392116362)) (node (lf 1080992019110461640) (lf 138004280361054) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907596) (lf 8633977040986658373676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967054551) (lf 8486466160781729382484) (lf 14967054551) (lf 14967054551)) (node (lf 62129856716849) (lf 127555697999884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659209) (lf 1117009265149542484) (lf 10134659209) (lf 10134659209)) (node (lf 12349374612) (lf 131953610063926) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675162) (lf 1130491476527284232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693419988264583256) (lf 828759099465662500) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 7822320292945868685340) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1035944469373550650) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1130494776672829472) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 1044957173836922968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 109960827576452) (lf 3318163) (lf 109960827576452) (lf 109960827576452)) (node (lf 127005875364007) (lf 1026937269984591912) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771728) (lf 8855401035659521736776) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407546245347) (lf 8781370829800298774536) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5570256915) (lf 1116987274916986924) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 8043744281021662281772) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 8855473099850629562452) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419314353) (lf 7969930269934786052116) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563942537) (lf 864776894657396764) (lf 14563942537) (lf 14563942537)) (node (lf 12953526455) (lf 8412697182392592056374) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 1130491476795719692) (lf 14832803997) (lf 14832803997)) (node (lf 2056413) (lf 972878685722574886) (lf 2056413) (lf 2056413))) (node (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 1053965465221333050) (lf 117111478853765) (lf 117111478853765)) (node (lf 8634112179769926238370) (lf 138004279885860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 864785690750451752) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 126456722931776) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 138001058758704) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774704907278172292) (lf 3408241) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129204361732267) (lf 8043600165833586163756) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698602707) (lf 125358687682646) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 7969903241739952013320) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312403) (lf 900825483422728199) (lf 10537312403) (lf 10537312403)) (node (lf 91882494649641645491159056) (lf 1035927976698921014) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136903762026697) (lf 8855473103149164445786) (lf 136903762026697) (lf 136903762026697)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795))) (node (node (lf 711654513434574986) (lf 7822239228152575868956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362575917) (lf 981890277923356730) (lf 4362575917) (lf 4362575917)) (node (lf 53332690051153) (lf 1130525562193559572) (lf 53332690051153) (lf 53332690051153)) (node (lf 3252619) (lf 8191327243009885143088) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 125351036928040) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 8634058116775067467840) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 1130534361507938372) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 126459138850916) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090855) (lf 7969714092754625363980) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256777044239291965458) (lf 15435874315) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1499315) (lf 7822320307239519846454) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625001034) (lf 137999447662624) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7986798647) (lf 882806692772347936) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 1116978477548388380) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 14362001466) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961617) (lf 1130493676758532122) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260685) (lf 127557845844056) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 1053952271081603112) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 128656283091016) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 5682227753418909384712) (lf 1925227) (lf 1925227))) (node (node (lf 11879456905) (lf 1026906483658555403) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 119858310889516) (lf 3288719403) (lf 3288719403)) (node (lf 14564384919) (lf 8412697198885266473044) (lf 14564384919) (lf 14564384919)) (node (lf 132507192107241) (lf 6125012668180596998164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416458903) (lf 1117010364661170262) (lf 12416458903) (lf 12416458903)) (node (lf 3691307031) (lf 8265096208204882935862) (lf 3691307031) (lf 3691307031)) (node (lf 1810525) (lf 1130500272620437512) (lf 1810525) (lf 1810525)) (node (lf 1153058410315055288) (lf 7969903257133114802212) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1008923970718318650) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (lf 3227927))) (node (node (node (lf 352267) (lf 3490145) (lf 352267) (lf 352267)) (node (lf 126456052433063) (lf 1026938369496236072) (lf 126456052433063) (lf 126456052433063)) (node (lf 132505178546321) (lf 9150593976835685220424) (lf 132505178546321) (lf 132505178546321)) (node (lf 129207851638955) (lf 6272640657369000624136) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 12214255627) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082866342) (lf 8412697176895033917484) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426865737) (lf 8412697199984778100822) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445818464107210014896) (lf 1044923084546768918) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972865490509791368) (lf 6715389547731715719196) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338139) (lf 1130500272888872972) (lf 6510338139) (lf 6510338139)) (node (lf 140754267504860) (lf 1044953871946547238) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 35736342732817) (lf 8265105201110486532124) (lf 35736342732817) (lf 35736342732817)) (node (lf 954873085387358340) (lf 1117018059967332410) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134568224772871192612) (lf 138001058676774) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1026915279751708712) (lf 15101075617) (lf 15101075617)) (node (lf 14564270277) (lf 7896161332227578953792) (lf 14564270277) (lf 14564270277)) (node (lf 128108608643239) (lf 1130525564072607792) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 253963) (lf 3359091) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 9150404810258172526636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 136353804124246) (lf 14698569875) (lf 14698569875)) (node (lf 62129856929895) (lf 1071984263790706696) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1286293) (lf 1008911876090232843) (lf 1286293) (lf 1286293)) (node (lf 106114751766673) (lf 7379562420672666271798) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 8855464099248444571744) (lf 15101272265) (lf 15101272265)) (node (lf 991349) (lf 882806692369694746) (lf 991349) (lf 991349))) (node (node (lf 981871590588432522) (lf 8486322014807327686684) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362559535) (lf 1053947873035026490) (lf 4362559535) (lf 4362559535)) (node (lf 53332287299617) (lf 1130493676490096662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 963875879145439272) (lf 15235113123) (lf 15235113123)) (node (lf 8560262142083443753096) (lf 8634085138372831739968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 138004280197194) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238059478307602444) (lf 8265006130714777223212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 972894631594852500) (lf 128658296356966) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 131957436268774) (lf 7453232280287582666764) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14429642899) (lf 16107044871) (lf 14429642899) (lf 14429642899)) (node (lf 12282388627) (lf 9150485880549023481910) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 138001863581764) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130743) (lf 8191327234213792120864) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 8043645193033766928412) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441873568) (lf 15435874362) (lf 140750441873568) (lf 140750441873568)) (node (lf 123709622460577) (lf 138001058578458) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211535) (lf 130857454469230) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 8412670170690432434248) (lf 7449731147) (lf 7449731147)) (node (lf 61030076801099) (lf 5682263782215928414216) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14027202705) (lf 327691) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 14967038103) (lf 9150566961834990714964) (lf 14967038103) (lf 14967038103)) (node (lf 132507192074417) (lf 6051252713483388846100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139159) (lf 1026943867054456839) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 1130517864806744072) (lf 6510321749) (lf 6510321749)) (node (lf 2056411) (lf 1044928583178731558) (lf 2056411) (lf 2056411))) (node (node (lf 253975) (lf 126454307012636) (lf 253975) (lf 253975)) (node (lf 11953868501719538221060) (lf 1117010363385823290) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772459235) (lf 138004279853088) (lf 15772459235) (lf 15772459235)) (lf 3162395))) (node (node (node (lf 1400971) (lf 3424613) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 1080983764853276712) (lf 26940786647049) (lf 26940786647049)) (node (lf 131955422724240) (lf 8855491107652069310536) (lf 131955422724240) (lf 131955422724240)) (node (lf 9224435015574619766954) (lf 1044926382142177288) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013756563) (lf 105557411708935) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 8855464070661142249516) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445818463007429755056) (lf 882806692101259286) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320413320) (lf 7822194192156302082076) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 2039993) (lf 8855446061760190873654) (lf 2039993) (lf 2039993)) (node (lf 6376087639) (lf 138004279689228) (lf 6376087639) (lf 6376087639)) (node (lf 210014640652382) (lf 972878685991010346) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10625756950164884652048) (lf 8634058096983858167836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276696404100) (lf 1117021358502264890) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108474425509) (lf 1130525563401519142) (lf 128108474425509) (lf 128108474425509)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 8486529180390187106332) (lf 123705863954589) (lf 123705863954589)) (node (lf 14362935490) (lf 8855337980866691924032) (lf 14362935490) (lf 14362935490)) (node (lf 1044961022799544484) (lf 1130511270018580522) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887580933094851559428) (lf 3424615) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827026571307) (lf 1080989262411497512) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 125358553464916) (lf 6107603027) (lf 6107603027)) (node (lf 7315742765) (lf 7969786148149640167432) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190509573) (lf 119852807700487) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446957) (lf 900819985864540214) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272279) (lf 9150611998930776129622) (lf 15101272279) (lf 15101272279)) (node (lf 2056439) (lf 7969930271034297679894) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 8633850931400998748188) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840811) (lf 8634112154473037873206) (lf 3959840811) (lf 3959840811)) (node (lf 123710025162911) (lf 1130493676355878932) (lf 123710025162911) (lf 123710025162911)) (node (lf 17248952513) (lf 1044957170749915178) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 981884780365135912) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 8043744292016778559552) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 118759604789336) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187979) (lf 3424633) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 981879282807029804) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 131956025983066) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211023) (lf 6051225687487578062860) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 1053952271081603079) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564880044) (lf 8265006136212335362102) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52233044189259) (lf 9150666047623862812768) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121147495) (lf 7969930273233320935450) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 963856087936090140) (lf 15944730714125) (lf 15944730714125)) (node (lf 483383) (lf 963880277192015930) (lf 483383) (lf 483383)) (node (lf 123710025212121) (lf 1130514567211335702) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 999910180299456586) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 10773096719422698307588) (lf 1053947873035026472) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328513094792527882) (lf 8855473088855513284672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899593) (lf 1130534362313244752) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856315822162) (lf 136355548954736) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 131407344877742) (lf 882806691430170636) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 1008922874092453972) (lf 118209782210711) (lf 118209782210711)) (node (lf 12349489300) (lf 125356540198966) (lf 12349489300) (lf 12349489300)) (node (lf 122610245001371) (lf 1130484879457419272) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 7969759141945038684196) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 8855301932278463594524) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 981901273039798330) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 138004279803930) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178773) (lf 1044957172897398858) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152082650513412) (lf 3211615) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88859811120685952352403462) (lf 963886874261880872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750363153) (lf 8265105225299742343240) (lf 53331750363153) (lf 53331750363153)) (node (lf 13355938164705535475754) (lf 6125012661583527231496) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 909359) (lf 8412670155297269645356) (lf 909359) (lf 909359)) (node (lf 48934106603593) (lf 8634103163766457532500) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057856689) (lf 828753600833699860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563844233) (lf 1117021359777448042) (lf 14563844233) (lf 14563844233)) (node (lf 9076626847213796245654) (lf 8855401025763917086774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 1130484879725854732) (lf 14832853149) (lf 14832853149)) (node (lf 1711431637323710524) (lf 882806693175001126) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1080983764853276730) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 138001058660388) (lf 15504007331) (lf 15504007331)) (lf 3391773)))) (node (node (node (node (lf 155659) (lf 3391789) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 9150638988642703196188) (lf 10805813393) (lf 10805813393)) (node (lf 15436792002) (lf 119859653066816) (lf 15436792002) (lf 15436792002)) (node (lf 61029808365607) (lf 138004279935018) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 702640716170477700) (lf 3441003) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 136353669906516) (lf 14698586323) (lf 14698586323)) (node (lf 16175177963) (lf 127555697967112) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678521843716) (lf 125351036928011) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 91880723694654925561987088) (lf 981884780365168694) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622493385) (lf 8412724223781565628506) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056419) (lf 6125039693076896153626) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897410068490) (lf 7084369465202851627036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575931) (lf 12885426234) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340830) (lf 1130514567077117972) (lf 123160269340830) (lf 123160269340830)) (node (lf 3187075) (lf 7674728336952530599984) (lf 3187075) (lf 3187075)))) (node (node (node (lf 873787397950750852) (lf 3195205) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11476967587) (lf 475176) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 8265123235300205346880) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726941351) (lf 130854232694894) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 3539321) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 1053936877918699564) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 128657893703776) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449960495) (lf 6051252709085342334988) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 15033524320) (lf 1237015) (lf 1237015)) (node (lf 1080969475564863632) (lf 8855301946572114755638) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232909905947) (lf 9150666053121420951658) (lf 52232909905947) (lf 52232909905947)) (node (lf 974935) (lf 7674593220167616217120) (lf 974935) (lf 974935))) (node (node (lf 85837127663780156267462668) (lf 1035913683047759900) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575921) (lf 1080973869248479290) (lf 4362575921) (lf 4362575921)) (node (lf 123710025179297) (lf 138004279771158) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 127557308973136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 954873077803057192) (lf 11611185285) (lf 11611185285)) (node (lf 128656485138570) (lf 119860189937736) (lf 128656485138570) (lf 128656485138570)) (node (lf 1117020816129425608) (lf 1130534363252768862) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 864776894657298439) (lf 11879456909) (lf 11879456909)) (node (lf 1062944631225090188) (lf 8855337969871575646252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653084887) (lf 8634040113371674230868) (lf 135804653084887) (lf 135804653084887)) (node (lf 1657386792662171728) (lf 7969930265536739541004) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12416376981) (lf 1008923973604081750) (lf 12416376981) (lf 12416376981)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1130493675550572552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 206716307144792) (lf 7969786163542802956324) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214846491) (lf 8265042150715703230492) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 1080980466318344250) (lf 1663171) (lf 1663171)) (node (lf 6913040483) (lf 1130496975696117792) (lf 6913040483) (lf 6913040483)) (node (lf 3293461) (lf 1071984269159415896) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 100067236438178) (lf 1117009263874179112) (lf 100067236438178) (lf 100067236438178)) (node (lf 101553901350691461298454544) (lf 9150548940839411433544) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407411962059) (lf 828752500516749320) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10134659219) (lf 100059450884103) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 8265105209906579554348) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 8855491114249139077204) (lf 66526426882121) (lf 66526426882121)) (node (lf 132506789224625) (lf 1044953870738587668) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139169) (lf 10469310492) (lf 14564139169) (lf 14564139169)) (node (lf 1515703) (lf 8486484158687564480566) (lf 1515703) (lf 1515703)) (node (lf 1008927827197329564) (lf 1130493675819008012) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105581) (lf 999900283486847014) (lf 2105581) (lf 2105581))) (node (node (lf 999887088878043286) (lf 8634031075386093895708) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125907571875973) (lf 1117015860944044090) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3260721) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 11543085096) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 128655746220096) (lf 48933166948361) (lf 48933166948361)) (node (lf 1612353544697692198) (lf 1130514568956166192) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 139271) (lf 3441009) (lf 139271) (lf 139271)) (node (lf 129204227498147) (lf 8264961094718503436332) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134467) (lf 126458199326806) (lf 14430134467) (lf 14430134467)) (node (lf 16175177901) (lf 1044949471886704648) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 900825483422728203) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 1053942375476838454) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564368585) (lf 8855491117547673960538) (lf 14564368585) (lf 14564368585)) (node (lf 1859763) (lf 828755800259641370) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 7896026204447548293148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575901) (lf 1008911876090232890) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 1130534358286712852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260675) (lf 1044953872617635888) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 128649974464552) (lf 12013854883) (lf 12013854883)) (node (lf 128107668971721) (lf 8855419045659984740416) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404901) (lf 1130517869235929162) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140957193) (lf 3391869) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238059478307651620) (lf 7822284272944942678060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510330671253) (lf 128658162139236) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090799) (lf 1044925282898968588) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044238822162438) (lf 15704342535) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466531) (lf 7896107283534492270646) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625000986) (lf 137999716098084) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 7986667575) (lf 936849888300892192) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 105563585773596) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197630113) (lf 14630469690) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890961569) (lf 1130494776270176282) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 1071975470918910040) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3424599) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 1117002666804314152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 136352864600136) (lf 6376005711) (lf 6376005711)) (node (lf 61030211084363) (lf 5903588682303826657288) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14026940553) (lf 1026906486276390940) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 14967038163) (lf 8486484175180238897236) (lf 14967038163) (lf 14967038163)) (node (lf 132507192107185) (lf 828747003763834900) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14563942551) (lf 1008926172627337306) (lf 14563942551) (lf 14563942551)) (node (lf 7986405415) (lf 8412670160794827784246) (lf 7986405415) (lf 7986405415)) (node (lf 6510321755) (lf 138001058430984) (lf 6510321755) (lf 6510321755)) (node (lf 1121531562716496056) (lf 8781623046772594769956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1026938369496236090) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1130517866417356832) (lf 6913024067) (lf 6913024067)) (lf 3277079))) (node (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 26940786663461) (lf 1117010363385823272) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353681) (lf 8634103157169387765832) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023324234498250) (lf 828753600028393480) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10403111059) (lf 12214951990) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8486484153190006341676) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 8634058128869695373398) (lf 66526963769417) (lf 66526963769417)) (node (lf 8892402629997261095088) (lf 828753600967917590) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878685320429716) (lf 774704901707366428) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711622839) (lf 8412724203990356328502) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 1130514566540247052) (lf 6510338135) (lf 6510338135)) (node (lf 974959) (lf 1071984265803972646) (lf 974959) (lf 974959))) (node (node (lf 53328528777233) (lf 8634040082585348653084) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026930679425286276) (lf 1053968763756265530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134604253569890156580) (lf 1130514568285077542) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1116987273641295912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638012101) (lf 8043735284817523802176) (lf 15638012101) (lf 15638012101)) (node (lf 135805726957799) (lf 138004279984176) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (node (lf 1053937981860438154) (lf 864785690750566444) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8043744303020015894674) (lf 123159932829786) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211051) (lf 6051198665889813790732) (lf 7584211051) (lf 7584211051))) (node (node (lf 14295474325) (lf 1026926274868150279) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607917) (lf 105565330604086) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 9150612004428334268512) (lf 16711950553) (lf 16711950553)) (node (lf 958565) (lf 909828290133966874) (lf 958565) (lf 958565))) (node (node (lf 1286173) (lf 8633895967397272535068) (lf 1286173) (lf 1286173)) (node (lf 532539) (lf 1080969471201902650) (lf 532539) (lf 532539)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 972885284000301124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 981890277923356712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1130534361910591562) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 8412580083304722071596) (lf 97318390292645) (lf 97318390292645)) (node (lf 990909030104334484) (lf 131956831289446) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1080995317913796782) (lf 828755799320117260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282224791) (lf 16107044875) (lf 12282224791) (lf 12282224791)) (node (lf 12416606373) (lf 116560447045686) (lf 12416606373) (lf 12416606373)) (node (lf 121510733439179) (lf 138002266234954) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 1044953871543894048) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 8265006121918684200988) (lf 121506840682637) (lf 121506840682637)) (node (lf 140750441808032) (lf 15704342586) (lf 140750441808032) (lf 140750441808032)) (node (lf 141302345375905) (lf 1130511268944838682) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244303) (lf 1044949475913236548) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926016521) (lf 3342681) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 15301640232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 8634031099575349706824) (lf 7449862223) (lf 7449862223)) (node (lf 61030076801067) (lf 5903624711100845686792) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7674638256168252833928) (lf 125351036780555) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 385067) (lf 131952938975276) (lf 385067) (lf 385067)) (node (lf 16577650839) (lf 8412724220483030745172) (lf 16577650839) (lf 16577650839)) (node (lf 141303419363537) (lf 6125039689778361270292) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805747849) (lf 1026943867054456843) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669463) (lf 8043744286519220420662) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 1130522262853320712) (lf 6510321693) (lf 6510321693)) (node (lf 958525) (lf 8781415882289246978086) (lf 958525) (lf 958525))) (node (node (lf 6375596055) (lf 128653330300956) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 1008926169741606970) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789635) (lf 1130534359092019232) (lf 15369789635) (lf 15369789635)) (lf 3195163))) (node (node (node (lf 1663115) (lf 3457381) (lf 1663115) (lf 1663115)) (node (lf 1333091880732508196) (lf 1117012562409111592) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 131956429430928) (lf 9150639012831959007304) (lf 131956429430928) (lf 131956429430928)) (node (lf 9224444022773874507946) (lf 8781397851398063046664) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161240211) (lf 105557411708939) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 8634112148975479734316) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441764553) (lf 8634085150467459645526) (lf 119311441764553) (lf 119311441764553)) (node (lf 974947) (lf 936849887629803542) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 7895981168451274506268) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 9150593966940080570422) (lf 16711688377) (lf 16711688377)) (node (lf 6376087631) (lf 1130534357749841932) (lf 6376087631) (lf 6376087631)) (node (lf 17249018097) (lf 999900283755282474) (lf 17249018097) (lf 17249018097))) (node (node (lf 87046201075363972919820304) (lf 8855419025868775440412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14430052547) (lf 109964048269376) (lf 14430052547) (lf 14430052547)) (node (lf 125909316706469) (lf 138004279902246) (lf 125909316706469) (lf 125909316706469)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p39912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e728b4c05b0eb6426412f90ff1b71459e1d3875b073e2cb28b2c3a3162d204e1498809100e228445987fb1026426487e83a30c1a458e18a86c90d79458603d875b05420a7c01480b120f9457e0f190cea12f07a484b515d80f61d7407881b90335436e06690da8f931f2445987a4a2b736e43308dc0a017402c6a551598eba1da43b5875b1ffe1bf4361515785aa0b5c6f8515588b644ca8a9c27d1bc1422605480ad2111359e8a991551ace06846b551558352068c6c151539b0a36cc0d38d6ca2a30d0c6a3514f9baa07446d35123a24636640e78d9aa29b07346e781cf03a236e484b8da0a29704c407380e31b0544f602d87c10ffa02943588266a18702948618806900b22c44025121a27a44846b9514988ba11648938d771c6e109c8a3c04320fd45163ae875b207e38228a1c8a10ff5450606080bb1a8944fe13b827b1a9d44f615882ab1bc544ee3f6913991421e9a88fc05b04f6447a896c0c5225a373289bc6611bed44d63ae875b08ba44ce81f8df6a263084c2c6512f80b20294872813aa25b0304895c16b1aa144a606480a4a24f1d743ad903ea24b03140608d4c988b1d6c62286a5188d448e0e881d71b6544861538d6e970f1d6c5c486a5170d447e01a8060a23b22cc3d85093a1260c4288dc75d0eb643ba7f9c7050ece3fcc44e5119a1ee390a88bd0f71af542ae2f98705215621e288ac0d1222701340465111a20a44223fcc7f91166201a871d0e30ff5443e0e781a3014a021c886c7bb11621eba885c0bb05620c42884c07900860232883c75b0d3e2fda882c76d02a605340e251038eda010c02281c88f3b02943ce87c4a2031efc05250ff84420a8a87ec22704c143ee03c875d0eb6114287bc75d21ed43e68678dd0a1ef13742c850f58eba1d6c22e90f3a07e385a84bc07b212d43c63ea8130a1df40fc6e050ed80c2001409850eb808e4082189c3130149206640c84591ab943a603f80b28f331e6405250e791421f52623c75b18921aa46234a498eb6291c34f8a48a1cb1f54871c8a10f7d1e663cc87c090330b6c86e8d5d014a1b34189c7c306261e6e3cd8818a1c319846d350df80e601d46dc50dd819203046ae50db80f206ec84450d991621f426c3c079033e0684046804b1b0d1e3e02c878ea1af0184847c0a5211e1e8a3f1c8910fc5435620d83f6a1a70eb40fd50b38ffa1e663cc87d70261427e85987f6a11b1d7484690951c8e421c84f50d183ae04c2867c1b52171433645887f6a19722cc3ef50c985a2431e11782a2a18b1f7c861c8b30f7943063f481fca17f07ec85ec0a52177423c3f450b98eba422e03d81988f2b422c0d180791afd1e4605483248f1f039c05287bb0f7a1efc3c787910f2a1fa43ef87d503fa062c2b98132a16f04c403090b58fa242ce45887a2a16307ec08490af8fd642b645987c8a157231444e50a9818e391a853c07f08a542963cd87fea14705ac6b2488d91722232850c7ff014a1e6c3e150978eba425a84fcfff1c9d42763d987950f96042284dc07b212d4266113825ea12f03dc0ce5095861e424e05290919022423e45887baa11b1d743ad80c9061e20443c787bb014a1154842508b833e06840d18d971afe4226025808ca10f1d743ad845b210b40fc71f50839bde2266116826e8f3f1e7c44c50818092400283fc0cb00d941f63ae907b80f6067211bc23704721c6a83cc6410ea11e863d088aca0ef050c1b35075866a0d1a839c73d06e21d52838c73d0f060dd43aa5069a0d2168282ac77f20a941be816802ea0db1684390848510e621442544afd86162bf2835c37d068d41a642788b910e1419e246850120cb15b408f84baa0c70de4830c125068d417e39d850d20bb1e0c82dc37b0ea921464548850a0b30d1c028825690c32314430505790c2231445150558c7a1d42829c0d90649414623b85caa09f19243a84855918a2152826c323063602ca36ac6d50ee9230e177829c91271df436788c3118a224a825c7492093167c45388a910e5411e30187730971411639084e7090a129a821c01d00560fd2820c3cf089940fe03f83cf08a540f63c08758a0771fdc45888108b1707b426e858aa073102439f8406a06f22443eb50358812186e30d86250e3540ce0f3858ca0631c7c2fc902f8ece21f445488baa05b08c4119871aa0571c2438a84e0a053079c2c550278f061d62812c7390ead408e22a846ca04310e4036501f8a361d6280ec5b30901406e058821ea03303540364435886a01b280bc0d9076a0cb280ac8b11085404e0889011849200ba807c2ed0d89113603f844c97b31c1c2708bd8a01b1da43b685ca8b7f16fc2dc87748b6316c42d48774a017356c2988d6097b31d6c5ec500989c21cfc802500780fe0f2422650058836400e1e38408a003035c218806c9fff079c2d9858c9ffb109c2044ffb884e101a7fcc42709013fde24b84990e320d147fac255049a00ba7f9c8c511693fc6178829e9fdf08d414d4fed8e3a1d2c2f98feb914a21ee45c887a9fd31c6438581e906c93f9e23980b29fcb228c7f1c8c511853f8628f87549fbf03fc0cb4ce39fbe338c2748d009fbf13b42798cd08e9b1c74395874c958b0e5c1cc8ac4938f271c1ca89889fbb1244249802e9fb71a8435180a49fb3122429a4fd789da13bc59c4fd5860e1a2c15b47498e3a1d227e9c4651965) (ReplayFast.packedGroup 6 0x166c2375199875a0cb28cbd09703d636b40088d9f1b5e465c47fc0b10eb6188c363401183c607ac84b81cd0162015c3ad88ff0022366c6d680bf05c648148cc9209014a1efc45087fb21fe09e46ce91d11b42089c133860d0d8e465a87fc0b1015a1d6c84c825f21fe36828ccd09700220b8c0f18d9b017e23fc389870704b20dac02b8769077e368c13d83b111e64662008c1e300ba00448fc920f817e44946e851f9802223fc84b87130e0e09641b5817f2366078c0f581cd0162015c907827b04f238746e88de523f222443eb87ef24324894869520f91fe073417190b2a16f02c4056875b2132097c87f8dcea167015c876886d0ffe097c0098007216d004647f81eb039a02c405680570eb6483c17190b3002243b443687ff2132097c900d0ff1c1943b602b87ab0fb243b2859d20f05c623fc0f181cd0162015c05f80b71ada45748f38d851b9e038c85990988023483c17188ff039a02c402b875b240222443e087fd04be0994008860d014a1b1c90bc45f210d480647f921724324802871d0e304c948060f180b10eb6480290bd20f11fe425c389870704b20dac3ae8a26a41f483c05880a9243a0cb40f18279242223fc84b87130e0e09641b5817f236607ac0e68057242e47e444892252442078c0f58ddd2432393c36e8e4c9bbb377436e8ddea44b1d74911c39f161d488613c817f236602c40f580a9243a0cb490b80ad0eba1d6c330877b08a238ea90fd03f1ba948663f787d7039a02b402b875d026204e407085730336067c0fe5217a43e474470692191c1d483e05880a9243a0cb40f18279242207ac9079217243f37ac6f6877b0dba37ba90ec1e304f248440f580b10eb60eb490792171bc637ac8b0831f0d86486e3bd8deea42f07ac8e88e0d1c1e485c90cc6dd2429485e8e880b10eb61b0c90ac77b1c21484e6e791d11b95484605480b1017e02dc0618dcb1bba35b46eb82c50dde0ca2907c8ff02fe46cc0f181eb039a02c402b875b23f222443eb87ef21a6376c900cddd0ef6478c6ef50d3839a02b402b875d026207ec070920091ff0d5447f50bb814a42ec10048ff83c6425c02b87691b3602fc17190d3077e460c13d83b123320e9c47f5199a12e078c6cd83b103d636b490281cd016202943dd88b110220c543649198a41736a48c48db0a1a7425c8698d69006607ac6d6920505c6078c6cd80bf039a015c0589209014a1eec45887e90f5e02a4056875d2416066c0cf81fb010a0eb4906c2a50649482e84b81e31b3603c46c081a9010d434e84b81eb1b5a481417181e31b3602fc0e680570162482405287bb11621fa43d1915d1b0200d403082791b3a434c8cf520980ea01c46d09207a3ce35a2902c75d0eb6116c901d03f1b4d48060cf819aa3ff116c052518386aa368a869c19f03c6425c0e68d9d1b36434c8c151fd839a02a4058876b059e372c8698324a3f30b7411380750eb61f043fe80a504ce183435586c723f147ee05a80bf016e030c6d98d6b1b860ed416286ef065d47e68438e4ea3ef039c0eb807507160d540c491c923eb439c3f051f3a2ca2e728f8c86d1019479636e86be9bcb1d6c6f28e03218f01f486348238eb6089c41183ab07161dec6e391e51b91208e3ad881f1046228443687fb0f86099c052860d08be421c8f7c2ed0d8d47ae8f58dc8a3a308bc8e851ed88a637a28f5c38b1c2120c64508830a3d30b4c8f382df1be1479e03c875b05820a7a8f2c2ed23c71b74361510da21a02928f0c7bd014943161c580a5218a062280ac0a5202a11a28efc0a508de405680a87baa3bb0bb437951db806a015c05f81a100c61f24084515f817e02dc6e6915f1ae1476607280e31b6e425c6cf514b8eba452c098807b01c2066a891c1cd2172448a8ebc38b1c05475603e919aa3a7033c19251d18eb601f415f82a0a39f44ec0fd51cd80ae02dc0428063239744e43d951c981ce04c28e3c38b051947162ab84890ae614da8e1c0d903c6425c03d87130e0e0dac8e0c2eb016546fe03a828ca37b46148ddc27f2373200c455518fa31e02928c2c71d2309066603d876d0eba0bac19280a9019e066483e80f1039546de1ca8301076546d63b5875b05a20b3c17482a2a3371d6c8cd51b391f646841b790970e261c1c1b2481b9172206a8d8c057017e07440fd813121ce1fb28d7c75d0b2146b61b68364a357212c41287b8a35320348d3c86d0f6d46966da91a3819e0b1419251a191f60dbc6de519f80f2033c1629112a33b08742e5479d8f3a212a8cdc23505de0a8a8ccd0970eb607ac3618dad232f1dec6d8519585d609ba8c8c74b22f71d9c45288b9116d200e44d880291f723ec1d3917a91f745948b5875d0eb62dc447d91910422082410e819916f615d42c68dc4a327007402181cb033546468b2916b0ed245c285ed0bd03fd463e44887c0a31b1da40af81650779053e0a7918b82960ef28c4c6e30d8545ee3ad891322ca45ac1bc875d0ed236f48bd83bc8f431e84429518785d622628c1c76d016202a40f1918306494616392874aa3070b140e5518186f20d128bfc8c710c722e4431517d884a11f28bdc1e304220662453c8a9114d45e63e180a4a2ef040c1a3484f9172213a8bac11d068d45ce28385c4a2e30de41de5165875a1d6c8b39164a2d71d6c8b5516f8d9a2fea8b6c75b155e0e7c561516ba2ce)) (q (ReplayFast.packedGroup 6 0x440f78287017e0734058805706aa36dc03980e71bea455c6b88817033e06846c49089054a47646f882df071647a48cf8de102d200dc1128dfb051a202440388a111661e9c3ea87eb00c604cc2758200a3d336246fa876b06860b2a8ecc2a500ae479c1618df31bc20b6413e8037061e018489c8814902f455c6b880111b6e0a1c05f81cd016202b402b875b03f643c43f783a5071622446f8881705460a7c8f3822f054a37cc6f0827d061d455e0088db700e60a1c05f81cd016202b402b875b034607ec87887ef071622446f887b5053e0a940198084a1e3039c03981890eba1f843ef88a111661f543f5813303fa130c2c98588850f0e8c1d680bf025e00440e680a90162015c143839d1b6e01cc8e487d10fae22c444887af0f461f0487880a522ae378401b806104fa37cc19291e9054a47646b85157817e02a40568057241e018401880331ae2467c0468df30586455a907c0111b6e01cc1d680bf015202c417d8df3233e0c946b882a522bf00cc8ec50f18eba1c4c383875b06d648948b2844122650e7600881cd015202c4056875d0eb646941ce8dbb236643c46da91d1065a371c36e8dc908a2456a878c0bf0022073405880570eb609e411190b321da0b944368dc90ffe483a1cec1cd234a0e7405f805700e647243e887d7116222443d187c10ffa457c6ba90f1006609e403051a5817e09ec16b90b2a2bf015c0e691c90fae22443fe87d111621e8c3d7839d017e02c43ad915f234a42cc03082e5000e00dc8cb920f84c647f630686c6a34b02fc05480b100ae09e4192832d054a47f48d282e5232e1b7470791d11bd947f603980b1015a1d6c1108007054635cc8ecc1a30109469603981cd0ffa02c43ad82670c1a1b1c89e91979c2247446f7515f80ae07348e487d71122202c03980a90162089c16e832521a70a948e3439d817e073405480b100ae0e7403991c90fa21f5c45888910f461f043fe880b21a609ec13c90f123ce0c9419691a3054a378c6f6822705ba1b7414780a504ce1aac6f750f1839a02c43ad8de5044e0b74052826721ea18343638e20850f0eb40f880110eda071c143839d00e61db40f88011038e015c0e6839d23921f4445887a30fae22443fe90d304f209ec3ea88a10fc2039c0cf80b1031243c46f2828523ad43c605891e7234647dc6f150d3817e073405880570eb642cc03082d705ba0b9400380371bca098c8f3860d0d8e38421cec0bf00220734058839d21660b5c16e8dbb23ce36e21cec011016209ec13c91a51b750a1e008819f017e04bc0e680ad00ae1d743ad8db700e6039c8e487d70faa224445087c10fc206240c5828708a237da143c073039a1c4c383836b22ca0e7422080a48023073405880ad0eba1c4c383875b212e07ac0f18011232e4874143836b22be37f46e69235247237c48b082a3054a00a4016819b08a6067c6fb807721a60ec49128df32432479c4488d710f6a0212869d23522be07ec8d887ef23b222446c487b522ba02146b8428781621d6c8ea924321a648cc14350d380ea01dc8a24287a3aa48748cb81e3039a015c1438dcf017e47f405287bf21a6228400290f0a3fb4754058875b05ce48c470850d3a32e078c8ea8dcf017e490c90e81cd015202c405680570eba1eec3df88b111421ebc3f487d50262434c07083ad0762066c701819f064a48b41528084850f47f490e9197039a015c1438005241d0a1e8fe921d232e073405680570eba0a1c0cd80e1241f04c43eb88910f8249128fec1e300ba02fc89280b723fa3742143c1e300ba0a1c907828705be067c921921d232e078c0e68057014a1eec3df922d1162228492387e90faa0aac09c924b1ba10a1e0cf9243039a015c14391fd248a48b690e919703c6073402b87bb0f7e22c445087e90faa04c409c80e3245a492e2bb81fca4930dbc1b2522d9ada45746c251fd82fe46cc0f180b10eb602fc0618dd71ada43ec9168dd4850f067c8ea817f2366078c0e680570eda1da404080b70396491c1528287055e02943dd88b10fd206648fe83430779491e05b81cd00ae02143d888b30f7a491616f80a4a487475490e919703c607ac0e680a9016202b402b875d1bb6383405f807505be490c05287bb0f7e22c445087af0fd21f548698131075a0ec4070800501c638740cd8d95064a067c8ae82a5010a35ea921c1eb0eba1d6c920d23d247f40fc71d523d81621d6c22e92311c9d487690e81eb069e00446fe91d51c1a05fc8d980b1015a1d743ad826f1c9a00b447f84531c9e48ee3308e3aa43b00440f181cd016202b402b875d0eb648748af8dcd22aa48d491c8df122c20a8c1528029005a08bc0cd84531bc2067c6fb8077247622cc3d880851ae2479c6f983b105b209f484a523b8f7a1fac05283a103f548e6008817f236602c43ad91271bee198470086c7246f18846ff5235806600d46b8915d1b1145563ae875b22a94876058875b243a48ce22f9087246318c4363522f85ce3842916c6612312377a915c3b1062948a68ea92211bc5487690e91d5069e078c0e680b1015a015c3ae875b04de00a4016819b08a6067c6ea8e09017e01d416f80a50f7622c43f483a303f548768ea834f02fe46cc058921d0cc2489e13a86271c1d48860588898a43b0d3c90e5083869e02c4841521d816209d431886271ca1482613e8deca3f3) (q (ReplayFast.packedGroup 6 0xa1c6d692051b3e1edc0088d9900e6073405880570eb60b743fb8db10d8e1b0c30688f304c21ffc43687c3014a311606080c31b461b8c6d448f384f6368c4118dae8fef0814143877b1b590a1e10281ed1b3e0a1c13d8da31b5e208c0088d9904f236748e88da107161edc03982e303ce366c05f81cd00ae1fdc6d8875d0eb60a4c40388b3207e1ef46d3845d01491fde0f682051b3e0a1c13d8da31b5e208c6d882791b3a47446d0875d0eb61fda411c0b10eb6478a3fbc66124050a1e10281ed1b3e079c6cd87130e0e0dac1439165102e1edc0088d9900e60b8c05f81cd00ae1fdc3ff886d0f86029422091271b4d1fde17186ab8746097a143c20503da367c3db80111b3201cc17181e71b3602fc389870706d6073405880570eba1d6c14382610c1a1aac3638da31b6240fc6d3845d014a1eec3de88b111661ebc40388231b420e2c33082928d571edc0088d9900e6366c05f81cd00ae1da417b83bf22d6493c6d886ab18891ede05880ad0eb6088411382a31b410a1e02b820503da00446cc8d9f03ce366c05f828700e60b8c389870706d6073405887690eb61ffc3fb886d11621f0c40887b723060efc18a916b0d923f6c3618db08f6f07b410281e71b3602fc0088d9900e6367c17181cd00ae1ffc43687c3014a1fec45088090f6e02c43ae875b10463684113838b05261ab46d886c30dc636a481f84551b4d208e00881ed1b3201cc0f38d9b017e02c4056875b053e479c152915f1ad10a1e03982e3039a02c4056875d0eb643fc3ff87f70ff621b445888a10f86204440f80a507560e2c6d082a3053e00b41528453061e369c6d1845d08aa482a102c1cd0162015c3898707025e0a1c10291d905c60d541b5882311e642348fd80b71b12079c86990b71ada1fec8f388a11b9e207c8f44d8986aa04bc00881ef227a039c1aa82e3016202b402b875b1b120e2c908826504be183411086c705464852908c1cd0eba1ffc43687d9027615dc2be9157041a2daa8fdc1cd06aa0b8c41190b2a2d31d743ad845d243d44f600881ef1c5238741da915724862c12846c287040a47641aa812f0e261c1c1b5882311e60b8c02b82f70182379484690d3227a393a869c355104623cc3b481e7077e434a89ec07305c644f4706838b144144f60e680b1015a1d743ad82a3053e00b41528453212a117471d508d80ae0b8c1aa88230182379447980730022073405880ad248a36243bd875b211a47ac81dc2a5053d3796058875b0d8e1b0c30686c920760992479c2e3002202c4056875b241e45a43fb88b110221dec6e486c30d9223cc6dd80c1062923ce3ad80b10d86004436e8dc690470d541718011039a015c13d82791bca36cc9078dbd1b7636d46e383b523a247ec47988231b71379613c827b06aa0b8c0e680b100ae1d6c0398de51ba24844909822707160eac40f8821114222443fd913d04ce47f46ef4de584f209ec1aa81e71bca48b471483b51c3937960588d89071637946f383b522ae060c2ba898f040e2c9a6f3ce0523a2379a6c4c75d1b122c3a622c2e500ae030405287bb0f7e22c445088110ff60c5413086c90d3a1834622524f85ae02c43ad86c70d8618343648261207740ec18a524d8546373a925c40908220192923c89f0e09491602b81cd216e1ffc43687d9239147661d68205050e04bc00887130e0e0d541b591d9241e434c9169238a48701cc17180b1015a015c3ad838b03063834151829f23ce08841528d7b04be02dc0198085234f469c3ff5239873e2882916c07305c6073405480b100ae09ec13c8e1d1bd63934192832d23a2468c36e82a50dde38346bd8e4f1c86089c1c580b708b2430c14650d380e60d5417181cd015202c402b81e723921f5c44887fd101642dc13d82791ba2484c192822721a54896152828ca43b1bbc196521991421f548e4520f9b8a079c6d951d986aa04bc008857103de48941cf8d898aea082c5884205850e04bc008875d0e261c1c3ad8db71b9a079c1b58dfd040a362440bc3a3244908161438dcd03ce37f48aa80b1025e1c4c383836b002236dc03981cd015a015c3ae875b102e380436186c9040a37c4151829f005a0a942298df70a62455c18f8df301820b6418951578eba446e59283a7172908161438dcd03ce37f40088db70eba1d6c1c58205172a36262989132840b02c41438dcd05be1d6c40b8e010d861b240f38dfd22aa08146c48df322270ed46fa4d89802236dc03981cd015202b402b80c106260a9415582a71ae2444c6f04817850e37340f386a18ef637f21cec05704f200dc0304287839a205c6c491a5050e02fc0f880b1015a015c3b4875b05c642cc13c86a1053e446c07391c923621f540cf81a311420e7440f83bf07560e2c6b9919f1bc5446e008875b016202b414f80a9236636ec6e38db906521b746e4866122351a866c481cd102e02fc17190b304f2469409787130e0e0dac143801101621d743ad86a1236636ec6da91d1073a0c7c3618dc9207e456a350c1cd017e0b8c859827903e202c402b875d0ed21d6c03980e7239246c43eb87d5112222841ce87c1103e0efc18f80a507561b0c1c58183232e2dc43508b729b13205c0f8812f002207bc14380bf039a02c402b8db701ce47248ab91b10faa35c40cf81a11142362440f908923b237c416f91e987160eaa40bc1f1025e) (ReplayFast.packedGroup 6 0x475416c818700221da43ad881f050e1a9c6d98dcf077e0e2c40a8b9c850f117414346a783ce061c10291d505b208a440f801121be073402b80a50f761f044588891102220843bd920f1c1a0e2c1d5834f24421a9c6f5481f802208148ea90df039a015c6ef8e1123d6079c7279087014a1eec3e088b11122204441083ab21061a9e13e82a7061d08a610291d505b2061c00890df039a015c3ae875b045237246ef91eb03ca079c6d88e4f01ce421c05287bd11661f7c0c78531210908a602b8011040a061c8ea82d904521a9c40ac6610eba1d6c3bd87b703ce487a3dbc75d0eb648fa143c75d0eb645a422f828686b30d641a98ff28453437c8d082290d4f373c0f3822b8ef63832114c3af039a02a4056875d0eb60e2c3bb877b045208ac40388b30f7a02948b4828783ce48fa115c75b05220c0451b42298eba1d6c5f2845d0a5614cc05287bd11661f7c40382930522004c1158229054a0aac15681891fe6067c0498d32830f0ec414382050eb602c4361876903e20efc0c387b723aa0b64008876b0d4e37247088c45059608b410291d5002247ac6e481cd0162015c1378e31069e0d6c1d58db12432207a353c011040a475486f81cd016202b402b875d0eb61a9c84a827d102a09bc914916b005a08b433091ec902b004410291d521be073402b86a7014a1f0444888210f7622c43f4875d0eb60d3c1d5869f234230d40c181fa8f6f0c0c1838a2d06060c1c3ad80b10d86004410291d5149247aa0c3c76903e208143ad80b1050e1b0c1df91d500221d743db83b1186e2e7c624828b1c2236e43bd818703060e9c70681ed236236823dbc20523aa1d6c05882870d860b643b481f1077e00440e680570762437c3ad8313173e312435691ea850f07c410291d501621da43b5828720b21bd41df82d90f6e0b2c116862704e11ede36481f1002208148ea90df039a015c40a87b71ade361c15583b1188a45b418986ad1b91361e00881ed040a47540e680571b7236840d183b101ce43c41d391b0902b015c01b827d00c21e9c4508815245535be0f8820523aa00440e680a900ae1edc0f690b71b3a36d46b78d871bc60e2c87850b7840a02c43898707045a492413747b7816207bc3db8deaa1231eec0525059840a02c47edc75b246131161d8838b153d0a1e10280b10eb648cc2b886c903e2004410291d521be073405880570ed21dac14386f503de0b64848827d07620c4c152921b0f6f1c4c116827104de18dc1ad9058850f15c40f88011040a475486f81cd00ae23fc14382d921210a1e1028011241238b4910835b03dd081600881cd016202b402b876d0ed21d6c143820503ca1edc36186c91fb642dc6db8dcd1bfa455403980bf188a0efc6f983b106260a946ff829f0db637c42e38df90716166c5cb4c45a16e31143db50b79fb602c43ad87b70d8e183410281e5050e00440568057216e37146ed8073017e48048f192051c3a0ec49278221044e44f2902c75b01621b0c3ae86e31c86480e81f84551c75480685b87b7050e09ec70e91fb904639328f1c1cd014a1efc45087fb016202b43ad88f321fa480289ec2a31c1942de7ed80b10eb61edc363860d040a079400881cd015a015c3ae913d216e36cc05f90ef21fe0a8c016822108a623cc03b8dc0a1ff437c6dc822711e543be3ae875b08b643ba85bd13d1fb602c43ad87b70d8e1834361820503ca073402b875d00e642dc87f91d911e6116c90f51d98182030c6e886e31bad43fe05880ad0eb60884113924ca16f02fc039913d1fb602c43ad87b70d8e183436181cd00ae42dc11188f308ae476441186e31c8942de05f8073227a3f6c3ad80b10f6e1b0c364820503ca0a1c0e68057216e476487f9091814a0ec48488314a3b302c43ad86c7015a116c86983b1249e088411382a3228944f613d827921ff00443db91d9040a079434d875b01621b0c87f913ca3b336ec8afc8231b8d44f66ee8dd0a1ff1d6c05887b70d8e08140f28287216e434e3108e1ea16f1d6c05886c30eda1d743b488230dc637b42e38e45207e47442cd8e3d1c1e14c4850c38b17bd3f6e17187b705b237cc622c8231bfd1ede3db87f385ce0b8c70047b78f6e08140f282870022073405880ad00ae1d6c6228e011b92377c727908700e602943dd88b10fe63f6c70882a3053e088411782a51bde09e401b82469fb700446e48073039a015c84380a50f7a22cc40387df015202b43ae875b0716089c14682a50f2a063429884511c7d31163db828700221d743ad877b1bfa37146228e0d07163f6c846c45d247d3f6e6228e0d044e00446e28073039a015c3ae875b014a1ef4459880705263626330923e988b00446e28073039a02c405680570eba1d6c151802d044208bc2298deb1c7609e401b845d11e6029430687bb11621e8c925435786ae0d447f947f78cc22f923dbc20503ca0a1c00880b10eba1d6c05f80c1016e36cc6ed8ddf1ba235b48f390fb1b9e37541c586610a622f92102c287040a00440e680b1015a015c3ad8d991b3e36b403987b7240a1fdc6d082a3005a08bc6ce8279188a36c41728d8911e6030405b92071b45362638387110c1a36bc207840908521382622c205002236641438dad015a1d6c05887f71b420a8c6cf822f1b3a09e490287b700e6073402b86c70d86183462282e311e7428413047f7840a)))) (q (q (ReplayFast.packedGroup 6 0x183422886bc8a530d5c102875b0d86114636d8e4c86af081471d852b0a663504051807300ae1d6c72180c308aa114416982ed05e60bc470e8dfd1c1a09ec11381d911e6029430687bd0f7e1af445988a10d92201c3fd90930526426415682a90cc60d5a228c2050eb61b1c3108e4c840b14a410280af0a62076c039875d0eb61144297457f818202dc6ba452f85e20bcc17682d300ae382470b8df7018209ec5f682270eb61af4306857f11e514a610282f305da0b4c05785290a5e14c40ed80a300e61d743ad908308a234fa87dc84308d534fe02b875b1a7e38dc70b8df70186115c113827b014a23cc3dd87bd0f7e183445888b311421af440888070ff61b24188829304be1a1c15485d506ad420e10282f10a624512486c59b12192fb636d8e3c97b335dc166879585563112229c76b0eb601f414f82a3016608bc3ca42058eba1d6c81f85310eb61b1c3108e3c830b001403140a3830a081403980110ed61d6c1c58e0d00fa466c178829f08a60a8c6fe8e3b044208bc1718deb04f2028c5ec8e428147015c3ad80c308aa028a102c531030a01cc008876b0eb60e2c8ad807d23360bc414f82a3044208bc229820517b31b0c05986e30f2b0344168445380fa1d6c17882a3005a1d74229420580ae1d6c71b8df71bd2030c22b82e304f2028e363860d11e500463ad80b10022028c06080b7018608146dd8d6b1b8643ec8c49082840b0814058875d0eb61e540f3912717b23f6c5f691ed1c76393c1c587f6a3db1dec5ec875d23da02c410280a301863f6c3ca81e51b62391c9008bd3098a15dc72585bd17bd48060e68011040a475486f8bd90f2a07945f680b11fb643843f088a10faa36c40738057098604ca8f6c38b17db02c41028fdb0f2a079c8ea915497b3449c3ca81e7040a02c47ed81810f4e1e540f380b1040a3f6c0c091d522b60e2c0f287130e0e1d6c38885310cc247b47248bd90412082c5ce8bed22ca13b41b2837717f947b605180c303ce390c05484230b7a11ea8ecce0d1ae614c487d8e08a1e3380c3718e0a8f2b028c05f80b71ada43ec6ea820523aa373c3ca8ddf0cc21d6c1c58bbe8f2b028c05f80b10eb6476436140a3840a02c43ae875b014640fc7ed90828147004410291d521be0734058805701461e540f281e7034a47b405287bd11661f7c403883b1fb61d6c3ae903f22aa43c4870d0e11b611e56051875d0f2a477e1c58bb6a1e34164870c0e70716063a004c00900c541666d38d89902a11223cad059016208143ca81a503da475432c91de8f2b08143ca80b103491e5682c820523da028c00891d521be073402b80a50f7a22cc40387df21be07343ca818d071645523cac1cd015245543ca875d0eb60e2c5f2903f1a871dec91d47959bbe1e541c582a5031e004c14647c58f8a0292051c011040a475486f81cd0162015c3ae875b0146079c0d2915b23da02943de88b30fbe201c41d9059207e06041ac87a78ef638ea0c3cdad0a62369a0c0ce4f0a624212051c205039a02c43ae875b1b1207b405181a5030e0a1c81f8fdb071634cc3d381809a6736c422e8da68f4f015c8784287a3aa3f6c32c41a5a3aa3f6c5244187814636240f68011040a475486f81cd0162015c3ae875b014a1ef445987df100e40fc7ed8187034a062400980e7052643846d841a59b12028c1c581878f7e22843ea87bb11621fa410291d51a66373a051cd8903da069482c80a303030a1c6ef40a3840a475432c80a30302060c0cf81870022437c0e680570342068c6a1845d224e369c6c78d77233e42246f482a5006e0894146880911421e4c3d387d50032018c85b83c323c7104489ec4c3080d350e0c1875b210a197e2208bbe8cb3451422e8e10834b08148ea9059149236240f69059002208148ea90df039a015c3ae875b014a1eec3de87bf116222cc45087e90fbe201c41d87d523be40fc0d28ddf1baa0d6640a8661088d06960c0855b0306067c0f68187002208148ea90df039a015c3ae81a50342068c89e90b72392130c244834f0b12164c1008d4322ca196432f86611a7e0d626a1c34f1a8642148b286630cb60d6289ecd811ad2467c89e51df802208148ea90df039a015c05287bf11421f540588da123920d3c9134d89840a47b48ea915b0022437c0e680570eba1d6c1c582df014a478c3de88b30fbe201c82c818900260a4c8ef8d891c9d47b6058875d0eb63f6c90b9240a3c7067c10291d522b60b7c1c5801121be073402b875d0eb602943de88b3100e41648ef8e4f1bb640fc0d081a31c7636546bd866121120a9414851df8a621dec842c75d0eb642128add1450a6238328aac22b1c2144f66d08d691b3a42241129224a16f015c099508784ea0c941a783ad0755420e10291d50022361e8d9915b1b91112633084489adf0e241c28ff29a67004410291d51b72073402b81ed1b4247248788c35873607ea524c2df245d28de26188ff81ce04ca40fc59b23bd1a9e89c8846830f08140c380b10d4e43d47ed8e20902b0b7c1c58015002e063c22182928d4f004410291d521be061c70182df039a015c0528e1f0f7e22843ea8011030e36ec10291d51c060e2c0e680570ed623fc71086a71ba21dec70e81ed1b46039c09890f1069e067c0d081a31b1a35d491082cb21111a9e0f382298ef638720c3c20501621d6c9188229040a) (q (ReplayFast.packedGroup 6 0x15c05287bd11661f7c04d83c3002a005c2048407031e1834261838b11e6028c84182790ef6379c724815d1b5900263de88b30fbe1eec45887a303b2026c0398057001249241c58185830a063a924c75b0eba40fc920c7bd116620ec04d80732482420a3d3c75d0eb60bb436186c7207e1b7430687a71bfe076404d807300ae0b8c05287bd116620ec2228e3ca48b015c05287bb11621e8c032800711e51e9e3d38dfea4871d6c03e829f1bdb0c8405947a7802e0764039805705c6029447987bd04f222cc71e8ded0fbe201c40a91d11c1d112622487a6a4831dec2228e3aa47f37f43bd8e0080131eec45887a30011428623087690eda171c04d875d1c9e377c841859b214148ee3f48200a1cb02948728132a4671d743ad90a6a20f1b243529106a45b441c3528bfaa20f441c5fc51198eb6197e5df86a91779026e04d80110eba1c4c383875b0cbe02d405f80c1016e030c9149227071648b403c91c1224e44647ff8dd51b9a43dc912836b1b36377c918c355245f198458b51198ae21c4c383875b1c6e44649048df906d60d549128b170cc2391a916c75d1af23ffc6b652298eba37447ff8e18a44f1d749138fff1b9e0d446b652279af20d4470551a59c220d446bf43598fbe201c41d83588cbf1d743ad903f0cbd42ce3b4876b0eb6118422c9085146f0bcc8d286c290271054234465f90260e2c0ec809b00e6004402b875d146e16442c684c30b26197c87b8da701ce04cc3e887d70faa22c444888a10fd2202c3f081892166486c71f84591c6e3ffc6ea820103460ec46bb8e1700f20bac8d850b39b4e0b7c00887130e0e37dc1b5822706aa0a4c47890b30d5a09ec71f92251c2d197e4098a3707161d6c32f522585da46c290fc06923cf44ec1004a3790260b7c0ec809b00e6004402b875d014a1ef43df88b311421f7c403883b0faa479c1ac90f7146e369a8f3c81305be01cc0ec8057014a1efc45087d5013600443ae85910986484c90d920523ce028c87b8da6a4370bcc7ed52138eba00442c884c300ae23fc8f6520b85d63f6a8f3c75d013600442c685930b22130c40982df00e6076402b80a50f7e22843fd87d50f7622c4421838b0ae21da43ad9205044e028c8f691e7240e1af4364902324123ffc36d83bf171e0e8c84c827b1c3d482688c8da8a40f015c30688f304f6434a8f3c2ed23cd47b687b8db08147076403980a2a3cf015c05287bb1162210c00887130e0e479c72290f723620dac6d8835511e139163ad86c30dc61b7472251e78eba00442c685930b221d6c81184690d92106436184cd1c95002602b800886b307640398358a34b1b1c31186fca32f231c3be48138eba1d6c81f81d9013600443ae8d3f232e204c22c845d0cb243dc71b807d233634cc7ff913506aa37548d291e71c2d204e8cb82e703b2026c039801100ae1d7405287bf11421f5440991d521ee28dc6d04813a32e026c87891ed01360764173807300ae02943df88a10faa204c902c01100ae1d7487b8d9f146f28dc2c8481380fa0b9c02b80a50f7e22843ea87bb11622044008875d0e261c1c3ad8591098643dc1b5920104f6204c15082a5061e0c4434f916490271efc45087fb0f7622c43d18057005a0884117826104be18341aa84091b3a1044409520180ae460c09c8da2a3db01f404d801123cf0ba48d8c76d0eba1da42c8858d0166133406e80d90b9543c6173807303b200443ae8df121ee43c46d05197813634fc008875d0e261c1c3ad8e111c7e01f48cd8e01232e115422090f71c8e0dac6d88fff22ca039c1aa8ddf162e060c8d851979c2201f48cd8e010fe6076403980110eba43dc6d890f18b22039c1aa84c3225d420e3dd88b10f46384403e919b1c020e748cb4d3f8eb634fc8ea82f3202f1b1c3118e0e9a7f00440ec82b30c1e43dc1ab8df11c0636845f6c27b0c230d54859460f85b20b8c6f943af8eba164426181d900e643dc1ab8df1014636821abc7690ed61d6c17886c30d8e188422986fc85671d742c884c30b1a0764039876d0ed21d6c17b82ed0d861b8c87b84cd0b960364059807d1c1237c48788da105c61154051c0e706aa44ba04dc75b0eba40fc05183571c9e01cc71d82b3017e030405b80c31bb638746bd8e4306a23834330838b0136393417586ef202e38a204dc75b0182387405b8d7b06a238340618e430136393c6fe82270526202445087fb075e1a945fd86ef1c990ebe04d80570e1e1c1c3ad90fd17ee017c31a842517590d4617491e685670d5c71d80a306ae393c22e807300ae076417380a50f7a22cc3ef880710760acc8ea83591c190ace05183571c9e117403981d900ae0b9c05287bd1166201c6fe82b31c1a19841c5822705250ace1ab8dfd0146393c22e807303b2015c17380a50a5614cc5f68e1d04f60acc36486cd1c8639341a880ab22f90d460088452856701f417380a50f7e22843fd87bb116220446a0875b062a424c1d782a50542088411788f304be37ac308860f06a20acc7f94bed80fa1eec45887af06ae01cc3ad82e923ce0a7c6bd82a50a510d5e8938356902700dc032452f81ba02ca294c033011111461b5815506c50d5e0518531040b1dec71f40a38eba1d6c81f8205014601cc02b875b1c760d5c29482d305da0bcc1788e1d1bfa3834060822704f6076422884411025114602b875b11e6) (ReplayFast.packedGroup 6 0x2f941cf8314902b03b413d807300ae02943dd88b10f46205480280651c6a104420b840d110a392a69ec2ad013638448789188834b1da43b58e0b0df2391c187860d0d4a0692187c07d014a1eec45888110eb6350c479834f0442205c15082a5061d34de068808c913f0a84152909288a310bc23e42ad83b20ab416f845100e6015c05287bd1166201c3ef80ed0012026c3ae838b1216063c0c68013033e0a3415282ab054e34dc2fac057014a1efc45087fb0f7622c4408875b04f6426490383a322c5114607581d900e6015c00482ad05be02943df88a10ff61eec458881101da026c3ad8df904f6089c84c9207069e227a156c2ad03b203b4004809b00e6015c389870705b202943dd88b11022482c6f8908d04f610442fa86c9062a48ac40b84511b9d17d63ad85f49a6f35c488a8de0913f1af43648817062917d636180ab08f90ab607680eb0eb637e470582e300fa0bc4151829f03b2088415285f481db002404d807300ae07649018e2105ce02943de87bf116622843ef880710761f540c280ed23aa362470140ed9c4207640768df281d7002404d80110eba1c4c383875b01d6116422a8017210a42cc81f90f71bee34fc1b58da704530e2c1aa8b0e830b1d743ad90f281d7118400487690ed603ac37c809b00e6004402b875d030a0ab48ea8a4903b202943df88a10faa08a4366877b17ce1fdc1c588ff0b2108a607582ad23aa292403980570136076405287bd116620ec40387df04510ab60ec80eb0fe601cc02b80a50f7e22843ea87bb116220440c2846100121da43b586f901361d7415686cd0ef62f9c1cf831504f648146fe42ad855a01f407587f300e6015c05287bb11621e8c0c28e0104f620540328411083210547258e35078e101c442c4c309aa028c6d8481580e6015c05287bd11661f7c04d8031000a001c019818b0bea35fc0cf82a501290ab607587f300e6015c05287bf11421f543de88b31076201c3ef875b0eba026c81f8011055a1644902921321e2137426180a320b117d60398057014a1efc45087fb013609ec84a825f069e205a156c07300ae02943de88b31076201c3ef80eb01361fdc3bd8229a10a2054708418588c200243b4876b01d61be404d807300ae388484181d905ce01f48cd80a51be61efc45087d501db08a4008875d0b221374261920081d711840048a3703b21184901869b0012026c03980570eba1da43b5875b05b202943dd87bd116222cc3d187df100e44cc37e8e0707162f940c2818f082a004c07680eb051a0ab4153862117c6175439686131106221446288b910f2227c2fa870517c234dc3008d3c9c0f00243b484610ed644cc37e920305b2482c84686210822105420483c71c0d482e0088356a26701cc02b920305b202943de88b310761f7c004809b0eba1d6c35e920b0716063c00a8013240e1114899520b8eb61af436182f10c42383a901c69b0012026c039801100ae1d743ad8d3b03b240fc1ab8e172436380c8eb8df30c1e089c5f29207014a198c5f187bd0e5a22cc30987df110a063c45c80ed01d6491a8f5c6cd034942861148e20946f1da43b5875b146d061604d807300ae0612846c07300ae02943df88a10ff61ef445987df0f7622c440887a301361d6c6f8827b248a01943068005000e1af40c7825f0d920e6c18a50838eba1d6c8eb8e2117ca3f6e34f8be6850f067c04741a58eba1d6c68b86a91a29002600491d505d606941438fdb242e026c008875d211a1fda0d2c1d92106002417591d5013601cc00880571fb6069405287bf11421f54850921521c71d7487151898ef61fda871c38b12161dec05980dd1c8d420e0ec908292af166c4ab508380120bac0398057034a02943df88a10faa420c90d90a185d6475404d80110eba1fdc2c888ff211b0e2c48591b091ff130c02b84dd11fe36823fbc75d0eb63834727903f07161fdc71d508380e6015c00482eb034a0294841920b0011420e00482eb23aa026c0bf80110eba420c06c80b312161dec8f550838ae21dec8504bd38eba2f7c2bb8bd29c8b166c1004d43a1c60292224c75b05da4622004c009013600443ae87130e0e1d6c0ec8d431c8a16342248593207e43dc1b58d33102e420c89a83550d5a2dc2841c75d1c8e484c7ff87d11bbe22c491d4e458eba1d6c7229217211a393a722c75d0eb60bb4361903f0dc6390c22d8e369a87076404d80730022015c6a184490fe602943df88a10faa48146a1800903b201cc02b8011013611243f980a50f7622c43f4875d0b1a164c2c884c30ae21c4c38380a324123ffc87b836b1b36205c1004d43801239143f9809b0eba1d6c81f908321c20e2c6a18be4a1c300443bd8e431c1a03743d3508383b201cc02b80a50f7a22cc41d88070fbe026c8419085102b20542224e4585da39126f3c8b310750026004809b0022379c22c8455089242126f3c1d90012118404d80730022015c3b6875d0ed21d6c2c8858d098611243f980a50f7a1efc45988a10fbe201c41d87d52426481481f90f7099a028c82c85cb21e203643d3c07d05d202ca224c75d0eb60bb481f91b1056605761c5890a8013002400bc75d0eb6115c90140098f4e1fcc91f875b0eba40fc03981d900ae02943de88b31076026c0048419002e490422481d900e6026c3de88b30fbe428487081571c95005e208807303b2))) (q (ReplayFast.packedGroup 6 0x446e48d3d1b7637046db807708ba0e74308c1dd013643dc6cc439d84f6030403e80092366015c3ad80a50f761efc45888a10f461fec1ce8d9906aa350c12f869d0442227a1cec27b018200241ce80ef223e360a1cec07d0012015c1ce80611b6a00c401c822f005e0f1c6df45f5876207ea296ca371b6104de70b8e030cc2388204ed21b002e0024008875d0a5a01ec84b90b9033a067c078881505e204dc04e81dd03c2074c04d8da31b0236846cd8591099a00d48678fff1b5635a490482ab0832473209bc0170a5a01ec84b8011217215fc3ae819d01e2205417880e10c1e015c2fa8591098618446f88d9f1bee01d409987d10fae22c444887a30f8204dc05246118eba00442fa85910986163400b852d00f6425c85c857f033a03c440a82f101c200ac00e80290c1e1db43b4876b0eb6184435e8bed04f6133420484710dfa172c32290cf042e0b3412b9121142a0e7c5094bed9c2e460c6d18077081244bc23884551c3118463ae80110bea164426180170a5a01ec84b90b90afe0674078881505e2038430780570c1a184413d8bed21fa01d411387ff240e21b43d587d9026e369c350c355027504de389870706d6005c00491b30eba1da422a8441026e03ac7ff83be8c23005c86945f5802e14b403d909700221d740ce802b0bea48dc6be45f5802e14b403d9097002242e42bf875d033a03c440a82f101c200ac30785f504f62fb46be86a10c22369a6bec75b0d7a1c1c3b4876b0e22102420784e10852108c37e46a1844e01d402b860d240e43f422d87ff1b5a21b41aa90ec8beb005c70b91831b461a8403b912f0bea130c207481580221da43b5875b0d8e1b0c05988150c421bf240ac76d10292fb63088da08beb380c3508227240d14b6307800900221d746dd8dc11b6e030413d852d0b2213746cc81dd0c2114b6004801106ae36e411380771b76030404d8dc521de17d2293c52d0a4e3fca40ac0db01a2072a3fecdf717da369a2bfc011017e030487c857e831f0b7c16c8e02826f20546fc8d91223e386200bc01700221d743ad813723aa0bac0c7903f1a7904de3ae875b207e005c3f980092366004402b875d1afa01ec84b90b9033a063c0cf802b01c203c41748de10b22130c7038e1f0cc237dc6d38d8f044e13341aa80351c7204dc3e887d7116222443e387fd0216099c252860d1c66102420f8e3c9c3f425c7048da103ba3622703c75d0022164402b8db11b2e384470081dd06aa00d411384cd1a6e392c3e887d7116222443e387fd0216099c252860d1c6a102420f8e509bc30ba4004809b110a1edc6c4c75d00f600440ce80e1212e00248d9805700ee11743308df11b420d5409887d711221f0405280bf016e373c8678d72910b002404d875d00f600440ce80e1212e015c7088e4f1a6e01d490b87d711221f0444280a49afb00240088dc91a7a01f4174883ba36220ea69fc6611c15221605f80b71109063e3b6875d031d34f60048d868f6f1dec3db4d3780ae36c447f8e00975307746d88da7146f19846d048ff86aa04c2442cddf219e35fa41dc77b1b89069616f82e31be1005e22482ed001200443b6875d002e370c0c7c07b2172067407881a50165005e3ad82ed0d861b74004801700f6371a00bc75b0eba112440a903f05da1b0c36e818f05be01d4004801100ae4894059809b002e036405287bb1162210c71e86dd0d92112440a869b204639342cd8ddc902b002400880bf016e030c6eb8d79219e370a0d2c0cf01b2072a0c7c2ed00221d6c36386c30c42490c707409b83ba07846d690971b8900260d2800880bf05541b5400980120304061805f017e026c91490a08137002405b80bf0186489c02f90e12349017e00480c30182026c008875d102a11240c7838b14620024060809b0eba017c5d484251c3d205600480c3016e030405a80111c3235e4176807901651a8670b845b1c3919661d88b94801300240d2c09b0eba477a076d0f706d503ae40b9156801303b4004809b00221d7438987070ed2069490b82ad01d60c3c22e865900fa466c3db8fff077e45a487b836b08a70ec48ab430f8eba1da47088e4f00fa466c7ff8e01077e377c13d83b1147d03ae07680eb0eba1d6c723845d207e38da156d0f51c410696076800900220d5c8a2843f08b634fc706418f9c32380c178845281db03b40758009013601cc008805703b206948ea82d9014a1ef445987df100e20ec156830f05b20764039875d0716242c0c7818d0d42004c07280e7033e0a3415282ab054e449c40a90590ef643dc3fb48159b2e35fc6f780511a6d1a863ae875b17ca1da43b586f91fb6391a187c2ad03b201cc02b80ed034a475416c80a50f7e22843ea809b00221d74708830f0b224622187ce11013623fc8c442ad83b201cc02b80ed034a0b6405287bd1166201c3ef82ad05e6002404d807300221d743ad838b1216063c009828d055628dc36380b30c4603446be42ad85e647543ad9016834b0764076807300ae0ab43f980a50f761ef445888b30f461f7c0d2809b0eba1d6c1c58be5224e0c3c89b8e00861f0764039809b0716063c002805704f601820d2c1d900e6015c15687f3014a1efc45087d5034a380490286a0834b03ac0ec807300ae0ab43f980a50f7622c440880ed0012026c13d81a51a7a01f4187860d102a1d743ad86a90d4a) (q (ReplayFast.packedGroup 6 0x164073804308aa031c05287bd11661f7c14381889a6f079c058875b0d8e112405480090eda1d743b48b0906aa35246d2804300da2f4e0b88b878806172c2c4483b83ce02a4004876d0eba1da46a98e0b1b9e37c46d0804308aa031c05184c30b1201b428e85ca8c231db40e3861107162c2441d83551b9a34dc6b8483b9b3634dc6b446119b9e37c46b98da103460d544c9422b8e261c1c1ce836b006207bc115861107162c240418355107518463ae8df122b60d545a1439d80621d6c05886c31046112405687130e0e07940f6839d23a20d4414f831f0c2205641b180eb0a623932308c073001235446a28d611a9a02746a7805b05c6116c308439d806207b422487690eda07942e38b8717be0e2c5e981ed07392f7e3b4876d0b8e1d747058dcf22b638342cd8b6b074e2f7a5e9c53102822f4a69ecd7b1bb634de0d189a297db1da43b685c700121d748058d611aba35345d4c59b17bd2e1e09f803091e30e2c91747798012354c1c587789077444c0754611807a443a018c03100fa0ba430888f110763722478c0730c2200c43ad807d05d20a7c152835123a20764297877711e123fe3b4876b0de608ac47f8a3706aa37fa51bcb490d522e1a47fce0106aa23fa4abc0d5003e2436216806c91ff1d740c08b4291e300240ae8d5a8eef0354059415d8012359422e8d5100b605721c4c389070a1ddc7f948ef931a0e7c4c7489f80123594405c77b1ac11846018875b05d2490c361422b8eba061c5db83a7168505760048d511aba353c6a282e3007a02f404dd10d011100c601881d90c2100c686f809b02ba361c11587130e0e0dac0d2875d0eb60e2c0188df71b4e38fc02d822701ce0d5458b877b0d5238ec13385910ffe130c09dc86d0fb204ea018c38b0e261c1c1b581a50eba1d6c3bc80d50062202c5f2852d0cc20d54700480b87161de406a80310eba020c2c68591098613344058e011b3e44d41ac805901ce22cc3e98132901703541c5876d0ed21d6c02d83551b6214b46998da506b245944598b9d0f7a0ed405285cb1b36109c05c806d008635a2221c0830fee03ac3bd83b51c61020e298818706aa37f2018c38b0eba1d6c47788f1161e2c5c22085310a5a198422180e71c02393c11385910986028c09d87d70faa2244450879710161f8400c828d031200c404182a5033e02346bf4885931a0e8c4d0477980121d6c6a88d4924623592115c15d1b0e026c0d280090eba354c7048df11b42384406a845d0456164426180a30ef23ffc2138dcf017235cc3dbc04300d91de63ae8591099a16340048d530eda1da470585cb017a35cc021807901aa084c04742b387120e14299852b0eee197432b8ff282bb1c4c383809b06d6002417682b31a9636dc0ae8d988a4f1de41c183870a4d0ace176809b056622143db91b0910b0bb411480d501661ede1c5890484531c4c383836b00121d746a88d49201608a2159c2ed0e261c1c1b580091aa637c46d0815d81aa0d5447b80b28137026c0ae8d870566054c04d815d1b0e0acc0d290f71b0e437c44287b7071643dc097875d0eb61174330891117ca14c41ac8ddb11661ef405280b9018e35ec9048185884e0612442c38b21ee1d746ef81810afe109c8828185135220560d18d7e8aff393c3b687690b8e15fc72347fd8cc248b23e6c1591c4515fe3ae838b0ef62f7c2cd8dde856700243ae875b1ab635941c5866117ca43dc805415d8136002417682b301b202cc87b81531a9600243ae900b02b90ace22482ed00121db43b482b31a96370c6d980d5016643dc2e38dc50b3624ba159c09b21ee0acc1cec0091ac20c3e0ac8e28856711243b4876d21ee171c17680090566402c29880d5071638dc6ea890d01650ace22487690eda43dc2e3838b08920bb4004875d12162f7c5e980b309aa03546af85971ab9099671b80c71ba902760048d4d018e357204dc09b013906160219018813b43dc8aa409b8012354c0a984491c160bb40048d5301aa36e4704876d0eba1da46e780c7056602cc2e38e0d0a62255a00bce230a6238a2008c8910f9900263ad875d207e00248d9809d0136475469e90971752027404d91d51a7a1d7403d8011033a03c4070802b002e15fc84b8a4900ae01740c28da71b1e382401a807504ca029485992171c6e0c3c71d426580ae1eec3df88b111421e8c3ea8264830b027404d91d51a7a1d7403d8011033a03c4070802b002e15fc84b8a4900ae017403b8185014a116c22e84551c9e391c187c5911ffe13340ba4185801246cc8ea852d00ae1eec3df88b111421e8c3ea81850cc2362c01a826580c6478c09941858f7e22843ea87bb11621e8c02b8d97006a018c099841109863944313840a8137027400b800900221d743f9839d212e42e40c281dd03a6026c8988d9a830b005c04e87f3073a15fc84b82650ffa0612132c09d0fe6005c1ce8009236620541428265055a116c22e844108aa0c3c7234265a2c20a9403b875d00f600440ce80e12172067c2bf909700ae02943dd87bf116222843d787a30faa34dc4428265246a02146b880610586454a132c07700ae02943df88a10ff61eec45888110f5e0a9400491b304f60c4434e88f304ca001c1118355011236741618d68910b015c6d188ff1be520563ae807b0022067407880e1005642e40cf90971b12381c442439d8012) (ReplayFast.packedGroup 6 0x5646d14a378e261c1c3ad8441173a43dc1b59164933f00246aa82270716016c0ec8073014a028c3de8da311ff22cc403828d054a44423cac75d0b1a164c2c88769077e183c7018dcf076203144068795171d2036389870701d6050c1b5479583b201cc3898707030607fc3f788910f82029422080ed22cd1de6261805b03b201cc3b6876b0eb60b340e3880d0716089c47f87790f2a35b415580bb155e0a3422090c28f2b1e541c587790eda071c3ad83b1018a31145ce89a1055611046b380a3029a35a23cac0091a9a1e546a248ff8716130c3ae875b1ba235d405c81a3136226a44d084410746028c4c681431b4520360ec80730eba1d6c7018d731b9e068c05d83b10f8707fc4e289bd0fde11048c743af8f820292187c05b0ed200c41df860f03b201cc3ad8187075e1f0c1c587fd0cb214c46ed83b1018a2e7422080a50f82224441091e9061e020a32cc769077e1c4c38386588ffb1c4c3838e1d0fbf14c432cc7f30cb203aa3e1c0810ed20efc38987071c06373c8ec84530fe619660ac836a875f1db43b582cd038e0ebc1c586590ef214c46ed87951af51de63ae8b95154e0ec41558d6c8cb31d746e88d751c3a068c29889a8875f1d747018d731b9e38340d183b10a6226f20c3c0090eba354c6aa8d4d20160e2c32c415d806205740c383af02d637d21d7c1871be20e2c0188df30eda1d743b483bf1b9a0ec45ca8531031a37f20c3c03102ba183c0ec80730eba016c0c387790b1a1f7c1d7838b044e23fc15287fd051a05ac406886d0f8638944abc455225123fe069821322111ff60b58e14875f183c7018e0b01920eba3efc75d0b22130c2b8860f0ed60b343ef838b0ffa38646bc82ab15411ff622a87fd1aea032440ac0a3222e35a23fec455071602f40518aa10556054c6d147df8c1e380c6b98e0b01760ebe22a83ae8ef3016c30781d908861de41c582270ffa390c22a80d300e6387406480a50f7a22cc3ef8807051a0a9488490db033e365407281888ef31ff470644438ed60b34221838b0ef235ec3fec5310fef05ac3f9c7130e0e1da41b183bb01d51de63ae8aa1176e0aac2988e1c88871d7438987071c1a14c45db83a702d60d8c5a1418780620574307876d0eba1da41df8443030e06362c685910a0e172a0c3c0cb00b6076403986110716089c3f987bd11661f7c403828d054a44243bc819f031a062407381868fe71f3470c8dd71c8603148ff47cd88aa029406480c71ba11de606591108c231da43b685c70eba380c6e78e0d1c160ec4268c5310b3630ba221c76900620efc3b6875d0e261c1c0e384430b1a16442e584d10aff0dac30844438eba110c1c58d3d0a622eda221c7690eda171c7018dcf1c1a382c1d8859b1821057630781d900e600246a88d5d1aa6355402d80c908aa0e2c11380a50f7a1f0445988910fbe201c410828d054a0aac1538d451a9e01e4026815d21b603346a3808d01ca067c0c4415d87160764004876d0eba1da46a68bed076216342c891e90b960d542688d4880631d6c01880ad016207340ae8dc11b6e01dc02d82e322be361c6e491d106a20a7c22e8db51ad60a9401e809b01721dec907422b8346277a0aec031016202b400487130e0e1d6c11587f302ba356c6fb844306d6369c1aa857f1c120a8c4ab8e3c8aff37dc02d8e3f00e6073438787070eb60e2c1138b170ef61ab434f86a91c762c6458a826703ce18d43ff86ef10da09948bc444382ba00243e68d5a82bb08ac3f98031016202b438787070eb6110c0f3877923a20d44151802d02ba205403980091aa235946a68d4f1a8a016c22e803d0172443a0aec03101621d6c056877905460a7c152835123a21c4c383857f06d608ac03981cd0e1e1da43b5815d12ae1bcc31a8e51146e0e9c88c47798062110c0f387130e0e15fc1b5822b0fe602a43bc87f7084e1edc3fe48ef8cc247ca3fec7130e0e0dac3bc876d0eb6071c3fe838b11de19848b289b1173a46346b348ef9c02377c6bf8db106aa068c4c647fd8eba1d6c7088d391be235cc6d08dcf06aa068c4cc898d0566267a3fbc77903ce02a438787070ed21dac3ad861100862434379863510760e2c3fe8e011b620d5458444438e261c1c2bf836b045600c40e680b1015a1c3c3ad81ef088647441a8829f05460a9401687f7113e20564ab86351ff91fde039870f0e0e05744ab863511fd110e8aa838b088623ba2bfc22b006202c4056875b03ca07b42bf889f084e44143fb801f00860a8c0c047f7815201b20c0c75d22aa0e2c0c087f70ef626a440a8dde83031d6c29881811bb635ec33081a3136123be3ae875b162e2c3c411c661030115fe01881ed03ca08ac3f981cd015202c405687690ed61d6c44f813f0afe0a8c0ac8957077a1bcc196457f80e61d6c5ef838b073a393c6ed8e4308ba19841ac80c711661ef448880a4873b14c43bd857e845700c4411822b1c790a1e91c8a2282770d5407382e300b61d741c58227161e099c2be813b0ffd08ae018875b01621b0c3638823089202a405680090eda1d7438987070ed20e741b5822b06a20a7c151831f003e03ac14381e7038e23bc69b8d5100da2f4c6fa4d3786aa36ba477c0eb1612060c47742878a6247ea115c7130e0e0e741b58031089201cc0e680a9015a00240d2822b03ce184441d838b1a6e367c6a88df91b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x61c05180310012017c3ca8d6080bf1c4c38385310fe6017c075428d8012202a0c3c76900620eec051808302d6227a0aec00902d6355209dc0092145028e04180310c1e076403987130e0e1da43ad83bf030e02b405880a31bee385c71f8dd500b60ec406282051c7607b41b58da722d60d54582838b0d5a1a7c704903b0625028e0c380b1015a1da401883bf01061c4c383875b027607b41b580a3053e0574161830f1b9a34d46e88ddf1b36372c1aa827724720a32187c2a50e261c1c1b580eb0c1e0764039830f076203148b5844106ae110c6cf80590711110e8b5805b07131a7c18943579c0237bc02d827721290c3e389870706d637cc69d8e2123060a34156c39f16110a36075852b0a660c3c8b540a38e261c1c1b58769077e183c3ad828d014637346e78ddf1b360d5447840a381d614ac29981d900e60ec4062916b088214b402c80a50f82224441082ad0cc2197432b8d391be20d540518b050e5e35ba156c1d91c0238441aa91e8851b1d6c09b91d723e504ee3b48031077e002409d87fd1aa909863ae875b172a208c5ce42298cc2393a0c3c76900620efc041860f03b201cc004875d030e356c6fb8e171c7e375402d83b1018a081471d82290102163415687ef11221f048a480a48453385c6ea80c500e61db43ae875b1aee071c0d189c50b1a1ab42c990bc830f1da401883bf010600243b6875d030e04ec130828d04523532187c65d0cae0e24582428d8c1e0764039875d076203141468e01226a163415687ef11221f04052805921ee367a146c0c507620764039875d00b60c3c22e828d01490c3e02d80c5076207643ae858d0b22130c15687ed11421f548f680e70d410ab62c9820084c315c4307876d0eba071c2c685910b26130c1308dcd1bbe45a46b680bb014643dc6cd426183b201cc1d880c5055a35c40d188cf04c10ab60ec807300b609840d18d7f08ba2052130c75d0eb61f0a09dc031010604ec44f80cb00861aac387870704c2243431a413b8ed20efc3b681c7113e04ec6ef877b1bb504ee3ae875b07620ab409d8d411af60c160d189bd13420acc4e242ad8eba393c6bf8531034626f2130c769077e1db43b586f90b8e09846ef8ddb1bae14c48f542618ed21dac37c83b104c204ec62386cd1c8509863ae8e4709a2393a0c3c769077e183c004876d0eba35546f98dd1055a04ec70e81870453010c06587f6830f1d746ba80b90b22130c05190f71b45057603e876b0eb6432414f413b8e261c1c3ef40ed8e261c1c3ad813723ae38845ce877b22ca03b470e40838106057209ac80d1ab5020e3b580310eb6020c03e82f1053e0a8c11782d102760334110802d0c1e1c4c38387690e2207940f386c70d860dac3068135030e196437e816d09c23fea0c3c1e703ca00246a8900b1ac244fc6a4805b102e09840738355242105763b580310eb6020c03e82f1053e0a8c11782d10276051e06680b28277020c178875b00fa0a8c1178221006204ec6fb8e171bd2375402d827707620314927835682771da4018876b0eb6020c03e82f1053e0a8c1178221003e0a941ab80a90d8e1b0c09d81ed026a051c18488fc828f00246a88d4d224a44fc02d83b1249d04d63068221005a007c30781d900121da43b58d551be6368c8c1830900b6039c13386fd0ffe3fec43684c30fb204d209dc0a90ed20efc016801f0c1e0764039876b03de051c09d83090dfa05047fd413b8012358422d813a828f02a4016801f00121da43b58d551c3a0c2429886fd01d6051c7fd413b801235446a69125227e016c1d890948107076401887130e0e1d6c0ae80b10d8e18340418df71c12061c0f281e706d6369c09d8e3a830f00246ad875b01621b0c36380a90ed20efc6ea81f50cb238f2041c75b02ba02c436186c7015200c438987070ed21dac388818703ca079c1b58305061e0e2c11486590dfa05b4213905509c2082410580eb0a62020c7248b1b1fae2c32187c0a90012354c32c8e0e860b00c418284430451061e3ad815d01621b0c36380a900621c4c38387690ed60efc0c381ed06d60c3c2bf838b1076010c32c88fd8d561bf241dc0091aa235546a68d4907620d54582465980860c222bfc1ed0eb602c4361860f10761b6c707430f8e261c1c0ae818703da15fa0c3c76900620efc0c3830f1bfa14c432c43098c7e01b20aec031001205746ad8309101b05ac71143099c120e2c0048d5b1c2e1db43ae8769077e37541d881f50196010c18487f78b1a164428385cb0d57109c03643098eba2e543b687691c7615f42ba8b9322e62e5a0face091c2e1dac5ec415d806205740fa83090d561fdc3ae8fff0a621e560b58e288ef31da40b583ba8d571d747ff8031001208a480581550fe50c263ae8fff060b383429887f3001205ac6a941f58062183c0ec80730eba1da43ad83bf03ea37c46f98dcd07160ec406288fd173a2e542208531014a37f4146c7bb0b1a22c42c9923a83eb1da401883bf02ba183c039875d00b60c3c2c685910b26130c3bc80d10f2a0e2c11381f517a620344cf8a3711fe2e3c1828309051a202445087fb0d5523fe113838b00b6076403980a501461ef447f8d9a97a700246a6899f87622e3a0fac03102ba016c187860f0ed20efc3ae85910b1a164c3bc87950716034426180091aaa37444068a37133e2e3c0fa8e1523ee) (q (ReplayFast.packedGroup 6 0x1d6c6a88d5b1a9a352417181d306aa00c46b286611aa60ba4151802920fa07ac405403180ee016c004875b05da11246ae809d08aa02943df88a10ff600c41338221044e0a8c6a9403185da00243ad860d0d7e1b746b140178062475400b921b1b0d005e04b813500be00c4389870702ba07d40b5815306ca005c0f78e30802f0bcc389870706ca03ac13a862322b2005a0fac05f02ba04d43bc415d826a017c01891d5243600246aa8d5b0eba1da43b58d65051a3ffc37c830e826b017c01887130e0e04d404b81f502a605ac1b28e3102ba07be1c48e2282bb00c402f813523aa025c0fa815d0ed607bc167804301b201e4108808e83df036417581ef064907d61c582eb00121d6c6ad8d65051a19840f38913236105760b5815c83df0ed406c87130e0e054c1b28209232a00948e0418583ca02ca0aec7130e0e461c0a98364827700246b182eb0eb6188c8f240978062017c00491d51aa605ac702405f8ed2017c1df803123aa00243b5875b012e356c70b8dd51c1207d41d8838b0086032c5ce921b1c7e1a7c3548b9f17360c2437a40978ed2017c1df8031012e04d40ae80d7030a0e2c09d86aa831b08b412b418581ae1da41df91d51c0638446e783b1084e1edc6e78d390eda1d743ad81c7060a35ca0c0c45508ba391a0aec03100be1da41df809723aa04d40c0838b027605743b6875d0e261c1c3b5875b031a01b40c2842d0b9616242c6858b080602b4058827104ea08b41b282cb02ca02440e28d671ca219844d8418d8eda1d743b480a9031906163ae851d0a1616220c0c7690ed61be43ae875b1c06384469c8dcf1c160ec43668c49186e0acc5cf415d8c220e741c58e1d1bb60ec4130413b808a010c8818d671345025e8ea80091aa635546a6838b133d017e01880090276356c04b805f0dde38f204bc097027605740048d5b01aa00c409a8e3f23aa38240ec8a4905d6437c3b4876b030238dc13286f308b202940c281ee82bb01640ae8da683df035417587bd0f8222cc44888071042471c0f7920c830b475470480091ab6088411282711bd2011c184405f81aa0bac8ea87690ed60cb419483bd00be06141674291a152377a09dc03123aa437c04b813502760bac14880d5084e01b400d802123623fec2c3847a852300c48ea90df012e04d409d80d50ed21dac0c086f3121a10b43138205804210220f7c38b01aa076417583ad063e47a4843834f0612007c8ca418181aa0bac8ea876d0eba1da43b5832d06520ef402f82cf008601b41b98171170e09d209dc1d923aa2924004875b1aca354c22e8661071624441ac88b30f7a029404e813b001247546a9838b0cc21d6c5fd91070c4e358a09dc6ef1ac503b60768dd7017a35b2076c0c7017235e204bc031012e38ec90d8204812f076401882eb23aa437c09a8a49113e035409d8325065a0a94076831506ae07bc04b81811c9e3834330838b07120a441a7835b101248646d6418183020d5e714877b1c610c5622d845d1c9d07be8ea8a4903b2437c3ad81811c9e3834330838b1222430c148418188c20bac29880eb06b607bc87191d5242903b68ea87690ed603b43798047045a0c24138413b83b2475486f876d0ed20ef402f80ed030a071c0c040ed862a04ec6ed80c708aa03b218ace43073a382a076c7690eda171c524875b01da04ec7278e0d07161984112891121860a4a09dc39d242904d690d803081db1d746f18deb1b960e2c2988ba880bf0dcc8c340318062017c6de800902d6352a018c05f1b6e016c6e080770062183c6dd91a10ed21d6c1df8db303a60ec406280ed026a361c6e4807d08ba02943dd88b110220c5409d909524560a9434e82a1044223ca18acdc91b761c4c38387690ed61be46e186cd030e0dac0aec1ed21ed04d606283b11b6e016c8d087130e0e04d422a84411b86114c09d834f06d6379487b413580ee04d406281d300b602943e0889110421eec458881107621d6c9158313054a05746dc807d1fe105766e380091a96468414582ab07562e7c6b5825d019619645cd41358eb61b2435e86211b8d03b6018805f1b6e183c6dd8db3018a370403b81d300b6371487780a50f7622c440887e9076200246a58135027648ac364815d1b0e01f40768dc682bb016c3ad86c30d7a0bc430690fe827700246a580d704ee36d48758dc6826b37146d980c51c8a370a076c0d70ed61d6c21c90eb00da007c02182d10541028e17886c68107011c036405f8012028c09a808300621d74051805f1ffe079c30781d900e604ec0ae80ed1bea389402d80c90d9a255c3dd88b11086408c2c9858c830f2e7c1d38b2e81db028c004912b00e60764018860f0106028c3ae805f1ffe1da43b586f902761174076815d062a05ac3ae8fff00121c4c3838d5d0d9a05541b58d4906aa0e7c58c415d82ba3852076c0310106028c02f81e7030e04ec389870701da0d5c1b18e0507131d6c1c588ee86af1d747ff87690ed61be41ab813b827638c20c3c7690eba3ffc30781d900e60eb41dd813b08ba061c0ae831582d601f4004875b1aa243746ae805b014a1b3440c87bb054a22c41508811045e44fc18a41878ed20eec09d876b0eba3ffc37c81870eba3ffc1abc16b061f00243ad8d531aba0e2c330916e830f0bd40f380090eb6355409b91d701a6244c059405f8146017c004813480bf) (ReplayFast.packedGroup 6 0x72c0b381990302374a09ac261212e00a4078826f02ee02ac0ae40a58062005c004813502d6356c03b81e3217206cc0cf90cf212e00243ae8d551a9245046a28d4705b201640ee803b026e02143d888b30f7a255c0528d5d08b63ffc6b0413780120a9415591611aa504d63b48031077e005c84b80090eda1c1c38881351ab6385c6ea8da702ca03141d881711c7204dc0f58e3b0b8a13842628599185104de71c90971b4e363c07180591baa453c85c819f03f61fb445087d50266130c26291af1c7504d6018813523aa063c3b483bf002e04ec130816502e2066402c81dd026e02c405481eb00da07d40c08d851bb2376c07184c50451060638390970e2213843b4876d0b8a07748ea813b034a03141d8818083eb116c91e418180b201dc03d875d0302066c0cf90be834b386c70e84c50b3230a41cf8bd48303016401480e104de0d3c0d28130826f005c0188769077e47540c7813b0332077402c826100f61db43ae90b9033a072c07080cb00da060409b81f50453069409941f59bb2130c26291af1bb5060605982f3084e060209bc0172172067c0188769077e47540c7813b0332077402c8077026e03141d890be826f005c130876d2172072c065806d00b200c48ea818f02fe363490d813711f60d3c07681a58fae224421387c103e9066603b803123aa063c3b483bf002e425c6cd8da3076206940cc921b1a6506968ea875b1242486c296413b80ee425c0048d55224a35246a6805903ba0ec409d8d4701c606940f58d6108b602943dd87bf116222843f487d5040204c4099834f0ae603aa0d2c009212e352402c80770eba42e40cf81fb0fda1fbc45088910faa1f0409980a50986116c2c88d60827700246a98d551a621d743b5915d01e23514166907d055645b455d81eb153e196c33185271ac104d600b9097026a1c4c383836b0ed200c41df80090eda1c4409d8d5b1bee385c8a78dd51b4e09840b28355018a0ec46c780ed02e21f4425d8e3911622c843f484a5040238cc2ce90011c6d04ee00b90970e261c1c1b5876900620efc075860f02fe23ec09a8077088204ec0b8819903ba069405480b5045202920d2c0170062425c389870706d61da41df80eb02fe23ec220813b02ca05c4130806d0822109c84b81350c1e01dc0cc81dd03ea1eec3df88b11142210c3ea822903d609940cf81a501c636346c88d931b2a165c23480c51b0909960ee9097026a01ec3ae819b229603841aa81331bf613146fe4229a12e04d403d875d217206740cf80e1034907d603b87cd014a38640628dd6834b07743dd87bf116222843f487d502620d546f98dcd225a17d20ccd0971b36368c0e980c5076202943dd88b10fd208040fd8dab0b32067c6d681eb217104ee075817f11f6110403b860f212e04d40048d511aaa44946a48d4d06aa07741d880a514461efc89f88a10faa4544076c0e3026100c6018801700f61d7407681e3033a00a48e1919481db00c48ea8017212e05fc38987070ed21dac07683bd06ca066447d9187232a0b3c09d801f22ba033c0d240ed8062005c84b817f0e0e1c441b788fb232a00a4016907d03d604ec0b884e11ff6005c018836f232a00a483e81eb0e0e425c388817f11f604ec00f80a902e213840e6807b0eba066c3b687690b8e03b46ea8da71c7238ec2cc84c516c20e9c5ea40ed80da10440cf82eb23aa425c90d8a490a5a0164076832d075a08a40c0807703ea42fa09dc03123aa00246ad8d53027619846b242299b9e19846ef40ed8d9208a40768dcf0cc23772076c18100ee07d40764229845238320fac291018e34fa076c0a50f7622c43f4884303fa47e42cc8e408063005c01890970e261c1c1b581e3217206cc84b871301da0d1a0f7c0091aad03b61da816b001235446a483550139017e70286611c6100c600b90970e261c1c1b5803100f61db43ae875b00be0d4417480ec80bf005c84b87130e0e0dac02f876903ea0ef40f74261808a09920f7c17f11f6425c0f78e2283eb00c4389816503ea09841a5426580f61db43ae919284c300c40238427203107be29681ef013907d601881650e260d2c3b4803102ca03543b5804706f207d448686f283eb1db4196832f01620b140e590b883df0d546f886611c01017e1768017212e1c4c383836b006201ec3b6875d0eb6017c1a880ed854600a40cd81cb231a059404bcda501da027202fc2ed002e425c389870706d600c406a87690ed6017c04b83bd064a0b3c8ae8043034b05dc0aec42b00d903b61aa8df4813b0ab458f409780621c4c0b2834a80bf005c84b87130e0e0dac01880d505da11240d2805f00ea05fc47d8769008e40642088097077a0cb419291a30d920a9471180ed01d604d42208da503ba029404e87bb000a22c404d884308d635e204bc031008e4064208844905da03540bf88fb212e01ec3b6875d0e2205940b8837909760cb419280eb23461b2415281cb0336094401580e107f6025c6fb8da71b1e38e47198355094a2cfa04bc1350882025a09ac05900b6367a04bc0ed0eda072c8918097013b02943dd87bf1162228442187d508d604c41aa8df8812f1db40e591231b5235a46cd8d81018e00ec04d405fa12e38246f88dcf229a3684705807700b60d5422a80c7014a1efc45087d50ff604c402d875b002647f4133403182fe23ec84b807b0012))) (q (ReplayFast.packedGroup 6 0x155c2d04d658aca123c25d4d63914a46126b0c84f10f617c438084a68a7715f429d4d478d06351a6afc48f097d3576128834a9ab719143014d5986f20d326abc74306c9355624684bc9aa715dc27685a09aa30fac2604d4f8f0a11c42e543cb8e2a1814301805507960fd26a6c48d09750d2619a83489a971d0c0a183649a93229c3a54d478d3e19a26a2c7850ee9350e2ee83149a831e2410b83bc97a70fac82345398aea14e2439cbd310e534fe35f8d3d915a1d22428c851095134ee1ef8611108934e63c387749a6f1bfc2f84129825212fa69ac5e10bbe00ba699c48f06b1085618c8dec840f085410380b29a630904624c12b0695311e8bd8748988b14542684bed845e0a725efc8a7111d2f660f883bc97a7229c3a44ba988ee02ca5c9c7890ee92e1e03b845d0f25051e03c8146965f0f1c20e840695db013c0474ac583520212524c5e3062923ee05d88fa946f15ac0e549c783d203dc0ca45c98a3a170e2e487710b8521ae042886b03f9267e07e819492af409c81e821e886b0354024843483330ec40e98198924307741aa8130922712542b1858306b1244607881e303660652486c257066e0d1a47fc3c709ba101a47ec0bd11f700fc044485f8d22217a21dc047087601b20c0c5eb030123ce314862d0e3523c603c81c891df15b43ba48cf87a60f4438d48c580ea0b7c86248c3837e023a40ac04b102923061e683f4876f0edc3ba46f1837e1dd42df86f108fd21fe067887e917f0cd41a248bd86521e1c1de48bb81ba487245cc621116f107c20448b588ae1e4a459c033082a018c458d1cb010d22a6025809091434364860489f8bba180a44ec2ed0649226e17686dd0651224622c88209117010c04746e98de21ba43ba487f809a21fa149c38b05be00c4402888700260a4a444c04b011d221e1c581d90311220e163839d0e2e0d1a43fc2c5012121f636286c310ef178c1ce487581de0522437c1fd10db021c435d11d0fd5217e2ee839c90bb1e543d948598d1e0e7242bc03103152096412810890a7035c810484b80660182420c59d03f920ee19f871a90731bac066847c8dd71bac3728774906f03440e0808e905f0f1c1fa482b805a0fda414d02d04ad209686c87c690471e4c86048218f2643ea40cc4a50215205e09991f5031520560dd80cd011d1fce06084190fe5204e34982ca902311c437e480f8d12154a406c3c7083e0fe2405c84308d1201e02680908fff033404847fd8f8e04223fdd09d01091fde0688090879b0f341e5871a8593013416480908feb076c3c947f38d9a116423547ef833e023a3f3c57f0ece167a3efc42d01050da606d847a86c30d8438683688f1f076c3c7418f80ae063a04dc07101351f761e790348fb3048480947d780ea471a3eac0c310251f4622b91f88f9b03948ed47cb80e24732076c1d101d91f0e0e890b68a5301c4294406580ae0192030c05700c1019e02b806680c7015c031406980ae01a22fbc71f0bed0626039818884bf016c12f408980e20222147c075051d062e039818a810b01c4042444780ee111a131c05b04c5099e02d826682670164099413980b204e2098c0590261111603b8444810f01c404344ad8e4212b2255c721095512a639084a8852701d4149474b8e3a1d2a3a7c71d0e9d129e39084a68f832b144e347bf872a3f522fcc71f0bf117c638f85f08be71c7c2f947bd9152221a3ddc8a910ad1ede454887c8aa722e42a947b19172203a3cbc8b90fcd14ce45085328f2b22843e5479391624242296c8b10a591e3645888388ef320ac414476790ee21d2382c87710b11afe43b88528d43226c444467f913621fa2a5c8c50a9519f6462888a8cf723144414679904a21ba33bc82510bd198e412884a8cbb209441b465b912221aa32cc89110b9195e44887ee8c2322cc417460f91661fd22c5c8c10ecd15fe45f87668aa722dc3b34551916a1d9a2a7c8bd0ecd153645d87668a97227438240198f2e0062299c793003114b63c68018833302fc02b81988a57039c02c90d08a4f01f446144d18efe413a229c0d71ff1113e06d901c812b01e404a409180f20242224c07f089d110e3ad8678854701f4151429b80fa0a6a14ec07d05390a7e03e829e888301f47f742a180fa0a821d5c75d0a990e763ad867c87131d742a7435b8eba15421acc75d0a95023e03c808e811b01e4046409380f2024a1abc75b0cf50d463ad867e862b1d6c33b430f80f63f7a0cbc07b032d065603d8194833701ec0cd43098eba154a182c43f002d0ace39c9054855b0f3c2034291808e4062146c0d721d500260048d6484cb00246af426180123572123c0091ab508a60048d5883eb00246a941a58012351a0cec7ed03f506668e78060831f167420c921e830317a4017415d8e761d4209dc0ab0d8904de40488a10faa04d60ec805b06aa4722075c1e70b2102961588246812f15dc576405f904a2102018c8b10fb9005e0528e23002e425c05280eb03c605fc389870706ca23ec01891d50eba01ec0ce802904de0bcc02f4031802e1c4c3839097014a0d943b480310776025a075c017006202943898707212e0d943b483bb012e03ac8ea818e81d7005c01880a503de09840bf87130e0e425c1b288fb0ed20eec03d876d0eba1dac0758441012e475409a907d033602c405481eb04de01b411682cb0122) (q (ReplayFast.packedGroup 6 0x3a2473e50a18ca619442ed860884b701c401980870f661ebc89c90e70f26018412d813090bb06a442e4e5f8e4a1df22c6c5470b19397628083f49cab15943ba4e539caa397c72981a31cb9395672a8e57034e399272ac1a90342395242ec08710ba042a84cc68f0891425e34a8602a12b0f7c30887a49c8b1a347225093863e0f021bac73d06ea3a8a848c6990ee9423624284a6a10f0c2c1d94e8784ee09e474350858c220f72841cea30e1a1e0c1de816320d53a2613b8e88a0fb0afc192506d8ace1dd27a6c27b04f23d32834c69904a241666b68344a0ab1a64305504f8e2a1c6411f50478ace072a81dc455088a0f74811c8311079408605586c68a8b151483d4daf846e09ba3f2c38b05561f940c48005002636ba3f2c7e50fc647c43da87d7000e02126d7c2d51b5d40762a390408df70b7413346f78dee1dbc37d50198372361a40bc1d701ce068440b50178e3619be33783d70891404e3a1871aa01712441fb50018ba217c22e3c56b0b8d3ffe1b7907491531dcc0e388a9038939362ed8e4c9adf181430180551add3ff62ee829508853fee19c811906953fe62ab85750a693fc61f383ef005d3fbe3468395048a0c0415e4fdf8a2635927edc04f012921de03f807d10ed3f5e1dd8fd585ee1b427cfc5210c993b863548614912f1edc44b4ed784ba3dc275ac7391d471e0c3a94e9f8f0614643aa4e519f023b341558f8c9c9f02bc03f807d0e121ce47184e4d8c76180a725c787077539263028e478e2e0d12722c2450bf137c61bc87831be1390e39c87529c831c641a34e3f9b56168271ec5051bd938ee39484e9188d38e610e83c09c6f1e241bc8d9089571c041a68103095538d634a87749c6707c40bb4e31873a0d4434786c49c531ad437a4e238aa63886452874e9c3f3b8476b81a31d4538762ad892c9bff01e403e86991bfd386e28784b89c3301e403e831f1c09385e03c807b0ada04ac0e44e118e561d2a707c56909fa3532706cedd03463a7a6fbc0ad00fe01ec6fb858f0711382e38e9190926701fc03e86870d1a24ca704c487095119a614586689c0f01fc03d8565091e0d6a702c6970599380e2a7867f0be1380616680af014e0cb26ffc251059d21f643e8356926724ec42f8932920b1c5c1a5414f8ee2053a47bc905074e23da6fec291078137ee113852c9bf315d429b4df780fe01ec24a835a9be700cc03191cb0a5137c610883bc9bdf01e403d856b0426071a3d0c7a1095137b639d87549bd702bc05383289bd31e7c2a7485190a215326b5cd6b094d379638e8c469bc7069c75a4de185de08d41384ddf9bba08b48ca8741066a0d1c0a583649bbb0bac6eb4ddb809e02426ecc23b047a1c6a6ebc22d04e116be2d7858e88ff037423f48b7878e22da6eac0d9076a0c926e9c07708b61e4a6e8c0cf058202426e7c0d91b9b079c0594dcb9f3e10547d54dc98dde11f26e3c2e9057e3716117829a9b871a246cc4dc18ba23fb26dfc5f91b7b3fac3a54dbb892e136c1e9871a9b732f7c3334db78da21e7c4554db5a2fe14da33bc4fb0cee1eb26d9c033010d36c629884449b5f0aac04291a9237d36b60eb80e7031136ae3b3857e9033010440c4da98ace07223e4c417094a018c3e4810a9b4f03f483d4da580b243926d1c055005d36862f28d9f8e821c6a6cec0ab0d85366e26a8d9783d203dc0a44bd9899a1032197c2eb06510c9e19780ab064d0d4e386835320d526ae3b28a330aee21344cecfe30ef91d7e28f903c870315dc5ec838086a7267439e873b0e461c341be8d93024a0d14120835313560e3c1c983911372263c4dd897906661214128875f138126ae44282410ec60e5c1cc8b05153e09445168b9904ba173c6cc88790cf6185a1c0c76509ca41b21a9c70d06fa0d14092899d02061cec3b287230f060e041cc839306a626ac6cb8aa509ca15dc519884f077a21c40f885a09b2f1c8c39d899d06fa049438683450f060e041cc839306a626ac120873d0e720924128827307760bdc18f878302061d8c1de81631b2e36645898bd709ca3db412e8a349b33173c2f94d978eca1d8c440887b0d7e22545198bdb0d4a1b42519c48509ca12a24d5c2410ec62f1455182510aee2f2c2e785f310f23f8c3be86a507760c7c5e7435387020e4c3c1837d024a0d4c6c88bc886a71c8c39e899d06fa1c341a2878307020e4c1cc8d9714661ce439d835317aa08744d54a339b222c421a9c485049209cc128824106fa26ac10e814b14662fac12e875f06a63bda6cbc7831b222aa24d5c78307790e063c1837d07020ef24cbc6150cf621e21c0c1250e1a364c4ce81030e761d940f8821d0702269c4d289ab090a13942bb906909510e0638681251b261cf41c083a713290e06386837d068a364c39e873b0e460e041d38996870312141c88241074e25d4128899b07021d7e3b1875f1b2b173c855499d8e7a1ce43868d950726364c1d3899c919b1d9c4664d958e722ef26c9c37d22e9364610e83bc9b1f1e0c3ba4d8d8ad21dd26c5c5690971362624a83aa9b0f03c40ca4d858e1a41aa6c1c1f11b031e0c6bb4d7f89721c543014d7d891e12e26bdc68f0ee935e61e784089aef0dec1de4d758efe1dd21fec6950df90fce1f9802107f935ce2a7879f0da535c60278d6f87920fd26b6c7170c1135ae35f857e9ad31e043ba4d678aea) (ReplayFast.packedGroup 6 0x52c8044cc9984213dc6004c6396aa13d459c4c599992454462c8c62999333249258d029993332467284ef18b5492e27484f518cd340e63a84e71a05318e66984eb18c523c603d88f0a493083c0e580cb02e9491e3958729164549162ab8b42a4870ba414e50af821642bc0fe52418792112291fc69f1cbd489691286870d062b7a91ed23d1a2e1a1c57d523d8d061a2c57c523b998a1a1c57052398d0e1a0c54d52378ada047c28b84c0a46b15dc61352318d2a35d2917cdb7230948b635286cea45715dc276899ca45314848124827904e0eca912d2251985489e2af89dea14f0f2485352258d162b7290fc557194906b62af81aca43b13b427b8c6aa34b15d48d2521b9952155c659521996ea0e8c61c52178e82179c38d52158afa15d468152139822155c60752118aae25c24dfc9bd0aae26fa67ec57d19f93fae7f58748a41f014c1fb488f911e477a906c6950bb618dc301520b93c6157c65952098a2e12ea903ccab0abe276a902cc110abe26da901c565091e015402884bea3cb1a548f251678d2e459a872c6f321ca1bda824d0490e9d36f63428dbd20014806346855299f7121467d51ff8d521cb43be51fd848a3fb28fdc5590aba327a8fcc73b0e3547de23885c8a3eb14843ac51f38aee1df28f8c5cf0e4e3fb28eed1dd0df947be8f786fc82bb14340ae4d6b8e4235aa8f6c743028613828f5c63d0ea547a60268094a3cb1dfc32186f2a3c713a42798cfca3ab1a148ea51df8baa1aa433251db81ba0c928ecc4710de5475e65b868d15b947563438ad8a3a31824302864507e9473e8e789d30abe32128e7c55d0ac227628e6c04d011d472e17b82caa393034404751c79fd61d3a710c68513b535866b08e20a387176c31b8604a383347c2728d069c7f15dc71f51bf879e11228d9c3a316a527d627489f4a36313a467f51af8ba21a14817d02f0be546a6466859e90e721cc2d051a58aee33d28d1c4f709de33fa623c729188d468617482a2a33705fc0e35193840602ca440c6bf11010f5e1eb83c90c05464611e822f0c09463e8c18fa79f4e23228c6c1e901ee065a8c4c0db0901223e3928d49111d06c60fc81b08fb718e43ed51838e5a1a943be517f9b861b4413b861498f71a7c3548c7a9aef08246bb4c5989da13dc62c5179890e3fe282bc4871ff21c9482b517389321c6a6e5cdcb1d19415e82b874a90eb21d40bd4dc18d0a3702335c5d50d5219aa8b7c5770b4145b61cf8bf48f771eec263504587b64112888d11118f945ae27884e518d545a60f180b2a2cf0c7c87b4d638aa6358a8b2c1f91b55162e344858aa2c717448ad515f8e4a382a8aec4f109e631fa6b9c30b1ae5456e3928feca2b30ba41964d4785e21bda5efcbdf1a8d06b60fc81aca2af13ac667515585e21bd28a9c23505de0a8a8a8c4f109e61394637514f83c6087a8a6c6830d0a34728a5c2f10d85311e2768c468fcb0b643f2486b817221aa462c1d91189063e061818ea2630104898507f818641fa862c0c5218942f605c90bca1671cb4859503b878a40ea8a4c0bf03f926ae39789aaa25b036489650b9807a42e28a2c0bd010d372606e8dc88b5f079c2d74ac580762b1229dc4890a7514e62ab853890231e1440848b3817a22ca3ebc2df0fad1f4606387d08f9700cc3e54e1b8ad2386a87ac45521e916360f5858ca1bf07ac86950c38076430a849c78721253ff63498ffc9d3f0dfc74f432f81aa0cba519c55d1465230e06688c281db01640764529816e14a280fc781203d350e3488d428a8b07ac2a2461d8c3a437a71ec7811c79450608e8ffe906f012c41b444185de110289fc2f101652cbe2668b2e91d744fc474869111d544fe34c869312c544de27f84b8a26b09143468d98a2670bac13a5131894a0432896c3b5043d44ae1168272a25317743488604a24f1c641b35125806a066243ac87502f9448e06880928df7089c37d4ead8ab23ab2890cfa91f7a19847c0511fa23e44843448cb6a243330c88fc6830d0a32e2756c56113ad378e7568de31e2544662b484baa22f037406c85c2a22b1d0c3a0840aa2271a246e185f30ba232f2888c6a50d3e31e2887c0d5065944261ed8a4c912f225c368454581fe151283fc4190b3a11ba21cc043087241fa883c0cb111544161178256a207123c1d550ff83d6361a87ec71b079a43ee2f3802e933b1c944ce50f9878e101a87bc7870df143d61e28444a1e7188420450f18ce61122293c2350a4d43be07f854920f543b63bf90eb86fa1d4a872c3250d2e0cb2871c56b060b1e1418250e1806a030403049978b9e370c3528996a1bf1c243878715046e43761758270a18b06a486250db836a065a253c559090e129a85ec03b217936ae6d585a4a1a7151c0cb50d183a203146d24fbb8f0e0efa75ec07100ee3af2756c1a903423ab27d3c8a723093dfe7dd8fa70cc23dfa2ddc5bb0b6a1dd2867c10302f143268038d6507e9431615880849a7b131c3828d3ca18706a405c8086a1831d0c1b550bf8f2a1f8285ec1a910dd217601d80b910b942e615880888fb7176c30146798b0219e43ed50b782de072a3cec79d08d942ce352861284b702fc12d50ab8e521d2212dc0e704b50c1634b8774848f0c141234e098ab238224cec749133a228a854c8a5109e12b212dc1a304b5428e2e886850be53a262ed86049cfb)))) (q (q (ReplayFast.packedGroup 6 0x25c90686950bbe180c96b875d0ace1dd436c92e709361d743328c59180a19a45f7888f25c119a619a90128ccb126c965914116623d342b892c1087e4b8c8c288a5111a19a454f8b9b173a175434386648cd34614452888d074e49645968669151d4b2e24d91412596197c447c571258210fc1d1839f24b22c5c4478b14a5cf112c6a152d7a4361a5404b920d25ae4b9a7f2d2e11f2b1dec7f24f3d9e7a0ec47ca52e7804200ac3fb809101520334067902120f61be43b8811d03894b5e016921b0042025c906809101560a6c95ecd7910bd48d65928575164d3f9639291851fca4b6290dd21b0e2e09449414cfb8ace33ea90dc695012e4af28e9c13d02e933ee24e819308920d6a669ccd319f633725eec19107552cd659a8b3909e62cf2591c47b0df91c8e5208575147d025e34a92f1238618dc04b878504a24bfc8e94097a5e21a548e1804f00f24b9c04b82a525fe4bc42ed86370d2a470c027807909c64c542b683e9096a12bc6ed80a9019e1bdc37e869b0d6a1da492087ff02fe4b5c017930503261c6c6cf87230e7e2c8c90d8bdd185a36d461c4b238e92228c7f192d9242648d45914097a5e21a548e1804f00f2025c973d2e707d2093408b52e59fea4c149724097a5e2176c31b86952386013c03c84e3262a15b41f484b5095e4c6497f8ddb0152033c37b86fd0d361ad43b492410ffe4b5c017930503261c6c6cf87230e7e4c0c3a488a31fc6267496c809715794b5e014823120f643f497a92d6a6334c64978531b8e824bec38d53198d2a09448e15317a5962cc298ad2f10a461cfc2ed8d71009e01e400b83c709964c1438d51d38dfa47748e952e5822a0d1a583c39f160d2e2e1d38b8aa59300d40314e6f8ae24b04737511b878e4c12143ca2d050d3d3697092e49cdf4b2488d427784ee39bc7a68f40a5af123c9604bef980a0e7c61292d717dd4c4e27b8ba4984b30941cf8bd0a6232f1c1cf8c1e86cf0d9c07d871aa61f4bec1b1530d8e8645ca985c39d0d6e0a6a984c6050e2e177c2f0834b260f04540175305866e0ce40175303a5962b1a980c71d1c454bee19d92faa5ff013c3fb52fd83da05ea945d28b15853a1624a92c084ef09dc74252f58b12123c97a4fcd9f9e1dec7e652fb867a00ba97cc6c70ded28b61d183a714594bde1798270a5eb16242b3835b0322163a598cba1074e2cc2979c57125814bc697383e920ce102a977d2ef180a4b9460d52efa5c24b2a61ecc3d0d5230ea976c3e9023e4ba2975c15706c12f761cf8bdc8cbf26741cf865ea5d33fec1a58337005d4b9e027882ea5cb2674971d2e5074e4b8a972cb2d0d522caa971cb9d0d522e6a970d18511460e7c1d18fe3162e47fc58a427784fa09dc73b52df82560d3296ece8f1f1a4b6e13d8f7089331d0c24c833d0e3548d63be83a724694b66969877c822f15b47ee802f022e12ea6a2c56b1a894b5e2788bb08407072c0e4820320f54b5612882d0a5a70e8c1cf8b110aea2c3a83bc74320ed332608e834c96ff2dfc5ae4c3f89e62c2a602cc05181230942788c3e980b332427a84f318094b4610985c2a2374b343a788a5109e129c88d52cf89ea2e9a742cf611e9a3a12966cb21074e2e425eecbdd17d14b2e1d18b4ea5931d3c1d188a5073e213c58584a7161d2c8e5918db516494b1e07980f50e354aae39292aaa16f15b485b84baa58b079c2c75193841e464a961d07b03852f766da8bdca583159c1ac5235a46a2e5a95fc49d07554af612886089f4f3e9c72f4805900a1fa295dc56b172541463c2856b0426414408e834b100e072a95cd2b909ea13a463552b998be13bc6674c01980213bc60e52b78e7e18d295acd9702e93d5e38584b89eab1b343ce4f479e8e3d543308f56a567156465252b18e8218d2957c69f1b6e1d3a956c51d1a9d21864308550a5571cbc3988b68a553379c42250798e721e0428d90789b6b1cbc2be84891b6a1df2953cca90ab2323a669c4870912334a952c56d0975199e2ea8666a54713b46654c478e3a311a87dc73f0e3617962f290faa543485c017529f8e5647f294ec02d04ad43f639f90fca3fb174434291fca537031c41051c7a38e17ca571c4ed09e62b8a3fec52d0ff94a660d983b8a52f46ac23452958f1a1eba3d0c7a10e9d066613d81988cb70ebc32d858089a3148426852938f6e370a8f5c77f0e7a0dc48f5529186161b42947c5090ead33e62ba857719f14a368f08de721e9025e2ba8096a46b15d491a528b8d522b02944c5d10ccd4a1e12e8614a3af00b424f51d5a3aa475a942c8cf081d46be38f91ae910322042fc5283823a0d2a940c4971fe9454634586a522a149fe1838303147d49f61bc9174a4f7191c937527986061b4293bc4970e3549d634f922ea4e70dc483a486190c214da938c12704aa0d2a937c52106fe409a936c577230549ae1858a18a4d31ffc02781c8a4cf3fc43015265860e1b42931c3ef0c0d465e2a991969ab71a546ad5261845e490a92fc52d105a0f7a92ec5db0c0d496e34a91c2a49f1a5430551fba3f6493a92ccb4b24af1a1c549525599161a1c56847ff838a1ffc0e450c182864302929c69f0d9d494600f802d07e9493e64285571905367e2ed8d9ea49b32943438ad49bf3121c6fc524b995e1a1c56b4db99b721d2a8a8c303245d340e18182b696ff2dfc2788b3c99cb) (q (ReplayFast.packedGroup 6 0x4afe2899118a57b0bb46e7528b83f2157c2d051efa3de1bca93bc2d1059e0c5c151524d81621b0a8f6d2fb2619470e0a191ed0e32355a080c70b0e1a04027c5c0cb01212dfe2ef83e90c051f9605d87e48ddb182c30285df07e917ee0e18d9702e50c6638b870906c9098686587a4822f09845bf4097812e045c1288dff063217ec3768c6387e24bb22fdc56d0d2a045c12891c3012e0b4463186dd063217ec5968f8b1801092e2f0824b0c0948d619e907aa36b40fc00b46ed8d2a0b3c18c86ed0c0a46442ee8c008ddb1a54167807d05a217ec3768b2d236a1dd28e8c5e1165945e613c8f6c86331a5416782d10c120c642f085dd054541463a1927698030b3c168831905451f9e2bb87e69757095497241b7866a368208bc117036e138c92c869517563004602914107462dfa5d5c1b709c61a545d58c019a8a1c4c8284bab836e4964602839f175523c660084e909ea300a32fc5831b11171e0368174836f171c34a81b71a8a1d7481f8695002e35122e3c1b70d2a1d6c6a241b78cbe045e34a81b7025623c42e39125012e072c1f892ed049a4b940b78116a2e7124c7fa512587d23e5624884be9e9b1a1c5df4e6f8d6a110a711c687182d37e639f91729ae30cd498b465fa4b2197c9694c639bf2177c3024b31991e15746594b2d8d2a318a32fc11d1c46025c0db865f1f2a2cb46b888f10392072c737802b20862cc2737c1e323a215c44ce869b06d21bda6b8c6951ae12cb634a8b2d0c09388e08e8097036e45e473792590c6e3e5447881c90396078c8a08f4d0ae247440158cfb23f6388c89251d1a0f63fd424d92c09cdf45e431b8f9524b21a5494187190e2e0cd43048f4d07b239ba8bcc6371af13e5634a85dd1f2a18dc35a820ea1fb01fc8e84f958bba1a547ca86051ade223a7cac695036e1d6c3ba86d91f1735e46a14f2b87460e7c5464d638aba169232fc1b724b2025c34a865f1ac6005c3ba86ed1d1a3cac90691c320860f1c7fa4f2b8f223cac1e58017081200ac2ef907b258215c42c786691e993cae08e81c89d1b029c05783249bf31814305871724e20fd26b1c6951ac635c622485df1add358e34a86ed0eea1d7481f4c3da56e0ab25f7c193257d197e0db865e966b0ba417684429647177434a91c30d6a1c8e6e384428cbf17743ad86950eea1bb4370820f9ade350a0dec2e9053506de2b6856b036e49645f741b7836e496496941b78cbe15ac3b88695036e06f431b8b2301b61bf20ded2590ee215542b3856d0ad62cd40db86950cbe45047a68f950e9e229443191791e9a083c23d86f90d3630f42988c0e836f15ac59a865f036e06f492c85670aaa1dc434a82f725c6414c8ee863722823d346b182411f2a1c8a6b1c71d03e20d340b78f2a966b15b42b38d712082223a32fd2590ad615b45f7925925a63a3412a8b350ad615b42b3876d0ee2025c34a865f241a18dc82183f507962c8c01380a9223641ec87e81c30a460d0c7da465f8d2a15ac59a92bd24b21d3c4518fe30ace1554392865f25ae3e2c4ce4c3d933a4b3491a83a7181e37e45cb465f8ad6159c2aa87710d361be42308c3d0ef6197a61ec74f115a1d9c38e928b187a167c2ba924d1ac62e5295ece8d049a2cd42b587710d2a1774714888f258619cc95e52d7a2824b62961c6f9088611ec055829aa2f33044607917918153a362b692590d2a470c74692c30ada15ac5f7cc0517de0e8c8a08260a5874b0c969d141262d4b0e8a092c29f174b4c7c58b96a5a715d460752c38ad6159c7a692d3246a303c1d38575172d486e02a86029c531a5431b8e289fcb0c041414b358ace496404b8791166a45d408e833925852cd692c879125ae159c2b6921b0ad6025c1a181c320f6410c906914104820bdc59a479181621e4259ad2ef0e463f94659857516693e2e9258f8a8e47306c91a8723237a09741d38b9aa5af025c92c92e7064a02a496b52e7812e02c496bc11d0ace070c6d3834aa437486c96b52e381ba11ea970d02111394b5e2ee86950c12181436e92cba00e350a8a2c03f22894a0611782a0a4b308449194d638722358a795c6dd1e564492919c78722e1388e38e8575249a2edc56a83911c45486e6e386950bba223c22186dd1add47461e4802ea24b492c7c58bb89e571d3c45687670b4215d43bd924d176e3cac1c28e22a0270de46644baba0262eac27a8bc8a02713cc9894f8b8e3a388c1c88ad69d1b159c6b8c6950bba35c480386089ae3350c34a85dd2616318e00f802d23a12cd65f483a716e9003e099800f0f252b2e07181328e230c7c1684097812e1e1c56586950ada04ac3ba87110e2612fc938834b0c02094404887f7019e1bf2565c09715960844128804d16692f66389927c966b1e1c04880cf077d2b2e04b8acb03823562565c6950f0e1dd438786091ae2005a332d233002d06961ea844c812f01e434a8097034a15b409585c7897e1c5424884931fea1822130cc6309ee2cd2114c669261a4a020face8d1f1609ec7b641a5812e48348a38695243619943c28d450eb61c3c389860924e209343fb82a103ea06941a181ee834b0984114875b034a171c1328413094a2e9462f828b1595171e1098bd90b8d3c6e05485909e273c6c1d88f12973b09ec89246658cca025c598d20d08112cb638b9282911f177434a8d43073a08bc9854665a436) (ReplayFast.packedGroup 6 0x1a4c16853f983aa374a297c2ed0a5d4c8e2a3844c84bf03f407f93f6800f09ec991800704bd4fde31586330e354fd62929040903f075440f53f3884a101a9f8c45905ce4402991c27b26454fbe05f8062a16b42d403453ed8bc619cc31a435d81820d729f5c569097d4fa606c8184a7cf11541e284468b5f13342d7509f87620802032d09f00c9207e22b881e801f211c42190e7001d4f96216862708114f8e0e982d90f254f861e68da2a73b10849e84eab891a4e7270fceab1c3d2cae5958b29074e2e62595c3a316270e7c5894b1596560e8c58a53df89a6132c38d4f2b9e562a3c1d38a9ea7bb4c5c61fd3dd073e2c441d18c3ea7bb4b342798b27964e0e9c5cb53db89be1c6a0a0c14102f12f762b38bdc965b00b411c8b2d07f51e6607187989be701541fd4845816e37ca235c46b108a379c2235165872e45929ecc739269b1ad49a653d79ea63dc413c8e8ea7ab44cc11a8e6ea7a7082c2e14b11873e0e8c5884b0787462c1a61ac68f166a1adc37a41ab83563fba58ac39f1629062607387b30f5e1ed487380310cae14ac61a8188a7a3012403653cf9ade0fca29ec53d200d4f362b08c889b5315ac10992ac86930dbc1a4494f80fe01f442c494780f201ec6d44945928a13a4279894e928b251427689469d4b121427484a89b1b1e146c64de39bc63a92497c5690a1e3542496c92f0aae24b29e5c50f22314a3e1be928ea7931c848cb4f0d8eba158c3ba4edd8d2621da769c07900fa3812706ce0d1da53abe7578f0d034e3b729e3c5bb0df93ac60d38eb0a78b37fc74651658abe4592872c56306b539fe05780a721c938c6057807f00fa38c273ace750cc239fa9e1c1a303f90fde013801b07ed4f0625a83f8a77f02bc36182b30d8d4ef634f930ca7771c341a250018d2e35d27f5cfeb20014ee62af855d13d54ede9db855b0ab226929dbc9a90ac22f1a4dfc9bf0abe156c617521fa43e32ba9dac07d00fe217a9d9c2cf2763033c04753af8732157c2a953ad8d121b42281c5030b0617029d5c21d0a45098e07181df0265088e111827904c536fe3448dbe8a6f0e1429b53a981a211f29d3d11d21854e960ee8acaa5cb030c97253a3a57a1bca9d0c4750df94e7e8a38174a73b138427f8408a7374adc2018652a7331a4c943c5e308851cd639a92869b730f5c2244d498baa1a746dc481d9a9220728e5c28523954e5e12290a2a72b13341565393a58e00ba415c01f10554e460258094a71f0cdc1a251ed8d3209447444f658d3218127a2d1ed005d39f624a81a49ce73d1473e8e729e8b3d1413d82791ea13d167a2827d1ec9398e0eb81cf1cc54e362cd81fea717015c06082d5075d39563ae8e54a71315d472f50af81c607448575023878a111c81183de9f17010c7c55095809a1fda788c6650792005a737c5e31cdd3aae84a8f111d554e1e2b684bea26f123489b53758d6a292284ac1a91d553aa60d481a11d513c6603a80731e312cae5cd83a716553b9601c83c5212a3b7e05b80649dab0bc41514eb38e4215842a94ea19d663a82752cea51db6068c7724eb39daa068c76f4eab9d6606847554f11834e3c421aec03726e909d601b8062846f09d4138835d046d4e160198084a707039c099538181ce062a9bfc6bb0532110a9becdd905354dee3ca810ea6f31d1c32953778a2617129bac27d00c14dce20d90f8a6e300cc031536f8cba1ee29b6c6990c0521060638840a6d7176c31c8604846b08d4177826ea6d30354175832ca6cf0f3c2075365831a4d8e19a836d00a20d1a30ec61d1bba1822993c691264d4d8634b82caa6bf0bcc13a535d88aa11aa282c7810a094a3e39d928ea6b74c140178111068d47d61be877f23e91e8624284e90f414d6619a8d4aa6af049428b84bca6ab04ac83a53538e4e1aa43be53518e321c34270534f825635927ebc6a51b3221ec5f5c8951fad2dde5f583a716ed232e465922ea69b178c31a534b84b20d8a9a4c44b06b14d1e1b69074a68b09444a853438ab64d061c98552a67f0db445f533d8d3e1c942ea918511561a84309533b8d3e0efc17b922e9f770c7c7dd533980aa43f26a5c36f1a9545fe274917f0e9d4cde0f18194a66b08dc1395333806a03940d080bf03160984031533183be1314565532f883623fa14fc0e5039e062a11ec29f053608f418a532d8b3207548a4532b81ee437a3e4c0350f914ca625283dca29719cc8a553278bba110a881c56522054c961aa8f6ca6470304032448b81c6122c2645321887e0c528e2c183238948262b6811f24114c7e28b8d64a63b02fc0fd913b00c54c661f58d5a90e715742798872a62b145c98153138d2e1e1c18f86f4a2ff2294427908c91970bdc1dd47bd8b9e1a2446388c9119621ec3de879f22fd4c36181868b245d4c0e1f58d7ca5eb0fac72652f19bb20a8a977c63125ed06b61cb81ac9aef1e0c6bb49978e5a265a862c03b2189141639d85049cdf1a3c73752898d0a4a22800c685200142e605d90b89b9310946e44ac581722b1232fc5630cbd2fbe2b38bee84971a641254d7d8aca35f212dc05904b51e6602c8798a5db1e246c846f181a21bc2441c2bf11051e3e039878ea5cf074456552e5882a00e403152e3808e41ba900c71f24014b6638f8552862f0c7418b80b28a0b14143a852d780a60fd2969c14906720d1a961c2410bf1))) (q (ReplayFast.packedGroup 6 0xfcc7ce483fa1c23eac01a930507860ce426a8d9b079e05240ab8f211f4a07b479b80e51f5a06843eb8109002220fa870c41722363e72087ceeb054a10449bd8e8b006a4384087810d033e038c0728eff138e3c82870c2a508224dec74580350f2a00443d987a9298e3cdc8708ecb016e02140cf81a7266e3c82870c2a508224dec74582c51f12531487054c780221ea43ca87b3054a10449bd8e8b006a02fc56280611d960b14a628f88a6f7451ca5a8ecb1e6e2b140d4803b26f61ecaa62c27b1f5e3dac3138272a98701d416a9100a983037424042538d321914129824b1fe152fe38687170c6952f665d868d15c152ee36e9326a9730a5c11f54b789e63822a5ac0d301053a2631d8e88a2cb11948b2425384a6180aa59c68522bd52c63448bba8d771aec52442539a6a094c30552678496499aa02c05528092216442839f074e263a425c0b7109544be22e912e9b1712346c5409b88aa026aa57c4f3172152b65dc855f134552ae05c8088a9532ecc2798bb8a94f322c3418c8ca94b1c5c19e92669713297c3448a6297072e0c3428b8885c70b8c16f8f5aa5e31c34389871925e151a6a34835a898f12242be84c6a947140428b8406974f0e7c5d34d3d8e5212242b98d3ca943306c1cf8bc2a93f1ca4244857d1a7952765a1949b8746303a091c113024600ba9e1c1cf2785499634592649dc31cb47705333839e4ccaa2bc03928ad52660e88138a3e71cbc8f9538b80ea4e2a3f2c1d90fc9523621194828a2315a428854538a2e523282dc78320b53ade2398eb6a8771e1ca29437786ee50ea6c7c75b1b1d517e34a945ea7b318f49ec46e381ba1b8a9bfc5e726fd4dc605b9370a6c30c7c9b04edf80663b7a14fc1a1053d1c4634b87109a671594699544d8366513244fc691113d4dd63479374a13707a484d530b81a22bb2975c16f25d538ee3908e3a86cf0cf41b352178d1e4c2a600c6971801096e0e8825aa16f047c85b4f958676485a638c3c71f293196632857718e119e633c8acaa92f03345765495883611ea837c05120dd4f0e05c93c2a707075c9c1549388b6166c87a92a90fa94e161559384a8fb0bc43398beca24f1c2c893541f8f0651f286ac3c721a9497e092941e9aa3145c6a848ef8d2e23ba30bc7370b9e097430b45d98b9e176492f53a184e237742f0860489171e1c19186950c8a4e820cec4850e5213cc2ae874910e6229445188ad109e21543b38ea5211a1324245859f0082074408480c70f2a0672a48c6411d69523e2479208a91b048c1f684bca917025c32748518e422142288c511097552261f284b890c3156c0c188609b6f36dc3a553038a1e4c0aa11c3d91c99416e39c905a8e6b1a942e7873499cb33946c552298c8248a2957c75d091e480c4144d2f8f0e508a681c68b1a0534b634192ae9a5734ac69686a91a5d34ae34f86a51a55521e1b7935b024241d2770c5d51dc1225e1818896a90b0e7418a82f10d894e8e9d186fca90716f41b453c180a64f02672c5c119ca1712a40c6430d2a1812a3fc371117d51f61bd947b868a1c343aa4229866a08a2a3cc11d02f94ff634893fca6df00fc1ee936f010d199e3548666a8ef14346f654759ea218d2855c4ed215551ce0f6858e90b3060442c5471866a1c6aa37c43708f151b63c38d7aa8d707440fe46d78dc21b5c3ba535f8c464d7a4bbd46b12f20e3c4bb546b872a0e444d04ab387320e4c5595469832a066c0f58358a213442452f5467919e101aa32c127022a1792884d10914b1518e34f9288a8c31914894545f8c8a1812a2ec4a5021d516e212847aa8b3116c2cc8580a8af105c996913b27dd36c607287c88faf116c6d841c7838e012c0e241c980a201340e44137844e04dc3eb4d8f8d26363aa2ac335254306dc95054538d2e3952a28cd3504a2505aa27c0f1032d472602591c8a89b03c40f18196a8970944a0ec773283a35b66b6834aa893127424d8ff4a88f1e146bd5445a60a199438d48a98d2e22a2a21c029003a095a44bc68b0d4a225c89a5441872637927bbcf771eb209e474e543f8d1e41049ba4d7b8eb635eaa1ec74b061646eaa1dc5210e7a1d5aa1cc7870d2e0c7c37e51b98e9646e414054378d6e02caa1ad305069550ce4828606a4c7176c31d9262a6c74d8c99f5431849e049c1a5542f86de22fa860c051008e05e2762c33521813b0e7c0838b1e49377e19a933f06da0eec1de8ddf06c53ade10d85c89b9b0e5c1c789a8855f01fc6e642a7855e3b1475b82a71d8550b63b783baa85733e468854298e820d92a13c70b0e320d92a12d2f70885508e18f83baa8431a5c23e541f8a023532a0ec3e907e212dc974541b867204546ae541987d612f438a8d5aa82f1a6430454158d364c9aa09c63f26254b0e386870b02564e1c1a583d925853f56349939905961a6c7ea5411872a4802a07c01d022a1ffa7bcc24f025a0d2a7a8c7170e120d8a7a4c45703c21e4a157cf491ef20abc7a84f4985620aac7a4540d8ee2072a371c2ed0dc60caaa05c7f70042112245ac0c7116950261759187268e0c92a03c0ab04dd5016300880c983b13b42798c1ca807104415654018b66163a9f0c33f27c141f6174907ca7ff08d48c382ce844737748c3863726c9019699f9132806f088c01b8064840b081403653fd8bba182284fc1d3213d22e61e388b8a7f7) (q (ReplayFast.packedGroup 6 0x366c0768591071613147e54a3da0a23d121c5c38b0fa642b45cd80e322623e3c51e8f3897373ba451e8ee287174e949c18ed882b308b40238347066a09bc057862e826f08b40238137029a0564731834701f20cd413788f726b602c42028148826f08141168e8b026e43748958de104e24bdc0588ef102be05948a08d871e0a0ee477c8ef31cca0e2c5cd86a5173d3bc609b8eed9ffe44aa732cef507623bea09bc22d008e3b3c13780af026e05ac0af83470c5f10049824137845a108476791871516011c13780af080637ec058862f0856109c319862b08024c143328d9b026e16440bb85c906fa4f74732462f85e618bc5c388989d17109c7454eeb861215ba767c741170d381688390971c0a0632745c205045a4bbc37b8ddd230e18cc5c34e659e161dec7844e63a25639860a68ffe9c4b01fc0db9486970f0dbc5c34d9b8eba366a6fdcfdd26ad366e38d849d893a126c01741b787aa06da12fc4010cca100412f802e813700ec04d40ed9e7603b47764d4993a6278c4ea8ead1c75349e27484f314e52a2e1bc83b8945b17248728590910f28b45114189a04a0ddc89540ed83e21f7c7838f2701c606840c48ecf1a923e441d880c503f61fb43f590e7219603b4443834f046a3e120c4c1a1017200ec6938189010a0ec415294091f21287e5458a1f060e292a6a4c2c52811349e0d080e5017200ec8584d0d9f1a3ef47da86cd0ff933ce9cc844899c71164366846e985b01e403d8ed11e52068c4684b87866a0d9251ec3b1147a30b492391b8934337740a694289243177435d9484917b1c9c6a440df8436037a41fc4770df11ff66718d271a1a13946794227844e0b741474261853e09847d647fb9cc639940e88e608feb1a4c2f5829708851f9685a81328fbf07740ec81d31de11f364f0855f1961081621693e50c4e00b410280ab04e117ee03e913e8a6701cc3fa452d898a4e0a21dc0a909010b1ea03806c826f01149c94135892a1382087cc8f0ac2278a05dc399154502367758135026e271c79080e500e641d41a6834711ee08c419c808d1f12467c6e391871d963dec7b5803b034e089c02d810f01760b1c745843b078600bc02a8f9d03ca052426a87c91f55079605880a903ca22f43c8443b81ca01cc3fe42c79dd604dc09a89c71e4201cc0729075069a0d1c47b808d1f12467c76581a7230e3dac6e38f7b044e016c087833904621c3438c8e25008e0a44971815b121a0f0c7d58ff10a5a3e7205dc0b90175043e01d82a5049e4c141e185330f66021456280bb816e3a2c0a98f36811b0d347758135026e271c79080e505b20764087808d1d9600ec0d380bb0fca3dec2208dc51ed60bc402d8fb102121f1c0188b8703164fd47d2410f869a04d409b8eeb021e271c79081d905ee03941638e8b02a63cdc1dc81a1018a0ec44d090b1071600ec7bd82c31d950b1e072803501821f340318f370f4a42b408481a71d96066606691cc826f04d421d8137019a47341a64137869a3bac765803b08763bfc071813503320a941a38339266e3c840d381371f1202ec3fd4137887604d40cc834706724cdc7909075054a3bfc16382bf27fe3dec09b8f6a83333bac765803b08763bfc071813503323e2406c94091ed624843e990ad0bf604220ccceeb1d9600ec77f8199088237147b580b106aa1f7c79081a701c6209429547df826a267c1a341999d963bac21d81351ef606642fdc1a71e424cdc07e834683330aac05d8eeb00763bfc07187fa811b04d40268199011910ee7758eff1e6e04d483a834d0bf63b2c6fd8fab087605ca2fdc03b03521f7a09aceeb033e41d409a834d1e6e20fc77f85fb1d9600ec3efc0b90fbd17ee41f85fb069a04d421d8176907f04d46cd883f0385366e09a8f37068e0ce4712834d0bf61c64386907511ee4b8c8a3815b24123eac6cd8f21038a1dc42b583bd0eaa3e2c16182c51ef63e241c583b1174252bc5cb4d9b87fe365a2fdc34d026a3cdc83a819f1dd63a2c01a80bf0fbe3bfc2fd8d9b02f91f7e0e980e3021242c43e383b121b23e2449091871ed504d63ef813483333bac71280ab019e03340658f891e6e3a2c01a90cf033e41d41a387190e1a36bc0cc8f6aa19f033479b8eeb01963a2c01a80cf1f1202d48708eff138e3c8407281a1039e433a870c0cd1e6e3bac0658e8b006a033c7c480b50152074477580e3068e267c79081a1219f0ec4858443b819610ec7d75047833e441a6fdd10709c604bc86747df81a60d343ef8fae8a5b01cc02091310f8e00c42968dfb044e3daa7d6c035017e018209ace8b026a3bac01a8347069a41d40cf88f70bf606d40ab8ecb1f563eb49b887a5215a51747ce880780aa446a09aceeb1d1600d483a819f1dfe038c40381091e421f1c86c80311bf604d47b54dfb846a221c7bd48079dd600d40cf80e302121e543d981b51d9602dc04345fba0ea23dc7758f2101ca01cc01a8057068e0ce41a68231033e04243e385fb016a02dc0608ecb1f12013416294091b8e00bc7b58f7b078637ea2fdceeb006a067c79080e5021200443d4907511ee01741a38339069a018c0878fad1f5613540a481570bf602a44034fad882e438402a8f9c907f411c84d410fa0ea0d341a383390822092408784a104a23bac41f8e8b02b63eac2528fac907f0d1c1a6824f20ea23dc41f8eea9f5b) (ReplayFast.packedGroup 6 0x4a62b6871925f60fb409445858ac6172c2e285851fcd3f7e1f281229fb715842ac89f89f9f1d0417694749f9b15746434fcb893a51527e2c3351ffe0dbc3ec83449f870e5c7594c5b892e43ea4e7c9cf18b627327d6cc4f13953396246856919c9362e27e8d8a99cb383c27e8ce49f3b1d742b18b9298b7273c2af8c5a9f2311848b34f8f872248027c4c44b0629319e63285750afa319a61ec235187938e63c48e3897470de46a04b8d96660e9c5d14b1da6822292583cb07171a2c727c2c56b042628dc0e29147213605d25c6cb07074e2e326ecc2ad14910a866ec82a09c071c7c7014f45919e40d279ec55f1c153ce602a8fdc90f30dbc79c467d90f219f49444c4f8ab6313a79dc12506913ce60929074897f12fc6bf84930922093c8084f338156406a798c2491fb93ca62b6812b1d4e1f7c88c805520153c9e47984089e270c9c7c64f0b8e52382a784c0cf01253c1e3468ac89e0b090485149cf8ac215744e74eff8052475a77dc3911c15025604a8fdb009a4ff277cc6511add3bd624e9349005d3bce14294149de304946b24eed8d1e1be2774c127260d3b8e06c91589db71e148ec4ed984d64ac2769c48510a1392612886991c910ff63c383fc9d831dec7b74d7f9afe0d2a757c12b18921c649c34ea78256312438c84ba9d3f1e1c71a4e8b886e3dc273fc103268d39f634984429cf70d2c38c91189ccb0c2c9d64e618ac6511a6afc5651abd39063c28e349c1b14942264e058a4a062a6bfc719097d353e09587de9a971a4c3ba4d3d8e4e1a0c34e8db69a1b145c638d0650e32312261fd3251e0130b60958e41270d2f4e2b0917e97371ce43aa4b038f0a11c437c45d98ad217022ebc5d70bb12b8e13e8e7a945b04947ef494787220e4c4c548558d022b948ea480787220e4c1d389748a03180432944c7918a1404271812520c61c6495f88070e1a3a7c1bc9075294631c43b88565077a07c41d392ab169e1d3c5a188ad0ece228c42a8d67098e2d82462c12506f241d447b81251ab2418c38c84bd00aa12ec1bc9065067235940cd88070e1a3a7c4628947005e0fa45168ae295df01544864ae5862a0e74178937c95c71dc432983bb1b8e3b0a516c0551a5e095a403c37925da418c38c880717721c3474f8bc3024a12fc2b284bd0a02138c5da8d3d176d201e1bc81251ab241d483188f7100d268654683991319251ea29935b07ca37ea462c33720c522661568d428a2b191c1f585150ea21dbc3b88d7e8fbf15b4260470b8e121c2c28a8bd28f1f145ca0c476ba58e12c48374665874e2a5a319c5e1045a1812315cae315de13a45724543808a01b224fc50727a50cbe1978e0c871701ec8b4432f9d5e06a40d08ea685df0c5493b42c78ac615a424f426f8a46081662c8fb4834b39f41564189822e0e8c602418788b2117c22e8fc2813708b4023809b058e01b40558dd7030e3b3a044c08908d9061e023809b045a3984163409b840a026a0acc543034904de03d8fe91b36513a04dc1370136057c0ac81650312061c11690dd25ee09c4895812f024a04741a08d4b022202c40ca826f084e4d9ca138a2d1a1a3eba137c09b045a10840c3912b02ca04dc0978319023a378486e80471c09061e023809b045a04440c38401005d061e04d804704de06340b28187068202bc76989a11131061e09b812f1d9e026c0b2815902be01742018189230e0ee40c3426f813610840b2815902be0174726920d04a21dbc19783c11736100c9068189030f090412c818682b3059c04dceed02b20de40ac809b17360df498b425f86020c2c58141c38e3e1c84675409b82b205c404d40ff88aa11a4044d1ab011103b603a807100ee3b0204dc62b008e03fc0c6838b026e08b4177825f0136038c0738eda813708140768047045a05640b5833f080219949fb86332082097c20192ef054a04dc04d819f03860b14161836f0b1209bc79e82d308ae3c4c3b580c9018e3cca3b5c0590f1e2314798409b825e1f7c02c91071da23f3c7778fc5017a0b9c04d4633893a251c6168f3e8c5705640b58047045a138c12f82ef0c6607142b6862a84bf01ec12f463382b208b42108205067e03b423084e3008e100433293f725de03fc0c691070c6613047ee87730ee201f40578e7f221e0b32319c4e305de0564315c36f187d03fe3a3815908420cfc0b58e4d04a21a043b587731f16072c31584c105de100c20093f70c6603fc1b793dc8c6737dca2440ffa39e127c07f8de312ee4c02315c17102b1151634b881085df03b42308159045a1084102833f02d6011c2e1900d25de18cc315840127ee15146a787730ee215ac72686f3220e06349b482ee9a9f10840768461080218ac319822d25de056419f816b008e353c2e581c526d21dbc726818d220e0bbe166807d05de0a8c6cd844d1491398e2878b9f8ad213025cdc137025e3b3a1c5c137025e3b3c1c548879fba12fa1c5c24104b201742019247110d03b60ac822d08420814023817106de0de41be826f244202bc17984031bf603b41c584710b1e28869ee8fcc871705641b7840306fa0de4120825900ba061e9558187262e0e2c443d1b9110d0e2e1cf83a3287a28820c3c187073e0e8c58c40ed808e08b4210820502b20dbc13780af026e04bc2019221230e0df41bc817100d60cfc0b5824104b20174319862b04be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7143ef8d9707e249242e34abda9b22af2a7dcdff04a2506c6ae8717066e3fc4a0b54f99d4a3032182c75d0ac60c12a7bc05122092bbe6168aeea9bf4c141a25459849a4a0a616cc2d1c2e0fa44f451a1859e46841684ee184ba3b82a28c3e926094b7e322809695df4b7c0958aef18594bc634b80ab0642472e97882ca9a7b472c69e544b88ca2b5aa12c38f072a2a829f1cab5275f0e445c75309a5e20d2a938cdff0d32181438b927092fb0e5c1ca897ca4e349c498442539bfe506c12953a1a84a264a4c6c397071e26324bac397072a25d29c6c687275d4e16a6f89d69ff73fec55b94170e2e3de28dcc5db23713f3e1758fce907f1e1441f4ce38192338a8d2c0b727092cb61168b2c84470c7c11148bd8d0622f25c0c0c71701318e63188619c2e218276cc64523493a9e70b8ea6953f381c54f45e78bce3b6224fc587093d1c2e323870a83871c740e150d780ae435a007c059001d2eae17593a085af0754a2c400785ae001a5c1c0c527c522d60ea88b4965b007c596403784f200da5c0c1d527192ae66ff944a956f37fca2849e99756049a4f2cb830d121a0c5c049b193d213cc27689e4817726c41c980ba936326941c8897c930f261c1cc839113612a8e1c98974930f2abc1c98986951f2a3c55b839117212a3e1ca838f1545263e4c78399151d26ee55c83991375318e70b8c6295872adc1cc89b8938b53dc5618399138953de1ca8397130d53cea798b8f072626daa7ac3a3161553ce1cb838f134553c634b8d8ca9df101498254ed88924392a75c05307f512c638d83cd09624b5a795cb2b1c371a34795454b87da386a251c71d0ba236f4251854a988331046748fc3141527be670855f13dd53a688d90faa40b53441d19204a9cf155c2af89f8a9cb53942b08559133153965a9855b1329538e34f8beaa9c352bc1d194cea797277c2ad8ca4a44f489c65743ed87da0f940918fdd27955026a04896b0732284a9c3d387135a0e64555538787220e4c4c15263a4c626b41cb8b9893672ac44d9839113112ac61c983991561498e1c78393138145ce34f91f2a1c3438452c486182563abc9c3825522e51226244857d10c1467612a926296fb2c644ed4b618f1246725aacb7d16c22d525bec4f309da2d425adcb7d09e62d6a6a4cead1a92156c64154dda9ba25baa6fc55713b153762ad8a5aa79b4f344ee54cb93be15846454d498eca3522a0cd4191919522610e817ca3c705f4077817aa34b0fac9274eb19fba3ac27abc12506953c3e211863526e63d5a758c5170976145ca44812299fb469467e4ccf89e613b46674b6189d22d82754c25304a22d6423ac11106950c8e23a83229d433a847548eb11e1d3f367e68de4a35b532c6434fcd8e561c9c5a44cdfa3c6337a5b1c72716c52de63438cbc96b31c5c19b833915833fc46ad4abf9f9a32aa4d7d1ad157e27024c2c9af130a0e4c55649af87320e444d74969a82a25b41ca896893872b044c2839513852b061cb8399158112565bc84f316b10d6624a91bf06b1536e6c38346a9b30e445cb54d787da0f949824cfb99f63fd2a6acb450aba2cfa093c345069a049c9824ee99dd20d2aa69cee9260a0d1a582cb05072a0e3c5464b05960a0e4454754d19326157c5a254cf981615844db54cd94ba157c4b754cb8ac2276aa64c3a7171d4c7e092931ea98f08240bd54c582424c12a57cb3f0ac2264aa51ca590ac225baa3ac1f9236d517659d868715212d8e394872b16c533962c18ce4a44348841655455819a0b32a24c56924bd45ce1268fdc9d4f15b409591251d4e45cc25d4c55a1ca3592564cac90d0e3152a1ec9e10ab6329aa14c0d1239950962ad8b42957f0e6455f4b198ab63282567ca9b07222c62566cacd18fa1a1c5674acd8d061a2c56654198ac22782a0ac399072e2852a04c393072225a2a03c4ef09ea332a9ffc78707760ef49f2c20920994e4e0b18169077912be2ff84aea6f703bc18c52ed9bc24bb29b4c04d00a2072a334c48d0bb619a29aac68b15b54b0696089c6a6931a645c95063a0c632b2992cc8d0aba32c2958cfdd25614c1e0159486a5ab1a6496a4dfb849a09546fd52678d32499a977c0b101520ca2976c27105d60b2a693c2eb01ba0ca2535cd2714d536766ce8480a563048c95f52ad8ab6328a376c60b0c0a1bb438b80531ab94a8e80286f689331d6c2ee8498992713cc2748c92a5133784a124d47853a0ba46a3524787d648da614c373184304fc1b04bc9978a13b45e446b98e821ae41368634983b307461484e9184127d6963817893d327d44f444af895e1c6a910d1cd059948762638522a4133fd42ef8228a3b30934a4351d78bc2048a8dcc5df081108de1758236a35b0e541cb8982a0c715746444fdf8d0a32f254fc5171aca3f7c6be497792ee418c1c98399153d46ae016802104ad45a610e92ac99fb33f46875159877a4d9489fc14b06c1446690e8c72a21f0cd48d650e5891e15941add46901e20d6a191c3230df943862ae8a5ca1bb02a42c750cf809e072a85ac68f0d6a1bca798cf791e6142c63ae848f0e35337e9518cde94d7299c2768a6a95530e5455450658f0a1dcc2d486f298d3163c0f5835a98bb31a42748c5ca0c70e5c4bb501b8f0a1dcc2da86f2a01b414c2e5500b8e4a155c2ba904a9fd303c40cd4fe786da4d520cec5770339) (ReplayFast.packedGroup 6 0x3e8c20a8fb0918b34042be942a91030de475a87831aee4e4c6c083bb068e0d346e390a10e320ce4083808d0c420ab42d783091efe33e4232857518c91ede79081a31d9519fe20a8f3486a7305c1a9867e86ab0bb436043538f6e0d541a988808f6f131c1aa835319e2342c27288c486a7131c82f8e3706a6348c68484e519dd0d4e937864720be131c1a986891252346a1a9c4e3283e0904937864706f248a43c183531a423f5c68d435386f2138c26389ef20ba507c120926f0c8e48a482f89290e3e0d4c2a687b7222524a667384e51a0922069ac888086ab0d546624927898e33c42b0885091032e2c5fe435586f249bc29092290c8e38dc1bc878320e651ec8958f6d098e27bc1bc87830eaa1c341a38e2720e6417c1de81f102963c041aa835316ca2dec4f28e3e8cff305c263867f110233c48ae88c59c6e3492440c4c720be38dc39bc73718d6317c2728c728e6f1cdc8b584e719fd1cde8ab8ce08cff041466245f19c6e148a082c1050a322312082c78306f204148138ea30e1a4e4c1a34105a0be041421dd05b0819041682f878306f2147c4f78105087631cc6358c5f18fa31dc34485d7020649cc5d683a71675175e242838110a110ee3c1869d020a147c4f7905f06f219fc1a3834d06720904083808d1986119467f8ce11a361a241ed88812089041e21d828d029246240b941058a3e27bc82f878306f218e434e85f113a231ac62f892712522cec63c8a550e42121439b825d27260d1c1a68bad06621804128912b07263d9c5668ee71fe6041c08285d68d3b4e4c9a345f18a3e0de433f946f011a17c4661467f8f064e4a2f8c465195d153e390854f0cfe0f6c2f887011ad5184e34e8612932b32442ad89d4931f2ed42b98bb8840f308c2748c2a838f081c0e3498d92f6156c56a4975976e156c4d14973981e156c4db495b9372156c60f48bd9fb633542ad89ea8bef381c46b855b12b5171e2ad89d88b0b25cc2ad8a78895b1d848ef91ff087e4bca253c54d1c161edc69b4117822e2f145a54325848217da08bc585178a045c19284ad094e1d1c45e94ae8b0b2f142c285c712ea1c944c64975822e0c942538747117b3adc8294585822e12b42538bc50e8e3feca578747022e129c7fd8bc50b0a25d495a4585978a045c2538695095a398c182872504a21d2c452884f167e2d0c69f8b32864b0c942568bc5295e1612192c5850aaa129c08b8d5109c6084c08e81cb1bde2adc1928bc5163e2a4c45e8b4c864b161425684a7022e2f143a38325012e52ba2c2cbc5094e12b44c7858512ea495c59f8e3b1681161650285c7132a2d043948584932b2d444ca8f0a940b094492d8b63167e1d2c452884f1d522d024c6c98d1c15263e2538117178a1d1c109856b023a35440e58def09c6147404b8ab724722c1498048bd860e34b2256c4a7022e2f1425692451e5228b492b93a122bd171e3418b4c895b419c2e344a7978a045c50284a7295e2f145a3811d022e2f1450284a7163e17443b087250e963fb4451824106960cc4251839f1615129e51693a1289235fa08bcbc51fd6045c2aa94d529a24494496811f19f5045e5e28ab9131e2f147f58ab9022e1d1c980874f0d021a0c92b88a5169a2cfc128884f095a0d2c8e884a70e2e4bc46008b43282e3e14576411795723fac5e2874716422d5408b92d112ea1a641288e6308062d6c24a8d3d11794b46582811d29f52c863a78bc525a226324cacb21072e2652968c8a5109e2ae47f58bc50e8e2c1434c825125a20e3c58584a71f0a2c3a968cbc5163d2ae655c8feb178a3ca495ad25722bd2ae67f58bc515724916794897495732f1408f8ab916093fae5e28a0529aa5344833811f16821ca48928d651abe138c1ec8feb168d44969228b44931f2cfc2798b4492eb25d44c7498d931a2c7a502d125178a28148af5125978a2c7c1c78b08940b1a145a349ef93de15742b08a0499f7318c8928cfaa493322c2ae8cae9c0301f403c8e009a7f13d4253458589d234fc2c251dd89e6358a754c4e90b09382603e8079059d35b68a38e76895b040c09081111d5212b2253ce09094e040c1ec8d6c9cf7158473d50a1933e536a829c507042615ac08e8a37038a3e2c0ba909b0a0e244c2c1940b25a13fee6d480969d6f09446ff86990a0e084ca0d811d1d6e49c49418a3729f6194438c8713011653a485043598ac6160c1ac4abd951e13cc554cabd071e2aa27c2c251023a0d2c38994fb0d32159c3ba80970f153546109811d146e07146cb8d51273d25fe1cb839512fa13a44bf4f29824a2ae26a4c7611a913ade182811d1b523e1255bc2512836022ca1a83c7156d16161288585211935fe2b48513024a385c1098f29039607141f68f8b256933468928d7f07e24ba2496ce071259280e687855b14052f161d194c8974b2e942778bc4990332142768c8098c333442778c6098bb501c62e4e7b8ab226f23bbc2511bfe41a41a283e707de4c122c2cea507b2040c73d9416864b1a543c2851d08e2191473188110eee477474683251baa3adc2c28f1a8eef1a543c2851d08e2191440891dd0f223a34829877710e93aa61ec8ab69cf71c5c6ae4ab9957237fc1288ffb1aba44941f893049cc737fc7544d51823a15ac10981cb0a3a35421f6ce6307da092473d4d5182ea53ec7c545c78ad6084c08f85131aa2)) (q (ReplayFast.packedGroup 6 0x1a3c36e87a704f5096e1bc868f06a246046ac941f0e2e0cdc0b1825b21261b740de844286a338dc1bc87870d1e48cc10c8209076a058c3aa87091c9e0d421dac68f268e41ac47b871706a350dc221847b1b8e43da177d10504f508ae1bc822b05de016c115865304de1942115c22b1ab21e0c205431b8d8a110a137c2ad0c42350a123c2f1053508ae115824704de2d82115c3790636091c137822b1c722d52115c31b048e016c6e3835102fa01448f1822b04ae00b420343578d8a09ea115cdc700a21a4c1158353a01e09ea115c0510d2609ec1a0875b045623ca1a8c5dd0d2235bc42f431b848e09bc291878922e109ee221835700fe0602137c37b2106409a123c379048e09bc9d5805b0ca21d6c1048c01044509be123826f06f61e0c1dd426f80b603646e3827b04de194a13dc25104f509be06c83b5041209bc0b1905b0cc2193413dc89b264d09be835871704de226c156835084df220c03f831684b70dec3c183c0848f2a2c1bc805b0eb6371c1238d810ca6194442f824d04a23894502424786f236042f8422b8bc61a4c76e87d907aa0e72102c37b27763a8a082c1051d0e39c413d8f4e820b3d8c5718f4280b704141bc805b14aa0de43c389e481db0de41a281870e1a43b4102405b820a016c076818786f21e1c1a3870d21da061a076c37900b603b410c81630412255c55b405b86f204143c3805b029f279452a405b86f204143c383bb06f2016c082933f11ee0d341a287130dce34e40a7822b27ca05ea115c37900b60d4c1a64223a0ea21d202dc10500b60de4725405b84de0de4082878700b6061e83a8e37077a148c104887480b704141bc87872316041418f805b044609bc1bc80ed043a058c62c89cf06c230fc59e8a9113222ce459b945d0732311a076d2330209016e08281110dce0ab41238d39029e016c99b923280b709bc08286dd0dde088c18f805107f21b9c15682471a72467c18d8bed06f21b241d6805b043a058c47e405b81da05ec29185930b4e08ac02d825b0ff61cdc33f8e911cb6061c45f467f9cae39b47358187017a1e7212dc8c50cfe1a7420a8f9b1dfa3e8c78e845d04b51a7634e87b713bd08ae4f789d11cd239641158e6693df3d9c20a8f6a924f462c1b048fd98b2372a33fc67f1e6d231676384151d950fe630083f8917f02e485d473785ba0b94741426f86f204143c3826f069a102e9c9941e84df0414321863d04de4174386906b00a2189c12b802d0815189e1bc8d2e84df041431e864304de0de41a9890d0042102a1a9c1050f0e4e4a137c3791a5e04161bc810514aa0a84082426586f22312083d2b91a1633c42738c7e820b041c13783531c6e27bc39b8105020e261c6ac8103244a4c045078d0b19e212144934105820e0994082873716a10996082835304de0de43288627140a08241328875a5a605e2132c10506a61944083873704ca3002313cacd17150d4e08383ad0e8e0d4a137c379020a198443a8e370c4e194c1374627a3020cdc386871306f2189c8344875820a1984128865316c20a9471b8a8b233e0fcc47e466186f2507c813905b04a219322f8cb7b0a45041608285f087f34a741fc410589c6041c082448987261222313c69924ee013c57693b1118202ac8e542f5852238e41374107820e0de452a810705430a44a5a8a8a820f041c15082f4840b08740b1820485eb0de43a382ef9c6e09ba150c1070e8e189c10e8c5926f20de417a834d0206473c40a82a1285a4b5482c922507b21c946f28749215202ea150c627043a041c3a382f526f2473c62c8379069a058c10c8121068a0cdc38b870d0e261c6445f919505de0a8444d92250e4a0ab46f28f470cc245e4a04462786f20bd40838b7b06f21d1c29183b9077a1dbc43a42f5820e2c8417a8626956f087410246279c6e0de455b42f59666094408387470ca22eb4104821917fa307c3108627250223dc17a80b2983f2ff459081070e8e2eb410e8c5904ca08641048b330ca20954126825106f20ca4057935b005605240bc8c01868218925fec1070e8e2eb45668650975b38dc5d64a05940a0ee25d6c1070e8e2c845c5c65106f205f41a08c5904ca18925bdc78907792d8610e852316ab31645a8c3791f692cce71b8b32858f0b1c5b04b3386f22c840839379156f1d1c10248fd98b23b4455b8fc10f4a447447e84791f912c8608387470be12b369a3814b1d9d2ae615f9260956f31642918fc11d324b94a608fc894ab0d34022815f00da03545454875869a04841a28337117e21d450280a9011e49da312c62528cd28160bd81e510e927ae3a08362918b1e0c46289e5a96a37f2330ce811d36198474a49d19cea39e24dcc0bf040124a6029805506992316a0f8167069922067e88f870cc23f1a426cfaf1d1e10547d0480d9a0e15f4689469d9f623e943308f7a8b5f048c1a3443b8cf62132083ce37020d0bbe9d8837920d21a6412882ef24a23b54167431d85162baa177c37920d21a64128831d07ea0f24576925105dd041e1bc810718b2148c663843b18de31d434f85771f6e3ecc926858e8877331c2918c590d3e3edc6ce8fd31f55041e21d87830d3a1e0c1bc840d1d6a22046bb93931b020eec1a3834d02da371c85087190672041c2d782ed0d8516be31c82ad0b5e0c247bf88c5101a24a4628480d80aa2032494c69f1d22) (q (ReplayFast.packedGroup 6 0xae618182b895c31a2c570467d8cfa428a3ffc1c90ffd064e2b38193281d2eb619b9458973715745684b978122376c0268eae90c31a2c5e044af98c630b47538861067e12ba24ac49526012e463bb86511c91125624a8e0a95472f048e7944113c126864d0839115452b1e1818ac6971709745f14b7b8d12304a5b1c9e30ab632a25b0c63b23d918be8ce862e8cc319841cc8393154104160fa833f020909be31d826e90eb091443a460b863e1a5c02d82510916191496a8aed0c152d56139912b271d2c9e5938cb296a347046754b418d122d3259ec6891781083e7bc83450492083a309d1cf16c6184a1f8d3b507e24ff258ed1b119c1184e38e86130e4e26c458e874a8c271d2445586a11c1626cc4c289870baa184a59dc749114a213c7528b3995a61a3464a4b37849a2b02319c69104e608ac3194ae395c6298a535ca6b150a29dc2728a6e958334d45604b33822e4c5a593c4e519392c8654983a715412c467ee92be85df510c1774ae1860636da561cac315c1280ea738a0295c71a2c50b4ab384062acc9344acda5261532561c68b198d2796a778218931f263c5db412387d2048a4e7c9e5139d2ade610859090b300bc2258858937709ec03e81811f1200ba3ecc7d90245265e9a5899692ff318427484f518d9255e3a3895712fe13a44dd46ff8dfe21d229ac5351fb2121c6654727979213a42798bd4892b1c9c39584949567013c4da4a91972e15745c84a5596222c9a4c5c68d15ad20fe810883e91fb1a3455a423f91fa2b1c47e898a81db177411f80ec949b4f343529418918b221449988c517a64c5a507c69f198921366bc8409005a21321adc44906b52816096854a87e30fc4a28409d978a02721abc18106ae01f413d49b584060244054907a919f125c8fc431d99e20c745e846718eba41b2336c8cf136a34a21abc6bd030219c433680af06ad21362f4884c93df50949f1497f92fe0e544c5c39713152796a5e84f513a3321c3468ad0939f3c1c62949c9879e52124dac689198d0b2e9d982ca92b739ec4ad4991a62e13d4499d2cd073e53d2473c93311cd25f67e98c568a334ff434890fd15c912ee28c84bb0ee21d524abc97d1585251e224830891fb0e641ca89c8919f1a2465d454b9fba152a462cb410746303243bc55f193d21d638f902e909b1a3c90b83148ff700ac2b2844b28d10cae05880a906551f6622590e48f6f25144a6896109ca25521a9cdc706a51b9e14d831a87ab44fc1dc43299c6228f2154c2a91eb90a86150868b0d122b62150ccb90d1a2b7a02dc37900b60a8452a805a824f049c124824f29a5016e71b837903de016a18bc75d04b71d6c8da421990ee16ba104c947156626d20c3c6010c9d02361a088ce80b702349ac805a811b016c82f808d0f6e0de41948651226608641a6834711ee371c6bc86e7030e217c1aa83d50ca2096a0c3c37911ee0d1c373834d0ca211e402d8187171a0f0426a817304120c5a1eaca4d224231e476b8b3a8433023419487b70ca2131c23c837900b60f5402883411af204443ec8deb030e34d49ef900f0be2350c10c47d986f2016c2048027119e0c5c26984df298d0f563288379068a1fec47b871707aa1b9c3034329811a1edc1bc805b0e7e1f641a68347230e1c5c426863505da0ca40bc817d11ee4fa2194c2ed06f2016c26a817301b2082419480b31dba1b0a426c379069a0d1c02d865304aa09446f594ee8ff70d149eb83372329061e8d58408811b1edc23c83790ff60d340c3865122564b740468a4c830f0de43fd8347069a131c3db805b030e095447b94ee830f11e432983f3030d1fee47b87b7098e1f641bc81210ff6194489592dd07aa0d04088847900b634d452693df0be11fee3288379068a23dc38c870d0e2e4c1499a92dd07aa0f1c30343d588f20fcc5c6910907aa3efa3ecc4c70f6e11e41bc805b022204843ec834111ee43ec7fb8653171a132c2f847d982420d1419b87d911ee4d6a3ecc40500b502361ea808c8f6f1e1c02d87b70e86377a3dbc3790e6f23dc9ff46e79252446a34ecd5d04a21c5c7b2467f8b0e4132330c9db13be25ec4f1929f13250bd617a8e528be320bc1e045af8eb6178c20545a78d1e1bf2205cdf918b600ba1e0c3c10816105c2098e9688173a4c20c8fbe87f3507466843d594ba1194531405b80b604741bc83d500b60d34148821107710f5602d8df107aa016c5d1921c87ab0f5402d43bd877a0fcc1fb882b025631c479c84ba87ab0de4108947887833f047e484151d310ef62b683f2876b08448b8405b898e016a1a8c6b526ea30f4737432f8732457a17ac32f04f23a82132c7190922048c1a5425b88f22132115c23526be4c9a10cc2191f79088e6ee83ba843331ec888420fa60a16ba0c3c84d1719053e3c18b9a81db4ff487e885e80b703b402d878706f2053a02dc0ed06f2016c52a826506f20bd202dc0ed04ca194c328826f00b503b6115878706f2088c0c380ed0779061e1158223030e0444090837900b61a3c12d8219041234bc1079437004a4ed412b425ba46608aa107c27b00fa44140c0820e84470de402d822b0f0e35ec3478223267e46046ac871706720cdc09088f726b6096c10c821d041250dc18a844b0add096e3c3868f21260f0436e81bd04f5088e12d83790f0e48cc10c82092756088c02881110776) (ReplayFast.packedGroup 6 0x25ea4ddd42f137527862f1931a937703b404e44a78e3a129a4c7cad10ac225ea3fdc48f0ff524860158408906f1a4449045038f0a140a2e3c5570b8d1c2e12892708a2b1c2c28a41378e3204da40fd2b71e1d2056341933a8e231a247eb43bfa2c24df219dc0c7103d08361c48ef482430ceca5240eda026048419c820d223e461445280ed0e3a131c1bc8d5923020cdc71b83bf285a0bdc388927517211c468e7871d0e210efe15192768243308480981210d3638dc076820d267e1c9426384bd077e0bdc6db8bc115460e9c5ad43bf9ab20de49fd88150771048607687f50d2635648c08111024226ec1df471193c24d045e044bd96821a241d38bc0877f1c5c820831484cb0de471c420d81da0834132871126c20bc47dd88152611099618f87870d2e1be4809871123923562106c0ed1c321c449b0831f0f0e1a5c02d933f0eb651b414a8297041a308c477943b04ca0efc41b869b1f4e3eec40a84bd09fe263c1d38b430aea2d1241bc6f90dea20dc21b84bc98471c4418f946d0f0e1a5c61186f9106e3562611c71126c20a54106946d0d3619cc7d385711f76033440a838b06961c640df8eea841b3eec10681468a8b0c7c2a24c21a67e0ce430946ff8dfe382a076d33f01d92c8643d8b2120c62b6c7c78bbc964344d4590447385b63d5206fc47300d6037a60fc80714bd0e2603d807f07113006122910881db23dc3a38d59023a03b2281c4710ac6140a5d2cba509d24b3a5fec75d1c0e123c98d4bd5828a0d92572cae509d2529a07fc0bd01fd046e08d90ce97a71a2c55a4bad8d364c825c8d22713be4d045df42a380960a8a59dd1a322312ce67118ab4960f1774348900707392b96572868319312b96a5384e919352b1e9de94a294cf1a0c93a4a4f98aa35946be83c929d9275618c8604930b0dcc71c431ba67a2612134c269063523164628b4c9387293c2778a66877f1e1c18f8711292e0efa4c8c21d23ed23163458a928e8b1a2c56b45958b2a1b3a044c0bd01111c4e0fc8bfe8437082c10d94368c3f1e143778b352019146609e874486730ce417a822b22820272245c62106b341046a1422b86720d641158dff16b21c5ca0b925b20050f363a388c486b30ce4115834b079a0d141ac822b24b64ff4a309002879b016c388848b11110d661b7811685470b2c44480ab054508ae19c8dff0456505c38b85df0bc22f441a5422b867208ac17ac05b06f21dda115d42f022e177417a805306723d941ac8dff022e08ac88d875b0222014c7b28dff29722f4487e83cd0c3e350a1a4c991160d0bd61a483391eca045c1158d5d06b237fc310911b1ffa4e64024804f25aa3b8c19680a9133e0a1c17a888486b30ce47b286991bfe1d1c3288b9107de0f9c1b7943505962f4414b811686731d1c1ac9141023a33241bc88f70696045c5d689c30e321c4c386833927fa1a444e2851915ca013c0e58567200d072e3ba81cb04261e2a4e2d45f012d270e38b85df0bc23ba21acd42f06b11f063c28f0c87e3270c4e2933d0f810d6647b874701db03b41ac83f0936b1a3454948078d1a285a317c4c723590fc604e83f100b618bc403866195420e644d1462f8c264614452887b0e4a18bc7058661074e4e84a5794d10f123392330c975295a2a843c48ce5226a100c9e6462f8d1a2c821f8d40907e2131ca514613977611d61d38b4687e346144528a5f2402285a1acc0ed013a0fc41ac8475100e457c1d394ae88eb016c330847524490d66392874b11561a8445280ed013a0fc431786130e3a198433c83590aa626844c38ee1130918be02d862f23010d668e78359276d19e67a68aa08cc3016c9fe83e707de4c148c04613a946502402d915f15c611d65ac918087e30494a0e925e81db03b45e183a7169d06f62b183aa82d306f4a5d40ed8c2619e44e78d5901da040c1f887250e2e1c34389871902d2198423a89b4939f38dc8e749b5a30a229438e915f01761e845da8855a68227520b4c05b0e4a05a442a8555239e46b48b489b490ab4614452887b22be02ec9c39409130a1e8489a8ad282d31d840b489d08cf30fc43098f2b12ee53848af447590aa0a8433c84751cdd184e1f880ed0e32131c09292bf0c2519e615688548c2725dc795867922bd0fc60768339066e1c5c1f889cf00b60de43178ff116b24ff430492250c261dbc6c849cf81da0fc408b93fd07b223121f8c3f1098e045a4dac74b11561a844da8e0b279a528ca578735283126d64d09409130a1cd44d946bb874e2a4a33cd4d1074e52b223ac2350c7e4fb2076c47501d908f60ef867882d31e8459c40ed81da460498b40ed9eae0d2c4da918102421794a709181022e040c09080ed0d7639bc11a93750d6a1a3c11e863f287e0d144dd844b02d205949bf94eb087a476c7398286847b1c9411e89d1139e2cea35dc97709630a848af423d92ee457a076c75b27fa1a448948e890456494425880ed21fa187c35d823c8cc347547058661281121864308aa084f33d7c7a582791d05287e9e69419267a532a4dad1810e8a2ccc3ad92848fff191492744af989212bc95742038ffe080c02689b484bf097c50f4a47942a1a1c5234239847234d4057827084331a4c10c4811a76a3fd49fe47f98d2a191440842278ff2089a187c30f231a138212fc25f1896097c5634bd1822204840174bc98d16)))) (q (q (ReplayFast.packedGroup 6 0x124c55942038db21b520e4c2c5022d04a60e48a9f0e82178c4a78203025242c4a1f4203840608d2190c321071508d62f187410eb651c2101c48d163907262f181c91cde1ad42b68351046a52fc40f86f71b8e4a0a0e4c6b50c7e1a3c8338dd883871e140e18d7b2501070e3b98c730c8a18fc0bf9281235611c43c291e900fa371c06f86f9286e127c207417f820a0904142833f220a070c31f864908824a04101856724060724a36817f22822cac98b87250fba2af43818369103a0e32381c7250e060da47f6833313691f7698b87dd06d21c0c19989b5238d1f763a788a506d2206c3ee838c84074a04347833f020a070c8828051003a08bc14d8dc704060bc43b884250df111066d4810483870cfc882804d00a2011c6e3844118de1e1ca0681c302de4bac96e8286838731bc3bf833f220a1dc4028801d0406480c0e18dc7045e0a6c17886f708c21e143c3804d281a07c4082824113164b1426e840321820dbc1b4931712a61f761d38b0486d31f741b4498b867e4414637877100a200741019203045e0a6c17887850f0e1dfc8a08a2092a73cac52a8b2b12a647c42018b1492a73cac1cf8c1d1b560e9ca6a47dd971e3cac3ee8abf23e2418a3eec7dd155647c455647dd872a4f747e6436997420e8c58d433f820a01f411786452502227c7f8888f0326401a082d28106d231b408286b529150416636809718ee159c4c592810d1e0da4636822f220a011c901829b1b8e11044a990f703921d6c3279375228215245c6833f22ea04142718f2b14aa2cac499855d07b627bc5a0410586920414143433f867e1f7263bcc6d2502025c1b4943f0c9d262e63680970ad6262a63ac4d720690da61b48c738f0a31ba4c5d10504264da235bc98b19550da611783691a8e31cc35b82e90ded31ce637877118da025c882936900fa464a1b4cc6f0ee231b404b910506d24da2636c77f18da190c637c22f0536371c94086b70d1e1bd2636cc6d18de016c3bf822f20fa0a6c94086b71dd931b68828051009a31bc636847a98df02ac6e24acd8d122b324e1c1810629217e24289c2906f217c41b8dc48f771214396857709ca47cc3dd88c8945709145154c6d842628da635c4db09ae40b2632cc5f255243d2197c8a51146218c7f1832e98c718842064c6181521bbc21b847c84d337841349288919f4b1c7fa8341119d317e22a87d498b700e403192e5017e3cba62aceff2059312e730844895bf02a44cf4953815611ea4a5d44b15bd24be092892e91af254c4a589650f4217de46b85610bee252a57ec07d2242259a543d07500a209346258228949718e43a94a1d943a0c0457e4a1d943a0c1c5434a3994960e7c51c4b87970e41d2629c1f91ac5312e2ef8bd486eb191c1ba4bd58e864bec5ea802e989351549104c3f988e48ac27686cb20912f4e5e98c18975715a428992b11fba0fa425c4b2d8f221642138c695175618745968270987b1d6c34892ba8f1f1a5432293190f1e2dfc8eb4c2b8d161a946154c2d8c8e0dda615cde924f123362bb859f119a460a449c6a51125308e1169288954708b45514c218d7a34ac7cc4bf79a5e4d925d6c7411cde11049a64b9ba8ca2e461248d9a970f1cf43bf875502a22e1a5c4d07116b7148402d4b419ad61c047014b218d124592528c77f0c921d4a399c71f0d121cca2a7c6890a9d1cce39986a50aee465a105cb9b15ad04fe09f820b02f525f64be8cc693871c7c6ca4877992632022e3d3850b8e21da27ac9c309d213d45284b1d855a4dd24f0c75b13c12bfe3ae8fca90eb0a5c43a48818b122202568c75b1a952a8e97b8ddd0df12a7e3ad81b726e927763ae8a9e93a30f6c60549c981621b1a49cc99720c524de38c8a3c921b178c1a84807999e2c72162c0ed100e0b1416648758ace2fbc10642c5823a08441da940d058a2a2a403c5ef059a03b408e837904220ed4486877126d11f6621486348f9b2fdc1c88afe8d0b10044e4466184361be230ac68d10e9168e8c094c51ab116163c6880a897b032480a432fa7122eb47fc432587b20c92189c5850abe4842166c09d062626ec12082cd0ec62d6c38f8725230a3fb445285d117210c4e38f82cd230a229419789bb04821d8c3b2805b23e2277476e824f0492308a166c9bb065e09241208b5b059a1bfc2aa85c7239e24b4330946d0e4a1f346df83d90fb221dc56842cd875a0cbc15285ef137609045ad87610d0a1a2425e8a61223e1c9449c8937195e2d2c4ef82cd0e963f7c45588ad04ba173c40186a10ece185413f82810d361ac435980c122ce0c4c230857b03e6168a25ec05b065e201c61084bc900f17bc4dd912b0d120cbc3a3880706f234bc65f864b1dae2d02403c5ef065e189c5c4432f937609045ad8807065e25dc70d92050dfd201e4dd82410bde47543308aa30dfd19864dd824122c6489a197c4c7137617bc1978b5b0482201c8e786ff0cc20e441c9897a900f016c4c582a113a21e1c31f84f3216a0de42118fb4865f131c5ad832f230a2c84452432f92de533450b8807065d1f663ec8d5e98470de4200935a859b0c7c34b824900b618fca1c931328523b541664c218d6a504a5adce3701392b464c983a7134527764ee934117792a8e4dd82410e4a2a8c7f683990ba22b72132c2f704c90a8e15191a0953f123c7ca8a9e95471c944ef896f23fa) (q (ReplayFast.packedGroup 6 0x3d8405585511e2a068c8d280850b073d6c1528dc48aa31e8c06e8f6101ae39dc02b80d11d7201c406d8f2d1706117480e8f688a7b1e9488e8f6121723d02270c0711cee00cc13b90d6861f03747b082db01ae39dc0688eb9006601c406d8f2d016a029c6fa841b078e4dcc81c84c3061e2cbc26a84cb1ede3bdc22f81d521ae434413b80e1205a368a187d3730986106c1e39039200a03747b082db0d36035c73b80d11d7200cc03880db1e5a37d418788ff1dee138422e8f69200e490499185250b06178c78a84790c6a205c31b920f1dcd13860e884c3078e02d405390d721a209dc0708c6b1b450c3e06b8e7701b63cb47b684c301ba3d8416d805701a23ae403880b501523dbc2cc845f03aa208c32d819f034614941878f1489a339dc7b58415116e3d9a256c71f0d12154215ec8430fd203042ce8201061641fa144c7f9012d0a163bf8e42822b13442709325095a04543b290e106060a2416294d5157e1cac5708e1106721a6c45282410f62340c142932714ce4922144c4e1264a04548708303095a1d1c8e7819f0ec21d941a785f101da14f445288ab04821ec4401879f1a060a0c15e827f0dbe1b4c1708289018600cc04387b322861a9413344e1895a1d1c8fd875d022a15543c38e9f157e17c4452887b1af643849cb9248895b2cc46f891ce89371d8434f8595247d082e1bd949100b50456268820b09c253542aa91fb0eba473c08a878321222afc80093251b1e49243b08df70e621a7c870837b00b6049ca7194910936223483187bd095913862aa91fb0eba04543c19091157e40042709324822b2cc42ec91fb239e15543b08df70b4e4cfc9b19347157e0904124811523e22bfc83145d9858a169c55f44d18bb213422f8d185166117668a091ce89c31cf42aa8df7239e51fc19a837109c2090449c453d977215745d944e18e7a51fc939833500a22e6a268d4d5074e0e8c548408b8d260b44409808b10e908ae7fa822a897f1cf41b887531f3e41ca1fdcf4910150eee323805a86ff15b409584be86971914583889e85e7094437642539af646d43ba421b80b6094c305416ba2a64d1c1b6933f15720f520b0c37f2451055605f882281131e140aa8161011241cc5c64089811205840aa853c82c305842e1816b04361b741768dd5087a0f1c2e187850b8215aca4b91170ee617649e98e630f4e37cc167421b82d602243c285c10ee61bf4324899103330dbc98b416b81121e142e087730b8605ac0cc8991068a0d1c0a587850dfa0bcc1b087850dfa192498b41998f0a05ac044870d066a29441dd931682d705843c285d90dba445c4c8843d113a0f1c4948e4907f5058604485c302be06640b59075068e087438684d1262d05563c285d90b8610440b08155033352d410d415588220fcc0aa81988437057c0b5834c82c3104404485c30436496c0b09003249d058632181610822016c6b84161868a05841a543c1882218242ef90f28437104404487850b821db42ec85c3296a095427087dd0be217f463182290822016c98b40898f0a17043b685d90b861d1c4dd8089082252d43ee819904aa17c42fe841100b6193a0ccc4110c460fcc1e040898112264402d40898f0a17042b585c301121dcc37e8199103a31244dd82f30aaa25dc10d881f23aa457a40fc71d0c8a4614564917a84370dbc10d8f51129d20764dd85c300fa08bc10d8ed4833315ac1668b8d0ff22caa044c5c30f0a17042b589bb03321b242c986dd222e207402d94b5113a0a945c6836f1d9a3ebc7478fb90066115c044481da22e1b742e187850b8226ec2b185d9132222742d3881d078e37ca40ec43d208205ac0af888320ea045a327cc630452086c08b46238822188432742f38c460bcc6eb47dfa2724dc23eec01b004e43cc2f844e18566400c0aac3c118c643cc6f6873b092e055427047238aee46a48f947039c1a062a37bc3c50fae4a5404344bb8a4a16220bfc17f13890ff609283fd09751b863c08fe08dbf1a2c93c46d982a207d236ac7390c9919be39c8a4a8b4f094419c453f80b6301c1cf8bae8a7b016c1af4519848203b224fcba7093d133e8518241285d127e02d8c0287fb1c6483543d795f60c0453e435f98120e7c5d840b18d2a0f5c22680b106be1bdc34a83d70cde18141fe807f23b10ff6058835f07fa02721afc69507ae127c6e3875d06be150436b93270891127e34a83d7225211221afc695093e18141af849f8d2a0f5c2ee844886bf02c424f86e10d2a0f5c22490b51caa35bc3ae86d70a7e425c02a807f099e00a4a228b5906be2f44080435f81de0d1c1af837d0a31133e03f8ff4893f1a541eb84490bba1c8a249c0b10d2a1e14379866f0887425c3e0900688832c9c64740b181621a542498db881631a546dc889f07921d6c2ee9129200e4f3c24780b1220640e40acc71b205a03f499c40b1913e44a402a807f0792177405884430b1e056422084cf2889110e3c28c351751110644f90070d2a177424993cf1aca227c34a85dd09264f3c3ad853d0882227c03f85dd0d2a110c8c881228927106c44f4069817e01a2058c89f0a7a1d6c05884418dbe38d2058c0b12252177434a844304a2371221ac6450d2a103c3049081086a1be2207c28d05221be21b4cc491f750d469ae83c51a750cfe2d392f8825304a48a081c8846b15b46b292a50fbe) (ReplayFast.packedGroup 6 0x7443f24003800a000c2c184c301ae3ae40668f2d019e3d8405282db21a2165626e8ef6857b000c02b81d317060af22c2c7a90cae427a2c1c0a11ece036e1e384070147107c7b840a189963db429e8e7701ae3ae40668f2d00263dac2ce80cf1ec2023462d87a90f5a195c33180a301420ec44dc40d781ae3d9c05380a50156036c7968dcf1ec214f473b84cb1eda02340098f6b26e221143d187ad054a0ac4155878d0cc63d047ad87f317da3dcc32a867327ce3da206bc0a7014a02ac06d8f2d1b9e3d8429e8e77011a211415282b105563d047ad805501ad036e29e8e770066132c7b680a5011a004c7b5859d27de1e943d6911d0cc602340098f6b016a02a4861808708d23b9c22a80da832b0654773453d89963db4052808d00263dac05a80a90196034c75c8f2d0b3a14f47b38583033e06a40d18ee71e2a0654a278f690a4a11542c290f48b07032c75c80131ed614f47b384cb1eda034c796859d011a02d48a287b50f72195c33184690142210229ec0a51bea0f1c210840718ea3dc2270d44f1e29134e1d88b830772245a265c0a51bea3dc4266842909a502960098f6b1bea3dbc05285971eda3dc421484cb09a7189420644cb8852134c2658f4489a3052c77b446f811a1f7a22fc7a326e1035e88286011ee102967b780d70149111e3d683c38cc611a206bc0131ed6115c04680d7108e44e416c8f61019e035429e8eb881af02340098f6b016a11a2052c0131ed63dbc22b80011d72032c06780cd1ec2028c73b8f2d00263dac04680b500ae211c4219139116a000c03140a3811a004c7b580b508de338c3648f731ee2188409d400180263dac7b78457011a02d403880011dee01640ef9014800301c40098f6b1ede115c05a80011e5a034c73b80571e92035a035c0a51ee5000603880131ed63dbc22b808d0156028c26180d70f1a22d402b8001001a39dc06a8f6100d63da407f8447054a0ac415586551e822fb47ad406b80ae39dc03582ac81af02340098f6b016a202a051cf6f03aa01c40098f6b08ae023405a901503e2023400980571cee01ac491892509aa170a046c0131ed637d4208808d1eda10642098e771ece3dc406a80cb01a60f1c45c8f611d723cb42038f730d9a167416d83c31ede035c0ea90350146136402c8ef68787004c7b5808d1eda106473b80d51ec23dc42098f6711723dcc16d84590822034c796859d01963ae403886cd016a23fc77b805903a21e7206dc1951ed1035e0098f6b011a3db42098f67083239dc02483c7014e4bec0698f2d0b3a03542e183b914a902360468f708147004c7b5845700e202d43ce408d8822004c7b580d71172318c3108f6709aa13342688d791dee3dbc06a80cb01a63da475e80591ec23ae4796808d0f5e1e3445a93e705aa19540518f5a81af3dcc06b80da81bb06a445092e681b73b047b940d780263dac22c8411016a2cbc9ca8f671ed2105403b8e7702da0354065815b1e5a3d8475c8ef7011a0b6c02c81d1221903460ad8ef6811b430c0b38ee6802702347b980dd1ec2035c73b80d11d72004c42592db0db600cc05a8063061e07d406d8f2d03a610441ae8f410156029c6fa845f18c618848798f6f098613542698d790d82194432683c307a63bdc7b4865508b6233c2238ee7107a439c5654013811a3dcc06b80ab0f461e34009841109c23dbc7b886db0c4243cc6bc86c107863da432a845b088d154625a83c725ad138673b830f1eda16b47b886db28dd117e1878f6d0822133421bcc631ee10c3e20b83079ece029645c8f708027036c79681d30f4a447406b8e7701b63cb40688eb901ba3d8405580131dce06a48628ac5234a160c7a04013802602920cac19f03463c5407890d281c3211485c82a505563d04a3e8f5a8027004c1e787a5223a02347b980d71cee036c79680d11d7203747b080a921e23d6c8d2819f03463c548f18194814b1e9488e80d71cee034475c80dd1ec23da4052842508364b747b388fb1dca42e415282ab0bde3d04a7b8f5a814b02347b98df5014a00ac07980f51e4d029600987a90cae1e9488e808d1ee6035c73b80db1e5a034475c80dd1ec202a407080a50b2611dc9e19149137214fc78a819f060e065c47d891326e63d9a070d2db11721b6c7b380e10a7d02967b6808d1ee6035c06d80a51eda3cb40bd8a5309ba16647b740a5881a318c24f862d0eae294c2768a568027004c7b4845f086d004e06e8f6101a23ae406d8f2d01ae39dc0468f7303a60c3c773842302a23bdc3d2860f0f46436401980a71bea0f3c1568d7921e640e426184cb11e64b7409980f3002641bc0528f4088bf036c79680b501ae39dc3d1805727f2037416c8f60861f4e9c3d2408d861e3db404684379ede16b426690dc81c30c0c47d408d81ba3d8416d80d71cee015c0688eb9006601c406d8f2d016a117c0ea91e10f2644743f490d7011a3b9c0d48ac5060207ea046c0db1e5a07540688eb900e2035c22f80b501ba3d8416d830f1eda3dc421b84e1014e37d402881511dee154426184cb09a6434481680e1011a00ba2a8cdf527e610341e883410c3514f69b88e76861f0c3c7b380dd1ec20b6c06b8e7700ae034475c803300e2036c79680b5082e4fbc3d1853d1ede117c0ea87928a7b02d406e80d701a23ae406d8f2d061e3d9c73b8033082e4fbc29e87a5223a))) (q (ReplayFast.packedGroup 6 0x194c7b840a5824a02947b68c5900b63b140c440a58002029405a854301a74b1497e858e816b02943a38f6d019a3d9c00084c31bda1dfc3c184811ed6104c05a8e7725ca1e8c3d490d90cb213ec2ce84dd1e5a3bdc0f39383043e06cc78a40a58e8e00047b780d31bda1cec3bf80a501af150c73b40a59ede3db4052859708f23daa052cf6d1ede130c0668f670072105c06b8f2d09f6052c42d8ef7026a436405240d78b3219dc9f740d39eda03347b380d71e5a034c159840c81af057c0a58e771dee105c262849e81a703347b38001055a3da40698e77082e319c292949301ab11ec7b540d3819a3d9c0a684531dee3dac2628413093d033e0b18f2c819b014c092882e81974f440bd408da5ca1eb433187a90cb213e462f84c3011902d600085428153053473b40a5a706513478a40a182963cb204fc59d0b2e3cb48148f6e811b0ab47b4406b882a059c73b403da5ca0f1484287a480270a9415582b11eb604147a0400582be3cb2001c45908ae3dcc95e8f6e8003027c75c80cb1cee015c0678f61000a3dbc01e8f2d03aa004c7b5859b0002115c001808d016a02a40508f5b00d60b0c13b80690f461ea43d686570cc6369c10087d11e2a0bfc29940a180ae07542cd845700ea0b549c594c30676195c89c8201061601a2035c003015601aa04fc0051ede00f479681d500263dac2cd8457011a02d423488490cae07f404f8ee7007a3cb400080a9033e068c270409f80263dac0028f6f007a3cb42cd8457011a02d401d81a9252e021a01ec003015202ac0a380d91d723d8406b803c80d708ec14d403d807a1ecc05480ab028e3ae406985291ced00f605480ab028e3ae4069846f1ced00060018525000200f478a806b1d72069c77381a31e5a036406980050e320eac3b881bd22061c340a5834102c609dc7b693510eaa29aa035c00500061c64292803d07561dcc1848f150002067c05380cd1e5a0684773804b27220d04982833708960a8a01ec0030002067c56f400180263dac0028f6f08ae023405a803d1d72028479680d301b239dc7b080010b2e3db404f81571dee02949c0806b1e290296019805700e21f843f191390f6a0ebc76f82f9010901ae06c8f6101a639dc046806b0f95027e00281e11edd000601e8eb9000a029404f8000814b004c7b580051ede115c01e8eb901423cb406980d91ec20b6405240a1800a3dbc0ea80131ed6166c05a81fd000a3dbc0098f6b0b36115c04680b507861fc201ec0131ed600147b78457011a02d406580cf019a39dc7b08f2d00ae166c1dc83b105b22e043f484d31e92172448e4005811a004c7b580dd1e5a074c01e8f6701f239dc62d80390f4a4474002914503b900160028f1b031e3ae406e8f2d01423c540d08ee70096000c01e8f6701f202340098e7718b61e8c3c68f6b014e149487a8f69079e4c12050c03d1ece023400980dd01f239dc62d87a30f1a03540018f6b015203f40cb90df0141063e01e8f67011a004c06e80f91cee316c3d1878d01aa3cb40018f6b0152068c0ca8f151ed203f40cb852521e903e606a80dd1e5a000c05480cb1d72063c07c40d5807a3d9c06e8f2d03a602340098f6b016a067c11880d501963d8475c91450f6a195c1dc83b103fe2ffc2ce842b1ed908c60cf803d1ece037479681d3011a004c7b58e77007222cc0eed31d1d72033c1d88f6081f300f47b380dd1e5a074c0098f6b016a03540658f611d7245143da86570be900f601e8b2f1ed900f607c8e7701963ae400180dd1e5a02a401e819f031f068c4cf8f14807b03e473b818f078e00f20c7c0131ed6037479681d30b3a03e473b80cb1d7203547b0818f10d500f60658eb900061c3438c80a71bea00f401d8f411dce03cc97140f981ba017407c8b2f02f506560d4819481f3000c00280a901f20cd40a440dd814e02ac6e78f610152051c75c80d301ba39da0c7c0030156035e15282b101ad037604693710f4a447400180ab108a42e415280d785563d047ad82310535028629280dc80d7000c386871901560a94155806a800b000c0098f6b098600147b380a11cee4b943d187a90f5a43643c686570cc6133426e8f6d1dee4e0c78a93a503ba03f477380d71e5a037ea2685250a8e037687a8f6881af16748a48c5f033e437c7b440a1800a3d9c261800300263dac05a80a90196034c75c8f2d099a13747b68ef70b3a074406e8ee701421ecc3da90e70cae4e0ca358f15033e267a050c0131ed645140cf81a321fe3c52035c3bf1eb500160098f6b000a116403540058156029c0508eb9000a3cb40698dcf1ec20b6405281dd0b29029673b805700e2023405a879308bd00160f880051cee03541dc80a5099a3db2052c0051cee03547b083b105b2074c0508eb9011a004c7b5859d00e222fc48d80df122900160e980a11d7201c4261808d00263dac05a8057006613347b6859d000a4fbc3d187a921b21e4c32b83a12786452409c8f15033e271c77b40a1811a004c7b580b50196033c0668e771ec23cb41d881d3099a3db40c782bd000b16748f393ee800702340098f6b016a02942658f6d0a7a39dc06b8eb9019e03347b08f2d0b3a160c00280030b0a4fba002cdf508b211547b98f6909ae136c80b4003800a000c7b98583098602847b380d71d72033479680cf0a7a39dc052808d016a137445c8ef725ba) (q (ReplayFast.packedGroup 6 0x4bc0548f1503ae000c0528e77008a3cb40198f67000a003c2c9800100da109c7b580c711123ae401f81a310dd029600980dc80070014007800101a63dbc2d98f6b02be39dc00180a481a702a478a80131eda14b481b87a901be017e002805e815324440548013025e003c00085c302f6011435540a980f604bc02c80331ece004c002800103d6437ca2780b31ed21494169807701523cb40bd81d1008a01b42138f6b08aa031c94640a980663d9c00785930b66057c7b58c651ced01a601c93ee806700cc25b83c701464b5a02fd37101f900ce019805f1ced00ce0198f6b0836014c00780011bea4354720847c806701a475c80330007004c7b6841926e21eb433187a90cae1e9488e80b7000a003c2c9846908ae116422a8f6f1ee63da486f807f01c23c547b093c300063cb202fc05300021084036404ba7a239da019c3c7014603d40798df5206a3dc2009c04b01a602a4000800f02ce39dc0348eb9006602dc03880570b26004c7b585bd0b6a16b47968f6f03aa03a47b4845b078a03ac78a807b020a26e4099883d00be44e43dc80ff0f8904ce1d68f69000a37d42228525289e0ec47b086e90655041605b803301d63c5403d81d500ae00043f687eb0fd244e488e8dd301ff212ca5582d305f23dc40598c611ec103ae0d186f681d3003c02580e88027012c0b38e770026115c22a8f6f272a3da2054c0691d72059c73b82a50152104442240a981523da400780e98a0e0ab2054c0a91ed60a9400781671cee01a475c80330b26115407f80130822034e2a88f66815300040078df5084650842dd406980020014444404b8a3a003a009c00f0b260412002c00f0b26067c0028eb9037606e47968f15039e004c7b380691ed6031c0fe87ed22724b9473b804b02ce3db2025cdf5001e001475c80010096024487180131ece01a47b581bb1e5a06e478a81cf0b26067c06381fd0fe2198c3f4841308d2116422a8f731ed2452c8df8f5b0caa0a4a034c0131ece001475c81bb1e5a06e478a81cf001e15ac0cf8593000237d40348e77007202fc0fe87ed2272018c7b884110dd611f2034c0051d72012c00780011bea109c04890e308f9004e0028eb90096003c00080eb0002004c9ce8e768027001475c81bb1e5a06e478a81cf001e164c0cf8f6b018e07f43f691390ad600046fa805d002601a413a8f41059235146b4887f25ba107c2804013878e3dac20884191eda12d496b4005833e004c7b380051cee02a479680e91e2a01ec0998f6b01a6104420c83c71eda27a49e0413380263d9c029800f000203ae20d93731c7a435404b847c81d302a4040800f0ad6466a054c00500263d9c0cf800f03663c5405484d081973dac73b841909aa3db2054c1d7015216cc2de8f6f1eda14b43e990cb2702149429890071ed102a607381d71cee02dc02b80711ed63dc406590d9015204cc22a84c31ed2107c15640cb9cee02dc3d78db28153075c86c80310f2614ac1d28dac800b0014054800f00263d9c000816703e2170c21088ff019502a60098f670002059c218814d02be032a050cf7305b63d82009c013016e02e40028e768027003c0508f6d01523bdc0b3803f033e164c0008e7711663dac2de8f2d03a251ac43587ed22724dc42088f7122fa37240098f60815303a4050c0eb1dee051c0548f15001e164c20b93710f52195c9e180a0828f06cc796803f033e003c2c980870f6a195c0e981fc81d700fc0cf800f0b26051c26184c51ede03ac0d98f2d10da51aa075cf1501ce075c007803f033e164c04387af0f6a00c432b818b28d614940758f2c828f00fc0cf81470f6a021a0a3c19f001e164c81b8657270651ac78a81b31e5904e69b880b7116104d636486ef0db63d847b982db221503a60a88f6c80d70b4c059400f801e01ac06cc4251ee1019e73b806726e24b749eb919f1d71034e06393710f4a44746d9400f801e3d9c051806a801f03647b68f6b00d610440698f6f0b2e115c0748f2d001e3bdc0a68e77020b4b943d686630fa9003e0ea80c708ae165c2628469108e003c87383a9027103a67b580d31ede115c06c8f6d0b2e052c77b84c501d2077c78a944d0a4a16040af88691cee44e497240e981a63dbc06c8f6d1ed6052c77b852d206e1ea497280df82be39da069c0e91e5a057c06c80e91e5a052c77b8f6b1cee4b943d190d90f1a037c78a93830986034a074c0e91dee07b426e858e81fb3ae4000888881d301ac0748e7701f310b47b840e9825e03640f880dd80ba05ea06cc06b01ab10a47b840cf88663dc2066c87f27ad02964448eb880d7029406780a501aa01ac06c8f710c7a1434206406b80d6016c6288713139501ae05281671cee03540668f67033e03747b5806b11663ae2035c06b033e07c40008df50372070478a80e900e6073c29f8167018e000473b805700724b9498e87a30f520eb432b81fd08c61e4c16982ff065a3d82074c8a91ae90376000847a81ab02940668f67024a148c0b181671e5a39dc06e86c901d202940668f67000201ac06a40e9807202fc00080630f5a198c06a84cd0fa23dba06ec0cd1ece029409281671cee00e40b18f2d017e054477b85230986138c08a810301b2018c3d187a521b21844a4c87c3002a03a405a85ef07c212a423c86bf1ed622b43a6897c81b302940668f67000201ac2408f6a816b) (ReplayFast.packedGroup 6 0x2640eb87c91dee054c73b40a980063b9c7b6804b1e2a039440c879501b5023632a819f1e2a000c00081c5055e0a541498f5a810300ec0708eb8809704240408f6b00763ae47b6843f00063b9c2cb8061011a02a40da8f2d03aa0f3c06381fd0fda439c9988ef703d203dc03f80010166012c22440a980763ae421f80811ed6441c030408d80763ae421f80811ed6411c030ce7701860182040c03b1d7210fc0008df5203a3dbc82085410102067c883808f224639dc0308021018202fc2248f611e5a1a4c1db85bf229d0206820854900763ae480e8f6f1eda02045ee81e3220e4c2c7968e7728ae3d9a040d0410a82000c6b28df5000200ec75c901d1ede3db421f8ee721d20204883808f22464c2c8e68e7700c200847b389bb0182112425289f11ec21a4c6b4900108fd0206820803b1d7240747b7807f087e06d45f78f2d03aa0f3c224804b1cee02fc030404b8caa0b4c0218f8b005e0a9414a82210fea3d6c147880501ad00ee7b680031dce020401d804b1e5a02e40d481051ede023478a8547200e3d9c25280a91dee42bc2c9858c81534cac51b858c811b012c79680031dce06a400a8f6d01ca073c06d8795103202a47b387eb200e432c702404b887e02340688f6f1cee3db4001804b1e2a037c00a819f265605e206fc5b30b19012e1e780b700063b9c0d38db101be012c7b3408d800202347b680031dce3dac00a81a71e2a054c77b80eb021340747b740eb817a115c26280ea820b10fc06880031dce00040d48015011b109c04640d19cee02dc030408d879e4104046847c8197000406c9041079e4ea4046cc4b08f5018e0008423055a141c23d40619ed23db40308f6b0b2e39dc20c845700063b9c01a808c80c30184000945b1ee101862c98f6d00063b9c73b803500c601843d4865901963d9c20b84a501a1032e00183c9200e49046b280cb08e202d484c93cf0bba0fca065c00108a23dc2031ce770006000403190071aca032c20d847c80c7164c7b680031dce00d47b38417094a018c3d4865901a313e426183cf27e63dc2065c3c908e202d484c93cf07e617fc9eb40b59cee02d47a080010d921bbc36d8f6104ee3dcc06082db06ba1eac3cd910b06223ae41528dda816b10bc0008df50c0202d43c286e501961dd205ac60100aa000c21783f307ee20ac7ee85110169032e23d856907e5005608280031dce03440718ef7002a042420880cb21f104260828e7700063b9c01d8138820b03f400a40ff8792432207ec001273903467b580031dce02f401d909d010d00567b580031dce00ec7b388b3228a39dc3d98795002a104c06840159ed63d9c8a287b30f2a22cc73b80031dce00ec00a80d19eda04240018ee701c6034200ad1450f661e5405e84a5103200549b740dfa6e2410499180de81eb054c77b40f382da3cb2067c0cf01e5037e78a852501bd03ce20e82ac81d3000c77384c309aa098c77b40e180022bb403f83c9024e376a067c0cf0792130c0018ee700964e5426a8f6f1dee077c56590370f524dc473b80491cb9012e208800101d2038402540e9882200047b780f327a203a2079c411079240e46bc82ad000600046fa9041237e069429285410bc605640798f6b08fa11ec92d8e0f07e503ce26180031dce0004230845701e63bdc11e84670b3603ac7968eb9036a2bb2079c411000613540658d4d00920fd2075c07100063b9c00080e303be369456582d30fa60e2c88e90c31e5903a673b80e1082235e41e482ad0892178c00090410cbe440c6c4949507ea0fcc3b98f6b00aa4dac6b783390c6e25f2070c411055a00049ca8f6d08323dac80385470cbe11ea06fc0031dce069c07287a3006207640c540dd9d16520a069c0031dce038c0d4803b104a4b9a054c0031dce06840728f6d0152206473b80d31ecd036e0018ee701ca073c3f093f50315035e17680a51ec1034e1e4804908624322054c0031dce073c4208f6b015202fc9968db11ede4cbc7b340a983e2000c2718176814b03142fa400581b60012046c44700c5004e0018ee703da079c0f58ef71e5a3c540d0946a800b164c7b58f67000a004c046803f1ced02360e68f670b263dac0018ee708560ab47b4807708aa05b4796815b018e42f477b8eb900b2441c0cf946b10461fac3f88de70cc64f9c23686550d461b249268f72802700147b385931ed6004c01f805f82da39da01fc00f1ed200ce06a82ac802700147b385931ed63cb401980131ced00ce21582ad01a23dac7b4845500ee031c2c980031dce000402c81d1217a3ae403c9107033e01ac4114013801e3da428e82ac801f4b943538c5e800b000c77380051dee038c7b38f6b1eda003c73b92e50f4a42b4898400f81f23d9c7b58f6d0826000c77384a51899001600281531ece3dac7b6841300063b9c2528593000239dc972808d0f5a10f43318c5f1ed201fc1e79367030a188431f8f7319c652247b082e919e60c9a002cf671ed63db420980031dce129402085c303da00142b581c50b2214942a3903b1ed100167968f671ed63db420980031dce12940be800501f22732002c0031dce00040d4888b1d71000e00280031dee00cc7b380131eda053473b841700bd00160008005001e222475c87a90cae000c77b859302963cb49e189c71e29000e08880331ece004c7b680010006104420b80d68007))))) (q (q (q (ReplayFast.packedGroup 6 0x439c3f691990401018e0018ee7007e3d9c0098062809b002c00a8eb9007e3d9c02782e1009901a60018ee701c6002c0028f6b0b36031c0198f6908b6075423688471092439c32b813107420802021c00500163dac2cd80c700663da422d81d500ee11cc0218f7280c74b9c26190f880870c1c01fc0130016005475c80051ed6166c0198f69001e35b2009c00500163dac2cd80c700663da422d80031dce10440098f6700820f1400784691cee211c215883126523db2009c4110016005475c80051ed6166c0ea80031dce00042108e77019e004a005c0430846010c031800503aa00cc7b480031dce002c0348eb90172430c85e87b30f5e15cc87393f925ce00fa034c04300c600cc7b4800508b6075403b80011bea021426a80e91dee40dc02c8069075d002e02180331ed2002c7b380031dce001422d808d1d7200cc7b4845b00063b9c0008df5010a130c26a8ef7047a164c23d408d878a430c94a8444810b101c010808108f611f46a2808e810350843fb406b8b761dd4240877f0a4501a605f8d6c808700cc7b4800b1ece00140018ee71eda01ac78a80690a4a426c021406980663da403b800b1ece001422d81d500c63db40348e77084e3db40018ee700663da4002800b1ece01ac78a845b078a010c04082d710ce379c222408183d215c40198df50986365c203840d07a23684960923480d703940d08531103242fc14f406380023dc48be80318dde1b6c050400b83e2000c005908102e5002e00590811cee00c478a807b03d201ac0318f6c80d7015c0198f69000a116c0ea807700021664035815480c713549b940319cee02fc0018ee7006a015c00580331ed2001422d81d500ee14c4130829f0fc600c43da83af0fd20b4c0fd83ad05f63d8445d91db019a0a940428eb8802700d49f7913b2291002e0018ee7033e06a49858eb8800b07c40198f6900063b9c7b780050016115422e8f6b1ee6004c0318e77006a4fbc3d190d901023d9c20d88ff078e3bdc89e92e6810307c47b7800500663da4005845d1ee6004c7b680031dce018c73b803527de1e9430884a5078a0f72031cf6f000a00cc7b4800b08aa3dac22e8f73084e010c26e84368087000c7194013800610447b88c6309ba05da005c0811ee600147b6800b061e39dc2088f6f1ee202a46318eb9098613740698ef6801702047b981d3000a3db47b780331ed201dc0018ee70002002c73b8035017e4fbc04687a50f520b64171911d0cae3d842fd80a5002607ac75c859d1e2a0b047b581a11b624bfc7b3400b81023dcc0028f6f03e2000c00080c50016010c17180990bf5002e0028f6d1ede07c40018ee700b2002c77b80631ece129406540c59ede00140f88003018e02e40628f6b1d723d8403c852f013307b40bb404381023dcc0e980051eda00cc7b48077000247843c9911d0fd2029475c80430fde074c0198f6900ee478488e87930fd2029475c884101323daa052c1d300063b9c0d48015158a02940fd82a51ec20eb4371408d80ae036a040c0811d720054001808d1ece00147b781f1265e05da040c08d1ece00147b781f1000237d406b841101023dac06892fe81af0b9c0e980331ed201dc0018ee701ae39dc02b8035017e036e84793ee81af02347b380051ede07c4001806281a350842d8847a819f067c57640638842018a046c2e703a600147b680331ed201dc0018ee7094a01a473b808d00b2002c77b885d1d7202a4065c0331ed20f140018ee700820f7441688330f1a0044222810b0a4a067c0d0918d1e2902360198f6900ee00147b681d305ce01a473b80031dce02340548eb901724e9c8f040a98822451a046c0331ed201dc0028f6d03a60b9c0348e77011a031c05c8f6b1d72026621c8f70811b00cc7b4807703a60b9c1e280031dce1294020910110620f72034c057082e02fc847806881033db4001841108263d9c031c8ff02ed00160028f6e80c3451c75c404d9ba23d6a00ac0031dce06a400a404b9bce12ec87a400583e20354000800300961334597840707a201349f58004809b133420380210099017e6348588809b000c000806d28e605ca025c5ad084611ea01dc63d050900ce0198f2d00763ae40018ee70352013400a403f80ae3bdc0ad8e76807700ec01f84cd007e00cc796803b00063b9ca019041055a4074292842b1e2a4ccc73b403f80663cb40268f6b018e3dbc0ea859b00be07f40cf91071cee3dac0258f6725ca1e8c030803f0075017e0258f6700761fb43f4913900c24b9473b842b055900ce01d80dd00763dac019804b1ece00ec03087a325ca017a030c03b21b213340748f6e809b018c01d404b807603840678eb88077000c01d8eb900c2010c0258f67084203fa025c081033e0f3c0258f15009a3dbc0ed80031dce03947b688190f8e00c4381408180763ae403080430002023a030c04d1ede00ec75c843f00c202a2026c0031dce012c78a80e500763ae47b6800101023d9c026809301223e2c0cf80211cee20646d8844d0f8e02642928856809b000c77380811ece012c78a803b1d723db400082a5011a0084021804d089a112473b8f410a4a195420b93331e5a0abc16982951eb60894147880922724b94054c0cb1ed502360408f6700063b9c0258f1501ca00ec75c8f6d0002023c0cf88190f8e00c40548f2d037e023481f85250316) (q (ReplayFast.packedGroup 6 0x14c44858baa80f7190c03d85bd01030df481e407b8d2a190c040860300061e148f28f1100f64efc9d180888103190c3c2870f0e121d4403dc5b7246101e603c94810c861e1438490ea80d31024802806880f30ce410e942f262d01a61e9860880cf191402d40658d2a1f043c285b904a5014e05786c68007014c3fc87851c52000c206406380b60ce41af40578ff2016a029d3b50eb61a546a280630c86191402d8057003e0074010822b1022014c0b48d711ab9015e03186dd264e191402d86950eb6015c2ee87851b8e18241e483f50ad24244289861e80c7015c2ee86950885015e2ee8695073a350c36e8dc72251000e2ee806304a2223c0018d5b0a06401a001c06304a2223c34a87850bba1d6c9da822900b2016c24986011b16141c001828d081e52d42e1869b0ae24c5c1a4899c80071d6c03185dd276a08a402d828700b21a543ad8d4500c609448f485dd276a08a43c280571846223c02d84930c0209340b485071b1601941a18e61288e1134015819b00ce0d2400140678f0a16e43304065869207d2031d42f0bba517c02d805900c30ce498b40598c86141202bcb231c51013e1178011853a490c8aa400f801e0042026c72f0aee121427287211c7e3b4c3f3857f232e074c063870508b20b9c3cc84c880971c7c818857f1c06090435f84aa8087143c1f6812d140a00b412494de8083121c197403f84ba000201ec77f1bd900d6185868925b220049a5827e80672d54000403187760812011c7db26d6015441740158b9e1852002c011000a07bc543801500020d3c00284c300f601f4037807900fe3b347478f811f523c9405b82dd0286008c7818fbd03ae039c8974023a76a006605784030d8d00562018011000a44ac6eb80af03de2a1a008c00500221ffca2f925b0d2a0fbc00a801900464f5c4ea81450471008e00a801128be178492d87ff000a008c73992f72545008e00a928f0672004492d8cc128be1c3c38a9129000a08dc01180af12ce1b1c3548f768047004492d945f0e2a1c3c11b80190ffe0fbc38487171a6a05141b540198032004492d91290f0e1ffc34a900523dd006600280150022517c2f0925b04e639cc9eb91290ffe1a541f783e700321c5c941850b1cc63a343c88d3517a244b48e9401988e21e148f7401586724a3c532401186724a3c53284030021004e98d8dae80230044894928f00310046894800500221af40094011a2520044002832706aa01947bb40139f323a7413e8f5880234a3c19c8005049641547b2869907de176c976801100261c2c1654013858239cc53240118d32092c89491a0800b4a3c00283390022004c03e8079002a1a64167401580f201f46f582a711d9004e0028013002a0fbc1f3816528690056002801302ca50ca009c0050842391c3034011800a10843ff4005800a026c76288f6800b0014007c3ff1fe9002e1bc800a800b10840028047001700ac011802926b500161b78427113e100c94780050d2a47bc3c38b32800b0944201889f251e0de4193811704be3082001cde311090006000800301463d9a001c0051eda000420880031dce002c73b803500663da4252803d01b23daa002c0d50003002c73b80051e5a00cc7b4807700063b9c00080131ece003c26180111ede116c00a8417082a3dc47b68f6b09aa16f477b848101c6077c01886ef1b4a03047b0401580223dbc00780131ece002c73b80051e5a005407490370f524b94a468f6a802b003c00180131dce3d9c7b684a5001605e409e814100663da40088f6f08b60f1473b8035000a3cb41ee882d0cba1e343d684450fae4dc42928f1521b63ae2008c00f0016000c26e84cd02f1003e0028f2d001e3dac00880151ede079ca004011801e3dac0098f67001639dc0028f2d082e004200ac00f1ed6101c01080031dce002c73b8035000a3cb40008df5002a4b249b880c11d723d8446180810de220e4033401580663da422d84070056004c7b383c5000a3cb43d1878d088a1f5c2928f1503c6065c1098c66801f00cc7b480131ece002c73b92e5001e1e8c3d285930f1a012c87a85751edd004e0058e7700ae00cc7b480771ee222e47b980131ed6030c87c8015165e13547b78ef701d2077c87393f0802b00540098f6b001639dc7b68419007e3dbc2cb8c50807f002c87c800309ba05e200cc3391a5500567b888b91ee60f1c0198003080e22dc4898e0f1c7a50141f983390916496c5078cc680273dc4005800108f602d423e4011a91a3db2005c0fd01f2000c7738f6700163dac0088f6d094a104c6268f6700663da40058f6b00223db420980031dce0104252903b0a4a35545cf809f18a1004600280f280170014796816d2102001479680f51eda3d9c21380011ee2020c7a0806100063b9c0718059094a00cc7b483c5008201dc008800b003100460198f69078a000c77384a5008200441f180e3000a3cb4121810d0f8e1f3c86c879b266204d42278f6e8023000c77380e3094a0104419800b80220432002c00b002a3ae4009800500ae35b2002c00500163dac2cd80c700663da422d81d500ee010c411819f0016005475c803f1ece000457640438016005475c803f1ece013c009807900863bdc0318f7305b601347b04063878e400c203873f0c521364a22404385a6002c0028f6b0b36031c0ea800100863d8403486c900c6) (ReplayFast.packedGroup 6 0x1a949368733118e232443188a7238a42ac3dd80f7195232ec98a8c8e81ef1a942af83930e6649b446387bb10c6471407b80f9073e302a07bc0f701f3145498f8ca081ef49ec643404980920e7c02d8bfe809301241cf805b182903d6275859e809313ac02440f39c2e0dfa075c75f0daa1b82074c3950d1a1ec40d592d880f347ac03c40e78e3e203a072c24905a1031634191850e4a1a7c53388ab1e7a3e9c16c879f018a1b3a071c30b14cd0126232872f0aee0122070c7290e9222b43b388a31fc645bc915926d0aee074c35986b12536167a011d20d083a008a069d14101a5037e28783ec81bb1cac5704093972e024a06dc92d0229036634194e281af1d6c19440d580560d6a069c56b1aa103463ae84ae819f095459b40cd8bd21a12065c5e306ad02e6276849e80471a54906840707d2008a034d18511561e7c8c78069245a3cf405c40c58192115c1fd40c186e22e1a05cc1e108ae0b6425e40b78c6e243205acea5190902ce3a588a511561ec43cf80a98f7e3bcc93240a787ce3932052c68f012e17740bf86710695028e7778f971eea3a647688f3f03522e72050d34706da02663c3808d97ee249a042c3790001020e5aa803e8103092c34e9129054501ee31c91ec80f31dfc31e868f0d6a4f649ea86f480db0df41fe406b8d362262034c6a5245d019e34f872280cb04640968b371db1018e7f382c480b3177498c4055a67e0b12022c3eb0089014e12392ca809323343b08892808b18ec44f40038d2a1f040014019873e19e2008c39f1829002632192de80070194004800300221bbc2e1863700a6141c20640118022014c00186371af2011403286950f0a1be42068069081217f424b80170b7600641a1817509be20ea00cc17d02f60d049ed401180a6000c00480650db6318c28385c28007014c00180110a3e006402d80788033392400880530092006428986950e0e1c341e58d9f00061e1402c902100aa22749e3405980a6004402487070d2a144c28387850de6406c23b806a80330044289851f0006141c029869500921c243018055022e4a9c66983d909c6025c179823f2476006202ac05300b50126008851300a61a5402486032086015402b83f5004e18149288d6f002e4f8202ac6950092004428980531ade18141e58507008a019400b871b068205cc34a860320861e141798335278e07940a440118d2a01540084057a436181202ac0210036007c12a8bd1120a1812008c0530d2a1e1400480650b8a15a42b580031b720114024860324a2020402a805b05e6045c008836f027e422c042405580a6016c98b86950f0a002403285c50ad2014c024860324a2000c022856b05e600441b7813f21160232024c05323710116029800900ca1a543c2804500aa1814927870f0e2e1c2402488c10ad24dda02ac04500a61a543c28291008e1bf423b806c808b014c00186950c6e01140418291107d01163c280550db6214c21a80451209015600480650b86059c0b8834c80a7002403291f6803335ac61240098012006431b86450819006600485910032000c34a878500a601548f691ee80ab000c81f801700ca00647dd80b680a7006400186950f0a1bd48f689c8803300640048b2d0ff2014c31b840c80a7002400c8b2d0d2a1e1437e85a904a500663c2806522e1002600c80090cfe015a004c06300060064029878500ce01ec02c85870d2a40fc02a91ef25be4b8404c80a3001202845b180030f0a019406291d124864b8402c923b0d2a47bc96f823f198203042b88a3904f20c7439693c8814317f40509316814719143c291b90869018e3c280670d2a1be4001903f0032015402c91ef0c8a028c03186450d2a400c1e040a3800640fc00c80550f0a019c34a805923de161c2fe903f002e028459940558e7e48342ed925b0c6e1a5400b840300aa383c5bf876a80ab015420283f480a7161c00186950f0a08540298477107e18dc37e405380b2161c10a82890d2a1e14059922104a60bc42d486f8803337fc001903f0146016400c805b0036029c036807b0d2a1e1474680a500a6002437a86f90b521baa052c0270036483400b894307ea19a408b401980061a5432280191db5028e056859080f701ec34d8003207e1a543c280a30dea1be42d480170dd5028e34d80a300b64f1203dc07b0196161c10a869b0132029405a80a3012e3c2405487850d2a02e4379863700ca102445b91b9005636ec30481970682387c4f140cb8d361e1434a80b90de618dc051840c81531a6c03d8099014a02a405a8198818b15a427e85ca81830bac13840b980f602942d486e8816f16a43c290910f2102d632191e520ca1ba2054c69b0146016a052c003236902660518003207e005c04c40a38d2a191476d40998672094404c40a18452164204cc78500b6000c08b80990f220ce42c889212411026634a86370bb61ae48ed86f280f71a6c34a87850df2019e2d486950f0a094a032c067000601ec032807986de2cca032c06700ca1a5431b80790c021e1404c85b90b6e16ac04486f90c3a000c03d94a1022e44fc83a406780ce019204fc68722bd026603286370c8a39046bc801680cb1a543c280650b6e1dd4249801680cb1a543c280650b6616ac9d186fd0de601fc00b86d680cb1a54032878501121bca046cec3178502168e18ec31f523ed47dc8f25174a))) (q (ReplayFast.packedGroup 6 0x1c7c2c5411b823e046c48c411f873e240a08dc941021b2d6c01f410b9c3201fa084c2c501390346276949e8127024c263810a8127024c43c810a81270344084810b054a17bc0e4811f2426123c2b6812b15de04349a781931abe20ac833816f216e046c04990dd0419047e068868d171e0e448af410d8256145c11a40d1873e0424392874b114a21ec085868d25860e5470582a5074604340688335161104365dc855722822c3a084c68d0e4a0a944bb8e0b021226dc1cf94ac82170434162933f268e0904081810b022a04243468725230a457c7f688a507221c044278727095245044d2410b854a17bc085810d02330cd499f836d26ca41da086c10d072a4eba085c1150d1a17bc0858119094e300437f4119858a1d1c1ca8c05022a1a341528b8d13a2358454741138d1a457a085c403058a042c086c725022a1a34705410b8d1a0e5460a91f1048a28ea084c19f059a1a3408483990482042c8af4109833e0e6434682a50bde1bfc0868115098e0422086c2cd07321a3437f810b9e760452084c3990d1a0b3437f91f1235646142af81150d1a2294457887b0ef217cc2e6810b01d226fc0848c3a81d303a48db410b822a0c4c5418109a4062ff2057d207135e457a03fc07d00fe02bc43e410590f2419c08241078d2e0c7c6249092820b019c98b40f9891a03e49ab4101805a041207cc48d28a621e41f280f924be15a42b284b7020a0424080903309fe041a084c13d11ee00ba080c4ff0806040492f856501f21a4c1f2902b01ea410414a86c50629040643c88f707ca03e492f8565020a12dc246945309fe00bc09e810707ca1234a2980f924be1594082802f027a100c25b85690ee2131c83384ff1e6640cc8048eab083e0cfc1908100820b1a4c2f5829701e903e692f80f907ca1234a298773096e382497440f990f203e447b83e507d61234a298105205a100c2f69444820b419c27f8a4f020a04f408981012116078c083c42102e9041643c88f707ca1234a29901081ff1a5c18f836881f31d6c3ae876d226e429c00b40f78f0e23ba07ac44d073900fe1bd87830eb200fc324805a807f38dc082941f048203e43c180ff0e221d6402d8647029e41c45aa8ded01ea00fc53a40f5820a507c12080f90f0603fc388875900b6191c0a7907116aa03d4263810701ee00fc5364107807e2a02082d41f048203e43c180ff0e221d6402d864720e22d1a07fc4c701fe03d40828e371961041607b8c8c81ff03e43c1814f1bda41c45b38b55007e298a07ec55317d503e671b87830eaa1c341a380f901fa049464240fd81fa1e0c3ac805b0c9203e43aa870d029e03fc6768d9313da00445e640ff8f061d54386906081fb03e43c1814f1bda131c66640f98f06053c6f68c97029e03d407b8e37195903de519884f10e2157427285771b06168207ac7830eaa1c348bb40d389ca3eca033c2cd165500a6069806709d2322c01489bb0482019c3948dc08053019c2748029190d019e64c80f500ce03dc08b40f580523252033ce3701e900a603380f500062b9401485a71c6e255c8af406780ce03d606980f50e8e201c4a28c5914d603e408b81c919be169c19c82550c56002c9de80cf0ff903e68a0942f230a26c412088a5073221ec31590a30b4e337a07ac02901ea169c06988072966337a07ac0d30052201c04f862a81a704942638fff022d01368a081168053013401480b9a2822e8c08b406789c6034a014c02900ce1d1c6a44067817200a402684e300ce1ca49e58dbd07b204945cf40678052019c05c85d1059a1d8479d824122b502e601489950052013427484ef0172156c6418c4f125e2c6205cc9d31f5a24bc5be406793ee156c67b402989c61d1c01480671de2041a033c76100ce17448ad806b848226ea033c029009a016c03384f511e23174071800312fd00a60268a2d009a1d7407a94cb235a000ca0c869f00d6461401488ab279a1a842ea90b280d7000ca0c8555022e52bc9a480b9294500a62ed85550e823e9c2b8838900d600a400e833d1b3503de8c288a510f6133a07ac7611376532c1209162817303744c7406b80d618ec50f406ba832532c03585db143d01ae9338ac7131d013602685c7022a019e2718ef0809b0454271934f009a04540338115248e48dc90f872507b236f465540678aae13dc276849f291e3242026c5c7022a15542718b3b023e130402684f70171013639283d91b7a04542718ea71955012612e8cb4808b0df49144011808a0e7c0084045808a012407b804d074e05845a4852120e1013602480f7008a0e7c04e8c150c820dda024c3930abe01241cf804c809301241058044809b304c5ff8b7b0e3e119427587e6802301142af84c3002201345ff846509d6019c391806b182d013610580488023011407b804d24f60042026c04501ea01341cf8161123103d628a83a7073e2cfc1ba8c0a808b0e4c07c894101ea03f407b8cc1009a0114647404d8726157c2bb872f09ca03fc43888c70b3e1df436583a7009903fe4278eb3211a1a04a1140fd872603e41cf805b183503d61c980f91282157c2bb86c90b2632ec336871f0e66039c1d38489198221c45a78ca9009a323c4ee8c5712fa03d207cc55f0aee30fa022c0f70726157c98a80f9030647146da88650d3e229c8558cc1008a331207cc577187e32a207bc3930abe) (q (ReplayFast.packedGroup 6 0x5b661b83a316e5016619c85dd0006356c067805907b2171c641917f19221264a4e40f186f230e2018cdcd02ea0e4c5188b9500622fa45c480f104162e2c587403182ea0e4c0188be11b9a2e540b98171059a4cfc0b68be50d26059a0bac1731b9a00c43b2876311a626f44fc817514021c941669185066a4d1c99f9363114a040c120824910f63fb48f890a30b9a27ec4fe85af0e821d6c4f9871b0f4204dc4f3417592e22e24078820b133209744fd40319b9a05cc2d3825102ea0e4c4de8031140105d65ca803117d105ce0b8898107262a9a0b8c391073226a2042ca1904ba02120b6d185114a21ec12090a317c2169c553409f8722027a0b4caf9267a2bda083d33f02d2094408341698d02059e085933f04920db49a393631a5e05940b3826906c20f54077835282cf4dec0c041658eb64d1c9b1933f0bc61d04099910f073a052c6e38a8a820f0db40b58107223d058e650868d15a905861a782cd069e2caa03bc71f0e422a245378077002d057e66f8b50824f421c3bc812682bb15e401b415b802e2e320acc05b002e045a064c2d9019200da050c4ed0141039636f8ef31a0502c600b805b121a02c2030c06101c9055e43b844082ab156c2a94153a9622fca098c17f0695039612582510d3a18142ef8bd0816302c4801889e8163008c00b8b3280471dfc321815d004604c420640ad8162223a011c0230565023e056858e80c3094432280170436190c030401fa4423b5400f808f01c9053e11386fa8293088c493414786e2005c3208f8c828b173c8c288ab0d4242ca090c01706de004a07dc31f130903862088016818b0db469740c3a9ba4ef49e5406f80de2242050c06f01c101a6037806880af01bc062404780de3d2201bc06f1041004e009863b1c5a176c3a084010c620d9c01b93b51fea44a201bc63b000e004c31885db006e107421590970c061dbc3378a6501424b7201bc63b000e004c71687410bb618c41b39025006e250c9334037808e18ec30684211d1e1044009863100020d3c00391bf1f52015c7d780c3006e3d4c1f583ef1f6a409420184010bb603ec00186b914d62fb496e8f8110fe1bec76690cd08bd03ee7da90251c5a1d042ed836701423e3496e825f11c229ac163931a81433f3c36140478c7640940038013237e3ea402b863108021d0492e843d008e250c98740578c6218ec20885db0bde108c213841b204a3a3c92e936d212e3e8484a8ecd1dca4b744a192ef0a5d004e003863b1c5a176c3a086350bce09b400991bf0142108c20d902524ba4db484b8d27212a149c72891211601004e20085db0c7618d434893b51a86015c009849d2081028631d84010bb618d48df80fb083a108405040fb8c76176c9b686030a4e1dbc890866f198902862ed863b0c6a38b4812843d07de2bf40098ff101f627d2003c63b000a048434d85db067238b43a084010c62028400083671f5e001c01493b51fe9001e20885ef069e3ed420e842b0c06227c7d08e8f0d02112401c80c31f520d441e2874f07be22ac41a865d0f3e42943d680070da104862ed83390c7610442f787411f7a18d42f3809b080202847478faf08b204847da841d26da227c7d08527089200e489090231f5104862718029087a1a449da8d4307de04846cd90408143108c20d8fb5113e00a200bc0a107a6008419a8027005a0f3c00b8a3d00560f44950840c81430dbc88a8409080e0c5c19a8d5701420d8a0a0d2871981049630b843b208901b603681251b09007600e800a827f0f5c61b411b84ba046a09ed27f24d62aea09cc521007d04de7bc8fdc826b09241358297209d04c632491f4825f0974096c37d0065047e1bc803282370c0c8dd8e1081e30dec1058032814313649fb408d97124c4203bc943024a0fac6fd83f8802b0e6400a40758abe07cc2bd85a080e71a1c333406f823e01ba038c6830aa501be0379185023501be48c811b114a04b4037893f0f0e028403882c506da023499f407180b622343cb807700ea243c1d388f906da01c44b1816b0cd63e0431f893480e34d1c081836d0f0e01cc038868f28da398472a86710aaa257c9ac894911aa06bc1c0895081432294431811b01da046c05080f1058a04c2078c07300e201d41b6934702d63afc78b81b91fd1028608d807300ee51b4050890f12120b1429c936306da4d1c0788bb88143046c05082c5074e23e2046c08d268d03c603980750ad63fa469791051e2d01be08d88a5025e016c9b185a7267e4d1c126893f00de1e1c560864501e231bc78c412f8236169c40d8903025e0e9c471412f80e601d41c8838d066623d2096c919025a046c162812f026323e41d3890e825f046c2d388e5114a1ec43458131048204bc46e413181da046a096c919114a21ec096868902620c5c037807300ee01c49b1836d066a4cfc9a38249048236642f989350b9a1d0438d81331e3e3b240dc813682671d0496381b7005d04c62f7807300e201d49b1836d267e4d1c8828ebf1e2e40640dc9088825b22943d8811b025a169c99f824111ca01c403a868b025e0aec1c888d8825b1ec40388075267e237c1208bc9025a258c3ad934702064cfc19a836d26c601bc47488eb049204c49a28a3d0bd22f52098c863109e01cc03b853b12b23e744af8a33098e2522097c07100ea0ae2096c11b00ee01d45ef9184824f) (ReplayFast.packedGroup 6 0x84018811700f60a9400580590076014203dc08100f6018401a85a717c102061cf802100620e9c592407b80c200d40108031022e0164005803b15e9018601a80310211016601a8059004200c408b4059806a00c403d8a270e56008451f806100b2169c19c8a19048202ca03dc03500c20164018802100f22c9470888a511561ec43cf85a706722aec12080e507222e5203cc03102e50186018802102d901660188051021200d2028c03116da00840304045a30a229443d851921450086010803500620b12010c0350016328402880450eb64ed42ee8021067200b402c807914622a9c41b930d04aa09349a386a502662f8a03ccb4300b6002c6508079248e320a03cc07900b201146508035001630f4028807b01022bcc06e869b06b1020601a805b00f2002c1d6819f033a328c2018c9080f70114650803500b6002c61e83ad033e29e453d819d080629c203cca5b008a32843488035067217743068c2300b21a94028872515c2021202cc00b19420144022802d00422f9a016c7870149008602d8045194200d419c800b00a246144528c3d276a01cc016802b00422b04923811500b20e4456a40598e3a01642a940738bba1a4407a817f089a20da029c0f500a60a646e24045994201e40408035230a22944468051008a2bec68b828b074e016c0398b7300f63452040c035230a229c028800b0e3a1b2491e80810f12085c40a8af90722153426392b319b102066528035230a228c7f188ab0f3e014434f83a7010229e450c849b013d020601a918511561e7c02886df02ee05a400b807b86da001a03ccca100a200d403c8be514624ef455340799942002c5f3890b012e2d6493e40518b4e00d2022d259001500ee2ee8131012d00d60058be9074e45045ba4031a282002a011c69b0d4a050200ac2b502e23aea005c03b001604e4005806d006200d40408045001600ec00a90790046014408a949b144e2a545928b6b060248040fc882680a301e45b64015808a008c03d8051010200d405e80eb1866256c00a8aba81d702f40288045010200d41d18a9516de539400a40bd808a05d2028c06d0015011601a800b004603041b88327008a3854036873d28fe49cc028935918aa095a040c0350016008c4b889f9137a260418083a31332030419389ff112e051c4fd4035804600d465040798416018201ac00b006201e404080eb0b8e02f45c483710e7a51fc1208ca7066a1c7c52d8035159a30ca05eca5b02e601e404080eb017a171c01884ad0cf6002c01d8139164a1cd461940bd817a002a075c00b0076023628d878120e600fca4e4081801600ec324808106fa407a040c00b010201b42b740818d2e096c6ba4079801600ec39c90790102311434b80790ade46d46ba4081801600ec83c85c7041600c44eb8a5b181e329c64f81f9024d012e41f801e8017002c654403d848a3f9201dc00b02c6056c011803100da0df404084e3011a139c278803d007633d471e8d0e807b29c471e8a7880770df400b804b007600f464b812d04ba2d7a025c15b07b60df407581151a221a24025408d86fa01b402d801702b6008c0188a6919aa302c38f808d0e7200ec3708cdb022a321434484651ae502061be806d00b6005c0ad80230102335460589e7011a1c7c39c803b0dc2336c5908c84811b29a45a9812f19ad020652d805b002e02044de83a3133102060ad808106fa016c018856101e20e8c0469477184e0494619873900762e543708c37002230ba078c017168502363bf854f186d020602d8017004601ee5b68061874630c2022c13d027d008e0228f29008a37fc34c800b0102008c0308d188047023400b8081008a008c03d80bd94c634540978b72811b01143bb837d010201140058e631a3102060bc800b008a094405e8081011902f63418ca9194a191c894408d808a09440058cdd011a191c1028c0a810301145b08777030a002c01887210aa62254040864714fe330435286d1061603c2040c69904a20202022c00b195205e405e8139008a30b40b6404582f214540c2803103162aec51f8c0b0e4230ac0228c32831705e41cf83a3185a2c3a046c08d236506167568c8282f3016c607801702e70e8c9114163802e016c90c40bd8016008c654400b80163ab44ba839f1906131c4b9400b801600c48af400b817a01640058bb680b3329c3458ad4801702f40b186c902e602f40b189bb04aa239c1268ac1001602f40b188e700b20e7c59c40bd82f202f4083815d976e0e7c60740bd8062457c2aa815d230a229443d80bd030a511c0c4c9bb1e0a4f2a0c2c03122be05740c2943d028a4ab44fd418582f200c48af815d230a229443d8335002e02f43a389bb0482093c12490a327961a4c03f82190a9635220aec5a7006205f42d38be102ba05e62d3817882fb2df48af40bd8b4e02f40bcc2cd16da0e9c5f040bd8b4e1c748c288a5017a2f844fc8a03268205761cf8107186102f643c8179230a2294018811501ce04540188fff0206327c4eb9185115e1de44568767114a1e5c00b84110e4a0e7c0fc81ad0362241c5188bc7076621cc8ee81d9017a0bec0ae4179806221e408a915f020e303a0bbcb71277a2a520b9c05b002e05b4001817302eb28fc1d18a2682e7169c8c288af0ef2526c4cc8b25152a51d45b5417189ee461445586a10e4a1054825877b0c31)))) (q (q (ReplayFast.packedGroup 6 0x2ef42f187410e3600045c78b3d0d2601fc8c288ab0f3e1d1c2b386710f160154028869b0fea39f424e8295038d01562f1875b0e821c6c5c7819121de292434d8051a52228ba022c0250bde447c8c288a510f600ec022806b0be501162e88bbe807b03b48c288a510f600f401d824121462efa01ece370072009401d8b3d230a229443d80010eb61a4c0228055048217cc380884f295239fc254403b800200f43ad86930076011401c9185114a213c000871d268e45049ac8103020e3a9442a40458aaa2e4c08a403b804a00f4000869300fe00e48c288a31fc622ac3cf803b0ec21564005839f299e30640a28c150e82178c0288fd5008a0a5c72f869b1492112c19a8ee880a30cd4124824f1b3501162b88001230a22ac3cf808b05ee1dec9d6403b873e1d6c8c288a510c6000460c814501ce3054a7987410bc60cd4a18871b090604d401d849d181a002c2be8536807b00e40129185114a223445385ef0e3a447c01e804500a215341c78c190706518a028d185114a1c94451888d09460e7c60c838728c501161cf8c16807b009401c8045267e4d1c081800104920db49b183350bde447c8c288a510f609042f985cd109e1c74661893b028a32f43a08d9b001652dc9a18caf1a82277a01ccbb30072322c1cf8045181500e60008693004a32345d98145191224ac1cf8c0b01da09240b24025804a00e4605839f176500e68a086c900a2020401e80590822461401c839f12010206028855d004a4614452884f01010146012942f230a22948a0884f00a2533c040cfff26b2040ca7c4051a30a229443d8241214602044ef89d9288e15540284087873e2efa040c56100a30e7c8c288a5109e3ffc9ac81031d4a2ed201cc397115e1de4456876709e607e49458c530766115c0f080c8804b0314000c03900021e1c16285ef267e4d1c1b69158800300e41629185114a21ec000808721450006046808100720b148c288a510f60d3c2f7874700b24cfc9b1836d04824d9412b91051b8600040128233029e3e043258741098e024c34d805127363df471b862a81273e043108f82811b020401c82c5268e040c8a08989098e2ba42b093590f422bc2043c241267d02060498e370073021c01c859301262a8404380390b260e7c0404087a2820422040c093156901ee02c8e1700f500e6046808100b200e428789bb0482021c04a9185114a21ec38e85f907b235f40aa800a812b1a3404c88fc810f26dc01ec39f134500e604b803912f2533c04a4039812e17bc0b0808112f6461445787791156200c45287b110f61a3404d82451c8a44d48db8301007a3fbc2f982b704fe00e405f80870ba60b7c8d3826681374614452896b29463e3a04bd185115e1de44528097013603a4a5194108137025c04cc39f1541025e6058561156a02560408112811b024c56b4085a63e0162040c081228225da040cb05069e0b145e2407b8a1e020203cc0ad225100c6018814306de3b1400b850b1376026c0bd4031a6b201e403d808506f200c40464033874e2f2a018c2cd0062100c019804914bd02361668b46810b0b340b08b2880f70b341d68161162501e6108914102122caa008cbf500224d6403c4011a2da310c0428b85268e0db4008880d00162fd48a08a0d1fd2060c7918e370b1100460468011010a2e12008d16d18864d1c1b6933f012a00443c48148802345b46219347267e0db4683807b0022283204ad16d18864d8c99f836d268e0cd403d8a0d12ca02547ce856313d608b49b2849d15fe1a4c06a4095a2da310c99f836d268e341c008cbf51a3e004404c8d28811b02149ac8b84810b0e9c5fa4083869e020c660407b80f62fd2040c12b1a9e31c49528235077a535c798407ba28201e61d38b8480e3195438e8683230a229445588a30f3e3f8c5dd8a6709360e7c17b807126820e141c18c1313b60db49a3816b25323c5a036c87919d1018649e80a11961017e16d82e504fd01769238059802e0052029c48f26ce017c6994051a88606342f287d8807f0dcc1ea403b8e2a24da01ac6910bba014a00ac03102b2169c00a80b7109900560188339002a056412a88f7049a1d1c01a8650802b0054018833902b223dc2d3805b0e8e02c4392874b115622bc4018779007e00ec60c8255049a1d6c44f869100b60c9c091824102b6014418091b7050609fc0f8805d04b22c443c584790eea3e4c2b684b308320254051405187462a6a01dc15b0062016c0ac80150162227c47b8339007e169c12a824d0e4a1d2c1938123048200ec059830b162211e44a58f92807722ac3cf88a50f6200ec55a403f8b4e0ce4392824114c600fc51d8a630e4a0904059839b142500fe51180b3142100d634889e504dd00560188339048205642d3805b230a229445587b10f3e00d400a8a3b156a306401dc9ef01c900560ad805b0062169c01a91851156200c19c815904821d1c04b80b7000602c404a94cf0c66061c58f8a3b156a25dc60a8c1122be09748de8015050100d60189185115e1de43a385a7006a00ec04b800307462a4c4c99475168900ee8c288ab0f3e22943d880310b4e0ce40ac824107462a4c0548b4c806b0e8c51240318212008602d8b2a8017057402d800b004201e4284803f181d0086005808d00f2002c2c48021184e30bc2bb806d06fa14840698c0a804304e4005c03500c2) (q (ReplayFast.packedGroup 6 0x1992021c1150e3a461445280430aa6169c8c288ab0d42011c025933d22a22b72025cacf00960e9c5fd404b9dc22b3a023c7cd008e2fe41d38ace808f4ef456d40438b4e489201ed1410032016400f836d0026169c019803d230a229408a871d008648942a94043930e0c6c4d9403d803200cc00f86950f0e016419c833506da4d1c3228013000a38b411180290eea30a47da927d003a361c0a880cf224e15bc013808f128d0066019801f00321a0401e8339049a00ec02c915f01b6009201ec043003d006600f85a7007a155400c915f0087169c4f7401980322ce201ec04d003e0ce4126803b0b4e01640198043007a25dc02c8339049a169c08b915f11ce4c1c067403d81b600f2021c7470f1648943ba875d12ee171c8af4033803e000c39280b90066010c08b8047244a012c705812107e1012e4c680c32879011e02180330172007c00380592606045c3928003024200e491283f11c15010e3928007003e02e401980430006489470589b30e4a001c00f80b90066010c00192251c160994533898680870ce4126803b00b2000c021854b1c0e38744684043931e50649de94ca8073263c526930d283100ce2d3801f807200cc00f8063010a00048ea817c807300cc00f80630002131c4d74033803e018c0009387008600cc00f8063000e012c8af800700c6007c0198043008e000445e85611412260c9de80391415012e023800115ce339c8af93bd117a00e46744047822a00049c3915e8087007c8ea40398a060162019c01f00c600049c391d500524c0400091ac8043016406f8043068626ea00fc01f000232da00fc00700c6007c0108059230a2294000871d223e00cc00580372686276a01bc001177500ce88f918511463f8c455879f0002158c0198bf300a248fc929869f0f12232c2b884610b8205bc40a40338822000401980e3006e38dc4e0403780020e4c49880568067000465c4021803e018c00086970066008408b84710a8a0c7c8b3863f009500ce00f80fb000200e45dd401f800232ac02380630002007c2af80370042015401484f301f200cc5ab4055822e4614456876713763eec07f81f1218e16941788f90806f011c00f93590d9200a40629185115a1d9c000803717ae0e7c606403780ea157c00085772456354c945859f0d5e1ab40fb891f01c200da00fc0470d2e461445586a100c6001c00080550042045c4cd8787063e3b84503863f26260c8c00f405580c638840008063008e26b402a915f018a498a02ac0012772280c1cf943b1381011e000804700aa01c4031804700aa4614452800100d21284032911f188101960008a0b0abe4614452871d020e0192034c00100da0152032d34117e5011e0008d1d229a2ddc8c288a31fc648fc0038a6705fa00044ae88ab0f3e494c18680471086115c070846880c7450402ac0010c25014e1da927d0422404c3b487710e321c349b4882880a300045f88bf301c62e6201cc001073e304a003c0510072169c02e940900b2001c2c9805d299a169c8af88e70f1e2b8a01cc03900a3000452f4039945e00e44b785a700a20e4450b40518672093401d85a700b2001c2c981150e8e01448af88e7019e00ac0c994d300e60e7c59c83a706da495c53040518b4e001c2c9811515c6457a01cc001033e00e4a0483930b4e28d201cca2f033e001c2c9811500022964279803926020e7c5218c1f020e0e9c51440398072298c52c839f000e13cc2c981152602016419c85a70076191412688e7158202b400e8a468073001c00086c9007229b42d3872515c63cf201cc00709e61b242c981152602000452f85a715c5002608b800900f1001e0038287000e016400e80510672169c12a824d11ee2b045318e3714361a2c26381150072457a028c0011c6e2a02003c007268e040c2639185114a213c9ac8e3714e6045405a400786de450402c84110002014452188db148225b42d380070e4a000ca0a8a15148a298c345806880a30004028839f146901468a080590b4e25a452e892f00062b8ca51915e807b045403283eb110d00ee12a833880730e445dc40258aaa3ac408a40018002131c012400180761a240128001007a0b344dd94f3230a090445286ff10f617cc85185cd0072444c0c4893b0e820cd47bc8b90807300ec34489bb04824614452887b0be6173401280010d2600e438c8491091e03d4080807d026d00e600086930eb600ec344803d137609048c288a510f617e41ec94f30dfe1554364802509721dd43a380390f1500f60848335007901163ad8da113c100f62f78025230a01ec452887b004a15b4000874700761b243c58ad1007a021c60b403d9a62428a01dc03b004a000401e856d20ce011434b812900a2303460a918511463f8c02a8d8d00a63044068800a80ab1d6c3ae8c17001615f49a9405197b203da022c025007a00ec0318c18807b00f4166403b873e00ec3ad802500022f04a7880250bde1d1c00083ad020a2ed45e09185115a1d9c452887b177215dc276928b134604a45de85cf00b203cc1928d0c8077021c8c288a510f600ea01ec879004900ee03590a28073143c02c402582120114012803d007600e419a80010d2601fc5e08145177a178c59e9185114a2e3c7e189a30eb622ac3cf886300a2002c0808559286228bc2058e65176a1a6c2be93211fb101463ad8bc1028a) (ReplayFast.packedGroup 6 0xfe00092148077000490540398002258201bc00112a900ce000894c806300045b4402f8002323a016c001169d00ae0008c9c8053000460d40278002331a012c001196500860008b5c803f0004542401980022baa00ac001178500360008a9c8013000453b4007800229ba001ccc5000300042d3806300050006003801f00022d1c003800300020e9c1d180531731001e001805d0e8e000c00a8009005a006419c88370bba1a44003800d08223be2003c0250e8e000c00a8009005a0ce4120801f004e0064003839116162f3c08d8bcc801b009400c8725000e009c1c8800d15c21a945de400d800600540048c3d07222ee42798747005a461445687671156200c19c883704824ed400680210015009e550801f0d7500960018015001230f408a874700060054004802d003e00dc8af4009800600942b58019002a007c00483390bba1a449da875b0e8e016401d824d0dce02ac0488027019a27a2013c343039500963a3801f0006002400a9185114a1e2c34886710016017408a85dd004a01044994025803e1c7455480370aa500368059057001a359a010c44b03263fd200fd1410005003622a80150caa001c0e9859b018e3e9c235805f001a01ba001c015003e006401980030d2217742d38269004200944bb8027002a007c9da803b1376093402c80210a96169c0018019000e00e48af402797a60e7c430402586da4d1c3c489268043006400a80330006007c34885dd04d226ec12685a700424d1c3738b35007d008601089bb003e093401d8015276a461445280590e3a009c0128552804f007c2d389768043000c00c8015003e4ed43ad80331376177411485a7048246144518fe311561e7c45287b100b210443b080211936018465f40218ec6006400a800726aa03943a2926d15a5007e0018021000e00cc8c288af0ef2009c00a801f00521a4c70089bb049201647ff8111290e032c34240218056009c00180190e8e192c0008033230a229402c80150e3a498c2a986810542054c03f802126b20dbc28e8fb5073e081a015c027000600643a3864b1376016400091ad0bee304c0188021143a0d0c78940278002461445380150e3a009c3408693270e18bc2a64027800200cc00a9363000626ec8c288a70e3a01fc01382a1288646ac9c391050302153407a8f9d240d009e00a81670065000e019836f0006009c00c805908e226ec00a868f0f0a2a8c1248033066a00a47a880d720ea0c14238868f0a3a04440158b03057e09ea015cab70111009e00180330052169c00a868f230a2294431875b00021d1c903802700160dbc43c93591ffe04442b78cfd0b12040c29a8fb911ae10fc10189c2804f00cc1b7800300660cd400a80270ff6381c1074027800600cc83a89bb04920cd401485a7002a1a3c00c875b000e00043a3802f004e00ac2f4905110b24a240af82bf06c2053436c402f806641d408189bb049200a42d380010e8e010c18c80ef005e4d6446b40438066006400a8e311f89007e00080468007000c8c288af0ef2001c000801f0086011e02386b715b2276ca3a8c12808726ec01980590086005200fc003002a1a3c4dd803300b21d6c9b18d390aaa007c021d3b50037093400d9486803f26ec0199185114a0054000871d270e0bbc2a9869b26b21adc915801e803700ac06791aa8007005434789bb006601643ad8003235639840e180f50e2a1c242f588290036521a01ed33f268e1e1c8ac4037918a0e9c4304033802a016401983390b4e00d401d8037049a17749da802f0d221a1201bc01d013900d632280ac806700cc0008019000e01240338019023d00ce0008b46806346b45be850f1ac9007e0008c948033000400c801f08ea00da00fc3350062006400f8033054200d401e8042808f00040574043800245044d79207192a311c655403d806a006401880330542007c0009141098e273c9c38cdf260100d671b80190066000401882a1002a178c3a09185114a1c748a089af006a42c48d68552806b00044d78b7d096100ce0188015175a18fc02c4031802a3b7402c84011f8900a612789ba803f00c400cc0150d22016419c85a7014e393401a85a700b2005401d93b50d22029c19c824d005e064c98281210b5e39341ec92f5003a0f3200ac019098e007c2d38029003e00f447b80190086005402c8339049a261c0198e4d0ede0ed2019c01d1fe100a600f803d008600cc00a872500b2100c014874b114a213c08a93010d0219e492a8e4d07b20e9c8468b64802b005400393bd154246144518fe3000e4ef40198043007a0e9c54b805922e6100c5694015807a00cc08a801522be19e41d39256802b010c00c83ad0066011c5dc801515622f3c02c819d08062f6a00ac01f00662ee48c288a5008600f408a80190e3a1a5400a878724b618dc906804f07b236e40258671017645fc20189a7271a2a92025d18511463f8c005857527121a6c2018880808f00f41c886ba808700f401981150032007c0038339048244ac0218015043619149408047230a229445588a3111a1a847f1804b009a0144343849507221aa48ef93531dc24e24915843f0ae22c344d08e850015014608a80511e9a2c5c24a825d055246f2028c3a7169501360268a99074e2aba026d18511561a8435d8ee11519012e56d811516f212541c88bbc808f1c945dc924b1df6))) (q (ReplayFast.packedGroup 4 0x38dc01480250056055c24289ab10a100360318061267e09440088241066a0db40008743006a265c02940098002018c003933f04a20044120869f0cfa002408a8015070646ba004c00100c6001c99f825100220904851887b06da1e2406c40058eb61a94002802300a619d4099400780ae00b2002c69b0d4a0162000c063004e1e1c014804300820014007834d02060004003801f14d6017c004400180c6016c313933f11ee0d145ac80110662001495580010802168a000c02900a600040108031001a014442f400f804e010c02080630e6e018c313803d00c6016c3138005268e040c00d80630f0e00a401980390f6e017c01b400580c6016c00e80450c8a003c00288f6808b018c31381190e6d010e1bc8062806b4d8c01a40419c6e018a01ac335008a04d42d7402980520104021804d006a016c0314029802a0e7c02586270051012e03182f50095018e00a839f0051002e1d5800a808f128402340618d26042a02fc55d0bad017638f8acc809f030425f4047822a15647ce800a806b00d4a30403b809e011c516803a80b329240294057874e0052000c00101050046000801080ab000403b40238002008a029c001198101460008a2a809f00045b1404d80022b0a025c0010cd901260008208808f00040874043800252f2020c0012475) (q (ReplayFast.packedGroup 3 0x434000809d002e48a4000809d066a1cf41b280030286013c3b492848007000461680168003018c263806300b6000c00086c9000e0db4006801300a61a94002872100aa38bc71580190276226c1818e12800b0004003806300b60db4006801300a61a943968335268e000c0048049000a00a42a9919701fa22542b887710f121b4417b83b9029624446ab9427001500360318003000e4cfc004833506da000400282410092004402e805326ca27aa005c03f0015002603183792026084408e83b5281a21fc1dc40058076018c5d18114800700bc0008063000e4cfc9a3810304924d8c004800300c21a4c0238005001a) (ReplayFast.packedGroup 0 0x837d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39912 : (runProg 6 (evenMask 217) (s39912,get4 s39912 0) p39912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h103 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u12 12),Z5034,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1794 99),Z5588,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2602,Z6448,Z2602,Z2602⟩⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5172 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2081 u103 103),(R (R Z5708 u38 38) u102 102),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2772,Z6825,Z2772,Z2772⟩⟩,⟨⟨Z436,(R (R (R Z4377 u38 38) u93 93) u102 102),Z436,Z436⟩,⟨Z1193,Z5308,Z1193,Z1193⟩,⟨(R u76 Z2272 76),Z5799,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z2945 57),(R Z7253 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z606,Z4929,Z606,Z606⟩,⟨(R u31 Z1448 31),Z5495,(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2423,Z6104,Z2423,Z2423⟩,⟨(R u126 Z3302 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5088 u84 84) u93 93),Z811,Z811⟩,⟨(R u99 Z1848 99),Z5610,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2645 99),Z6532,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1074 u93 93),(R (R (R Z5224 u38 38) u93 93) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2136,(R (R Z5726 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2828,Z6888,Z2828,Z2828⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4453,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1224,Z5433,Z1224,Z1224⟩,⟨(R u76 Z2288 76),Z5843,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z653,(R Z4966 u93 93),Z653,Z653⟩,⟨(R u31 Z1558 31),(R Z5519 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2477 u64 64),Z6188,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3337,(R (R Z7746 u28 28) u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z5120 u84 84),Z864,Z864⟩,⟨Z1885,Z5640,Z1885,Z1885⟩,⟨Z2700,Z6676,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R Z2188 u122 122),(R (R Z5745 u38 38) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2874 u103 103),Z6976,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4547 u38 38) u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 Z1322 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2330,Z5942,Z2330,Z2330⟩,⟨(R u121 Z3059 121),(R Z7491 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z696,Z4985,Z696,Z696⟩,⟨(R Z1658 u94 94),(R (R (R Z5539 u38 38) u93 93) u102 102),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2501,Z6272,Z2501,Z2501⟩,⟨Z3386,(R Z7813 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3733,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z940,(R (R (R Z5144 u38 38) u84 84) u102 102),Z940,Z940⟩,⟨Z2030,Z5669,Z2030,Z2030⟩,⟨Z2735,Z6748,Z2735,Z2735⟩⟩,⟨⟨Z387,(R Z4184 u84 84),Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5266 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,Z5770,Z2238,Z2238⟩,⟨Z2913,(R Z7072 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z584 76),Z4668,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1388 u95 95),Z5474,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2367 62),Z6020,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3191 62),(R Z7578 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5009 u38 38) u102 102),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1736,(R Z5560 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z6352,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),Z5043,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5596,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R Z2611 u122 122),Z6472,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z270 u38 38),Z3789,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1028,(R Z5181 u84 84),Z1028,Z1028⟩,⟨(R u57 Z2095 57),(R (R Z5712 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2783 62),(R Z6837 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4391 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1199,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1199,Z1199⟩,⟨Z2276,Z5811,Z2276,Z2276⟩,⟨(R u121 Z2955 121),Z7287,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4934,Z620,Z620⟩,⟨(R u31 Z1459 31),Z5503,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6120,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨(R u126 Z3306 126),(R Z7692 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z5096 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1852 99),Z5618,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u99 Z2651 99),(R Z6560 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1078,(R Z5228 u93 93),Z1078,Z1078⟩,⟨Z2159,(R (R Z5730 u38 38) u102 102),Z2159,Z2159⟩,⟨(R u63 Z2836 63),Z6919,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z484,Z4499,Z484,Z484⟩,⟨(R Z1231 u84 84),Z5437,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2299,Z5860,Z2299,Z2299⟩,⟨(R u57 Z3021 57),(R Z7393 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,(R Z4971 u93 93),Z663,Z663⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5524 u93 93),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2482,Z6216,Z2482,Z2482⟩,⟨Z3355,(R (R Z7757 u28 28) u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z895 90),(R Z5124 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,Z5647,Z1897,Z1897⟩,⟨Z2709,Z6692,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,(R (R Z5247 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2212,Z5754,Z2212,Z2212⟩,⟨Z2878,(R Z6995 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z545 u67 67),Z4567,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5459 u38 38) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2339,Z5964,Z2339,Z2339⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7510 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4989,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5544 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2505,Z6292,Z2505,Z2505⟩,⟨Z3413,(R Z7844 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3753,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z954,(R Z5149 u84 84),Z954,Z954⟩,⟨(R Z2052 u38 38),Z5674,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2743 u61 61),Z6780,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4231,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),Z5274,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z5776,Z2245,Z2245⟩,⟨Z2920,Z7123,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z588 76),(R Z4904 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1392 u95 95),Z5479,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2386 126),Z6036,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3195 126),(R Z7591 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),Z5014,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5564 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6380,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),(R Z5058 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1818,(R (R Z5601 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2631,Z6492,Z2631,Z2631⟩⟩,⟨⟨(R Z296 u102 102),Z3823,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1047,Z5210,Z1047,Z1047⟩,⟨(R u121 Z2117 121),(R (R Z5717 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2803 126),(R Z6847 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4405 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1205,(R Z5424 u93 93),Z1205,Z1205⟩,⟨Z2280,Z5820,Z2280,Z2280⟩,⟨(R u121 Z2959 121),(R Z7297 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z629,Z4954,Z629,Z629⟩,⟨(R u62 Z1509 62),(R Z5511 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6152,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3320,Z7723,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u65 Z845 65),(R (R Z5107 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z5626,Z1857,Z1857⟩,⟨(R u99 Z2658 99),(R Z6568 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z5232 u93 93),Z1088,Z1088⟩,⟨Z2171,(R (R Z5735 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u63 Z2842 63),Z6933,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4529 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z2310,Z5874,Z2310,Z2310⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7430,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z678,(R Z4975 u93 93),Z678,Z678⟩,⟨(R u31 Z1614 31),(R Z5530 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2488,Z6232,Z2488,Z2488⟩,⟨Z3373,(R Z7762 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),(R Z5129 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1921 u102 102) u103 103),(R (R Z5656 u38 38) u102 102),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R Z2717 u84 84),(R Z6712 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4080 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),(R (R Z5258 u38 38) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z5758,Z2222,Z2222⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7032 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4599,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 Z1352 31),Z5464,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2346,Z5980,Z2346,Z2346⟩,⟨(R Z3118 u122 122),(R Z7520 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4998,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5549 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2512 57),Z6308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3422,(R Z7852 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5157 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2073,Z5680,Z2073,Z2073⟩,⟨Z2758,Z6802,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z418 65),(R Z4316 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5282,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,Z5784,Z2253,Z2253⟩,⟨Z2924,Z7173,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z592 76),(R Z4913 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u90 Z1424 90),Z5484,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,Z6052,Z2401,Z2401⟩,⟨(R u126 Z3202 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨Z1758,(R Z5573 u93 93),Z1758,Z1758⟩,⟨(R Z2581 u52 52),Z6404,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),(R Z5065 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1836,(R (R Z5605 u38 38) u102 102),Z1836,Z1836⟩,⟨(R (R Z2638 u35 35) u52 52),Z6516,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3829,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1062,Z5218,Z1062,Z1062⟩,⟨(R u121 Z2125 121),(R (R Z5721 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2816 126),(R Z6879 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4427 u38 38) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1212,(R Z5428 u93 93),Z1212,Z1212⟩,⟨(R u76 Z2284 76),Z5835,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z2963 121),(R Z7341 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4958,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 Z1520 62),(R Z5515 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2461,Z6172,Z2461,Z2461⟩,⟨Z3324,(R Z7732 u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z5113 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,Z5630,Z1863,Z1863⟩,⟨Z2694,Z6660,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z336 7),Z3875,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1099,Z5238,Z1099,Z1099⟩,⟨(R Z2183 u122 122),(R (R Z5740 u38 38) u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2858,(R Z6961 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4539 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5447,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u61 61),Z5906,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z3046 121),Z7463,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4981,Z683,Z683⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R (R Z5535 u38 38) u93 93) u102 102),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2495,Z6248,Z2495,Z2495⟩,⟨Z3380,(R (R Z7766 u28 28) u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R (R Z5138 u38 38) u84 84) u102 102),Z917,Z917⟩,⟨(R u7 Z1987 7),Z5663,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2723,Z6718,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4135 u84 84) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5262 u38 38) u102 102),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u99 Z2230 99),Z5764,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2909,Z7063,Z2909,Z2909⟩⟩,⟨⟨(R u76 Z580 76),Z4627,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1360 31),Z5468,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u62 Z2354 62),Z6000,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3123 u122 122),(R Z7566 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5005 u38 38) u102 102),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1712,(R Z5555 u93 93),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z6336,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R Z5165 u84 84),Z973,Z973⟩,⟨(R (R Z2077 u102 102) u103 103),Z5698,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2767,Z6812,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z427 65),Z4347,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1183,Z5288,Z1183,Z1183⟩,⟨(R Z2264 u12 12),Z5793,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2928,(R Z7236 u52 52),Z2928,Z2928⟩⟩,⟨⟨(R u76 Z596 76),Z4924,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5489,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2409 63),Z6084,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7641 u52 52),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z774,Z5030,Z774,Z774⟩,⟨Z1762,(R Z5578 u93 93),Z1762,Z1762⟩,⟨(R Z2586 u52 52),Z6432,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),Z5036,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 Z1799 99),Z5589,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2607 u122 122),Z6452,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z259,Z3784,Z259,Z259⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5173 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2083,(R (R Z5709 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u62 Z2774 62),Z6828,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z440,(R (R (R Z4379 u38 38) u93 93) u102 102),Z440,Z440⟩,⟨Z1195,Z5310,Z1195,Z1195⟩,⟨Z2273,Z5800,Z2273,Z2273⟩,⟨(R u57 Z2946 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,Z4931,Z609,Z609⟩,⟨(R u31 Z1449 31),Z5496,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2428,Z6108,Z2428,Z2428⟩,⟨(R u126 Z3303 126),(R Z7651 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z5089 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1849 99),Z5611,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2646,(R Z6548 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u93 93),(R Z5225 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2141,(R (R Z5727 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2829,(R Z6891 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z481 76),Z4477,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1228,Z5434,Z1228,Z1228⟩,⟨Z2289,Z5847,Z2289,Z2289⟩,⟨Z3018,(R Z7359 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z654,(R (R (R Z4968 u38 38) u93 93) u102 102),Z654,Z654⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2478 u64 64),Z6192,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3351,(R Z7747 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z868,(R Z5121 u84 84),Z868,Z868⟩,⟨Z1888,Z5641,Z1888,Z1888⟩,⟨Z2703,Z6680,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z341 7),Z3880,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5243,Z1108,Z1108⟩,⟨Z2189,(R (R Z5747 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z6980 u52 52),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4548 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 Z1328 90),(R (R Z5456 u38 38) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2332,Z5950,Z2332,Z2332⟩,⟨(R u121 Z3060 121),Z7497,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4986,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1659,Z1659⟩,⟨Z2502,Z6276,Z2502,Z2502⟩,⟨Z3388,Z7834,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3735,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z941,(R (R (R Z5145 u38 38) u84 84) u102 102),Z941,Z941⟩,⟨Z2038,Z5670,Z2038,Z2038⟩,⟨Z2738,Z6749,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z389 1),Z4195,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5268,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2242,Z5771,Z2242,Z2242⟩,⟨Z2914,Z7077,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z585 76),Z4679,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u95 95),Z5476,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2377 126),(R Z6024 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z3192 62),Z7584,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5010 u38 38) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1737 u38 38),(R Z5561 u93 93),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2544 121),Z6356,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z791 76),Z5044,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5598 u38 38) u102 102),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2612 u122 122),Z6476,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z290,Z3801,Z290,Z290⟩,⟨Z1032,(R Z5190 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R (R Z5713 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z2787 62),(R Z6843 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4392 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1200,(R Z5421 u93 93),Z1200,Z1200⟩,⟨(R u76 Z2277 76),Z5812,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z2956 121),Z7289,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R u31 Z1461 31),Z5504,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2449 u103 103),Z6124,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨(R Z3315 u127 127),(R Z7693 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),(R Z5100 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1853 99),Z5619,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2655 99),(R (R Z6561 u28 28) u52 52),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5229 u93 93),Z1079,Z1079⟩,⟨Z2161,(R (R Z5732 u38 38) u102 102),Z2161,Z2161⟩,⟨Z2837,(R Z6922 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4516 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1232,Z5438,Z1232,Z1232⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨(R u57 Z3022 57),Z7394,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z667,(R Z4972 u93 93),Z667,Z667⟩,⟨(R u31 Z1574 31),(R Z5525 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2484,Z6220,Z2484,Z2484⟩,⟨Z3357,(R Z7759 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5125 u84 84),Z897,Z897⟩,⟨Z1914,Z5650,Z1914,Z1914⟩,⟨(R Z2714 u84 84),Z6700,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),Z3884,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),Z5248,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 Z2217 99),Z5755,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2881,(R Z6996 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u76 Z573 76),Z4568,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5460 u38 38) u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7511,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4991 u38 38) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5545 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2506,Z6296,Z2506,Z2506⟩,⟨Z3415,(R Z7846 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3754,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z958,(R Z5150 u84 84),Z958,Z958⟩,⟨(R Z2053 u38 38),Z5676,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2745 u61 61),Z6788,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z404 1),Z4239,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z5777,Z2247,Z2247⟩,⟨Z2921,(R Z7132 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4907 u84 84) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1393 u95 95),Z5481,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2390 126),Z6040,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3197 126),(R Z7592 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z746 71),Z5015,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z5566 u93 93),Z1752,Z1752⟩,⟨(R u121 Z2551 121),Z6392,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R (R Z5059 u84 84) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1829,(R (R Z5602 u38 38) u102 102),Z1829,Z1829⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6493 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3826,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1049,(R (R Z5211 u38 38) u102 102),Z1049,Z1049⟩,⟨(R u121 Z2119 121),(R (R Z5718 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2807 126),(R Z6861 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4408 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1206,(R Z5425 u93 93),Z1206,Z1206⟩,⟨(R u76 Z2281 76),Z5826,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z2960 121),Z7303,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z632,(R (R Z4955 u38 38) u102 102),Z632,Z632⟩,⟨(R u62 Z1510 62),(R Z5512 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,Z6156,Z2454,Z2454⟩,⟨Z3321,(R Z7725 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R Z5108 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1858,Z5627,Z1858,Z1858⟩,⟨(R u99 Z2659 99),Z6608,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z3868,(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨Z1089,(R Z5233 u93 93),Z1089,Z1089⟩,⟨Z2173,(R (R Z5736 u38 38) u102 102),Z2173,Z2173⟩,⟨(R u63 Z2843 63),(R Z6936 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4532 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5443 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z5878,Z2313,Z2313⟩,⟨(R u57 Z3032 57),Z7440,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,(R Z4976 u93 93),Z679,Z679⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5532 u38 38) u93 93) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2489,Z6236,Z2489,Z2489⟩,⟨Z3375,(R Z7763 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R Z5131 u84 84),Z909,Z909⟩,⟨(R Z1923 u103 103),(R (R Z5657 u38 38) u102 102),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2718 u84 84),Z6713,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4092,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R (R Z5259 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u99 Z2223 99),Z5759,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7054,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4600,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1353 31),Z5465,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2347,Z5984,Z2347,Z2347⟩,⟨(R Z3119 u122 122),(R (R Z7529 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5002 u38 38) u102 102),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5551 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2516 57),(R Z6312 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5158 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2074,Z5689,Z2074,Z2074⟩,⟨Z2761,(R Z6804 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),Z4319,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z5786,Z2254,Z2254⟩,⟨Z2925,(R Z7186 u52 52),Z2925,Z2925⟩⟩,⟨⟨(R u76 Z593 76),(R Z4914 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),Z5485,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2402,Z6056,Z2402,Z2402⟩,⟨(R u126 Z3207 126),(R Z7596 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z762,Z5021,Z762,Z762⟩,⟨(R Z1759 u102 102),(R Z5574 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2582 u52 52),Z6408,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),(R Z5066 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1845 99),(R (R Z5606 u38 38) u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2642 99),Z6520,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),Z5219,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z5722 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2825,Z6880,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z477 76),Z4441,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1217,(R Z5429 u93 93),Z1217,Z1217⟩,⟨Z2285,Z5839,Z2285,Z2285⟩,⟨(R (R u121 Z2964 121) u122 122),Z7349,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z650 u93 93),Z4960,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1554 31),(R Z5516 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2463,Z6176,Z2463,Z2463⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1864,Z5633,Z1864,Z1864⟩,⟨Z2695,Z6664,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z337 7),Z3876,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1101,Z5239,Z1101,Z1101⟩,⟨(R Z2185 u122 122),(R (R Z5741 u38 38) u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2864,Z6963,Z2864,Z2864⟩⟩,⟨⟨Z519,(R (R Z4540 u38 38) u102 102),Z519,Z519⟩,⟨(R u121 Z1276 121),Z5450,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),Z5910,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3047 121),Z7479,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z689,Z4982,Z689,Z689⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R (R Z5536 u38 38) u93 93) u102 102),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2497,Z6252,Z2497,Z2497⟩,⟨Z3382,(R Z7767 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3725,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,(R (R (R Z5140 u38 38) u84 84) u102 102),Z922,Z922⟩,⟨(R u7 Z1992 7),Z5665,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2729,(R Z6721 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z369 71),(R Z4137 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R (R Z5263 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2232 99),Z5765,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2910,Z7064,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z581 76),Z4628,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1375,Z5470,Z1375,Z1375⟩,⟨(R u62 Z2358 62),Z6008,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5006 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5556 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6340,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z976,(R Z5167 u84 84),Z976,Z976⟩,⟨(R (R Z2078 u102 102) u103 103),Z5699,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2769,Z6814,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z428 65),Z4356,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1187,Z5289,Z1187,Z1187⟩,⟨(R Z2267 u12 12),Z5794,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2929,(R Z7246 u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4926 u38 38) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u90 Z1433 90),Z5490,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2411 63),Z6092,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7647 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R Z779 u12 12),Z5031,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1763 u102 102),(R Z5581 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2589,Z6436,Z2589,Z2589⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z5038,Z787,Z787⟩,⟨(R u99 Z1805 99),Z5591,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2608 u122 122),(R Z6456 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z268,Z3786,Z268,Z268⟩,⟨Z1023,(R Z5176 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R (R Z5710 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2777 62),(R Z6829 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z447,(R (R (R Z4380 u38 38) u93 93) u102 102),Z447,Z447⟩,⟨Z1196,(R Z5418 u93 93),Z1196,Z1196⟩,⟨Z2274,Z5803,Z2274,Z2274⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7256 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z615,Z4932,Z615,Z615⟩,⟨(R u31 Z1450 31),Z5497,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2431,Z6112,Z2431,Z2431⟩,⟨(R u126 Z3304 126),Z7678,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1850 99),Z5615,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u99 Z2647 99),(R Z6552 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5226 u93 93),Z1076,Z1076⟩,⟨Z2151,(R (R Z5728 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u63 Z2830 63),Z6897,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4485,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1229 u84 84),Z5435,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7360 u28 28) u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z655,(R Z4969 u93 93),Z655,Z655⟩,⟨(R u31 Z1564 31),(R Z5522 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2480 u64 64),(R Z6196 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3352,(R Z7754 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,(R Z5122 u84 84),Z877,Z877⟩,⟨(R Z1893 u38 38),Z5643,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2704,(R Z6684 u52 52),Z2704,Z2704⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,Z5244,Z1114,Z1114⟩,⟨Z2196,(R (R Z5748 u38 38) u102 102),Z2196,Z2196⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6990 u52 52),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z535,Z4556,Z535,Z535⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5457 u38 38) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2334,Z5956,Z2334,Z2334⟩,⟨(R Z3069 u127 127),(R Z7499 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z701 u94 94),Z4987,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5542 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z6284,Z2503,Z2503⟩,⟨Z3390,(R Z7838 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z164,Z3737,Z164,Z164⟩,⟨Z942,(R (R (R Z5146 u38 38) u84 84) u102 102),Z942,Z942⟩,⟨Z2047,Z5672,Z2047,Z2047⟩,⟨(R Z2740 u61 61),Z6764,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4211 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨Z2916,Z7078,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z586 76),Z4688,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1390 u95 95),Z5477,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2380 126),Z6028,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u62 Z3193 62),(R Z7586 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z736 71),Z5012,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,(R Z5562 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6360,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z794,Z5045,Z794,Z794⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R Z5599 u38 38) u102 102),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩⟩,⟨⟨Z294,Z3803,Z294,Z294⟩,⟨Z1044,(R Z5208 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2112 121),(R (R Z5714 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2790 62),(R Z6844 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4396 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1201,(R Z5422 u93 93),Z1201,Z1201⟩,⟨(R u76 Z2278 76),Z5814,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z2957 121),Z7293,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,(R Z4952 u93 93),Z623,Z623⟩,⟨(R Z1472 u61 61),(R Z5509 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6128,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3317,(R (R Z7695 u28 28) u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z5102 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1854 99),Z5623,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2656 99),(R (R Z6564 u28 28) u52 52),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z324 71),Z3863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1080,(R Z5230 u93 93),Z1080,Z1080⟩,⟨Z2162,(R (R Z5733 u38 38) u102 102),Z2162,Z2162⟩,⟨(R u63 Z2839 63),Z6928,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4524 u38 38) u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1233 u84 84),Z5439,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2306,Z5866,Z2306,Z2306⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7413 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z675,(R Z4973 u93 93),Z675,Z675⟩,⟨Z1606,(R Z5528 u93 93),Z1606,Z1606⟩,⟨Z2485,Z6224,Z2485,Z2485⟩,⟨Z3359,(R Z7760 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z899 90),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5653 u38 38) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2715 u84 84),(R Z6704 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z362 71),Z3885,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),Z5254,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 Z2220 99),Z5756,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2888,(R (R Z6999 u28 28) u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z574 76),Z4584,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5461 u38 38) u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2344,Z5972,Z2344,Z2344⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7512 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z705,Z4992,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5546 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6300,Z2507,Z2507⟩,⟨Z3417,(R Z7849 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3756,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z961,(R Z5151 u84 84),Z961,Z961⟩,⟨(R Z2054 u38 38),Z5677,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2746,Z6792,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z405 1),Z4248,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5277,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z5780,Z2248,Z2248⟩,⟨Z2922,Z7163,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z590 76),(R Z4908 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u90 Z1421 90),Z5482,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2393 126),Z6044,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3198 126),(R Z7593 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,(R Z5568 u93 93),Z1753,Z1753⟩,⟨Z2556,(R Z6396 u52 52),Z2556,Z2556⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,(R Z5060 u84 84),Z799,Z799⟩,⟨Z1831,(R (R Z5603 u38 38) u102 102),Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6496 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3827,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1053,Z5214,Z1053,Z1053⟩,⟨(R u121 Z2121 121),(R (R Z5719 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2809 126),Z6870,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4421,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1207,(R Z5426 u93 93),Z1207,Z1207⟩,⟨Z2282,Z5829,Z2282,Z2282⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4956,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 Z1515 62),(R Z5513 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2456,Z6160,Z2456,Z2456⟩,⟨Z3322,Z7727,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5109 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z5628,Z1860,Z1860⟩,⟨Z2661,Z6628,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨Z1092,(R (R Z5236 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2177,(R (R Z5738 u38 38) u102 102),Z2177,Z2177⟩,⟨Z2852,Z6942,Z2852,Z2852⟩⟩,⟨⟨(R Z516 u12 12),(R (R Z4535 u38 38) u102 102),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5444,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u61 61),Z5894,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3033 57),(R Z7445 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,(R Z4977 u93 93),Z680,Z680⟩,⟨Z1649,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1649,Z1649⟩,⟨Z2491,Z6240,Z2491,Z2491⟩,⟨Z3376,(R (R Z7764 u28 28) u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z910 90),(R Z5134 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1981 7),(R (R Z5659 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,Z6715,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z366 71),Z4099,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5260 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2224 99),Z5762,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2905,Z7055,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z578 76),Z4616,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u31 Z1358 31),Z5466,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2348,Z5988,Z2348,Z2348⟩,⟨(R Z3120 u122 122),Z7553,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5003 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5552 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5159 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2075,Z5691,Z2075,Z2075⟩,⟨Z2764,Z6806,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4327 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1177 u95 95),Z5286,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2256,Z5790,Z2256,Z2256⟩,⟨Z2926,(R Z7200 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z594 76),Z4922,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨(R u63 Z2404 63),Z6060,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7628 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z772,Z5022,Z772,Z772⟩,⟨(R Z1760 u102 102),(R Z5575 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2583 u52 52),(R Z6412 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R Z5067 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u99 Z1846 99),Z5608,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2643,Z6524,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z308 7),Z3833,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z5220,Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R (R Z5723 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2826,(R Z6883 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4443,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1222,Z5431,Z1222,Z1222⟩,⟨(R u76 Z2286 76),Z5840,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4961,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1555 31),(R Z5517 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2472,Z6180,Z2472,Z2472⟩,⟨Z3328,(R Z7743 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z5118 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1870,Z5634,Z1870,Z1870⟩,⟨Z2697,(R Z6668 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z338 7),Z3877,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1102,Z5240,Z1102,Z1102⟩,⟨(R Z2186 u122 122),(R (R Z5743 u38 38) u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6965,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4541 u38 38) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1277 121),Z5452,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z5922,Z2323,Z2323⟩,⟨(R u121 Z3048 121),Z7483,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z691,Z4983,Z691,Z691⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2498,(R Z6256 u28 28),Z2498,Z2498⟩,⟨Z3384,(R (R Z7768 u28 28) u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z926,(R (R (R Z5141 u38 38) u84 84) u102 102),Z926,Z926⟩,⟨(R u7 Z1993 7),Z5666,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2731,Z6732,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5264 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2233 99),Z5766,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2911,Z7068,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z582 76),Z4649,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1376,Z5471,Z1376,Z1376⟩,⟨(R u62 Z2360 62),Z6012,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7576 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5007 u38 38) u102 102),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1734 u38 38),(R Z5557 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2538 121),(R Z6344 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R Z5169 u84 84),Z982,Z982⟩,⟨(R (R Z2079 u102 102) u103 103),Z5702,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2770,(R Z6816 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z430 65),(R Z4369 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,Z5300,Z1189,Z1189⟩,⟨Z2269,Z5796,Z2269,Z2269⟩,⟨Z2930,(R Z7249 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u76 Z598 76),Z4927,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5491,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2413 63),(R Z6096 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7648 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),Z5032,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1764 u102 102),(R Z5582 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2590,Z6440,Z2590,Z2590⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,Z5042,Z788,Z788⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5595,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R Z2610 u122 122),Z6464,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z269 u38 38),Z3787,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1027,(R Z5180 u84 84),Z1027,Z1027⟩,⟨(R u57 Z2089 57),(R (R Z5711 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2781 62),Z6835,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z458,(R Z4389 u93 93),Z458,Z458⟩,⟨Z1197,(R Z5419 u93 93),Z1197,Z1197⟩,⟨(R u76 Z2275 76),Z5805,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2954 121),Z7283,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z618,Z4933,Z618,Z618⟩,⟨(R u31 Z1458 31),Z5499,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2434,Z6116,Z2434,Z2434⟩,⟨(R u126 Z3305 126),(R Z7685 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z5094 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1851 99),Z5617,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2649 99),(R Z6553 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R Z5227 u93 93),Z1077,Z1077⟩,⟨Z2157,(R (R Z5729 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u63 Z2833 63),Z6918,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u90 Z483 90),Z4497,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1230 u84 84),Z5436,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2297,Z5850,Z2297,Z2297⟩,⟨(R u57 Z3020 57),Z7388,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,(R Z4970 u93 93),Z657,Z657⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5523 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2481,Z6212,Z2481,Z2481⟩,⟨Z3353,(R Z7756 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u26 26),(R Z5123 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1894 u38 38),Z5644,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2706,Z6688,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1115,Z5245,Z1115,Z1115⟩,⟨(R Z2210 u35 35),(R (R Z5750 u38 38) u102 102),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6993 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z538,Z4564,Z538,Z538⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5458 u38 38) u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2336,Z5960,Z2336,Z2336⟩,⟨Z3071,Z7508,Z3071,Z3071⟩⟩,⟨⟨(R Z702 u94 94),Z4988,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5543 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2504,(R Z6288 u52 52),Z2504,Z2504⟩,⟨Z3412,(R Z7840 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3752,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z943,(R Z5148 u84 84),Z943,Z943⟩,⟨Z2048,Z5673,Z2048,Z2048⟩,⟨(R Z2741 u61 61),Z6766,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4212 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5271,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2244,Z5775,Z2244,Z2244⟩,⟨Z2917,(R Z7097 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z587 76),Z4716,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1391,Z5478,Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z6032,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7589 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5563 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z6364 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),Z5052,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R Z5600 u38 38) u102 102),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2626,(R Z6488 u52 52),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u102 102),Z3805,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R (R Z5715 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2800 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4399 u93 93),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1203,(R Z5423 u93 93),Z1203,Z1203⟩,⟨Z2279,Z5817,Z2279,Z2279⟩,⟨(R u121 Z2958 121),Z7294,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z625,Z4953,Z625,Z625⟩,⟨(R u62 Z1504 62),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6148,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3318,Z7707,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3633,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,Z5625,Z1856,Z1856⟩,⟨Z2657,(R Z6565 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z3864,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R Z5231 u93 93),Z1082,Z1082⟩,⟨Z2164,(R (R Z5734 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u63 Z2840 63),Z6932,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z493,(R (R Z4528 u38 38) u102 102),Z493,Z493⟩,⟨(R Z1234 u84 84),Z5440,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2308,Z5869,Z2308,Z2308⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7418,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z677,(R Z4974 u93 93),Z677,Z677⟩,⟨(R u31 Z1608 31),(R Z5529 u93 93),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2487,(R Z6228 u52 52),Z2487,Z2487⟩,⟨Z3372,(R (R Z7761 u28 28) u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),(R Z5128 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5655 u38 38) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2716 u84 84),Z6708,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4069,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),Z5255,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2221,Z5757,Z2221,Z2221⟩,⟨(R (R Z2899 u52 52) u64 64),Z7027,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4596,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1341,(R (R Z5462 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2345,Z5976,Z2345,Z2345⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7518,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4995,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5548 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2509 57),Z6304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3418,(R Z7851 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z194,Z194⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5155 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2055,Z5678,Z2055,Z2055⟩,⟨Z2757,(R Z6796 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z415 65),(R Z4313 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5278,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z5783,Z2250,Z2250⟩,⟨Z2923,(R Z7168 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5483,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2396 u102 102),Z6048,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3201 126),(R Z7594 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z754 u95 95),Z5017,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1754,(R Z5570 u93 93),Z1754,Z1754⟩,⟨Z2560,Z6400,Z2560,Z2560⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,(R (R (R Z5062 u38 38) u84 84) u102 102),Z800,Z800⟩,⟨Z1833,(R (R Z5604 u38 38) u102 102),Z1833,Z1833⟩,⟨(R (R Z2637 u35 35) u52 52),Z6512,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3828,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1056,Z5215,Z1056,Z1056⟩,⟨(R u121 Z2123 121),(R (R Z5720 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2813 126),(R Z6876 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,Z4423,Z473,Z473⟩,⟨Z1210,(R Z5427 u93 93),Z1210,Z1210⟩,⟨(R u76 Z2283 76),Z5832,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z2962 121),(R Z7333 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,Z4957,Z647,Z647⟩,⟨(R u62 Z1516 62),(R Z5514 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2459,Z6168,Z2459,Z2459⟩,⟨Z3323,(R Z7728 u52 52),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5111 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1861,Z5629,Z1861,Z1861⟩,⟨Z2693,Z6656,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z335 7),Z3874,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1098,Z5237,Z1098,Z1098⟩,⟨Z2180,(R (R Z5739 u38 38) u102 102),Z2180,Z2180⟩,⟨Z2855,(R Z6957 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4537 u38 38) u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5445,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u61 61),Z5898,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3034 57),(R Z7448 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,(R (R Z4980 u38 38) u102 102),Z682,Z682⟩,⟨Z1652,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1652,Z1652⟩,⟨Z2493,Z6244,Z2493,Z2493⟩,⟨Z3378,(R Z7765 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R Z5136 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5661 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2722,Z6716,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R (R Z5261 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2226 99),Z5763,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2908,(R Z7058 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z579 76),Z4624,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u31 Z1359 31),Z5467,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u62 Z2351 62),(R Z5992 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3121 u122 122),Z7563,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5004 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5553 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z6332,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z971,(R Z5163 u84 84),Z971,Z971⟩,⟨Z2076,Z5694,Z2076,Z2076⟩,⟨Z2766,(R Z6808 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4328 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5287,Z1182,Z1182⟩,⟨Z2259,Z5792,Z2259,Z2259⟩,⟨Z2927,(R Z7217 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u76 Z595 76),(R Z4923 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1430 76),Z5488,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2407 63),Z6080,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7632 u52 52),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z773,Z5025,Z773,Z773⟩,⟨(R Z1761 u102 102),(R Z5577 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2584 u52 52),Z6428,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z5071 u84 84),Z808,Z808⟩,⟨(R u99 Z1847 99),Z5609,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2644,(R Z6528 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1073 u93 93),(R Z5222 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2131,(R (R Z5725 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u63 Z2827 63),Z6887,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4445,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1223,(R (R Z5432 u38 38) u102 102),Z1223,Z1223⟩,⟨(R u76 Z2287 76),Z5841,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z652,Z4962,Z652,Z652⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5518 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2475 u64 64),Z6184,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3335,(R Z7744 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z5119 u84 84),Z859,Z859⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨Z2698,Z6672,Z2698,Z2698⟩⟩,⟨⟨(R u7 Z339 7),Z3878,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,Z5241,Z1103,Z1103⟩,⟨(R Z2187 u122 122),(R (R Z5744 u38 38) u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2873 u127 127),(R Z6972 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4543 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 Z1316 90),(R (R Z5454 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2326,Z5930,Z2326,Z2326⟩,⟨(R u121 Z3058 121),(R Z7484 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z693,Z4984,Z693,Z693⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R (R Z5538 u38 38) u93 93) u102 102),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2500,Z6264,Z2500,Z2500⟩,⟨Z3385,(R Z7810 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z160,Z3732,Z160,Z160⟩,⟨Z938,(R (R (R Z5142 u38 38) u84 84) u102 102),Z938,Z938⟩,⟨(R u7 Z1997 7),Z5668,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2732,Z6733,Z2732,Z2732⟩⟩,⟨⟨Z386,(R Z4167 u84 84),Z386,Z386⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5265 u38 38) u102 102),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u99 Z2235 99),Z5768,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2912,Z7069,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z583 76),Z4651,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1377,Z5473,Z1377,Z1377⟩,⟨(R u62 Z2364 62),Z6016,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3190 62),Z7577,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5008 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),(R Z5559 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2541 121),Z6348,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5170 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2080 u102 102) u103 103),Z5703,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2771,Z6817,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z431 65),(R Z4371 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,Z5303,Z1191,Z1191⟩,⟨Z2270,Z5798,Z2270,Z2270⟩,⟨(R u57 Z2939 57),(R Z7252 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4928,Z599,Z599⟩,⟨(R u76 Z1439 76),Z5492,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2415 63),Z6100,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R u126 Z3301 126),(R Z7649 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z782,Z5033,Z782,Z782⟩,⟨(R u99 Z1793 99),(R (R Z5587 u38 38) u102 102),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2596,(R Z6444 u52 52),Z2596,Z2596⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39912 ok39912)
