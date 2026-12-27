import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s40877 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7453160222693544607756) (lf 90117)) (node (lf 1008911880453079196) (lf 1035937874518523976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758931077) (lf 1080987066341130336) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738600452128) (lf 8486529200181396406336) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 79791760605869320014209030) (lf 3162463) (lf 6493992586751244533782) (lf 79791760605869320014209030)) (node (lf 96218878664867) (lf 123155772080152) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416439491) (lf 1035947767908483112) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071984270166769830) (lf 9150566962934502342742) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288604689) (lf 94567060045848) (lf 1044943975939096608) (lf 3288604689)) (node (lf 62126769446953) (lf 963880277192015896) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553310987325458780586000) (lf 9150593961442522431532) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503521126143666798638) (lf 15570763899) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214797335) (lf 128651921014824) (lf 891820490707484740) (lf 2214797335)) (node (lf 11585104750433446281258) (lf 1080958479038808108) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8120967241) (lf 8043645209526441345082) (lf 8120967241) (lf 8120967241)) (node (lf 16712007864) (lf 6494001586253917896712) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 1138823) (lf 3522861) (lf 936849886958714892) (lf 1138823)) (node (lf 12013854883) (lf 981902375571374166) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1008900880973791272) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772459235) (lf 8265105225299742343240) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887652990688889487364) (lf 3424615) (lf 7674638250666331865110) (lf 9887652990688889487364)) (node (lf 33538393350187) (lf 126450682626072) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939107644646129676) (lf 7379517379178834346028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621449416) (lf 8855446081551400173658) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1812111379) (lf 125353386082328) (lf 7453277329477995986980) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 1008923970718318616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085524113) (lf 8855274924974350483510) (lf 123709085524113) (lf 123709085524113)) (node (lf 8855513644349823500462) (lf 6051198663690790535176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120409073868947) (lf 1053936880133685292) (lf 8781541999571487998020) (lf 120409073868947)) (node (lf 1532079) (lf 963872585308356666) (lf 1532079) (lf 1532079)) (node (lf 122610245001371) (lf 9150503897146556252218) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 7305703361494888349704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 8781325800401094754324) (lf 1409392645)) (node (lf 15369281669) (lf 1026943869403299936) (lf 15369281669) (lf 15369281669)) (node (lf 4899512329) (lf 1035930175722176552) (lf 4899512329) (lf 4899512329)) (node (lf 128108474425509) (lf 8634103157169387765832) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385041) (lf 3482023) (lf 1044957169407737878) (lf 385041)) (node (lf 130304007577765) (lf 837769590141796376) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 7896071249239915102252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458690218) (lf 9150666049822886068324) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1243006692703223812) (lf 109961632899144) (lf 882806693175001126) (lf 1243006692703223812)) (node (lf 12416606373) (lf 1035953265466703896) (lf 12416606373) (lf 12416606373)) (node (lf 14430134467) (lf 8855337975369133785142) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 7305586267904576503816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990879889489035404) (lf 1116992772475125814) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115221553312) (lf 1080969474155085888) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305037) (lf 8855464078357723643962) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 1044942874816839688) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3293515) (lf 8191246162823429537812) (lf 73735)) (node (lf 1035927981061849222) (lf 1117019160754192486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747592) (lf 1080973869248479272) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13208400242012121219110) (lf 8855446073854818779212) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 3391869) (lf 7674593220167616217120) (lf 1695883)) (node (lf 11879702695) (lf 1026922976333217816) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8412634126500250615852) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 936836691678330912) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517438318590189256710) (lf 100064886702120) (lf 127555698245674) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 123155772080168) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839052823) (lf 9150566945342316298294) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 7305631303900850290696) (lf 1859763) (lf 1859763))) (node (node (lf 14966579351) (lf 1035933476472012864) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1080976071224852556) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 8486421113790339317824) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3375401) (lf 7305631306099873546252) (lf 155659)) (node (lf 1335331) (lf 1080973871060746312) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1080989265364385892) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 8855473088855513284672) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 109960357789828) (lf 3408225) (lf 6494001593950499291158) (lf 109960357789828)) (node (lf 129204227498147) (lf 131951865233432) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 1026943867054456872) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 128108608659657) (lf 9150593984532266614870) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805715085) (lf 105562176487448) (lf 6272640672762163413028) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 1035937872303685656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 114912858317001) (lf 9150611975841031946284) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 6051162634893771505672) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893641) (lf 136348502523944) (lf 936857586492899398) (lf 1677893641)) (node (lf 12550824091) (lf 900819991501799478) (lf 12550824091) (lf 12550824091)) (node (lf 1549304248956272712) (lf 7527172404258653405242) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1007725) (lf 7453232278088559411208) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1044943974596919308) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 900819985864507432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007363) (lf 9150548940839411433544) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3391851) (lf 936849887629803542) (lf 95118293082253)) (node (lf 33538124898317) (lf 819749693805658136) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323595) (lf 8486322023603420708908) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261609034) (lf 8486529217773582450784) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10403094675) (lf 128652189450264) (lf 1071957877390688292) (lf 10403094675)) (node (lf 3959873587) (lf 1080981565829988376) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 7896071254737473241142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1657386792662171728) (lf 7231790284410349322248) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 8043618171440365453450) (lf 1116987274916986924) (lf 1044946177512521798) (lf 8043618171440365453450)) (node (lf 864793395251757214) (lf 1035930179346415674) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 999920078253801626) (lf 9150548933142830039098) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 1044931879700398088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 7231844334202947633172) (lf 4630814725)) (node (lf 56628003282983) (lf 1080987064931844192) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 918839882200645672) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474179749) (lf 9150666034429723279432) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385031) (lf 3391859) (lf 1044928582373425178) (lf 385031)) (node (lf 1062946280693907620) (lf 963870381587218456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 9150449846254446313516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 936823497538797576) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 119857237549146) (lf 127555698212902) (lf 1220755)) (node (lf 12349489316) (lf 1080990361923141656) (lf 12349489316) (lf 12349489316)) (node (lf 14832787653) (lf 8412634131997808754742) (lf 14832787653) (lf 14832787653)) (node (lf 1085498367650955440) (lf 1044917586049024008) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375612447) (lf 1008908580172857402) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 981894680399265864) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 9150639005135377612858) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1044943974328483848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3490125) (lf 6051252714582900473878) (lf 1122439)) (node (lf 22542605918217) (lf 1117021359777448042) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 1026932871938015272) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608643271) (lf 8855464088253328293964) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 3506557) (lf 7305703374689027883040) (lf 1433759)) (node (lf 1433771) (lf 1116994970222805016) (lf 1433771) (lf 1433771)) (node (lf 16040730831) (lf 9150503889449974857772) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 936838890701586468) (lf 16175177933) (lf 16175177933))) (node (node (lf 118208171532435) (lf 109960223064104) (lf 909828291610361904) (lf 118208171532435)) (node (lf 12282388647) (lf 136349911810088) (lf 12282388647) (lf 12282388647)) (node (lf 122609976533143) (lf 8855446061760190873654) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 8781370829800298774536) (lf 958565) (lf 958565))) (node (node (lf 10625612834976808763408) (lf 1116998270033264704) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681079912863791333380) (lf 1026938373254447190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 8265105220901695832128) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3522857) (lf 828753600296828940) (lf 548883)) (node (lf 2886000675) (lf 1008918475777507404) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 1080992563899269226) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709957996704) (lf 9150666030031676768320) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 221195) (lf 3375461) (lf 7674593214670058078230) (lf 221195)) (node (lf 129205167022243) (lf 102258474024984) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1117015860944044072) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 8855473100950141190230) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456905) (lf 112159246352408) (lf 7674593222366639472676) (lf 11879456905)) (node (lf 132504104607919) (lf 963882476215304216) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 9150638997438796218412) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 7231754255613330292744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10404224882845061103626) (lf 900814492534374444) (lf 127556906319946) (lf 10404224882845061103626)) (node (lf 4094124077) (lf 1008906382558887990) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961290) (lf 8412616119798322495546) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 892989) (lf 8781397851398063046664) (lf 892989) (lf 892989)))) (node (node (node (lf 1597587) (lf 3522871) (lf 6124994653782087483412) (lf 1597587)) (node (lf 55528088969221) (lf 1117010364392734806) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120453701) (lf 1080963973643681832) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 8634058121173113978952) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479093893) (lf 3244399) (lf 7453367393773962166294) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 918828887084204056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 7379535393577343860780) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407546245323) (lf 8634112177562782056544) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013723795) (lf 10470088744) (lf 828755801064947750) (lf 12013723795)) (node (lf 1532083) (lf 1053962166686400536) (lf 1532083) (lf 1532083)) (node (lf 8855446076609772716176) (lf 8855301946572114755638) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 1044916486537379848) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121506572230805) (lf 963870384875814966) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223011872) (lf 900825489059938368) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510321755) (lf 8634058113476532584506) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 7305658332095684329492) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1053967666459263076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1035933474257109032) (lf 128107132035269) (lf 128107132035269)) (node (lf 1044961022799544484) (lf 8855401037858544992332) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 1044943975536443418) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8265042159511796252716) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 792716006044074006) (lf 7315742765) (lf 7315742765))) (node (node (lf 1220741) (lf 126454307315814) (lf 8191246172719034187814) (lf 1220741)) (node (lf 1499191) (lf 1117024657037197336) (lf 1499191) (lf 1499191)) (node (lf 14765670596) (lf 8265105215404137693238) (lf 14765670596) (lf 14765670596)) (node (lf 974931) (lf 6493947543058389352456) (lf 974931) (lf 974931))) (node (node (lf 10805829787) (lf 1053944576715079738) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1053952274437324872) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756520526) (lf 8043681241621995257920) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293455) (lf 1044949471886704648) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3293521) (lf 7231844335302459260950) (lf 1122313)) (node (lf 1333088032240467976) (lf 94568469331992) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385855918090) (lf 981902372551442472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 8855491109851092566092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 102263909990407) (lf 891813892027105312) (lf 1187857)) (node (lf 1958063) (lf 981890277923356696) (lf 1958063) (lf 1958063)) (node (lf 14966972615) (lf 9150548925446248644652) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 101166479269930) (lf 15906480301) (lf 15906480301))) (node (node (lf 963857191810515078) (lf 117656804573224) (lf 7305793455477668479024) (lf 963857191810515078)) (node (lf 828762948696850582) (lf 900814493943660588) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122060220711062) (lf 8855464076158700388406) (lf 122060220711062) (lf 122060220711062)) (node (lf 7986798679) (lf 828752500516749320) (lf 7986798679) (lf 7986798679))) (node (node (lf 123705863954589) (lf 963880280748900424) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311491) (lf 1117010365802020950) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 8265123235300205346880) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 1044916486805815308) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 828759097855049740) (lf 1138821)) (node (lf 11476967587) (lf 1053954472319729740) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 900814488306286632) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181475939) (lf 8633995070778330677320) (lf 7181475939) (lf 7181475939))) (node (node (lf 1269899) (lf 3506533) (lf 828755799991205910) (lf 1269899)) (node (lf 8633913990596238000266) (lf 117653515862040) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 1117019159478976552) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 9150666042126304673878) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14027202705) (lf 119855827861528) (lf 1044928583044513828) (lf 14027202705)) (node (lf 132504104607889) (lf 1053954470104891416) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 8043618185729653817398) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943823) (lf 1044912088490803208) (lf 16040943823) (lf 16040943823))) (node (node (lf 102815008792731) (lf 1008900883591462956) (lf 7453376426261984362564) (lf 102815008792731)) (node (lf 1581239) (lf 1116992773615976502) (lf 1581239) (lf 1581239)) (node (lf 122610379350171) (lf 9150485882748046737466) (lf 122610379350171) (lf 122610379350171)) (node (lf 1933532) (lf 7674611221371986198536) (lf 1933532) (lf 1933532)))) (node (node (node (lf 872488965) (lf 3473723) (lf 7231799298206673846292) (lf 872488965)) (node (lf 125905692565667) (lf 1053962168901124186) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 918836583665713192) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604253569890156580) (lf 8634085142770878251080) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 8191246163922941165590) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1026915279751708696) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 8855274919476792344620) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411962027) (lf 8855473108646722584676) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 102265051504698) (lf 7453277330577507614758) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1035951066443415576) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 8043681236124437119030) (lf 1794259) (lf 1794259)) (node (lf 132507191877809) (lf 6124994647185017716744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 720662262378037388) (lf 1053942377691824182) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526449) (lf 1008911880117026880) (lf 12953526449) (lf 12953526449)) (node (lf 1810651) (lf 8486511182484352008250) (lf 1810651) (lf 1810651)) (node (lf 3227913) (lf 7305793433487435923464) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 1044931880505704468) (lf 11074183301)) (node (lf 127005875298467) (lf 1053968765970890854) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249747652) (lf 1008916274136809512) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 56631493189671) (lf 8855419052257054507084) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 3539321) (lf 1044925284241145888) (lf 1433745)) (node (lf 3154468903) (lf 918836583665713176) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 8855337969871575646252) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 747685506925772832) (lf 7315693645) (lf 7315693645))) (node (node (lf 47830836387863) (lf 136349911965816) (lf 828759099868315690) (lf 47830836387863)) (node (lf 1396180759362289686) (lf 109961632350248) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14765555860) (lf 9150548930943806783542) (lf 14765555860) (lf 14765555860)) (node (lf 811091) (lf 6125039683181291503624) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 918839886160166976) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 981896879422521420) (lf 15235342531) (lf 15235342531)) (node (lf 12913148743045081579550) (lf 8633977051981774651456) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 1044923084546768918) (lf 40134926082057)) (node (lf 58827831877675) (lf 109961632350232) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 1053959967663112232) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143297191) (lf 8412697199984778100822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 2684551175) (lf 7305793446681575456800) (lf 5435957261)) (node (lf 35737416605737) (lf 1053947873035026456) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 8412724198492798189612) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897103) (lf 936845487771353136) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 18143619768341) (lf 125353386082344) (lf 1044943977012838448) (lf 18143619768341)) (node (lf 16711688377) (lf 1008900885000749100) (lf 16711688377) (lf 16711688377)) (node (lf 6510272537) (lf 8855491097756464660534) (lf 6510272537) (lf 6510272537)) (node (lf 206716307161204) (lf 7674584199774221926408) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 123708011454621) (lf 1008916276754251848) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576645) (lf 1117012564825276506) (lf 15369576645) (lf 15369576645)) (node (lf 6510321745) (lf 8486511185782886891584) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 6493929530858903093260) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7674521151578461880332) (lf 155653)) (node (lf 8265006124671624773776) (lf 1053952273028038728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 1117015863360159840) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212113) (lf 8855464081656258527296) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 79174032212100) (lf 3277151) (lf 828752501456273430) (lf 79174032212100)) (node (lf 102816082665643) (lf 125354795368472) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 1053962166686400552) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071983720075411622) (lf 8412724221582542372950) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 100064618266648) (lf 1044946174962384928) (lf 5436088337)) (node (lf 62125695639569) (lf 981894675969933336) (lf 62125695639569) (lf 62125695639569)) (node (lf 101553901283135817486237712) (lf 8486529189186280128556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503521126143398363182) (lf 999913474740699216) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1677910025) (lf 128652189450280) (lf 909834889216999492) (lf 1677910025)) (node (lf 11585104750433446281242) (lf 1116987276057837612) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510157849) (lf 8265006138411358617658) (lf 6510157849) (lf 6510157849)) (node (lf 1007723) (lf 828753600028393480) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1204359) (lf 3178801) (lf 127555697999884) (lf 1204359)) (node (lf 15235080355) (lf 981902375839809622) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1026915279751708712) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 8412679177889687191624) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887797105876965343236) (lf 3457383) (lf 8191147084731138834454) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 128649974317080) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 7527091331768779194412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 9150621008329054142554) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 125353654517784) (lf 1044931881579446308) (lf 1812127763)) (node (lf 1080969475564880016) (lf 1026938369496236056) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178546321) (lf 9150422830154240180278) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 6124985639985762959368) (lf 1974385) (lf 1974385))) (node (node (lf 6862900449933387776138) (lf 1080958477629521964) (lf 7674755369545411149892) (lf 6862900449933387776138)) (node (lf 1532063) (lf 981886983817871418) (lf 1532063) (lf 1532063)) (node (lf 120410684874907) (lf 8043744288718243676218) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 7453277314084833198088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 6125039689778361270292) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1026943869671735392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416009) (lf 1080966172666970152) (lf 5436416009) (lf 5436416009)) (node (lf 125909316706469) (lf 8855464086054305038408) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 3506545) (lf 1044923084815204378) (lf 647185)) (node (lf 130304007577741) (lf 864791188308672536) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 8265006130714777223212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469458493610) (lf 8855491124144743727206) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 151734014066692) (lf 112160656154700) (lf 891813892429758502) (lf 151734014066692)) (node (lf 12416606357) (lf 1053967664244621336) (lf 12416606357) (lf 12416606357)) (node (lf 14430134419) (lf 9150485880549023481910) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 7453160220494521352200) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302559) (lf 900822189384204346) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1116998271174115392) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 9150611983537613340730) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3342667) (lf 1044943975133790228) (lf 188423)) (node (lf 1035927981531652230) (lf 1080992562489983082) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249731208) (lf 963882476215304232) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13208400238163494748198) (lf 9150593979034708475980) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302663) (lf 3416479) (lf 1044926383752790048) (lf 1302663)) (node (lf 1450159) (lf 1035930175722176536) (lf 1450159) (lf 1450159)) (node (lf 14027448523) (lf 8486421102795223040044) (lf 14027448523) (lf 14027448523)) (node (lf 15906726093) (lf 127554087198752) (lf 15906726093) (lf 15906726093))) (node (node (lf 84023517546404981246148614) (lf 102263641554984) (lf 7305793452179133595690) (lf 84023517546404981246148614)) (node (lf 12416639143) (lf 125354795368488) (lf 12416639143) (lf 12416639143)) (node (lf 52232641372183) (lf 8412724203990356328502) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7453205256490795139080) (lf 1728691) (lf 1728691))) (node (node (lf 1826975) (lf 1053947874981527616) (lf 1826975) (lf 1826975)) (node (lf 55530505183301) (lf 1117004868243882060) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321375) (lf 8633995066380284166208) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3408169) (lf 1044923083875680268) (lf 286731)) (node (lf 2617548835) (lf 1117002667811340360) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1117018062383415396) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958095056) (lf 9150620994035402981440) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 109960827576454) (lf 3473761) (lf 828753600967917590) (lf 109960827576454)) (node (lf 129205167038635) (lf 136349911810072) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 1035951066443415592) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 8486529212276024311894) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 105562444922904) (lf 828753601907441700) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1053952271081603096) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085573325) (lf 8855473077860397006892) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 6124949611188743929864) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214797321) (lf 136348770959400) (lf 999907981276201030) (lf 2214797321)) (node (lf 12550758555) (lf 918834390011314230) (lf 12550758555) (lf 12550758555)) (node (lf 1794139) (lf 7896107285733515526202) (lf 1794139) (lf 1794139)) (node (lf 1007677) (lf 7674593206973476683784) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1044946173620207628) (lf 1335435)) (node (lf 1351717) (lf 1053959969609433174) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 918834384642424872) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007331) (lf 8265123239698251857992) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 3441003) (lf 999900282413105174) (lf 112710479126669)) (node (lf 33538393350181) (lf 837764092583575576) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 8855256905078282829868) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133265261609002) (lf 8634103170363527299168) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 12013707411) (lf 131950455947288) (lf 7305793448880598712356) (lf 12013707411)) (node (lf 3691405347) (lf 1117010363385823256) (lf 3691405347) (lf 3691405347)) (node (lf 8855378520966094717072) (lf 8265006136212335362102) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662171696) (lf 7305577260705321746440) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 8043618172539877081226) (lf 837769595577647158) (lf 8191291226307494019142) (lf 8043618172539877081226)) (node (lf 1581121) (lf 1053944577855930426) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 8265123232001670463546) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 8781442887394336833544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7305631310497920057364) (lf 9463472261)) (node (lf 56628540153895) (lf 1117015861950873696) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 963875879145439272) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497435301) (lf 8265105227498765598796) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 3539315) (lf 1044931880908357658) (lf 385055)) (node (lf 1062946280693907596) (lf 1008906378532012056) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 7527172396562072010796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194667) (lf 666609718516678668) (lf 7584194667) (lf 7584194667))) (node (node (lf 10537312389) (lf 123155772399712) (lf 1071957877524906022) (lf 10537312389)) (node (lf 12349489300) (lf 1117019159478976536) (lf 12349489300) (lf 12349489300)) (node (lf 14832787605) (lf 8855355989767643299894) (lf 14832787605) (lf 14832787605)) (node (lf 1085497268139327664) (lf 8781325793804024987656) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2080595991) (lf 1008908580441292858) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 1008916278163537992) (lf 6644359235) (lf 6644359235)) (node (lf 1826911) (lf 9150666026733141884986) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3178833) (lf 6125039690877872898070) (lf 1237127)) (node (lf 26940786663433) (lf 1117024658043895920) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 1035940071326973992) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643239) (lf 9150611993433217990732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 3539325) (lf 7674638256163890004000) (lf 1695903)) (node (lf 16040452267) (lf 900825483422728216) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 8043744281021662281772) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 792724801734443046) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 109960491499560) (lf 936849889374634032) (lf 118209782145171)) (node (lf 12282388631) (lf 819749700650844204) (lf 12282388631) (lf 12282388631)) (node (lf 122060220809414) (lf 9150593966940080570422) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756950164884619280) (lf 918844280247222279) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13490495683) (lf 1035945572509204566) (lf 13490495683) (lf 13490495683)) (node (lf 14967038159) (lf 8412679173491640680512) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 7305658327697637818380) (lf 548899)) (node (lf 3422871587) (lf 1008918476045942860) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 1117021360918298730) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709823778976) (lf 8043699260418551283784) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 352267) (lf 3391845) (lf 8191102048734865047574) (lf 352267)) (node (lf 6862972516324592599178) (lf 105557411561496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140427) (lf 1080989262411497512) (lf 51132727140427) (lf 51132727140427)) (node (lf 132506789388489) (lf 9150621006130030886998) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940553) (lf 112159514787864) (lf 1044926384021225508) (lf 14026940553)) (node (lf 106114751766673) (lf 1008918473160097816) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 9150666019036560490540) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 7305541231908302716936) (lf 16175194319) (lf 16175194319))) (node (node (lf 10404368998033136959498) (lf 900814492802809900) (lf 127557308973136) (lf 10404368998033136959498)) (node (lf 4362575917) (lf 1026920781068402742) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608357357961242) (lf 8486403096093294919738) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 761917) (lf 6494019600652427411464) (lf 761917) (lf 761917)))) (node (node (node (lf 1597603) (lf 3359035) (lf 6272568606372032331796) (lf 1597603)) (node (lf 10773096719422698307588) (lf 1008926172358901850) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528773) (lf 1116992771199516712) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 8855419050058031251528) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3285391) (lf 7674728322658879438870) (lf 112711552835717)) (node (lf 90673421238057828838834188) (lf 963864884028997656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 7527109346167288709164) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900334283) (lf 8855473106447699329120) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14161207443) (lf 10470121512) (lf 1044928583178731558) (lf 14161207443)) (node (lf 1466531) (lf 1080983764853276696) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 8781316786604770230280) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88521223348365) (lf 1008906381149601846) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187618913386528) (lf 918839887569453120) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869901) (lf 8855419042361449857082) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 936849886690279432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 1044926382947483668) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 1080989263955099748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 1116998268757737512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062975421309026468) (lf 9150548943038434689100) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187979) (lf 3424633) (lf 6125057710773940551712) (lf 1187979)) (node (lf 3288719403) (lf 1116992771199516696) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 8412616112101741101100) (lf 6376005711) (lf 6376005711)) (node (lf 7584194661) (lf 101165137092630) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 128653330571370) (lf 1044943976341749798) (lf 1237015)) (node (lf 30239992635415) (lf 94568469332008) (lf 30239992635415) (lf 30239992635415)) (node (lf 14765670548) (lf 8412679167994082541622) (lf 14765670548) (lf 14765670548)) (node (lf 974899) (lf 7305604282303086018568) (lf 974899) (lf 974899))) (node (node (lf 10805829783) (lf 1080966174479351866) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1080973872201597000) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 8265042170506912530496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 8781587002582412951560) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541129293829) (lf 3342673) (lf 7305631311597431685142) (lf 22541129293829)) (node (lf 1333091880732508168) (lf 100066027552792) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99740291233317385788735498) (lf 1008923970718318632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 9150639015030982262860) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 123154362793995) (lf 936849888300892192) (lf 1140957193)) (node (lf 1450033) (lf 1008911876090232856) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8412697176895033917484) (lf 16040714439) (lf 16040714439)) (node (lf 8855504637150434525356) (lf 101166881873968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870385950048390) (lf 119855827861544) (lf 7674728336952530599984) (lf 963870385950048390)) (node (lf 12953526455) (lf 918828892453175340) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 9150611981338590085174) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 7231862342004387381256) (lf 7986798647) (lf 7986798647))) (node (node (lf 123708011454623) (lf 981894675969933319) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543875) (lf 1008926173768187994) (lf 15369543875) (lf 15369543875)) (node (lf 6510338129) (lf 8855419045659984740416) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 8781316788803793485836) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1044931879968833548) (lf 1204357)) (node (lf 12013838499) (lf 1080976069815566412) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 918828887084204072) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778806339) (lf 8855355999663247949896) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 3539301) (lf 1044928582104989718) (lf 1400971)) (node (lf 8633913991695749628042) (lf 119852807553048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 1117021358502264872) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080992019110461640) (lf 8412724223781565628506) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7674638256168252833928) (lf 119856096296984) (lf 8781415881189735350308) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1080976068271767576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 8264979114614571089974) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 8781280757807751200776) (lf 16040943791) (lf 16040943791))) (node (node (lf 102814874558611) (lf 1026915282369413164) (lf 7674737355146901635140) (lf 102814874558611)) (node (lf 1581231) (lf 864793393506025530) (lf 1581231) (lf 1581231)) (node (lf 121510733373595) (lf 8265060181606887161914) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 1044928581165465608) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 7305586274501646270484) (lf 1409359877)) (node (lf 15369281699) (lf 1080983766396960858) (lf 15369281699) (lf 15369281699)) (node (lf 4899528713) (lf 981886979388424232) (lf 4899528713) (lf 4899528713)) (node (lf 13134604257418382180388) (lf 8855446071655795523656) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 1044943975268007958) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1035922479140667416) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9150422824656682041388) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411765419) (lf 9150621013826612281444) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 105563586355264) (lf 7674638259462424887334) (lf 1220629)) (node (lf 12282388627) (lf 1053965465221333016) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 8265042165009354391606) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 6493929528659879837704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990879889489084564) (lf 1080963975187660854) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526433) (lf 1026926278626541632) (lf 12953526433) (lf 12953526433)) (node (lf 14832853197) (lf 8855446063959214129210) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 7453367386077380771848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 936849887495585812) (lf 13221666949)) (node (lf 127005875364007) (lf 1080990363466727526) (lf 127005875364007) (lf 127005875364007)) (node (lf 936859236700815496) (lf 1026930672914726952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 65428391780423) (lf 8412724216084984234060) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 3187075) (lf 6494001599448057430048) (lf 1695889)) (node (lf 7449468971) (lf 963872580610506776) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 9150485875051465343020) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 747685507328426016) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447000599) (lf 94567060045864) (lf 1044931881982099498) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 112160655638568) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 8265123229802647207990) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 6493974564656153624584) (lf 811059) (lf 811059))) (node (node (lf 1302683) (lf 963875882433953856) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 1008918477186793548) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 8855337980866691924032) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 5903624713299868942348) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 8781370837496880168982) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 112160655638552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1080981565829988392) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071984270166999238) (lf 8486484176279750525014) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731785) (lf 9060024344) (lf 7674728328156437577760) (lf 2214731785)) (node (lf 62125695672361) (lf 1080969471201902616) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 8486511174787770613804) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 127555160989744) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 125353654517800) (lf 1044946176036126768) (lf 13745439023113)) (node (lf 136352328261814) (lf 1026915283510263852) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120885321) (lf 9150666024534118629430) (lf 8120885321) (lf 8120885321)) (node (lf 2040040) (lf 8191093033839028895752) (lf 2040040) (lf 2040040))) (node (node (lf 123708011454609) (lf 1008916277022687304) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495621) (lf 1026943870812586080) (lf 13490495621) (lf 13490495621)) (node (lf 6510321697) (lf 8634085138372831739968) (lf 6510321697) (lf 6510321697)) (node (lf 3309861) (lf 828744804203675660) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 6125039685380314759180) (lf 286725)) (node (lf 1008911880453079184) (lf 1053952273296474184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543813) (lf 1035953269090599012) (lf 15369543813) (lf 15369543813)) (node (lf 123710025212065) (lf 9150611986836148224064) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 900799099506311300) (lf 3318163) (lf 7305649325995941199894) (lf 900799099506311300)) (node (lf 129204361732267) (lf 126454307012632) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 1080983764853276712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404901) (lf 8634085150467459645526) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 102263641554968) (lf 1044949473497317408) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1008916274136809496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901350691461298487312) (lf 8634103141776224976940) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503516619794991923246) (lf 5460866824533992112136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619751945) (lf 131950455947304) (lf 936856486981271620) (lf 18143619751945)) (node (lf 94905178115550791936065562) (lf 837769596718497846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120967193) (lf 8412580091001303466042) (lf 8120967193) (lf 8120967193)) (node (lf 1007707) (lf 7231871349203642138632) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335431) (lf 3244337) (lf 7305793435686459179020) (lf 1335431)) (node (lf 12013887651) (lf 1008923973335646294) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 1035922479140667432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 8486466154184659615816) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 3539303) (lf 1044931880639922198) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 131948911853592) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 8264961094718503436332) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076801099) (lf 8855491117547673960538) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3422773267) (lf 126452897726488) (lf 909828290805055524) (lf 3422773267)) (node (lf 1080969475564863632) (lf 1035945568885194776) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353681) (lf 7379562420672666271798) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 6493920521460625080328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8043492070650799079562) (lf 1080958477897957420) (lf 1044949475913236548) (lf 8043492070650799079562)) (node (lf 1499311) (lf 1008908581582143546) (lf 1499311) (lf 1499311)) (node (lf 999920078253867210) (lf 8265105217603160948794) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 7674638242969750470664) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 6493974571253223391252) (lf 4630618117)) (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1116994970222805032) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307766132933) (lf 9150611991234194735176) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 253963) (lf 3539313) (lf 828752501724708890) (lf 253963)) (node (lf 130303739076749) (lf 900819985864507416) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8412580083304722071596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1062978719843958954) (lf 9150639029324633423974) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10537312403) (lf 117658214260822) (lf 909828290939273254) (lf 10537312403)) (node (lf 12013838485) (lf 1080989262411497496) (lf 12013838485) (lf 12013838485)) (node (lf 14698569923) (lf 8043699250522946633782) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587504) (lf 7674521149379438624776) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214846491) (lf 918836587893719098) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 918844285615964232) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 8855473085556978401338) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 7674737322161552801800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3375437) (lf 7674755343157132083220) (lf 319495)) (node (lf 8486322024707295297670) (lf 1080992562758418538) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 981896874993221672) (lf 1663051) (lf 1663051)) (node (lf 13208400242012120989734) (lf 8486529206778466173004) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433735) (lf 3441021) (lf 1044928582776078368) (lf 1433735)) (node (lf 16040468655) (lf 1053944574500093976) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 8633995055385167888428) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 792723702625468452) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546408279848181766) (lf 102263909990440) (lf 1044946175633473578) (lf 84023517546408279848181766)) (node (lf 12416639127) (lf 126454307012648) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 8486511180285328752694) (lf 65426780905495) (lf 65426780905495)) (node (lf 15168323762) (lf 7674566185375712411656) (lf 15168323762) (lf 15168323762))) (node (node (lf 1318945) (lf 1080969472745799744) (lf 1318945) (lf 1318945)) (node (lf 55530505150469) (lf 981902376980660310) (lf 55530505150469) (lf 55530505150469)) (node (lf 14967070935) (lf 9150503900445091135552) (lf 14967070935) (lf 14967070935)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3424553) (lf 828752500785184780) (lf 548875)) (node (lf 2885984291) (lf 963882479503720524) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 1080990364876013670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095008) (lf 8855491103254022799424) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1138699) (lf 3490145) (lf 7305658333195195957270) (lf 1138699)) (node (lf 102816082649251) (lf 94560953106456) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 1053965465221333032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 8855464093750886432854) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940557) (lf 109960223064088) (lf 7305658340891777351716) (lf 14026940557)) (node (lf 106114751783085) (lf 1080973869248479256) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 9150620983040286703660) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090799) (lf 6272523563778688778248) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 837764098019508268) (lf 127556637884486) (lf 1269787)) (node (lf 102816283967642) (lf 963870386285101110) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398212635) (lf 8043681238323460374586) (lf 51133398212635) (lf 51133398212635)) (node (lf 958525) (lf 8191102041038283653128) (lf 958525) (lf 958525)))) (node (node (node (lf 1597579) (lf 3424567) (lf 5903633724897170210836) (lf 1597579)) (node (lf 55528088969251) (lf 1080981567373705302) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486466157489704943750) (lf 1008906378532012072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442819) (lf 8412697192288196706376) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3457387) (lf 127555698081814) (lf 112711552868493)) (node (lf 26941055082509) (lf 864785690750451736) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 9150404810258172526636) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288167125515646877738) (lf 8855464099248444571744) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161191059) (lf 131950724382744) (lf 7674737337554715590692) (lf 14161191059)) (node (lf 3691405331) (lf 1008926169741606936) (lf 3691405331) (lf 3691405331)) (node (lf 8855446076609906966672) (lf 8412580088802280210486) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792661942320) (lf 7674512142180183867400) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88521223397525) (lf 864791193073483830) (lf 1044949476047454278) (lf 88521223397525)) (node (lf 1441187618913386528) (lf 1080966175620202554) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999919527894007962) (lf 8412697184591615311930) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1044923084412551188) (lf 10000343173)) (node (lf 56628540203047) (lf 1035953267949748324) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 1008911876090232872) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062977070778040516) (lf 8412679180088710447180) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 647199) (lf 3252619) (lf 936849887898239002) (lf 647199)) (node (lf 1062944631225090188) (lf 1026920777309929496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 7896107278036934131756) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 666609718919331852) (lf 7315742821) (lf 7315742821))) (node (node (lf 10537312389) (lf 123155772432480) (lf 7305793449980110340134) (lf 10537312389)) (node (lf 11946721428) (lf 1080992560946429976) (lf 11946721428) (lf 11946721428)) (node (lf 14161584277) (lf 9150503894947532996662) (lf 14161584277) (lf 14161584277)) (node (lf 1007735) (lf 6051225685288554807304) (lf 1007735) (lf 1007735))) (node (node (lf 6375596059) (lf 1026922978950807610) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1026930676673052744) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 7527172407557188288576) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 7674755336560062316552) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3211601) (lf 6493974572352735019030) (lf 1368199)) (node (lf 26940786647049) (lf 1117024658312331376) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 1080976068271767592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 8855473095452583051340) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 3383707) (lf 1044931881311010848) (lf 1695919)) (node (lf 1433767) (lf 918839882200645656) (lf 1433767) (lf 1433767)) (node (lf 14966972619) (lf 8265105209906579554348) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 792724802137096230) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782210711) (lf 112159246352424) (lf 127555698294832) (lf 118209782210711)) (node (lf 100617327796375) (lf 837764099160358956) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060220809366) (lf 8486529194683838267446) (lf 122060220809366) (lf 122060220809366)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046201075363972919787536) (lf 918844284206678088) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 1053959971018719318) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038111) (lf 8855401031261475225664) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 1044926382410612748) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1026932874555457612) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 1117024659453182064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 8412634141893413404744) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 3424613) (lf 1044926383081701398) (lf 614411)) (node (lf 8633859947400709554314) (lf 109955994943512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1053968763756265512) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899593) (lf 8855491115348650704982) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879587985) (lf 117656804573208) (lf 6494019616045590200356) (lf 11879587985)) (node (lf 132504104607917) (lf 1026932871938015256) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 7084387493895012302902) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 7453115184498247565320) (lf 16175194287) (lf 16175194287))) (node (node (lf 10404369013426299748362) (lf 918828891312324652) (lf 1071971072872398928) (lf 10404369013426299748362)) (node (lf 1581243) (lf 1053942378832674870) (lf 1581243) (lf 1581243)) (node (lf 104576584816600607743361050) (lf 8633977048683239768122) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020074998952721350716) (lf 828755799051681800) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 6493929535256949604372) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1008926172627337306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 864793387331960872) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 9150566955237920948296) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112711552966797) (lf 3309935) (lf 7453376400973216923670) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 981879282806915096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 8043618180232095678508) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900137643) (lf 9150621011627589025888) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 94568470110252) (lf 828759099599880230) (lf 12013756563)) (node (lf 1466515) (lf 1117012562409111576) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 7527172402059630149686) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 5903633718300100444168) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506840682637) (lf 1026920779927552054) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926222913568) (lf 963875883843240000) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321741) (lf 9150566947541339553850) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 127555697967112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 7305703368091958116372) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1080989264223535204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 963880277192015912) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070777794724) (lf 8412697194487219961932) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187975) (lf 3449251) (lf 6493992592248802672672) (lf 1187975)) (node (lf 3288719399) (lf 864793387331960856) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 8486403088396713525292) (lf 7449747535) (lf 7449747535)) (node (lf 7584194637) (lf 936831194120192022) (lf 7584194637) (lf 7584194637))) (node (node (lf 30238247673875) (lf 131951865454704) (lf 1044946175365038118) (lf 30238247673875)) (node (lf 1396146124410372118) (lf 102265050841128) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14094467220) (lf 8486466144289054965814) (lf 14094467220) (lf 14094467220)) (node (lf 1007715) (lf 1044919785072312328) (lf 1007715) (lf 1007715))) (node (node (lf 1319071) (lf 1116994971498381370) (lf 1319071) (lf 1319071)) (node (lf 13624729795) (lf 1117002669220626504) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393756454942) (lf 8412616123096857378880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 1044957168468213768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3178841) (lf 7674566193072293806102) (lf 22541666230281)) (node (lf 1333091880732491784) (lf 102265050841112) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 113813212455107) (lf 1026938369496236072) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 9150666036628746534988) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 10470088728) (lf 999900283084193824) (lf 2214731789)) (node (lf 35737416622121) (lf 1026926274868150296) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 8634058105779951190060) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 909823889604427824) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851398) (lf 123154362794024) (lf 7674737344151785357360) (lf 963870386419851398)) (node (lf 16711622839) (lf 963864888726962220) (lf 16711622839) (lf 16711622839)) (node (lf 6510272585) (lf 8855473083357955145782) (lf 6510272585) (lf 6510272585)) (node (lf 7986667575) (lf 7305649318299359805448) (lf 7986667575) (lf 7986667575))) (node (node (lf 106113677893777) (lf 981894675969933323) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758963909) (lf 1026940572277702746) (lf 13758963909) (lf 13758963909)) (node (lf 6510338081) (lf 9150566950839874437184) (lf 6510338081) (lf 6510338081)) (node (lf 3244321) (lf 6051207673089068548108) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 882806691430170636) (lf 1335429)) (node (lf 15235063971) (lf 1080976070084001868) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 963864884028997672) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181492323) (lf 9150503904843137646664) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3359079) (lf 828759098526138390) (lf 1663115)) (node (lf 1417261) (lf 123151745089560) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1117024657037197352) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 8486511200076538052698) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1204243) (lf 123154362794008) (lf 828759099465662500) (lf 1204243)) (node (lf 1080969475564880044) (lf 1117004865827602456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579089) (lf 8412553067204515938358) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 5534689829625983565832) (lf 16040911055) (lf 16040911055))) (node (node (lf 120407060603027) (lf 1035922481624170540) (lf 8191246189211708604484) (lf 120407060603027)) (node (lf 1581215) (lf 900822190525055034) (lf 1581215) (lf 1581215)) (node (lf 122610245066955) (lf 8412634134196832010298) (lf 122610245066955) (lf 122610245066955)) (node (lf 1949918) (lf 828759097586614280) (lf 1949918) (lf 1949918)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 7453160227091591118868) (lf 2483101701)) (node (lf 11611185285) (lf 1080983766665396314) (lf 11611185285) (lf 11611185285)) (node (lf 5436416069) (lf 1008908577555300392) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132963) (lf 9150593976835685220424) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 7674755344256643710998) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 1080958476085461016) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 7379562415175108132908) (lf 121509793800333) (lf 121509793800333)) (node (lf 129207851638955) (lf 8855491123045232099428) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1243006692703223812) (lf 105563586388032) (lf 1044931881713664038) (lf 1243006692703223812)) (node (lf 12550824099) (lf 1080987063388209176) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 8412616117599299239990) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 828744803935240200) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990879889489084556) (lf 1080963975456096310) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953460897) (lf 1035933477881299008) (lf 12953460897) (lf 12953460897)) (node (lf 14832853149) (lf 9150593969139103825978) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7674728314962298044424) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 7305793440084505690132) (lf 13221798021)) (node (lf 819750800901554310) (lf 1080990363735162982) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560226109437932765320) (lf 1035937872303685672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61029808136231) (lf 8486511192379956658252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 3219847) (lf 7231871362397781671968) (lf 1302667)) (node (lf 7449468967) (lf 981886979388424216) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8043699245025388494892) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 792721503602212896) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447049751) (lf 94567328481320) (lf 909828291207708714) (lf 47832447049751)) (node (lf 1396180759362191382) (lf 117658213859368) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6376054855) (lf 8634058111277509328950) (lf 6376054855) (lf 6376054855)) (node (lf 111830139851395718072385586) (lf 828750301493461000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966579355) (lf 1008911878707740736) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1026932875696308300) (lf 15235375299) (lf 15235375299)) (node (lf 15101321435) (lf 7896125303430559924288) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 6125057705276382412822) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 117658213859352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1117010363385823272) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071984270166999206) (lf 8634058128869695373398) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473609) (lf 2684551179) (lf 1044942876427452448) (lf 3288473609)) (node (lf 62126769446957) (lf 1116998268757737496) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 8634085127377715462188) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 114361558278224) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1677910037) (lf 126452897726504) (lf 1044949474571059248) (lf 1677910037)) (node (lf 1531963) (lf 1035922482765021228) (lf 1531963) (lf 1531963)) (node (lf 5839069209) (lf 7379562422871689527354) (lf 5839069209) (lf 5839069209)) (node (lf 16712007864) (lf 1044925282630533128) (lf 16712007864) (lf 16712007864))) (node (node (lf 864779649745649808) (lf 1026930675263766600) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907571875973) (lf 1035951070067343456) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332555735073) (lf 8855446067257749012544) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 7231799293808627335180) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 828750301761896460) (lf 548869)) (node (lf 1008911880453062800) (lf 1080973870792310856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412634141899923931268) (lf 1053967667600113764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 8634112159970596012096) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 900799099506311300) (lf 3342687) (lf 1044925283570057238) (lf 900799099506311300)) (node (lf 102815948431523) (lf 128653330300952) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 1117012562409111592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835916005) (lf 8855446079352376918102) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 102263909990424) (lf 1071984265401319456) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1026930672914726936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298454544) (lf 8855464070661142249516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090855) (lf 5534653800828964536328) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214797333) (lf 131950724382760) (lf 127556503666756) (lf 2214797333)) (node (lf 12550824107) (lf 864791194482769974) (lf 12550824107) (lf 12550824107)) (node (lf 8120770585) (lf 9150449853951027707962) (lf 8120770585) (lf 8120770585)) (node (lf 1007675) (lf 7305658325498614562824) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1044942875085275148) (lf 1597575)) (node (lf 15235113123) (lf 1026938371845161046) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 1116987273641295912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 8634040106774604464200) (lf 15772475619) (lf 15772475619))) (node (node (lf 95117487743109) (lf 3359083) (lf 891813891356016662) (lf 95117487743109)) (node (lf 24741897609229) (lf 136347495235608) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 8412535047308448284716) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 9150666044325327929434) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 128651921014808) (lf 127555698196516) (lf 10134659219)) (node (lf 1466419) (lf 1053959967663112216) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 7527136373262611120182) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 828743704423596040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618172539944263818) (lf 1116987274648551468) (lf 7674755370644922777670) (lf 8043618172539944263818)) (node (lf 1499295) (lf 1026922980091658298) (lf 1499295) (lf 1499295)) (node (lf 999920078253867162) (lf 8855401027962940342330) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3252619) (lf 8191147077034557440008) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 828750302298767380) (lf 4630683653)) (node (lf 30239724216359) (lf 1053965467167572064) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 900825483422728232) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132901) (lf 8855491107652069310536) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385035) (lf 3359091) (lf 828755800259641370) (lf 385035)) (node (lf 792728653582860428) (lf 918834384642424856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 8486367059599694495788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071985919098699946) (lf 9150666053121420951658) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10537312403) (lf 117658214293590) (lf 936849888703545382) (lf 10537312403)) (node (lf 12416491669) (lf 1117018059967332376) (lf 12416491669) (lf 12416491669)) (node (lf 14698569875) (lf 8265060179407863906358) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 8191029983444245594120) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214846487) (lf 981886982677020730) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 963880281889751112) (lf 5033730115) (lf 5033730115)) (node (lf 1810589) (lf 8855491099955487916090) (lf 1810589) (lf 1810589)) (node (lf 3293453) (lf 8191246156226359771144) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581639) (lf 3457357) (lf 7305604289999667413014) (lf 581639)) (node (lf 26940786663461) (lf 1117021359509012586) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1008918473160097832) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 8634103159368411021388) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695879) (lf 3473789) (lf 828759099197227040) (lf 1695879)) (node (lf 11745452199) (lf 1080966172666970136) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 8855355984270085161004) (lf 14966989007) (lf 14966989007)) (node (lf 16175177957) (lf 101166076616740) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279781031942) (lf 105562176487464) (lf 891813893100847152) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 131951865233448) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 8634085132875273601078) (lf 122609976631495) (lf 122609976631495)) (node (lf 991349) (lf 1044923083607244808) (lf 991349) (lf 991349))) (node (node (lf 53330676293657) (lf 1116998269764829248) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953832472922519257092) (lf 1008923974744932438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070927) (lf 8043744292016778559552) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 7231790286609372577804) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 1044925282898968588) (lf 286739)) (node (lf 3422855203) (lf 981896878281670732) (lf 3422855203) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 1117019161895043174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 9150639008433912496192) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 106507) (lf 3514795) (lf 7453232285785140805654) (lf 106507)) (node (lf 129204361715875) (lf 100059182333976) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 1080987063388209192) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 9150611998930776129622) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715081) (lf 109960491499544) (lf 7453232293481722200100) (lf 10805715081)) (node (lf 132503030849709) (lf 1117002666804314136) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 8855491092258906521644) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 6493884492663606050824) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738740763) (lf 864785695515344940) (lf 936859785516154954) (lf 50031738740763)) (node (lf 4362575931) (lf 981884784794615862) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 8265042167208377647162) (lf 52232909840411) (lf 52232909840411)) (node (lf 893021) (lf 1044926382142177288) (lf 893021) (lf 893021)))) (node (node (node (lf 1335443) (lf 3473719) (lf 6051207677487115059220) (lf 1335443)) (node (lf 55528357437477) (lf 1080981567642140758) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1035927976698888232) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 8486484168583169130568) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 3162479) (lf 7305793441184017317910) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 900814488306286616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 7084387488397454164012) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245347) (lf 9150612004428334268512) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10403111059) (lf 136348502523928) (lf 1044949473765752868) (lf 10403111059)) (node (lf 1499315) (lf 1026940568519524376) (lf 1499315) (lf 1499315)) (node (lf 8855446076609906933904) (lf 8486367065097252634678) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792527724592) (lf 8191020976244990836744) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 86322065875085) (lf 900819990092513334) (lf 1044957172628963398) (lf 86322065875085)) (node (lf 175926223011888) (lf 1116994972639232058) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810525) (lf 8486484160886587736122) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 891813890416492552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 6494001592850987663380) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1053967666190827620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 1026926274868150312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062977070778040484) (lf 8486466156383682871372) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 647215) (lf 3375481) (lf 1044942876024799258) (lf 647215)) (node (lf 1062946280693858444) (lf 1035927976698888216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 8043681230626878980140) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 792716005641420822) (lf 7315742797) (lf 7315742797))) (node (node (lf 1286293) (lf 125354795688036) (lf 7674737338654227218470) (lf 1286293)) (node (lf 12349374612) (lf 1117021358502264856) (lf 12349374612) (lf 12349374612)) (node (lf 14832672917) (lf 8043744286519220420662) (lf 14832672917) (lf 14832672917)) (node (lf 974947) (lf 6125012661583527231496) (lf 974947) (lf 974947))) (node (node (lf 6375596055) (lf 1035930178205564986) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1035937875927810120) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001951) (lf 7896107289032050409536) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 8191291192222633558024) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3244369) (lf 828750302432985110) (lf 1630343)) (node (lf 1333091880732508196) (lf 10469310488) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291179273090748661770) (lf 1117004865827602472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777063) (lf 9150621000632472748108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 9060024331) (lf 882806692772347936) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 963875879145439256) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 8855401020266358947884) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 127554489901094) (lf 15906676909) (lf 15906676909))) (node (node (lf 819742003734659206) (lf 112159514787880) (lf 1071957878195994672) (lf 819742003734659206)) (node (lf 12282290327) (lf 864785696924631084) (lf 12282290327) (lf 12282290327)) (node (lf 118211594469526) (lf 8634103147273783115830) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 106113677910173) (lf 963880280480464968) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931139) (lf 1080981568782991446) (lf 13758931139) (lf 13758931139)) (node (lf 8265145767599913156766) (lf 9150548936441364922432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326235) (lf 8191020978444014092300) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1044928581433901068) (lf 1106053)) (node (lf 11208532131) (lf 1035940073810214988) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 864785690750451752) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913040483) (lf 8486421118188385828936) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 3457381) (lf 6494019608349008805910) (lf 1155211)) (node (lf 8633913991695816810634) (lf 112155286634520) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51132458688581) (lf 1080990361923141672) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803273) (lf 9150639020528540401750) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027071633) (lf 117657073008664) (lf 7453250307880231714852) (lf 14027071633)) (node (lf 132503030833297) (lf 1035940071326973976) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724066449) (lf 7379535399074901999670) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943847) (lf 7674476113383164837896) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590957989897410068490) (lf 963864887317676076) (lf 130857454469230) (lf 85232590957989897410068490)) (node (lf 12953510047) (lf 1080963976596946998) (lf 12953510047) (lf 12953510047)) (node (lf 122610379350219) (lf 8855337977568157040698) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941725) (lf 7305676339897124077576) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1089541) (lf 3440955) (lf 828744804740546580) (lf 1089541)) (node (lf 11611185315) (lf 1053962168632688730) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 900822184887795752) (lf 5436416071) (lf 5436416071)) (node (lf 13134604257418382426148) (lf 8412724213885960978504) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 7674737329858134196246) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1008900880973791256) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8264979109117012951084) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962059) (lf 9150666047623862812768) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 100066028249142) (lf 7305703377987562766374) (lf 14161240211)) (node (lf 12550856883) (lf 1026943867054456856) (lf 12550856883) (lf 12550856883)) (node (lf 1761491) (lf 7896107283534492270646) (lf 1761491) (lf 1761491)) (node (lf 132507192074417) (lf 6051207670890045292552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506572181645) (lf 1035927979182309430) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187618913386528) (lf 981890282352754752) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 8412724206189379584058) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 1071957875511640072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 7674638249566820237332) (lf 13221601413)) (node (lf 127005338427555) (lf 1117018061242564708) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035209) (lf 981894675969933352) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 8486484170782192386124) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3473785) (lf 7305649331493499338784) (lf 1302673)) (node (lf 7449485359) (lf 900822184887795736) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8633977040986658373676) (lf 5302214727) (lf 5302214727)) (node (lf 7584194605) (lf 101165405528090) (lf 7584194605) (lf 7584194605))) (node (node (lf 30238650343447) (lf 136349911933048) (lf 1044949473899970598) (lf 30238650343447)) (node (lf 1396180759362289702) (lf 105563585773608) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120960373522580) (lf 8855401025763917086774) (lf 120960373522580) (lf 120960373522580)) (node (lf 1007667) (lf 6051252706886319079432) (lf 1007667) (lf 1007667))) (node (node (lf 14966595743) (lf 900825487650652224) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 963882480913006668) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393488019486) (lf 8486403099391829803072) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 8191075027137100775446) (lf 40134926016521)) (node (lf 1400875) (lf 105563585773592) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1035945568885194792) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 8265123247394833252438) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 10470121496) (lf 127555698163744) (lf 3288473613)) (node (lf 62125695688745) (lf 1035933474257109016) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 8855419034664868462636) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 936845487368699952) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7896026205551422750854) (lf 123154631229480) (lf 8191246178216592326704) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 981879287236476972) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967255) (lf 9150620988537844842550) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929))) (node (node (lf 123705863938193) (lf 981894679258415176) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 1080983767806247002) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 8412724209487914467392) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 6272568601973985820684) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 909828289194442764) (lf 1597573)) (node (lf 11476983971) (lf 1117004866834595916) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 981879282806915112) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023779) (lf 8043744296414825070664) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3408231) (lf 7305703369191469744150) (lf 1155085)) (node (lf 26941055131685) (lf 125351036780568) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 7084369473998944649260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465800) (lf 8634085152666482901082) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1543675923) (lf 123154631229464) (lf 7305703376888051138596) (lf 1543675923)) (node (lf 1080961229026328720) (lf 981902372551442456) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353737) (lf 8486340043499488362550) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 5903624711100845686792) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073885339) (lf 1053936879865249836) (lf 1044943978355015748) (lf 120409073885339)) (node (lf 1532087) (lf 918836589034569786) (lf 1532087) (lf 1532087)) (node (lf 122610245066907) (lf 8855355991966666555450) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 7231916385199915925512) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1044917586854330388) (lf 4630585349)) (node (lf 15369347237) (lf 1117012563415990362) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 1026922976333217832) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425541) (lf 8486529204579442917448) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 253969) (lf 3457393) (lf 8191291199919214952470) (lf 253969)) (node (lf 97318390243469) (lf 1116987273641295896) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 7527136367765052981292) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458690250) (lf 9150639028225121796196) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1243006692703223812) (lf 109961632866376) (lf 8781442903887011250214) (lf 1243006692703223812)) (node (lf 12550824083) (lf 1117015860944044056) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 8486403093894271664182) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 7231799291609604079624) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990878240020267148) (lf 1116992772206690358) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288670369) (lf 1053947876390813760) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843421) (lf 8634103149472806371386) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 8191237149027105013768) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3244363) (lf 7674737328758622568468) (lf 1105927)) (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 1053952271081603112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13208400242012121219142) (lf 8634085144969901506636) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 3375485) (lf 7305658338692754096160) (lf 1433739)) (node (lf 11879702699) (lf 1008908577555300376) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 8265060173910305767468) (lf 7449731143) (lf 7449731143)) (node (lf 16175177963) (lf 101165808181280) (lf 16175177963) (lf 16175177963))) (node (node (lf 84022336846697872777953286) (lf 100064618266664) (lf 936849888971980842) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 119857237147688) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054807) (lf 8855419040162426601526) (lf 6376054807) (lf 6376054807)) (node (lf 1859795) (lf 7231844327605877866504) (lf 1859795) (lf 1859795))) (node (node (lf 1302679) (lf 1026926277217255488) (lf 1302679) (lf 1302679)) (node (lf 8338874188302428700867) (lf 1053954473460580428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 8412634137495366893632) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 6272631657866327261206) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 119857237147672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1008926169741606952) (lf 129207314784459) (lf 129207314784459)) (node (lf 1044962122311188646) (lf 8855419057754612645974) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957257) (lf 9328459800) (lf 7674737335355692335136) (lf 5435957257)) (node (lf 35737416572945) (lf 918844280247222296) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 8855446056262632734764) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 114361558327376) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768329) (lf 126453166161960) (lf 1071984266475061296) (lf 18143619768329)) (node (lf 33539064422427) (lf 1053936881274535980) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120885273) (lf 7896071256936496496698) (lf 8120885273) (lf 8120885273)) (node (lf 2039992) (lf 8781388844198808289288) (lf 2039992) (lf 2039992))) (node (node (lf 1008894837821505680) (lf 1026930675532202056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369609413) (lf 1053965468576858208) (lf 15369609413) (lf 15369609413)) (node (lf 6510223393) (lf 9150593972437638709312) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 7305586270103599759372) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p40877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5e42887b48f57018404a87ab25fd4c56462884b10920eda989c7e910a54c46036844b0ce210aa951d2a301a149ee16c927aa61f0464985530d90a6217646e885ca617026c16f80ee89130274244530980c203443e488db0f6a01fc002927e862f0c5c07752a581a24a940b0448d813a12328f6d1ed0a0d4c1e03682e101dd4c1621f8500a607036c19152ff899e01841e492fea603018497fc439081d1f363e680d0a5fb21ac28147cd8f9a1ee403f47d38fa6034297dc8cd0f494be6030817f02c14bde3538472a5eb1ee443747a780c21e9a979c7c901a149fe93f82509193238c464875ca5e31d0419152ef80c209a401e807aa5db1ee441252ab82fe03ec13582d510094a262fb8506900b01849558885100a093c007800525114aae03087bd0fca4aaa951d2a304a54bae3a0831ea5d30a7418d52e78fc21faa947c01501a24a3c3d152e5824e0d2a40cc8851031213e466884ea5c71cdc8f752e1824e4b2242dc83f10b54b7e39b83228ffb1ff406847cb8f9603420f4d2c503d14a6610b9298a5bb1ee43e245938b6214d42e68592a4e701b4939427b812609ea96dc39305f20eda41ac8e31069205e4598816a56f025c08582bf256d4b6646988448f531ea443952d784560d3296ac2e104b94b4e3bc879511a2238c470480f9182203a968c0d701c6020a939c2e124e521e6471887890830c041d74833906623b442048d391aa234a3e8c7d101a11ece1d787b310654b3e1e0929d82124a72966c02f0036090c1a652cb89d203ba93bc0d701ba49da964c06b03be0d940b7481391b6204a963c2110cba0952400c8cd10014b163fa87b9919a1ee295dc06504d64aea961c17f03d14b0603180d1254a059a95fc10501a14af64768832a57700ec03d47c391ba1f0a411c823060d473e3ae8795239e231a95cc63725071d749418890a56f015405b52af8126019410892af04fa4ad63ff881591ba2052951d2a310014a7e03292ae8ffb1f2446d87c08f57216c3d4c0d10f561f4a3d0c7fd100a1e843d487b510b24a7a42ac7cd01a11e9e06887c90f9a1e843d387b510aa4a7e94f807ea567233442a52b1900a221442c52af84220942956c3c90ac61052955c07b0006057a954c04f23f10c2618480d08107013404152a7813a138c07752a1a54203423f0c8cd0fc14a963f092a3919a1f32950c7cf2436057a184c7d10612209e3d48826a53f001c207529d812e06cc93b47dd91b61f7294dc063007a03ec0bf927980f6034493c87b4a5330bb4036836304b94a5e45987eca52b0d8c1a447f190a21fc2942d2850ff94a4e0e5815ea523236c3fe47e991ba1fa2428c8db10a14a3e46e87caa51b1e843f881ea834f02640d3528b824e05ba3f1c7e31166200a944c15f00f64a1e3ee928591b61ed23f9c1e9027a1fcc3ebc8dd0fad4a0e47688c6a4fb026c93e5205813a4812940c7a9100922a647188a8a4ff201406887a90fa149f61748296a4f70844127482381a2208c93cc8db0f9149de02980b6a4eb01b41769273842e0972044c069011149c603682ed042e097a45fc72b0f5f1ebc45f408580a20212937cab30af62aba936c10f010506ae04c81aaa4d70fd4418c5c50aa11ec63d88830a4d308841118764a4cf1a3c3bd484190820ec2932c0ab09951eb646987ad24c721141d75261865e0d2a928c7950c024944470525f86ea1dfa92ec3770efd496e90580348f671ecc42052598602341a92ac53724a9495e29b85c724ab053c2a95253908220a64768828a4a3238c444524f8b761e62926c15b06b1492e28e8746a49304d43b25247822e0f0241dc87d111e20ea43bc8ed10ed4916345877aa4871a5c3bd5241a47e1d92188c319062203ba91fc02f006218c291ec5c9015607dc0de523b85d20a4a298c5c50dda0ffc26045278a4e036c29852398c9a48de3cb8550a46b086c10c838ca4670e34918c09b04320ba414a522f8ad2159c09c522d80d20444041522b8b8207540ff51eb87aa47aa914c09d09d60f5424652278ffa236c411522581ae036c2b785eea44713c40f085690bdd488606d80eb03fd487e21b8fc8a43b215c90dc8b30fc5486621392178cd21d9290ac3310691484e07080e700694846369920f8ed218ec906c795112a2354472520b8436482610e8764a40f01bc2758424a40b13b4246520389ea03ba900c5c1098d47fe3af856ca3fb043c8fdc0690105220646d8880840f17042654201840e035c10051f980d2115c04351f78de21e628fac60723e7139c29751f180d2115404351ef822a0efc19151ed90a2236c43551eb813a13ac24251e98c121e628f3c6030f3118160eb81ff0c0a1e628f0c09d079e47828f2c4e500de11141e68426a3c701a4272844d084d0216034811308a602128f0c4a509c612128efc4e5089a10928eec5410a861d8c8ec8348a3b71e541d788e111c6210a8ecc241047600d28ebc6f123ab17243cc51d38b661e1423586cf23a316443ca8877239f23b446f51cd85d60a5a8e5c21f052547263b387790c6e471e468889391c6224a8e2c6f1238717043cc45958f0a16cc2358594a383143429080eea37f04dc0d251bd8ebe19fc33d82ef04b946ee5e0838f175946e629d853d006946de36b82fd0e5d46d63c38329071e0e02132c21f05ce09928d9c2fd0dae0aba8d8c24b04dd398e27d84ff1cc5) (ReplayFast.packedGroup 6 0x175a9f0c4e5084d4f7e389879ca7bb01bc07753db84164bbc942824ea7b30cbc1a452f182324bc29ebc4f108594f562238426a7a701ac0ef80eea7a3181c10253cf8f7e21cc28353cd83c205ba9e5c6e30d894f2692983aea78f2a8c9e2c6e323a94f0e38c879ca783044495753bf87720ea29dec6210c994eee0ef82e307720d941d453b98dbe4ede38486c2a76b0b9439b831ea76712e43cc533180d64cc29d8c0e903f94ebe24780a28e7f1cfc3cc53ad81da14a29d5c1150a5214ac39f91e8a75347a429453a78b16065a9d2c1e307514e8e2e28798a7431ba43cc539f86360c8c37582cca73b0b8c0f19320a7371ba48ea520383c6480a9ccc6270d894e5e29b926aa72b17fc2805393878a10329c8c6e505994d260ef806b269107a601c81e8a4070bc4901536589e215a421551a78c421b128d1d1a326ca469a962d2c503d54dd69ba813ca71f1c8c34d538d822647e29c5c5c50aa54e262728424a70f111c21252aba7064aaa9c2c4e50a514aae08492aaa7071cec3cc42c5858a1e629c0d2bd11bd4dfe0198406a6f3223c3e987b510b64de29bed20b04854dee2218080a6f301fc003840ca6ef05849bac7dd0fa94dce2b18166a5fb223c97e5371879a10b29b7c33107194db610892911026093c13f835126d70df41d4536987820ea281ec18920794d9e3dc807ea07b060c81e5365879a109a9a7d34f02dd4d8e1d482f10f394bde1b292f6a6c30f14207535fa3d208129aec4e508594d6e37282c8a6b3077c945535790921e529aac51f0e954d4e28a874aa6a31b8c3cc534f82620d2a9a6c6ed23a94d061be83ab07514cf63e293358fb204f2992c3cd080d4c8e08684b701754c6e08b81fea60b1e5442483b087a7170410143d187a60f443b2530180aa0b1425f80baa5f301ec9439292a5ef4b240ba8131071a4bce1d482f1258f177c3ce52b1821e4abe02691faa55b045c29452ab8a5e4d0429552a380a606cc99e529ba562103a3fec08f0ff949fe032927ea5130194951521980de4862915c10526351eae26b87aa8f43019c3d0521f838e4a6a8d9c0ff260923b6269928891d7025497b48e980ce4b1a473c4d92559238e2e4922a91c3071c99a47cf80d21f3a46ec06f2649236e037932291ab071c97c48cd838e4aaa460c4d1260122de16c92ae916b110c90f407f80c201fa03dc06100f501f6030807c8103018404046ad8f061ab2355c7830d551aa63c186a88b231e142c846398ed218e20c8c0910321093e032824e814b023c052427d812609f20c9c0910325065e04881968823019c208440f80ce103a050c08f014111be04a846e881b019c206441580ce1052209c06708250956032825484a30194128425380ca094a0b3c06302cd0586031816082c7018c0b1416580c605920afc06302bd11b604a846c88e3025423840a3811e028a13fc09304fd11ce04a84728ef31d9c3bc43818f0e0e021c2c78707090e0e3c38382832b02440ca48b3872646ca31dc7690c7518d63b486348c6f1da431b408380d6020a450c8d5114120b646a882c901b2354406489591aa2252457c8e311c12076471881c802b233400a47d9919a1f62447c8db25e51e7e46d879e9097236c45748499096212241ec84b1079208642588209023212c408488d911e223243ec88f10f921a64478868915b230445648a39182228a433c8c110cd225e46088968f4b23b43d248a791da229a44ec8ed113920fe41f88b6910f20fc4434873907e21ca442c88511691fee44287fa910722cc44147f791661fda3d1c8dd0f45213646e884c8ff323743fc479591d61e52472c8e90f292386470879491bf237c3ca48cb91ce1e52463c8e50f291d76465875c8f4b231c3ae40158f4a00523d1c7a300291e7e3cf801483d303ec03081e8a6970ba43848395053549ee032927aa527048c0319292a623139498852d580da4b522c9c7850b2548ee04d923aa3bf01bc8ef51f5822e47d2242c09d090902f604b80bc8177025c05d425d80da0972243c09d090d122e04e848a84c301b4130425f80da097a131c06d04c50a6e04d829a8527026c149429581360a5214bc09b052d472e04d91ca8533026c14c442780de109a0b7c06b02dd05d6035817482ef01ac0bb408b80d2022a05cc097017102de04b80b682e701ac0b9417180d605c2043c069010d46fe04c91be834b02640d241a38132068a0d4c099035110a60378428885701bc215442580de1092903c3d5240d4aa608992a884cb01b4132534985e24b2a0f4c1e900f54d1e0e9928b80d64a2a9a2c62d00694d0e25b852aa57703f495d5341897647a299fc2430dda1e6299ec109012e02e405b91c503fd4cee03581d302dd49b603581d324d94ce6025810723f51fb604887eca66f0a7c119442d80de10b23f6c1970fda09fa40bc6e505951fb640b87ec90c720fc43152bf809e48b2946c08f01ee0ab402180a08f93040404a92bf0bfe4a343e45335823e05e40af533381320774990533183a603ba997c21704854cb620f856ea39b026c8e6532b80d2013c043532989e21a0a3e7c68d010d03463e780d0a57f133c95f5327809e47f297dc01525f60282992c44f010d4c8e08c84e501dd4c8608c931f89ce03ba97dd2fb0f891ff63fe80a4a4db49b40b7531d80d605c4936c01b24d91f6e45987daa63710e498cc7270a05)) (q (ReplayFast.packedGroup 6 0x92c4a84837936a1dbc194883692c30e443c3896112f60ca436d83810b5e1d9c9c0554ba22a0de4aa0953f04f21e5c04e809b0132254c36186c50f361c5c3af85ad136e55342e28942936f1dbc3b589b6a22b0de4aa0953f2a9623dc2c2894c92ab026c88a893305f62552aabc76f126d553636e954caaab1e6c3635551813a025c28c84c6aa970de4aa0953f0f32552caa855538ede4b4e3b392d2aa971b2449b876f2aa6254c371954b1285554e194876f072209e441b5551aa7e2524aa7c09d013217742d4554d9292552e1c887870ece55262d992d2aa8f469c4a74837870220dc4698778aa8b170c0fc81bc942b027404d86d10db62852aa1c46b0b2154ee04e80990b7254ea926c775249955064ac953f8b8e025c04c814f037d54f630c827908d61ab2a9dc5390b5554e604b8099068e06faa9bc0dd005205baa9ac6910ef5199e3338764aa67232c3d78728aa631b943cc552f8dd60b2a1c2c6d104f20e143558839915a20e245fc8bf119554b646588970c6954ae45686aaaa53025c16580d30645549e11f82ccaa4b23443bc4a198f0e0e44a804a159432469c50a5509813a0264a8455238ede0ca41ac87b111b21de29dbc09d01364edaa90c7610699547ea8f8a650dae2682a8fc6cb0da2269252ac6190c6d294652886d30d9a2992528ca510d962952a8ec8351055546e36a88e4aa331ec446c479f84221e7aa8bc5df0c19545629784c6aa27027404c853f0b55544606f80d3063d543e3d788caaa1b1c243a3550b912622bc3aa8636aa1314fc2f285acaa0f0b9c10f825eaa0b0b84a7a550380ae02eaa80c6d104f2237ca7fd2bd070153f611282270ec953ee3b294f9844e0e32a7bc09305a61f42a7ac21704bd4c3626b83c9082a4c3423954f3823214b29eac3cd27a953c608a83bf063553be26d83c90cba1052a76c65d082553ae09192a4a9d3121c24685bb2919539e04a84d9111d5396134820b0465538e0c18164a9c317cc2eb54df83b60e2c0d154dd822a536e0ea80ee895b17042568798a9b31d041df831ca9af04540eb80eea9ab13cc21554d38e82139429554d185be0adca67c219052553360ea94b8a99746e4a5154c98da6524aa63c63b2983471c3bc54bf87b21d92a1ac4170069506e03594c0a4ab170c92a53dda96a03bc04c838ca5f712542488fe6a5e70e4c17e91daa08350d4355503d8e563f2e3d788d69f234bcc1988f909adf185c30e8d6e9f2352fc97981d5040a07f42e1838d0132066c99d93dc9e67506c2064f1b80c602543538f1b1f963e4479980f700820a8c1e48211023e4bea819d03d0312060c81986a7208153160c18fd6a9871b1c3718484a7bb0e842ef879d0c1615c427493dca97f075410281fd0b86026c2ef879d0c164d24a5f94c180de15c2a5fc1d5040a52d42ef8571297b13cc3ce435d822e04247f6435586aa1d4c1ae54bb87760d4419892f2903720fc40d52f383aa0ea497980d9040906460e58123032152e617183a8a96f110c03e53af81e600e430393af0a5152d604d82e901dd52ce91491eb29631b8c36054af85da0972a56c135071217940d554ab823e048c7ec54a98bbe15b2a53c7a30f6d4a9603192a4a94b017401a54a38c521d92a50c6530dda1bbc05e549f85a6083414f827ca93b03b406d825f003a021aa4dc1d9025e05daa4cc4f1085552062759480a92f076c1c582e907510c961c5923a863b0c9406c831ca92b172405a81c0a927185c31b52b9913a22423c6c7910f1a1e2c30b92b8a92316fc3cc548f8b7e1542a46c53f0b4d522e09481a2a9130fd42ac54878a7249aaa42c5390aa1520e36f8798a9030f5421348ab912a22aaa3fc8cb0f5e1cbaa3ec10d017551ee3b08652a8f316e429c8552a8ef14e42ab5475847e0d32a39c6930c9951c6198834ca8df067c0df546d87fe155aa35c3f928d314dc2aa546787f21562a32c51f0c25518e29b8552a8c30ffc329545f85160e32a2ec6210d7d516e2dd847f0b4951662de819f0b4d515e3128034a8ab213443654538c4a188c01a54518a721692a27c6f50f3951362db8798a89717049a84317861e0c5aa24c76d0ef11c5638a80eea88f4b641d841f183ee07c40775445829e0d32a21c6e10f3151061788720a87f13a4305543d85161b02a1dc5af0f3150e6433887aa86f0c543a3543591a622aaa19c06510b24acc940885500160942a18c097021203baa17c5bb0b5550b602b80b8a857122424683cf040d50a63e18852a84f103c98b807ea81b13c40e88567281a167c0fb85eea84b075c08b931ea847018c2b188e7243a059a470c04100c603d405088e10fba1f02a10c6270d7d507e2e181c0a83b00fc21a840f28374c5c03e5171887611048b8541985c60ee4978404b809602e2a0bc2e50e7213a43905415825e4ceaa09c53f0b4950460ec812f0345503e37884c8a81b167c8df540b826a0cc40d15409822247c602891f0a80f07640b754058b72154aa01c53f0b6e176c2d25401825207440d681a2a7ff090c9fec33306954fee07c8045093a02928d3c6e1234d4fe60d181a7026e16929fbc31f01da14aa9fac34307a14fce0e983bd04094d163179344a7e319cc3b253ef8c621d929f6c097037d4fae2e38798a7d310b422e436186c24f9e1ec83d70ec94a169428250a7cb1fec3f241b5897206d405c53e39106) (q (ReplayFast.packedGroup 6 0xe9c3c7837d0e2e304496382f10e3a1c5c5318a650bbe262e2e181f11aae183a41dc78f10760df41c292c705e21bd42ef876b0ede1d9c4c58d75137a26ec6af871d1dae352c2e08a1b03aa183250dc5c1075203bc4d2c1fb0a36183a4c5c5bf070a4b1c2ef943f070a1d4c3b3874d107654043c792c70dea262c4d28a3d1dae47dc50e498b870a177c96382f10f1e0e9c41d898b0c160e1496382f10ece1bd450d80ef0bbe28ee08b860c9437286c76b8a3a9aaf03bc0f8810d17df06f4a0f81290355262e305851b283603ba3c7c37d070a4b1c2ef85b72a2614fc3c7948c92a735d438b8d7890770e142d787508f1f500c277878e907313bc35b83dd090d1e3e96382f10bbe545c2b6941b03e250423a8c5df258e20dca8b89530c164d1c1b585370ad615449f891e4870b1dac3b6876f1aae28b45178e91070a39fc2db85dd0f3a0e641d283a7073e1bd438e87171bda369c0778e95071e1d443c785390ea61d3c2d385a5031a11941c188390d511d462db876d0ece1d443678e510a36182a3a8c7530e9a1d3c3ca88df107a229c1c186a9031a11942d443858ed61db4748876f1aae1d4c3a8874d0ece3b4c6f683a5074e0e7c6d3838f070a172c2f0879b1316189c5f7883b0d921e5446f883d10ee0e042c8827708ca1b1a41dc6270ea61d44a1086c108ca09dc2c8883b07012fbe2d785b326a239424c5ca2f145a03bc2c58e9523a639445f780ab247a262c0d54385945e28b43ce86f50e3a1c5c07783850b6639445f7851b138307c44e043859d2a1d4c3a6874f2a0233bc76b8e510de20e1276bc74d0e9e11ac36788cb115a1aa243dc8ad10f50e1628d8e950b163b5c1c28cef015a50ac9004ed7831a48f45f74ed38732355a530c06d04be00ac0774a5991a2224c31a4a4d8e1e1e724eac5370ec926de36c89b693a7117c9ae8462939f013404449cd8aa615644e5c53b080d271630c86349383170c30749b98a7e1694a408572936f0f8c31a49b58a72181c2d3940128f126ae30f955090d321a444c498d866a05241a6498b83e2051ca0f497b8dee187435449658de202d4165495587da0ff401a4939813a026c9cc4937a7020232123c6a50efe091a478c89b102209ba123c08d2236091c9c0869888d344c48a286a72295091e06f802b04ba023488d86a5048e26f44c382a914b9091e046911b0d4a027404b809b08d2091c47891a70dca1b144bd82cb059a1b0c30a86d305e608ac37a872b0b1a18da478c97f01c2037c4c187210dee465a123c9b7011a446c35280e101be027404d824722c246443bc88d1112623c43908a590d4e465a478c09d012e026c8d386e50d8a293416686150da608ac31b424781be00ac12e808d22361a94070809d01360aa41238721234e23c436989b4848f037c015825d0552091c8cb48f1848e027404b809b234e1b944da82cb059a0bcc115872b2992163644a88bc848f027404d86f50dee091c4dc446981be00ac12e86a514c227044c582a984964522123c6e50d8502362c6893713aa023435289ab0ede54dc3bc82470ede1d9c4c689550136026446888cf10520aa445787850eae1e0c7788ed31dae0d5c16c82110396048c3f642a993a6263406f80d3012e026c4b2831f05f640641549158848f091c23489ca8f9f4a1403f408d8d4a163449b89d50ece26ac4c68955011a1f3c4e58961048e234447888af012e026c8b082a9204523c63c193b713a11f3e2c68469a22a24e2123c5b122110236352858d131a26aca9b80df01a6025c00c802b04ba25944e282470496273c3e78685139a090c1178f71201a03cc8418099218a027489289cf0e4623c404681cb0e1e11a489449c5931a027404b8019013600ac8989011228a0a8c153913522161cf43a082430c9213148a39141092227122c6c58d126e5502aa8c6890c99552e327876106915526117863aaa7b1b3ca9e51cf8c2e1da48e750038e421e727fed549200612447fe5549892a126485941e9838a07a2aa3c7350a5d54e618f83c0aa4f1d8c1a549378d4a1dfa2c6d53f0b1a24da863c5c12a4d1636a9c954b2a7e16324a9c53729511636a9d894d12925244aa3876f07221d9c3c386a50b1a55244a1458daa8e0e443b38787013a026c04c86e312a609e43bc90c722ba23442c688aeaa9f144c30953b78dbe4edaaa6c6e70f31551e04e809b2a8d552ea9f858511ed551e36886db2a8e254aaa2c5c9098d285636e8a1494330ca450c51f98c4e1c5c36346a586f2550435291f92a7354fc49a55278dd255424cdc09d01361b64367899b234e26828fcc3b923f14e0604b809b0dde549a8fcc09701360b2c16386c90f2e1b94377822b2a72555c3bc88d11126254c52a894ea237025c04d83152a5d445e3cb82ca8d4b1a94a9f8938a22b025c04c9544a21354ec4e349618ede1de24aac09d01361b4436d89d1234e27324a8c5b72a9d20de2df946288d3136c38188850fa1119e2338469251d1a961bc95412a7e4454352809d0136469c49b8953065216bc3b38a188d4b552c88a953f106e253c14e802b0032090c49986db013602743cb86c301be00ac12e839101a6006411791172212446488d89530d4a18dc44d8821055e0bcc1358f6d23f21d1c4aa4837aa9644541bc95412a7e258414e802b0032090c06f825d0722026c41b822f22120ee44aa89370e1e) (ReplayFast.packedGroup 6 0x415210ac43b0429568e1358974ab3b039c07180d500460694a0f9343a7064d0a10ac2152b3a20dc1bb559dab32085441b8f2f923a161c525421580d23cbc21790a300d201ac78e959d2b3e3c7a109c21504261e92ad0c7a5119d567e0c085611229567630384371e59566e42b92b3243621540048160ab3317c4abb55978c321b3431b55958c3e193aac9c75f0add5506aa08f8eab231a8434f861f0ca5563e9c1852eab1b185c31a506380de418aac5c5c528c556262d79382ab0f3f6c0e38fd6ab0b41dc518558388764632ac0d187086a4632abfc435230955f6037806b20e605ec82555718b7655c2a36c5370b8a51b2abdc26911f555e60a788f4aaef0ddc2c08583125d55d637880b5099555ce01380170dd21b9c20354eb839653aaab8c0e3004647540d2556f8b721e6299ed33d014555ae8c08faea94f529c03e542780260014a1355678dce1932aa4c6db2a91544e18a83c09e533cac2188f2882ab055c0aa928ea30310e421f9180a87f0de43be4fa78dde1e62126d2ef0f6a0934447437786ee556447d4377a17e559c7d3826b06ee110cab684f700de01a4a1f951303062434ab592deaadb0dd48a2551381c6035410280e500d641b419192432ac150fe2ff818b12393e9eab3837709ee038c06a806f00d601a43bf8375040a544c7a08f35086e17fca1f8fa72ad71a3c2305513aace0ddc07180d500d20814ab5891d0bfe3d741ba92df2ac21a3ca89556b81c60354102956706ee13dc072806f00d21dfc0be81811e3e0d1c7ab956104ce118434b83231eb5559e1bb84f701c60354037806d00d601a4102956108c21a5cab395691e7206047ac556980da01ac0c1818b20d5559e06a80e50646038c102806d1212247449585ff0602436aab2c301076d26ee4dd824b14b5558e2b0907ca83b0f14a0e555f93b60c04516511580de01b40348f87221b44341369136a22301bc0368069086e110c7c34eed80da01a47c5911104da44ea1bbc0e3217e035410283770ef60394aaf890911f64454ab092430d2a1a3c191892b1242249418087690da61cbc45d8893299209a448e80e701aa01b489d90db1dda14b42fd88f5115e0e4c8eb8900aac341dc851511591f6242483b911521460c04921892aaabf038c85f80d5040a1dfc036806b2ab2557c0c18189031640b4835834704d241a2aafc0e500da01ac034955f0302061c79c8f451e3a0d1c79b82671e924bc479d555f81ca01b403580691eb23d9479a817d1e3e0d1c7ab82671ece4bc47ad4f219e4205f479b555992ea15e483b8970a2a33cec0be8f24a22b039c07280e301aa01a483b85ef214614e4921926b064614b47d250bf86f21dfa818c06d00d601a485f8f39031240c285fc06d00d2060c0be8f229ed701b403580691ed6060c83e50a3a14642fc512858313dd42fe2bc857d13f1428e48e890d0aea245283bc06f00d614dc2b74fa79366092c52243779f4e01ac8a890bf06ee4454035806d2126039407180d5040a41dc0c588fb04d6430497890a286ef01b4035915121263e9c88a877f06ee557c922877b0d1e5562aafd2df0af24e664d98a45049625d296fc8fb2732240a8a8cfa7222a1dfc037806d0ac2060c8a892df06ee247447d89030aea092c486926712494b7e0378fa70ac246ac88a92df0f3a25d407380e501aa15d44b4924324ce14b4390955d8b8a4d4296fc06d00de4544072826b235e4bc48bb511580de01ac0348f470ac23f1a7d3c06b00de15c403680691f4e3e34aad90929f4f01ac037857112e21dfc7d391150ef61e7407280d504d64b7c035806f0ae2428caadc18312294456035806f0ae20ee448a897104d6060c8514fa78ef61e74035806f0ae21dfc0348fcf222a1cd4a0c868f145a3e9c4b88a290602092c4ed837713615566035806f0ae2039c06a852f217e46ac21d856113dd555e0c08f3caaa305e479e5047a08e05fc0c29036a08f411c0bd906e8fc709543f18166aa8f039c06a852f0dd214a2471c0d501ce14bc29488e3270555061338fa8aa2701a47b3550182fe061481f543f93f224340f389d6a80301bc036870f0d014e661258924982330447b35367856e0c6a9aec06d00d23f448ab8269225d4a1603680691f0644d4136910aa23b09ac134911ca2971bbc11f947b06914516036806b22830cbc1b8513180de01b4894c61f0cfd449603780691f5e09ac8b3511581ce0354aa351098af615dc4b4851f12e943168fd801d04b9408e3dd885708721034003807ca0330b5493f47a18f420942808d253076140363af876304513bc61e2843308193b5e1058ed385ba0942761c5011d2b4d9c4374e91803e009c016803323721552427c84f10bd394690984269b8f13cc2134da78c4e1b1a6bcc67129e93046876826b21c529961e784848b3f167c0d54a5da4d2097251ec29d05460a547cc4a1d8b1e065a50dc1cb0246059a4dec063039e1f424c5c3dd0ec9254e06a80d3079e016c01a483b8b4247aa3c7c05b08c2101a1c2c76b0ede1d9c1c292c70f1e20ec3a885af0b82170c2db8953073e2e5a4a9c6f51b8a367c6d991bb0e2e3b5c6e3483b87320e54690478f8ede0df43c7883b0b862e5c1cc91ba90771d441c2478f86fa0e1496382f10bbe1dac3b7878f1076254c1d389bd14ba296c7618719131630324dec3850ede1dac963883b12a6)))) (q (q (ReplayFast.packedGroup 6 0x47c07380d50a52123c0c2803b267928f651e806f222a3c6e134911e933f12b401c899f0fea3c6c3dc8185007601bc036806b1ea6423408f93349ea7061409d842f01ce035495d88f51ea6170c8d54f5381ca035403794950a3212dc18f91709e3712b401c81850276507c47a499f8be212b401c818501f607aa256c06f00d200e47d784ad133d3c4e2fb95768f47024c10887a2939b03d4051499f80d201bc0358f4102fa04eca3c899f1e26035400b89cd017202dc378879900de01a425c84bd1f8a10f47dc49cd80d201bc0358f4102fa04ec48a85c728c5267e034806f00d63d0408f89cd1ea6072c9bb899e939b0104034806f00d63d0408f80e501c6008c0d5813f0faa1f643ee87c502c202fc0e3838b01423d847cb829d054653c47d044ad807201a4037806b1e823ebc217947d233a3f1445a855f087a3f1c2568fb8933f010409f44ad8b7e184c036806f00d201ac7a0813b01ca005c0128799253e19147d089cd238a1b8c25684bf052a3f0c7898f9705461e6c78d899ea33b467401c806900de01ac7a0947d2ab63d840bc811f027610bc07380d52ae614ac24785c10ab212dc7898041267b03d499e5573807201a4037806b1e8251f4aad8f6102f204ec28c806900de01ac7a0842f002e157c2bd8fc7125e180c34889ccaab701a4037806b1e82181c2af8fc6a8fb01a4037806b27b63d029f1c75f0aad4f6e2af85750af60ddc52553438b8a14dc2ab533f9ebe3d942188f60a58b191c350529f8e7a47ba25dc0e701aa12ec8d5d47d0a5545362188f44a24b05fc962807aa22301ac03481c9039e3cd2851d3e310ad1ea632482428a0b1ea4282415982b21f4a7e7c27923693cbe037806b0ebe15ca0acc8870bad00e60ac85bf1e5e00e20acc03902b2172ca0d842f0c16428a0accfcf08763f3c217806f00da056422091112299056601c81591f9e4494797842f01ce0354037806b00be46ac81d909f088203f413582d5215e42ec82f9383068e47a4295908520e6129401e818b039242d403d94e70f6946ae0ac8fcf085e01bc8d5911122e146ae7e7826b0072172ca0d91a0a28703f413582d5111e4a943da800300f544967e7815900de00e42e5941b00da01ac21d90a7228644948d0c55f12e13f3e01c8159085e3f3c88895a4a33b01bc0348fc89f9f4e0c2e5941b085e039c07280d500de01ac0348017004a14ac8ce8fa11e82157c3cc86f10dc612ec4cb82951f9e3c4a8cec0d5085e039c29585cb00d2157421991111f3e01a4a0d80e5002e00943cc86f10dc612ec4cb82951e223f3e99f8fcea33310bc8514fbf8abe24520acc0390b96506c21780e701aa01bc035806902b23efc8cc8faf1e7a10cc39f8fad0a5e417c8f4959f1eb946662e5941b00de01ac21d90a70abe556a7dfc06f1f7e458e21d8443231105660ac8038a25b11048cf41598b9610bc0ac860d1e5f10bc2e5941b214505663cc80e701ca038c06a83bf040a182c9d5873f0de20c8201cc159087600e210ac21124fd00e610a815900de01ac01c905d0886462485b8347030655ec89647fd85b24a7a01cc15908823cbc10a87fd0c0610bc0378039233e44463cc905f81ce035425a95730a55409613493da8073056479782150ffa180c9c1815908823cbc10a87fd0c0e180c21780e701ca0354037852b233a43e401c917123ee0c7a01cc06f00d642bc0e380fb00de01b48a682d501aa039c295848f01ca017c012879b23421e6482f86f10dc612ec8cc8295204a136c8b180392221467606a842f01ce14ac797821502b21ff47b9c603096a1e6278bc98505fa259a51ec2f304d644523fec42f01ce03540378441088646748d791ab0a9e4d0a0accf2f042a10bc03780691ee63efc51e905d1f8a3f2421e8fb900d201bc1a38f750a9e01ac7a08fc501ca017c01380170c261e64ab9864523de101c83b8fa1091e12b425f86f1020a0b547e18f13099e010c15687fd120205644cb4a3d9f7e01a4217806b086e10cc7a28fd11f7a15842a7806901ca009c00b80250c261e64ab9864523de101c83b8fa5097e1bc43718997147a3c5a7dfc06f00d23ebc21b8fb29ee708547978fbf00de01ac03486071ee63ebc79e8f5d0bbe567a7b9cf2f042a3efc7b980d5085e039c295959d085e0354073852b2ae6479aaced59d2b4b01bc03495a39f9210cc7e0559d8c064e0aa3ec01728fa566637587989ee73cbc10a8fbf2b323dca7c2c80104a13dce1a385190c0e180c7b991e700d201bc7ba806d1f0e039406a80250de21b8c25d831f052a3c4c7d08fcf04ce256a7b9c42f01ca0354036806b00d210cc7c28f3f1ebe3dcc7e0820b038e1e6482f86ed0de212ec7dd869b063e3c4404a84d70cae3e7c07a901984ce40620f6c181038e07b2accc215096a3cbc8f38fbe9f9f0a8c1568f6c9f7f01bc0348fc708663efc2a7806900de3f1c2198fbf1faa10dc7e7842f01ce03549a1d3830f3212d4295511185461ff2831c0e501aa0c8a830cfcd09323c5a82fc0e701aa1cec254852a9e5f56641bb8f2ea0bb01bc0369111229d4146221912c9e57110c8d64215842a01bc0348f2b20a2110c82f505180d201bc10a8f2b20c201ac81d842f01ce035483190510c06181c0c1844120ba51e4ace9343037223d2828d599042a418c034806f1e5601b4828842f01ce035429787412b46) (q (ReplayFast.packedGroup 6 0x1b2c76054d385be0c8aa61c039127d3b0e10f82e70535298e22586830d31294e76386d31d7d293e52786cb0d9a294a527ca4f0da6298a5f7c0ff1d8505062e18bee808f011c0a0502381fe408aa3ec4d329c1508e0e79422a457135491547ab81fe1eaa4cfc4f7133d2136372884ca7e704549f947a380ca1e8aa2ec2e1218944b621d912c943b073450e49b58b7e26d2a2ac03d29c9509e26f94eca80f0464a6953db85c65372975c11925d54d4e374935291db040c47648eb89b623aa474c2db11d1239e03388e6a51f088494750d780ba435a236c4cf08d91ea60ee87a8939b01044e653b38b9255d2971c2e525c525ee365897aa75f04bca0353ab822223728e5c6e128b9167e0ee859e87cf19ac1f3499b8dba266a890c2e723951e8632e87a09f4713d417580ee9eef3e8c7bb826b22413e8e13382691f454ea610b825ca6ef0f84a47533d845e1b6ca49533585c2098a96ec22f0db609c4a4992ab9126202a94fc127003600c4ac58406a51f0d7c13051e7842e09828d5d3e727c146a63698634a3471884370864ea343530c360519fa50e01f27c8c3bb1f2146761df900888230f14208519989de0bac35d87208f43509c3d051918a7e17942b5518b8bca52328bbc38f176945868c891970d4e45828bad17522ee1b543698e66a2ef45d475e86d91ce145d636586cf0d9a39a28b1c5bf0aa5267e21c899ea2a7187c33d512582220c8a795c38d056e48ca45acf2b116a3f42795c43b1e5544367b38f191e92238479851098ad20dc287cc6d30c7643a62c6872a8b3f04dc2cf404b820e012a86bc2b70c9242e610c8242a11b14e42d350858eca0f44833c62b0069417e1e6938888db0f1c248846ca0bb19b46e34f1ba21a09ac78d5051825e4b2280cc6e30c5a11f435f501386361bac1915009822a07f4102831b06463ffe2e19598909b0a2c16443e78ebe49a4170825e81f3015c05b4045887a127402284d1078a03e47788853109a0f9a07cc43d093a011407c857907ce51542804f458122048c0e5928e9da71b6431a4a598ed6185c52c877887a71b648e440a58cba3b4a01cc0a5007210ec0358069085e10dc2198f451e7e417ca4883d29f8f17240e04fc384d63efe136907c9f5f0cbc1a649738b8a155a471c6ed23851f0e10590188f5316840d244bd84f62064a7b44bb86a2525a256c83f0e050f4e83b9198836b177c2b84039807202940be8561027601bc03589150ae2172c41b891d06ee1604497413f839e158c0b040a5895a00e4035806f014a429c0bd813f085e458cac188e30c0e506c7df918a814b04fc2568039027610bc07380d500de01ac013801707a612f4052909f088645d48bc8faf0a52101c30388370c9245dc51e91a0814b10bc25e813f007212b401d80a502f6047c3d484bb036a3f1a25dc06f085e039c06a84bb1e5625cc9d447a9814a05ec07e813b085e039c06a806f00da017c7e18f2b20523ffc8a991a905aa4aec3da87b70f864ebc3d491ae9fff51e48f04fc3814a047c0bd83d3007610bc7e18fc7a0ba4aec3db87d702813f0e09d80e701aa009c00b8faf0a5214ac20388370d22192451e8971221226227d7d05f01ce035425991e92b1d1ea60e794e6814b03f401d806f085e01b40358017004a42341358443031242dc03d90bb0f6e1ef43e18827036a3ffc7d7848f014a0a7415687a921093ebe035806f00da423416a80e701aa009c00b852b080e1c8c3248307055a42120dac0e701aa005c0da92aa9f2f0eec789d471075112f609f84ad007201bc78984bc9ea70bf41c983b69e2704ec78986090ab13c4e2179547085e039c07180d50f3247a429485c903fd0f4e1e980e5253e25ca4cfd19f087e46b24b9c42f00de3cac82f912c87a701bc09d842f01ce0f4c4b993ab1e5525ce1df80e523de4b8c978842f01ce01bc013801720ba12f41f0840728f21924342863f090a414435f8269130225b44b9846b0886468a25ec4430882466a1e9c3bf0f32038c06a85c907a512ee79584b7225904fe256803900de01b409f90f121be12ec8748f131ea60b0c25e82bf21ae09a406a8017017201bc21780e70f3225b42e1852912ea13e487f44bd9ea60b0c0378799097212f44cf4f5380de039406a8017016e02ec2e491010f321cf418f4f1380de00ec80480f31e261f14050829d01ca03541dc831a9e2701bc0359073023e04ecabe803b2669267e87c843f21fd12ee01c84ad027e01bc09d806d21be09acabe88fa827f12b4037806b0976267c09f81c7088642da09fc4ad0072061407d803b00de01b4035813f229e42dc8ba811f257609ac3da91250fba17c49ed88d4827f12b401c818501f600ec037806d00d63c4c0f587f50f721f647a992bb027e42327a9c06f00d6427c09fc11f027d267e4cf8f529e2717c47894f539ea612ec256806f23120ee40378f2b20c61cf49f54f53895a00e40c288f4933f110c25644bb933e071c035806f039242e40e29067095a00e40c2813b085e3d4c8f386030976070447a4f5380d601bc21780e701aa14a4aa3852f217655c49c1499f895a00e421780e701aa267c294852f1ea63e5c2e2848f00de4e0c39f8185007640a48bc89cd25ba4aea7cbc0e701aa10bcaa393b30a513d4e07380d5085e14bc29484ad00de00e40368f53202612e49c191529ea701ac037806d211a) (ReplayFast.packedGroup 6 0xbe45984b339cfe15d471948e5966623946778579157923961c991db11ca0be443e859318f52ad61cf8ab519ea16c47168e2319e533d667a8e0d1c4713fc6f9c3932c8933d67168cd318b634f45838e230f0a0bf4af88b3182b63b3a55ac39f16621e4c2d88df309fe591460f8cf5156a01e41808a55255609d2b22c2fd236e3b46b4e83ae9be7333c71882b5856a225452a4b319be62cc4706c5830aea2aca598c76907260bf497995c51da21e14b228e7d02b62cc26f9cdf3199a333cb538cd69be71da41c992f32b8a1e147184199ad461724198814f2cbe06341a6822b24ae5af48ea86e90d92540c0cc8e031c1a37ccb538decaab716343974199ad461724198814f2cbe06640c6839f07420d349d4822b24ae5af4b5f91d52a06556c6ea858315e9556e37486c90b921dec34d85530ab21d7c29d83e1097e18ec0e088911126081443b88bb01b6556c37a872909fe37442c98dcead83336458695f118c13a963c287831d4954ae46586192a555afeb5194898b92053ca4456bdad461724b5656bb8c3a1dcc37b96b984961982b5bc5ef200511de2f384770b515ad62f5841b0ae15ace27685eeab6f1424adb487b90f61aa2b58c275101a498ab57c14f2cbd5ab60a796ab833e597ab51c3312d46540cb54c5c7029e15641a6805d2bcb0f442034e67abca399ab51d50324865a8ab53c6190c6e164c43b8890ad4b4f9c21656a38de64faab50c7692b895a7e1778a5cad1b13f4b46569d8f5e211ab4dc0eb0a515a6637a96978b961e72b4ac54123b15a4e2bc8e52ad23045c10280eb0a595a1e17e9686ad1f11ac8bd4fcb8d0e1dea67bcfcb0e5d2cce67b8c85166637ccaf8c39303ce57c43ca568d85f61cbab45c2fb0e555a262a08764ad0f0e4ca3f48bf85fa22fab42c14b2d0709041a65681acce59fe02b81beacfb0bf4395567b87fa194245cc89d117159e617e82fb189959de2768486aceb187cb3654738dce51cab39c7130a1e1d0ab38c2ef04b959be30f8650acdb107c33d566b8dce1952b34c1e7076d599e0dd81bf021202ea72fc61f0ec9337e72f86cf0da2337a72fce5f0dba33f2820d0410ef1599617c83aeaa2b025c04e80d301c25452486c0391219594e04c802b2c45499608b9264aa07171cb2d83ff07e61014b328331029e0d2c9f6834d06f208ec91995032ca6066406a8204accb596c20283f907e6171c198814f27da0d3411d9653007227e450594630aee27bab31c4892bf713b4afd565b8b8e596ab30c61d0dee1aaab2fd6472cbb07540dd565b829e1562b2ccabf0af233c2b2bcb350af23a02b2ac5850aee16045805653867e00d40cd9622aca359442bf85871c415946582857b1641593e06d85eeaa074fb40e081bb2a06066c06a8034867f0cf419f8034a7db02649f6564d8c4a08a2b25c2050379592607680db063d591e0dd81bf02120812b22c7850f0635726a2c5b50b623512ae0d5c10991590e1808d329aa31db43b78d50ac8303b42f7563f879e121ab1ec6250ec958ee34a877a99cb339436786d10d96339ab1cc4fd09f238ca738ce710da21b2c6894cdd99ba0bec63256378c4a187c72856358a661542b19c5370aa1351e33f867d103f13cc21243b39ab616cc6a342b585fa207c42282b5013e07040f283b2ac63210c1db4e719d8e1b5c6884d0f806a0cf48424ce599ca39c436e8d0e97bf16d45ef4ce58daa1b5c6724ebd8a6e15aa682cebd0dae1b4c6824ebd9d7a1b6c687562f80a602dab16c6db14b139562da85b11ca958ae3158764ac53042c05b5627980616c45fc562591a657a2b11c38d05d20a52b10c6e92745587e5db85b1177158761f09608ac3716e429c855128f20f3cb0cc05b080d585e373861f0d0a1932b0acbe30b6a300ab09cbfb0b6a2f72b08cbb90b6a2ecab07c5b90a72017402c8556ac1b0be48ed54378dd650da3d6c7ad0ef1582e3a190130e91582636694c11389581e11591c8ac0b1b6c45752658b924992b01c25d0d05578eaf18488ac03225442255ff845e4722af6c5c12bd957f628f8748a8bb0444a2e55fb89de1e72afcc89d119d57de0f283b0abeb185c3b591c8abe7102c89b54578caa193c2019456abe3212496d45a38b461d92af7c68b0ef957b628c860aabd7128443489c4abd31dac3bc55e780aa02f24c5c3db1315579636695e4abc703b406d95e29ccf399c36d86d919c9399e68286dd1ccd579636886cf19c1578e18d95d2abc3015405c55df85e60b22aeec267075d576e36786cd1cb5576636786cd1cd5575e08680b8abab1b3c3668bdc8097012c16755d389c613bc3a355d18a8e06842d355cf8db22962ae6c3372945572e1ea84eb090d572622c805108c1571e01c89f8ab8b1e0c30c86cd2b87483431b55a981b2036cad455c1891a138c26555bf8b02161458355bd8072282a4ebc03913ad280e01c8a02ab770b7c14d55b98226021aadbc51701dd56ce01395b2ab6b150401a55b381ce1232ad8c3dd091956be27b8728ab5b187c34155ab89de0bacad4c29b00661232ad3c75f0ad5569608b852eab3f185c369952cab3b22a445d8728ab1f0464191557d806a0cfcabdc5430ec955de42483aeaaeb36eca648db8aae74d5c1d955718816197aaadc6830cfa1a3c21255478a26182aa78c3f70ca553b628a869307ee1172a72c1d101dd53864558636a9bb))) (q (ReplayFast.packedGroup 6 0x52362db948cab371bbcba254858b7252123a8c5bf0ea1532e01994ca9aaf170c6ab424d80ca09320aac06302a9119e04a8466a543018c95052f783be4bda9b6c2d926d91316031959a898713143cb84c2a537197494d80a4af0f10fc01f807ca047200c3dd807b000a0942799c17f204610e490d88d50022000c79954eb812253aabc2c04f24b558163b49604aa171da4a85578386260c3407757818b66231abbfc5bf0c255df6340867d0c521092bbdc54325915de60268086aeef13a43ce4cf799ee1de2bbac30123b55dce526870f0d0a4e743a25771866a0d2abb7c1d505e2182cbb6c11725955dae115863aaed307ecbb25447a88e1de238ac7130e295d9e2df860aaecb0e741cd80eeaec75d8c76386d51ce55d8e36586cf1ce95d8616782cd061a0a6abafc05101115d7602b805b03715d6e36091210d05592e04c80972c955d6604b809d09915d5e04c809d0b555d560b59592aea705ac2b797170ad95d4619c957aae9f188c1f9864cae9b06140bc8f3a93f727ec2c08585121d27ee48f858713f527c62bf858713e15d2e3f487b6ae9307e4a0f57478a7214f40d557458c4a08e4327574383a206aaba0c2cd059e0c3c14d573b8b3e154a885c24122155cce0e081bd028a5ceab2cc32f29451c3638697330e8d0abe13c82aea91b176ca465551acb23402823d0471eba5544793449b89361aa2b9fc3f30a76155ab9ec7070d815cee04c8034ac97034c06e964aae530274b94573981a6037c18d573785be0a5ab9ac53f0ec95cbe076972eae670b7c17286c0ad37035cb4d573183b205c2b97c0db06355cb6198834aae57076c0d55729879e00d2b93c1610012223ab92c315059d5c8e174829aae431a9c13e571f87b61212b8ec3712e37077c0b85695adda55ecb4a566587265992b8cc2ed04bd5c5e2788426ae2b158ca7556ed865e1d92b2ac5bd0a8e0674b2a96770b5559562de96ed0b4e121c0ce9212a2174764b86910aa23b0ce43b2510b828a0d2a7c1c3cd2e193dc67c18f71223a442ab28d6552ca15c4e1b8971182661d92b87c14500695c36199833500690ce619c970ca647015c9914f9d8a7e5bb27c1cf831f395c3619d8034ae17139c29457099e92158c7e45707807225a2b82c2ef04bd450e0329142ade35bc4b235703869e0d34197837aae0326341a6833300693e0e13682671f055bfe0a7834eadfb2a442c28c3cadf73ed48b6826b2291051e2e391b9006a051c2a956f9847e0b3ab7bc0b52a893e7689a911d1f3905b60b68572825704ac0968764adeb036c0758204ade71a1c33f56f183ae06eab77c5c9281d5bb62de85a4add725d44d982a914895ba6098856eadcf3bdca3f414183e203bc0548140adcb0b941914e1389fe58e470956e3847e194ab70c4f108c150aea159200aca74e6cb29542ba85611d490250b3a16633342c38ab2a16715ec2bf8aaea15f12a43cc4f3fa1663cfc21c90aeadbf15bc9e6856aadbb373c692815b15d5572623095c923f55b6e01c8990adab09dcb6a56d9833e16aab6bd2b108b55b5623286ac8e67182c399879cada7182c30985e103e15b461e684288a23144429293dcad9f186435456cd8a3e1182b29c331029e0d34b2981990b861e6437985592d9a100425a85e10c260e84121802503e15b362ac84b50c155b2e3b79608ad931bcc3cc56c78bbe2932a2cc5dd28b155c637b9570ad8b07e42e18612ad8708bc87456bf86f60d22b5ec5c30f314a0e94194c8854b1bdc152450b8a36142c07756b18b8e154ab57cb370afe3a0ab56c5770b0a2c8ab54c14f1d3506661988198ad4f0c441e056a38eca419e3149066acd358ac01a563587c258d2b22c76f2aed57be1f78556ab8b01742038033048555de30c86cd2bfd540e02e855683330e540cc54fb8eda1dbc6a74199873e053c1a5819906f550e62bb8585163d4c563469314a5571504a5152638db61b346884ea585fa1eb252ac70f149a1d149ce8742855717ac3ce42a58db61da415288af11be571445d88a70e560a7c59942a5855622ec44988a914aa0a9459944bd85a612f274dc37b069516561bd9214893f226c40891b0856b50e424f4199872a0ad40cc950324c6396c67c8eab1d4a3a6c6fb83932556495c0c68e830a6a1654644887f05f255da716c3751c59498e0cc9503056a37dc67c85c927423ab417e83930662053ca448b37069a38dc11592631912203467ec07904e90ad61ca8199056a33f46fd839316760cc436d839f1ace495c0a78e85069a1dd40ad822b191a0be49318895105a0d643ad8636a9c3034444185d2a62b107c34042b5a4ae0ad2874c6cd060243a452a4389aaee226a15ac3950b8e4aac1c487990332540c15a86f324865aa215ac14f069a08ac9d09489056a33b455b857d19a10ad698a8393056a323c59e8e3b05f201e4b5842b587261b3415a53159bd22bcc2be8dd2816302c47e352ab8b8e5aba767c4f10f393a962de96ac9cff0dd4af74e2d829e0d2a711c059265d38362e396328557186439582a1055653845994d0585fa33d61c9966899e7341436586d10d9a341a599c6190d552cc6a7d9622956b1e0c90689c483330e540cc48e5a62a1cba0ccd6bd2d7e5a8c8ea86e90d9217241cf95030662053c92b834d2cbe526c115818d063a066455a8ea5166616c447287691a0e324c6b88e8d168a) (q (ReplayFast.packedGroup 6 0x103cbd3c00d002649fabd2cbb503ce29f29cac437272929163708a44af471bac16457a18b6e17742d3579f824e05cabcec2ef04c55e6e0ef8174af330bcc39757978b72462abcac4cf0a055e4e1988764af2316fc28f860aaf1f18a4211867eaf1b053c930578b8f3a5e262f296eb89da1212b71c7630ad95aae0a794789c5b0cbc71655ff8c4e19f2ae9d1b90aa11c2eae9870b0d7d571e2a1856eab3b0dcc930558986e64f6224dc619112e22b424d8636aadb5674354552b80ba5ca27cec5e51f39317e3b4952a98bb317462f86f718c1549632e918ca9db3afca53c6d91ce54e6637486f106394c660829318a6e7159ca7e47cd80c21f329a9d26904c14c7e04d8097058e25728bfc67127a945e6b96923aa2ab1374778513789a215847785115822601a40f1931ea223043c309508d81360b9c077503f89ae0f242064fd5852e0a4c11386be949704bc3d44a49839e4dca523c18502fe40d2522c6210d812906384874494671c243604a258b724232508c0fd00fd27e63dd807c93bb189ca1e49c9a43605824d9c3231ee12666037806b0ae226c24bac5bd2d55252e07380e50dca1bac39048f38c2e0f4a355c4f708b5196621a91a4865b0fe4a39430380de01ac29f85e50ae509260bd81791ecd08b695c866282ab05544ba415980d640fa0aac22d02aa292c01c924313f105561818a450ed61ddc32c89dd0ef2235c467880f10520554179978d13664e648d8875b045616544e4415582aa0e7c11682490cb2277435586eb13921e1c1c781590e8d0cae2b18f3282b300e44fc822d02b21a4c5208303148a1dac3bc88d30ece145450886d92b12231a0aac303148a1dac32c89dd0eee1de4467882913664e6446b88a3007227e411681590d26290430b86630cc2137c468880f112623cc036806900be0d5c1aa832d06560554115891d86f63dc20aac63904e209bc1e2803f05ea0bfc0aa94a68eb70ca41ab46ab807227e411681590d2629041248303148a1dac3bc88d10dea1bac32f8709148d196611681590cb21bd412483150dd60c0c522803913f21a4c52086170ed61c24523865f113e19841cc93988cbf1b3444988a92926126e24d8b328cb30924116803913f250dc28a803913f208b40ac86931482284436c82490dd60c0c52286170ed6035400b91c904561e64b9285c70171126e1158277059109261818a45007227e411681590d26290430b876b13321b6caff4159860629143b59525007227e41818a45045a035400b88a902b2092437583150cb64d4c37a87091422291c30e86cf0d561aa413b846b05920b2c51982c50b7a02e2124c159045a224c01c89f906062914073806f00da01a40138999267a290437394ed14220e649cc894b0f3216f4519848522aa11ac52387092395056611688a9007227e41818a450ece039406a806f00da005c4ee8159063626649a9839305f2284405d917f227a45e477d86dd20361bd43848659115e126c5234159860629143b5877911b2212446b88a313ba08b4479806f00d601a402f875b0dea1c24523861d0cc2197c9cc8249073e27241c7879b075e0ec417f826b03ca3f54888970909ba05623adc22d0dd60c0c522876b0eee1de446c884913ba01b43a282f32f120decb75465b8dd60c543a2461b81720b3a181c22d007227e417bc68d280108b617b822d0ef6292a116c303136600e44fc82f71492571c52086d30cb61bd403780690ede1de446b87af0e561ca427b845d07c22474a63822d04610c0e17b95c714825b8c037806d2ada19fc89b8a4a85ef5b8c01c89f90d1e292c48e857f20ee2892118c2f30456099c88a422d9492196c37a86d30ede1de446b87af0e521cac18188d1115200e4b71865711e6134411683c5081e4acc43787170a02291c24896ce845b0bdc181876f0ef2233c41488d111261b4ca638635045a08c4133875b0c3605541ad55c7adc65e2c34495c6af1744c4b7156f38c3e01bc03696f2adc75b8c525803913f25e2cb1d8a40af172914b718a4b1492196c07380e52ada26cc3b993990e421bd406a86170cc2227c45288930f62532499e8357045626641938329069227241bc832310995b8e5248a450cb6039c07287210dea1dac01c877913f2235c3d7978b13ba0c0439586c90dae1b543698999142229041fb86212dc55e2e32d8a450ed61de446b88a30dea0e649cc8661119e20a44d994f18eb60d5a32dd4f10cb65e2c522876b0ef2233c414839913664e641ab8329072a2722a1ec6e528795e2e01c89f900da01bc340868914821a0c89bc627226e291a32dc06d00de196cad686830c4e291c5208681007227e43478a4b226f00e44fc875f01ce0354037806b00d2564c512926b0eda14b4bc5465b949227741808a450cb64e6489b8a4b2f1b1dac3bc88d910925e261cf97891391196e32d94f1949644deb4b83768cb7291452480d501ca0c8c03689dd060244fc37b8a4700de44dc32d806b211245fc07380270eee1a6434f87790ac2472c31086e111ae2894407941b0bca09bc242822b29e145fe037806d22fe45e432e913caf1758241f0845aaf130e3c1d749ab87f226aaba2c6792e09551e2e09546ae7b1b7cb9e56ef816a5bbaaa7c5c12a9d5b3e36696ceadb316f4b6c44778b7611da599c6cd166556ae35d95aa938b1b344e254618dda5182a03c44b280d) (ReplayFast.packedGroup 6 0x2c1454e822f05f655dcacb876d1136224c59088111176107c13a80710d561cbab92d6070de22adc3718b3b0eb22cf41228b370ef61a3c54e8b05045e0becacb889b1126204445d827508861d6459e924b0e5d50ee3b2868324d250eab03d6070eb2091448f81552e4a053c54057258a7214dc3b1875f0f2e15641a6834b00ba5c948dc8717046e1bcab92c79d03c64a6499485eeac0f1e5c48f8155246e581c1f583fb2e1a42140a48552ac0f0914b038b3f246e5c9402e840700625964baa578f8dea1ca2baac7970aa6016c20383cd2dbe5942b92c98d048a581c59f92370f2e247c0aa85532ca2016c8428407065e5b2e1e696dead1f1c5c33d5607a46e1e5cb03805b0aa5581e122923724ce101c1e887970aa60d0c3bf537f803a4dfaa1dc2ed06d2097277dc05301791d6648f81550eb21d7c314862b1df60f84a1d8a550f2e155c0a48151006950ee77d83e10eb21d7c1228b370d1a2c141f1883116253bee54e9245167e1d643138b3b048a2cdc48f8155138a226c44b884911ae3bec55b86eb14aa19a4346943b2d962b2aa1dd245167e1d643138b3b0f0618ac314875f2496091459b8769123e05541cc839f15e62b7c1c788cb2ca216bcbaa80352ffa518a77dc7790ede2b2c1cc966515e51d663ac9245167d1d661228b370eb21ba436f8b131676581c3ac86df16763bec55b870f048a2cdc346867b083e2c843b6957715391d661228b370e1e3bec55b8155123e29543468a9d28762cecbfb8465146608bc52685cb24965a3c56582e70ede1a0c3bc91c9240e23443ac85e50ace224c43c8b2d0c7616441f085af0aa15a3e51982e92fee055448f8a550d1a3bec3878a4d073e5d6c1499373240d50eeabb876f2ca22b2c19789d49df729341228b37123e05543758a550d161a3459f8efb162650ecaa09607167550ee0aa891f0dd629543468b05048a2cdc77d8b1307c61a2c52681e30e1e492c18b87472e164ab406c810d2d1e2cecbfb8a3305160a2456f87872e4a2bcc1c782cf045650ec90757258dd62954346870f149a0e64a8997252c0608f41a3883b07aa481c1a0922f00695a3e5898b3f2c0f2c141f196090ede600cbc74efb82aa247c3758a55153a1a2c59f868d149a078c387924b048a2cdc77d8b3b0c325a3c18b87470a3a03bc045976505da0e94565837b0ede581c7b8568f8dd6293427384ed2dee2a0277dc6eb1df5492e1228b37123e055436486db0db21b343698ab716262cec59e86271df71c5cbfb8a33149a11e40f194b5062e492a122c2452d1e187c37683ff0c990916c028b3f153a055448f9773167a602458986d52d1e565455b980d301e2bcc1bd831d07260cbc72f8efb30224b4c3b68245164160462d985391659603ec06968f2b2a2adcc028b3f02aa247cbb98b3d30122c4c36a861f06e62b2c4b088d70f5e1cac37a867d05ce0ee41ca8a4522b62b7c13c8b3ab01b5a3caca9805167e055448f9773167a602458986d50c3e45b418e83991596258446b87af0e561bd433e92d5a5aa49ccc05c33306916016b1d8b1302aa247cbb98b3d160a13ecc0486d50c3e602c59f872f30066012c05d8091626055448f9773167a2c1427d85272d1e45f43be83792b2a0c72c04c155123e5dcc59e968f153a0bec55b95958dde08fcaca568f8d121a1c59f968f300f1e642e38a80b00b22f446989612f1f5bb456557358b8a0ffc2a8568f960a1e5c3229153b0061542122c155123e5dcc59e8301167e187c1d582450dde1b84376831d16762c4c19796892e6a122cb478b2c848b055448f9773167a187c326959500ba08ac8a986f50e2e2cec365872b117a203413782450cfe5e3c20f8339160a600c72f5153ab2a187c326805d0cfa454c12c83cd2ea35d4401a57738e1e1a1437397730e85600e21785372ca1600638b879caab7556c31d554189ea13b4a10513d8e2e19f2889d1132a823df2889d11304d609a48915113a22609b489e55d381fa04040828f649f1f099c7c74305af9a09b418249cd808203d405086dd1399213e2e395d287d30f1c237884f07d10ae615c831cafff20dc2df97fd80b61542aa1c5352a85168e2d1838cae7b189cb9e57fb8dda1952bfcc5c70aad5fde3839420aedb026c175976cafeb024c04890c88f43137c3d057f385d60a6abf8c7732fdf092c3ad57ed89ca10aa3d9c7b323695fae893916d04ce4522bf4c5c50ab128ee51d860aafcf3f9c7ef8fe909be082c1e2843325355f9621983c50422137c94d47fb8d4e28123e3c7fb0f8d5f8e1359014af9b00f4be657e1807a01f2aabc18b2aad5f7e0c581811e755f760c581811e6d5f6e1359022afb349a412f509f9e7610ec84f57d7805a101abeac12302c15f4ea7e829294cb13b453257d1843e19bc12f52eda9fa48ea182d2ed06095f3e3358764af9b09b403d57cb8f3212d439f81190a554fd69fa8406af93111482f57c78dae1b4c6694d378ede1db469b57c581ae03ac295563f89c658fabdfc01b2f7d0e0e1948382af8707740d1574d83c205d2523ca472e9a3c92be0ce5302b63532bdfc031080d5ef60bc8fe4af77021430957b997fa2a140f38bbcaf6f2e445b0824b17f90b9e10f82e704b95ed69d4804f01b247eabd9c11105c20c8ab98c12f2e615ec60878204af5f13ac1ea842caf5b4cbcbd5c32f06e601641a557a9a866))))) (q (q (q (ReplayFast.packedGroup 6 0x61ce81f931d8ab615847eb81d3263922c607f807e90970a7c13383068b9f12847ef8105109621ac45892b309be10e428382a10cae49c21e5c3671fc90a8621c84df11824bfc20982a11fd6173c1e58feea7534ea47ee481b85b609f440d86feb0e30b7c18d8763308b0adc1a6515389da454ab2fc2e72c7f0d8c7f246fd87920f1c7f48fe708926112190c38701b60ba415b8f2b06421a8c38c87230dfa3fca10ac093042950161a893199fc24bf6a4b8fd8a553024c04a8fe11fd6138ca5a522ba5523fc2438c26704d63fc47ee8f0509424aa47f644a185ba197426f81050e4e3f1c78293271fb6618c21b886f10e24acc442840f08261bfc1e183c9054215743518feb1fde13b425084869f8f041416e826b149710e43d04867894a58fa432c4d709a23fac7f6809d2229208e2d092288f9f0b54032927f0fa2208c1048211110a0a747f086ff064a48ec35183872c451ea68288fe48d5b000400587ce897b47543d444a183ca071c0e28fd71fb23f1c52543cb89a21284458884b256621ac2079319078a123c1e58fe689430b5c39384d10e050f2e532859d28090a8600682d70e4e041426880670fa64bf4439883f0a0e0a84380430984da3f72150c5b507920f141e58013001a041426880671d963b3436784a110ca219c45388cb0d5a0a84184838f097923a60ef816f003610dc21d8fed1e0a4e347f84195838623a47ed933b00620474098812f30e205d47ec8fe30ab607347f7922f07763e447f4879b01b2036c087835d086e3fcc1d48f050e4e177c2f2837d0402597c2e484851fd640fc429885925661fa4442886f032a1c04235922a91d307149d78fd88f471e6c7f9407389be1974108809305ba019494d840f04d6214c42c92b31fc64a04474835100e661c442a407381f601cc7ed87a3023a4ceac38d3af1fb2070c0e281751fb604547c85337803e4e32973c65d078a137c20a4a1b841a4cda0c8ca1b25ce0642c37c6890dde5642c36c44720b902a605481c08e2b03bc38a93df09ce1d1a6d8c7831b6161aeaf495f925855e562b392689ebb3d740c1906ea587185c331502d830606240c5902c9ff303ec9614ff59fea0a9c14f8ff89feb3fd415190809b631e143c38db0a0cb5e5483284991fd95e5624e84911fd53a5607f8e952f2961a60bf8164b0cf1a0c34e5865838e15840b2586389a217fc21b8506b0c3007c213585f8bc24f7ac2bc4d530ad617624897950d4e616e436885d08dd61661a888e8af2b1244bca585781fe110c28392f500f957fe38395feb0a34a9426297e380221032893d127229209a47da510da66a0b9cb9e501583b60e3278cd01b2fc63c62470d0531822443480a826b11c14056c289014b0ab043425c970ab0a729bc5b081e716ad414e82c8f3104d6414a470d01b11c24292c28c8e12129613e09a81a2aef3044cbbc584d871e2e72c25c6d9199561261c98b70b08f10e42188fc0b08b014404358438222022ac20c4ab0b2e2992222c445307b1b9c30f870f307a19ea222c61f0e1e111433d57338ece476aab9c27922b127463c3878313a125361c8827905fa1eca4a4c6ed2ae5250e04d93b88043008404b802d003200ac2d7953b2e6625242d985b11286431c4a64a518d9224e452855738b8a0ffcbac4a3587f258ca509c5bf28cd271e3c28787138d283e51a8a130b62283a51ac5b30b6a28d243dc38f2ae51d0e04b809b102d164623586cf10f61642222c0d32c2e1b9c3a18745088a4e14259873eb07f037c06e83a8b07b0384016870f258e1d0c28f8424b0771b9449c4da7813a026c6d358398ec219ea979c6d725e554be04b809b2a5d582e04b80990372037406982050b864fb2786cf6d048d3c26786960b1e120a7c787560b85460a9c7b7536f81be037404683a8a627037c069960a9edb026c04c936e91cf239c9898a1c9e1b3c347b682ad1f255a3e313968ea8af1bb4a2b58378dda1932b92c61f2e494f8e2e283ff27c65182be1c0310a8a50bcbe185a4b06b2e8c2d88ba4b067026c04e91a6b0630a2c426982f859a60b608580b88473189411c9460b05717d41da58298bca1e72c13d2152e5a0164c075825a57e0f02c11d11b0119531ec10835490d31b4ca6344a38db2128c434863ab0431ec4452581f848a2ce2a16c1f90c194b6696c95e8820f117c2308107096f12dca16581d8c2e54b2c0dc0ff2f0d2ad63668ab4b0331dbca2358178bd64f7ac0ac82911bd041e086810708c1604e33e8683083e1a82c08c6e50c4e1b02c07c28b0522090ab5cc7732d71410630e86f72081603631395df8e2e1b028dac38f236a0ebc13b95deb013078c2f758078f0e0e3c8ed449b85e6126ab74d6e92dbd601631389d4b00716b4a088572aeab0bb493a825d04420d22b92c2e70d05581e1179596a9ff0bb452e515387b6167424648b3825600d23acc37103be5c4c4ea8170848b601cb0386e30de2091456f8199150109168a983e12c0e1bc455b86e31676091459b839104f222cca7f8b3f138a1d6459e837915e659e41c454ffac1227143a9924ba9fe2242459d6070de22adc3718b3b04f20e448a983e10eb22cf41228b37138a224444d92bd10420e04193832906922b2c11588b2855f0e4415748b387322bcc4598279073e2b7a8a9c245166e1d6459e9725167e581c3788ab70dc62cec3cb924b22a6) (q (ReplayFast.packedGroup 6 0x21c1738fe10126088c13181c31fe6137c16d867b085e3d147ed84571fda15840819850a3e34e7c32b8ff10cde19c47f98fe910af035c8f88fe706a261dc26f83c50862103c42b81db03c6486ca558a491fdd4e7e06b80e904be00748fd539189be3fca8facf451fb647c4c4a84571fce3fa47f69865243a44da008c0e9002201deb1f8262802300440ef8fd680233fc43378ff30ce23fa426f8f0500ee00440f18fee80ef3c1406b80e904ba0b9c10b8fdd04da3f8c9cf8f051fca09b41dc8fe280233fa42b18ff30cae070c1a881650fce216cbf0841500ee003400892a105b647d2943c0e92536097a208c4111fcd455678281c3042e3f7401e915503aa077c0ed81e31fb63f5ca558fef01f6157c03d928702c145567ee826d1fe24e447f150a38aba428c8aa57e7a98a062c0e98fdaafc3158c20957b386a24ed6074822104b94e4607580d701d21cdc33793b50e42541c9c8565f856e0c7aa2ec35104b94c763388ff0a5c715847eb526d89e610b2913c2db1fe60b4c7f1929b2fc147d6b2f8fe08fe30b9c7f041ed85c25414131988b1fb9078608a933080933d147ed8103081210bc22a8fe72fce17fc02498630e461c9c7f197b3075607847eb91370fe207b20f0c3cb28b9012602483c502061344033886f10e64acc89b8ef1081e3f5c2ad855d0cae3fbca8381e11fc2024c10682db002a1f4c08e989d02ed3d167f892271fd261e47f98f451fc64b8c7f24f45b0f23fcc7a284dd09a23fbc7f684570e6a47d27a2c10f23e23f9cc3d8fdf30f23fccbe8931d1de23d1442c8fd7250249b41a8932731423f72913c44f244d6286105824f04ce3f947f192e31fe1489e087808a90970bc482e84f3005a03ba3f1c00900161f8a082c727020a0b4417682e91fbe3f8425088711fba1ff4913884aa4533fcc07680d909aa137c27084db1fda3fa47f78feb0846107c91486272e7a46842ed852ea4531794914589fa4323fc2c4ec1c73105626e3cd8feeb13304c4b8857e182223c1408a8fdb02323fb406c98991fbe5f84c4d825eb0d34a1cc3457e182223c1408c8fed022a3f6cc4c8fdf01b25f847f4989d04bd5f8608a8fdb02223c140bf81c70126018408c8fed01e210e479985632fc23fbc3da888f05b61e8ac4ec0f102223c1408c8fed022a3f6cc4c8fdf006605fc0e380db084e10b4217855b2f2a5f847f785ff0f6a22042eb589b899e13442698feb1fd23fbcbca97aeb133024c16c8269243e61fe26984d52b531e8c7f7534182fe0c160b78fd684f70b4c14f8305268209eaa4dc55b0ac661faa0ac1cf039a07247eb8fd9282a3f6a9dfd49b1e094cdeb1f8265253719bc7f85249b11a3fb2812c4d51fd914a61c5859f00de078c27894b501e20ba42948fe3022253447828fdd02fe49247ef902506a24efc7f2524985ce541c1b491e38cee1d9250dcfe525323f724e4c44f1fe114a61c5859f09e2078ca5a85291fd61684ad481ab0d7a4922401c6a3053514a603181810f91114e2ad811308a614a47f484e51006272432b91e3266e3fc2401c0690ffe200c3fc921b02c2000ca5580992656076ca5a8fdd01de3f841718a1b1fc5272676b932b1fb914a62ad845302260b7432e89c929de4b9c7f58fe709c6129441b85289393215c42c921b25020584007c00f04a1114e217844d08a63fa47f383c509be4b9c94d8857001e2722c4bd89708ae3fc2c4bc113010e013c7ee826730863f8ab93c86f10d61f84b935895889e19c4a4e8426b127006404e80d31fd63fc404384571fda113cb988fe8b12301a408880eea61f0b5416c8fe3261e3f82c47d389311b112c7f8588b84d262267f283671fbd52961e894a4b1073f941b38fd6ae6310dc0818067099e0254c418fe32fa25cc4437885503923fbcc3198878e4e1e8ac41d8831fde502497d8fe70222040c26791fb00364e5443792b3207e44dc2ad8fd703c205c2c41d40925f6040c26785f70a0221bc9599886ae634acc81f855b3106071c0e28fd72e623f62c41d7d100ce02542678103111e21ac08184cf272a4becc39c4552ebd5f4616882d305aa0b5c7f08fdf2fa23fcaa73c26704160b542688067020a13d42778fef1fd60254a738fdb039221549598437310d539e04a84d100ce10dcc39885925664a0442a824f039e07341a88fd7282a3f62a4dc43700ce3f8c082826d007a01fc3da88512522620c7ef82d504163f1c1278ff306a213d42778fef1fd6539c81f81cf039a156c7eb949b1fb1620e21b8fe3020a09b401e807f0f7e21cc3de88270f6a2144c418657310a3fcc27a84ef1fde3facc43c55d207d62167f1826d020a0b5c3939507060e0a7c7f05883899a041497f8feb09de3fcc39382a18542141ac40c3b91fc961fe0bb8fd6b0fb13547f94221842e08841a6486589ba21947f74f45b0f63f7c16a810f00ce47c47f383c51fca4c9c8fe808b1fba00dc22b820b04ce3fb42688105226e3d1442988591fb21fe4940824f06a2286c1dd94971fc161eec3c8ff305de19bc12f801d23f961e6c3d98791fc561ee7f283bf05c607548045879821e47ec08791f11fce4c7426f8069003e013c7ee98791fbe022c21784571de23fb442992b30e4e041440a886f0a06141c24790650be63fbc0eb84ed2cee4234351949f1fc161e613392e70cba21649408ed6b0ef3fb4c3ac4570115) (ReplayFast.packedGroup 6 0x33c0608031005e0a6c91d86b906260ea419d957b0f365c4438b8fef026649b47eb832b1fd100567ef82dd1fe613bc7f584f31fd20f2427a8fef00464c3c7f682d91fc20b547f180cf0196032406382d1023a00bc38c829505360adc1be838b1fba3f64105858f143a1fac3f78015110e00f42ea8f050bee4e4a987c2dd1fe60044274930eae231ae43b2488391061762a74c4ef0d6e53a2a82c0cb032b0d940ca4881885e17cc26980ff10e6221c280848f23d6162c3d485d28ba313ac97585d11e091ea60e781cd1fae1ea47ec45d18be6134c07f97870f6a1efc44088732366123c8f5858b0ba15386008817090d7018403785f309a603fc0088855111e1ee44359787236652b4a62848f013a0f5427591eb0b1653842ad842d2a0a05d4334801b0a8e4472a82c0610be603fc00894e10abe49a60b88fd690db21b4bca8fef044617cc7f9821f1fc200cc00e9505084e45fc2178fe72b9a52cc29f9268ab9b135427b8feb20ca52b435383c730b554167f98fe101b613ac20d8feb0d8e1a9c5f780871e092fbe2f98443258e38e2436c033085a5ebc9368429099a13c47f58ff31fde21b47ef821f1fc21a9c7f8844f088e3c147f392fb0be60f1cc2d91b290db13c47f784cd1fe210bc22784471e0a3f9c97d85f3078e00fc8d98bef10da09a442e8fdd08de0864a75c6a71fc14e562259388a26f135426f84db1fda3fa47f5809d11b528461358a109de317dc0e48fe909a2428a355c09d002213b435582e3312123b6443885b1fce03fc00888ed1fd21344c3191371de24e543938fd70ab615742478ff31fde20e40b8974d06765c42476c42f0bfe03fca758fef09a6072447685010e4e3fc42478ff323d619b42c597af0ab6174aa75cfe70bfe3fc422794eb1e0a3fcc01f818b0e4e615aa75c42f0bfe079407f84f709e601bc179844f0cda4f54782811b1fce062cbc387bf10e652b4a6cc09d240552b607f84f71fd641942678500a75713cc00882e5312200649d58ff090973d147ed806900221f247f1811110963fc23e4c18100ca072416a87c8a71b156c2c585d28e270bc47a28fdb00d2004408883b931260c8c38980eea6bf115c08c808aa5970b9496551ed84ce48ac7ee4a4981f6062c03e48b788121bd47a28f05023200447ef8681116e09a47f28fdd29b20efc160935e916f1bd420486810e823f7c32b8fe523de536416f829d30223f8445b97e50d4e3f9c4338fea83db10e426f81ed039e07247eb8fdb05c66204524865723d92926171843909be29248f6c11501fe0c8c391855d0be647b42094a498cba3f7c1b7933483db10e407f84df00ce0b6c04980d1111e1f4c90d87b510b64e34a56865d1fbe541499a8fdd06a200f403f81ed1fae158cbf18a48a95b024c16d84df271a019c07f87d125021f4c42d843900221e9cbf084131fae156c0f68fdf30b205d29c6c06701fe1f4494087d310b610e4008865711825f8420980131fae156c0ba835104aa62229b2c6a70e0927ae16d9720898b1314206446d8226022a229c453003e3fc49c68177803e4eac7f197d11e8a3f6c08083d51fd602541e68fe707ae00c40088fed0986419426785ff087a14044f5886d10d62174447846d038e07142c58fd71fb24d942b481772b9a5caa229d71708a64ed698e8fde88a713c421285691fae159c2ad97170022114c7f693b501fe3fc433692191fe60b74a7594ad1fb14ed62298fed09aa4ed2229c4f1084a15a422993b59fe641747f844539e8a3f6c7eb81c7312e114a9cfcf45044306047ed41c3af0e3f9a008c0111fda070c0ea8fdb03be076c0f18fd729563fbc0c0855f02c21f9c443947c81ff03fc0818220a7273d147ed52eb9fce4f547f8519f88624e4a008c0111fe104fe26e939f1fd100460088f0508ae035c045401180223f7c03281c31fe207540ef81db03c65f9c7ed8fd71fb252ac7f780fb0122467c09f8fe9273e4bac90d88d51fca156ca0c905f1fc63f9c16a826b007e49e2975cff103c63fbcbf381df1fae076ca5581d51fb603ec8cf813f1fd24e7c7ec809100223f7c03281c30f764bbc7ee92eb01a14e7e27084d91fe64ed47f552eb80223f7c07482d905aa4e7a09fc1db1fb202440ea8fdb01f6078c7f781df1fae52acbf38ff100223f7c0e180e909ba158c09f91432e2a486c7f182d90f763f8497792eb1fb9467e217845108963f9c7f4803f233e04fa9dac3d520b94e9e2af8feea73f3f847f192eb856e4baa94dc7390a5d4a1e1c787b2a3eb53f414d51f18c4e1aec33e5155853612341be93a690af040407e82219fb63d14782401180220f2c9da401184425ecc00842219fae3d147ed8ff103024ed41a891551fe63f5c06b80e904423fa442b865704be007401991f5010d08860748221218b19c412f40119fae00440e180e91e0a5f9c8f880fb218a538c90d87bb010201ec21d803d1fe23fa46bc8fdca2ab4a1c06b801d23f647c47828fd702fe45528f8c1d51fb54316782801101d25f9c2af85611fde3fa40ee81d71fb23f6c7f880fb1af25ecc97c803d1fb9004606b80e92536004486291f131054a6e8f88fd701ae03a4bf38f0523f600741e5825ca3e34a6c8f88f052fce004294dc0d701d2097400e929b23f65f9c782529b81d209740198011253662547f8529b81d2098c94d8fe901d2097400e80d70022))) (q (ReplayFast.packedGroup 6 0x3f744e4932a8a3b215c32e87c31fba12849158fec88e703ec032812f1fb2024400a885525661f44940801108e63fa432e80a52512004c1a884150ab605d2239c0fb025e3f640488015019203b4099813100620cac1e5c42f313d0cae98487cd0cae00fc97540d18062034426a84df1fda3fa42b4988e81a3019442b80fb019204bc7ec8091026604c400a80310fa24a0406841e1885e4c22068c0ed05d23f8410880a501a23fa207dc0c901da03640978fd9026604c400a8031004600a405f81cd038a3fbc7ed92031e8a4f6c1768ff31e0a3f8c7ef826b01a23fa4065c43b0f4103260978fd9026604c401880cb0a3a3fa406481cd1fde03462b48674819300a40118011019603bc0688fdb06ba03ec7f981e11fc61c9c26a847301e203247ef812f1fb2024437e87ce81a314747f485a71fd603ec7f980c90062034427084d507960cac7f78fed0c4e15a49ca913c81a304bc7ec81c50dfa169c7f580fb1fe611cc01480230022032c07780f101923f7c0328091002a0474018802f01a21f4494b8885042a1c147f086a322a91bf628e8fe90b4e3fac065812f1fb2024409880150062195cbd784271fe248bc21793d50896113c7f78fe71fda21ac782451d81f63fcc23980290046004406580ef01e203247ef812f1fb2005432e84df0a39169e07d8ff308e600a40118011019603bc07880c91fbe04bc7ec801509b6169c7f4865d0a3b1bf47ed81c50a391bf60788f4506ba1ade21b87a11e09169e0658133026200c42d38675885a1d943348ff08b4f03ec7f984db0052008c00880cb01de03c40648fdf00ca04bc7ec8091026200542ad922f1fde07342c7888301a1147604892892f520d4447444738052008c00880cb01de03c40648fdf00ca04bc7ec8091026604c400a80311fe211cc7f49219085e111c225844f1fce3fb4782803f04d63f8c9ed8fdb038a292443587b51fde223c3cd987c88e700a40118011019603bc07880c91fbe01940978fd90122005408e803101f63fcc32e887109be3f8cc4893db02323c147ed8fed038a3f9406887d10f564eec94b88851fd60df40cb858b0e0a1a8c24640fb806204bc0988133019600a4011801101de03247ef8ff10cce147407880651fb2024400a811d0eca1e6c7f781cd01a24a5c07d8feb0d6e169a07dc1cd0b1e064a065c0c91fbe01940978fd9012204c400a811d099a03ec06584730cea3fa440188711fc63f941c693ba8ceb11cc0648fdf01f6032c7f08211099a036c032812f1fb2024400a811d09e213ac2798fef1fd63fcc0e6858f0d4e1f4c3f6886306fa23ac37e8f0504d63f949dd8fe288e703247ef80fb01963f840978fd9026619d47f484f109d613cc7f785ad1fd63fcc0e6858f0d4e11cc64146758cea3fb40648fdf01f6032c7f084cd00ca04bc7ec8091002a04743f588039fe613d42778fef1fd607342c780d1252e064a3f5c211099a04bc7ec8015014a1974403821510b607343f58fef07921fbe2768fea8ceb03ec0658fe1099a036c0648fdf025e3f6400a802909ca4d242738fe91fe63fbc32e81cd042903ee0648fdf025e3f6409980ff0ba63fb47f984e509ce138c7f48fef0b5a3fac32e858f0cea1fbc78280fd01f63f8c7ed843b116e38bc28693f28fdf3f6407f8fed09c63fac2738fef0b1e13947f98f451fb604047f187ef26be1a023f7cfdf01fe3fb42728fe90cba320233ac8711fc606567f294191fe1032e2668015019606547f240cb899a036c0648fdf00ca04bc7ec80910262005406887d110aa1f4c94b9281110a4acc43180cb1fe619d427584e31fd23fb432e87eb002602944388fe30fde1a8c37f872331020c8a3f7c02f308a0a523f5c4cd086e103a33ac12f1fb2024400a84cd01923f7c03280d1252e1f4c43180cb1fe6215495980db023a006c0178feb08e60a6c1be8a1d1fde13c42738fe91fda19741e492ff081e3c14217808688e73fac7f984cd0122005403287d310c6215495987d1110a1a8c8e584730b1e3fbc27884e71fd23fb432e83c90dfe103c27d846e88e71334018801b08e611c41e483c7091e3fa47f38407088e3fc2065c4cd023a00bc27984f509de3fa47f78feb0b1e28741e480ca8b4f123424385bb0b4d147628e8fef09ba13647f48feb24da53a43b2451d8fd63fa42688fed0a3a135c7f5451d8cea147438496768fd715a493646758e42175635b87648ba7008c014801101e203fc07784e91fd90f2e098812f09c2137c26d8fef1fd23fac91797ae865704c40978031004600a400884cd09c2135426f84871fde3fb47f495b7245e4e22064c3cb0191032e239837d10050326017825c802b0054168802f04ba58fc00a40c782ce487481f40c18cea1d9200ac0c105a20474018801b004600a401780111fbe0b7416a82d91fe63f8c7f0801527b662447ed8f05018e0df419f838b1fb2032414a8f2b062e3f743cd87211fde032c09985471fae12340bf8feb25de5d2c50e40cb8cce3fc2064cfdf05ba3fccc4d8fdf05b23f8416e8ff30d763fac35180c707163f641be82d51fc6004401482d1002a6244782802327b63f6c9878fed019e032c08e80310bee163c50e87eb0fde1ee4431888708e6174c00383c90ab63fa440f842f1491031e7ef82d51fc6004401482d1002a6244782802327b63f6c077930f1fda0b647f082dd1fe6) (q (ReplayFast.packedGroup 6 0x8c01480110426004c07880ff10ae03bc7f68fe309ce138c7f28fef1fd60ee49b588e6802702fc7f484df03863f7c32e80c91fae072c0488063002a1f443e9928110b6030c0cb8fe310e214740528f050026001420a815b24f1065e0648fd703863f7c7f280bf1fd2137c0e580150122018c3e9885b0fa222143e587e90426197408e803100220ee41d4837d0e061c140cb87230d46162c8928f050646563c06d8fed091a4bfc7f540c3817e030c7f44213817e3fa426f81c31fbe1974064818d1fae072c0488063002a04747658ecd06a20cec09c853303c21f443e992a125824a24940885b0aca21c412a80130416084c207880919f9078605f8fe901923f5c08e80230052004407880ff01de3fb427384e31fde508c7f541c3805e0bb4097d63f04b9030e26f80c281a302fc7f480c381923f5c04881cb023a00542b092c0817f070c782812f0cae03441a880c91fae005401880230052114c7ef8fe5018602fc0e781c70396055c7f78fdb1fb213c41dd8135026e525c9ed8fe11fc60844135825125221ed41e58080818703247eb80d108a63f7c7f281c31e0a030c097865706a2018c00a80310036008c01480110b4e07847f188db07723fb41d480ff067e0c2c1348ff11fba19a433687651fe604dc7ec80910fa2221438286a31e550c2e01880290046006c0648fd701a2005409786570186070c78285a706a200447f281e11fc60ee41d4833f11b63fb407f8063042a3f84a4b8fd9027202442a1927f26121f44105842f110a3f74190842483c303247eb8fe503863c14061812f0cae005408e803110ae09ac18584f303c20eec7ed817f2046486c0b0855b084a10bc356930883c304bc185867309e6005442b80c30cae070c782826b042a3f8406885a706a200c400d8023005200bc00883a9292e55f47ec842501220782185c01510ae030c097865703863c1413582151fc203442d383511fe63fc433a87cf061602441d592fc8ceb04bc3348ff30062006c0118029005e1c8c3938fed08964e542a1957d25da0a6c96386e50f32149c25394208617215c3e7830b00163e1441245a785c60ba47f18fe110ae09ac10a4453a63a04ba0e1c9c903860324018801b08a6021c06d84250a8615b2061c0c91fae030c782939f01863c14266812f0062008c01480110b4e03bca5a82f124523fcc8ef90248b4f272408984531fda134c7f741c381924e7c7eb40c38192070ca6280c2838704bc7f886710cda3f7c7f9826b09aa3f8c0ca8fec8187070c06180cd099a04bc32b80c91fae005408e8031010210bc212855b02c2486c81193b48387070cc3f8fec889b134cad441c38062133408e80cd01923f5c3da87dd02c2156cc46842482c752d47f0412f806204bc2139249006204bc213842f01923f5c011802909ee03fc0e18fef089a3c14a628163019a071c0e58fdb1fb24f6c7f18ff1088e3f9cbc387bf10e6621c281848f10764192239c03f01fe3a542818feb091e20ea0b1c031025e10b4064844d1e0a531407f855b1fae04740b08163243613543dd8ff32f0e3f9cc368ff0889b00c40978674838703fc018812f084e03247eb81cf09a6058c4e48f0482c700c40978427085e10b42ad80c91fae005408e816302c24a9490d800113f1058e06494c4825f03247eb8015023a133427884eb09ca3fbc7f58fed039e025407f812f254a169c7eb412f81923f5c27893a681a303247eb8015023a034426684f109d613947f78feb1fda073c04a80ff0abe4b02068c01b025e03447f681632b723c120b1c1c31fc6215c018812f084e195c21280c9002a53140b1921b2fb64ed20e1c0d11fda00c40978427084a008c014801108e6046446d92cb261648a2068c031025e109c32b842501923f5c00a80ff03863fbc1108f05089a058ca6284431fc61f9490d80d125021eec7ef807d000a0952110cf450442114a226c031025e1094064801502c61f9490d94c52502110c3dd86fd095a3f7a0e1c0ff006204bc2138657084a150c2ad80c91fae005408e81cf09a64b0404887e31fb23f7c09a91e2825f0324097921b0f76113478281c31fbe03447f1988d1fda531437ec8572f0e3f9c8bf8ff081a300bc008847305c203420e1c44d1e0a04bc90d87bb0fca4a042178015095a070c7f180c308e5113609787e710e610bc7a2844d08923f6c7f68fe70bfe52b44768fe308e64eacc3e41c381923fc42258447298a070c7f6425384a601fa256c26b1422094e002824e825f03247eb86fd019a071c0e584731fb63f647f18f45026a04dc782812f1fbe09ac0b182532491058e0648fd7023a156ca62816284a711cc7f18015006210b432b93f104a63fcc4038727095904be176812e8dfb03247eb811d02be169e9cf94c51e0911ce17180c91fae005408e8031004600a400880ef312203c408a8f051fb605fc0e3815f2542486c04880010f763f6403e8135026e0f2a097c0290046004407780c91fae00bc0e781c703963fbc7ed8fd9281a04d48f1825e81a344dc7f9867904bd032606480d101f70bc47f940d1819203441718fe281a303447ef802f026204cc7f88fe506ce5f3c13040d18192036400d80d104d621c47828fe911ba3fc2068c85701f60324076812f1fb2024401880d11fde13842398f050a3a3fa42d386570ceb272421345a78a3a3fa442b80d90f86) (ReplayFast.packedGroup 6 0x124045406785aa019c07f84cd09423fcc27784f51fd63fbc04a83c9086e065c42a92b30aba10320cbc013002207240e78fdb1fae3d142ae8f05207e216442d92810f7e065c129435f85e6539c9df43219fe613bc7f584f51fde10dc1e4809500ce03fc26680130022087c7f082d306162154959840d2936158cc41430ba82a073cc4142ef90da431212ac21309e23f8c12a842d2f2a5c6212ac44301fe00cc1e183cd07aa3f9c7f584cf2a0e5c147f08ff30e4e6172109d63f2669078600994c525923f920e1c26b05aa215c00980110f72200404084ad298a065e1a8816e82c30f3442b85071fe21c9cc368ff2827f3f9c01f844309ee09ac03898871d2a3fac09f8463290104fe3df88730f6a1f74221826b002613aca4097af27aa156c7f388ed11023f6c7f785690ace3f5ca629887027e538c0b08fe5297652ac3b2883b10461acc25e413f819a072c2398fd8825f10ec2208fe91fce13949ea40a58c42194a03bc03d05ae215c3d0807f1fbe1ed4036881300220b5ca4f87a11fc242347ef406580ca044c78281951fc63fc42748fe5025e01dc7ef826b1fb6065c0c58a95089611447f48fe70f363fbc05281c90bea428a03bc0d90cde01da032c4e91fe2004409f8ff11fca06547f181c330ea3c1416a8065025e3f6c42b84e90022062c0cb81e108a23f9c01f82f111f603bc1098099038a3f62109c4e9002203bc954802324f10786274801112d65c1c17880ee838713a400881351fbe09ac8f68f04825f13a40088f45022e3c14097826b027f3f7c09ac2ef0cde2982097c11710ae1cd4274813503863f843da8813027e3f7c177812e83873d1478281170e6a13a40098011032e020403f94c5007e05c47f38451106e14ba0cbc44108763f9c7f4866d27a904fe00892910ffa195c17883bb0e421a8c9b641359e8a3c1408b873509d2004404d82eb2eda4cc403780391fae3fa4a62856101024c5c81f8feb23321aec32b8867082104be008806d0cde4234a7a87211fc23f74351949e820b0f34c3640fb8a56170429740c985c204ba061c6e5059d02fe0d58fd8814b13747f4844b027d008e009802b003200b404e8feb1fe2135c7f4866d0896394200ac35f1fc9004e01880bf1fd2004c7ec8135026e005426684df09ba135c7f98fef1fd616842ea848c802b00547f980c3313500560618fef01f6065c0f080131fb202fc7f480c91fae006c01181051fc64ccc7f680151fb63ccc9168f04802b029407d80c31fde008c0098fd9020a3f8c9998fed03c2070c7ef8015017e3fa432e80291e8a535c1de8115086e3c14276972f0646509c1348feb0e4621647ee8885056e53ac37f40a581f6030c7f7802300263f640828fe326663fb405f8fe903863f7c32e819703c203247eb8015014a071c7ed8f450d6d041605f8fe903863f7c32e80c31fde03ec0cb81e101923f5c00a8023005221c405281c71fb63d14a128f051f8e3fb207dc1e103863f7c05f8fe901f60bc47f9865d05c60ba47f18fe110e204143fe8fed100e216ca7792e71fd647847f340fb81f6004c7ec80c31fde16847f5858b03c2070c7ef80bf1fd2197498686a705d23f820f0c0bf1fd203249714197804600a400880f101fe03bc2738fec818700bc0618fdf05da51740618fdf05da03247eb81cf017e3fa42b180131fb204dc09a8015023a065c9608093012a3f847f5838b1d861af43b24197805e0784068c65704bd030eb4b80c31fc603247eb81cf017e3fa42b180131fb2005408e801105ca174c06892c1032e0d447ed83bd022a0ea40cd81fc81a3004c7ec8031005e024c04a8fe101a23faa0cbc0c31fc60b942e980c91fae073c05f8fe90ac6005408e92a502fe5ef43898f04818703247eb81cf017e3fa42b18015023a215c0618f051e8a3f6c1098ff3032e06049524197805e024c04a8fe11fd6065c35d97f28427215c0648fd7039e02fc7f48563002a197443880a4832f004c1c58fd88187215c0648fd7039e02fc7f4856300263f6400a8031005e09ac052865d1fe6030c04980951fc23fac17580d189de1aec14d81a10919030e0648fd7002a073c05f8fe90ac60474a6292a4814b50ccbd38414802702940098ff301923f5c04880bf1fd20054011802900220b942e980c301de624408a81191e0a3f6c7f6817f09a25c54c4d40c380263fcc0648fd70396024405f8fe900c6005426684ef09ea13a43e98feb1fde3fb442d80c2814b004c7f980c91fae072c04880bf1fd2018c00a8fe310ae03443e9885b014a13bc27a84e91fd63fbc7f680c38792158c21b840c814b3f8c42b80c91fae072c00a809100c603443e988870f9620540618fe506a202940098ff30f363fbc0cb8fe103863f7c10880bf1fd203247eb856300263fcc0e58015006200442ec85d70b16163c7f5848d090a1a8c358827f06fa0ea41dd8fdb0f3217dc2538fec832f02fc7f480c91fae004c7f98fe30f363fbc2b1885703960054048806301a21f4c44380310bb2162c2c78feb0d761232068c0131fe602fc7f484dd3135030e7f180a503863f7c05f8fe901923f5c01180290022030c26684d110ca03bc1ae8f05119a3f6a061cfe310ae0342052c0fb0027070c7ef80c91fae072c04880bf1fd2005432e84df002602947f1851d0b4e3c12052c2e3002702fc7f481c31fbe19740648fd7023a)))) (q (q (ReplayFast.packedGroup 6 0x6920cac0371fbe084404984d1001a3c1421c801505aa09ac42b806100260044447885526f21ed4400855b0102093c0ad9268806f0bb401b40ffb11a3fa2039c0732e7a219a03bc341294900de0368015001a3c1400880371fda4a9c7f580ff1fd201dc1368a1a81ff00dc7f6806d00221394077802d1fe219c422593e080ef00dc7f6806d002a0034782801101fe3fbc273908d01de3f840328ff30d4e065421780771fba53d46d38982832b0034782843b12d503fe0068f050876135c04a80371fda005442b800d1e0a01947f982d706161e9c3e68657007a53d47ee40fb84063f9201bcff1002a003478280fb1fd2134407f86570cde3fcc16b8727032a00dc1368fdd0b9e1c0a01bc857001a3c140cb8037000e00fc01e88c11fce3f7442c8649042e209c121829d060d065639384d1001a3c1421c88570f6a1efc4288873054103fe07d8fe9002a0bcc0068f05002253d47ee803d04da065c3de8827310a097c1908a60810f0b4c04340fb8ce20bbc338801109e6298200acfe31fe2005407d8fdf0ce2084a07dc0fb1fda3f8c00a806f002207b407f84d5099e3fcc7f582e5013a03ba07fcfe51fc63fc407f8ff30772103207fcfe303da0054037801101fe0f2c7f54177a8fa3fba07fcfe302ee06547f082d901f63fb407f800d1e0a018411080930fa620fc9b2422183da06547f082111fca3f8c00a806f02ee3fc400880cd05c60ee4077840d06460c6c04e8ff30e460a747f586a7103507b60ca8fe104220b640068f051fca03ec7f680ff1fc600540bb806101da133427884eb09e63fbc7f58ff303da080ea8281cf1fad07b635380930fa61f4441f88190dfe27ac391829d063d06560068f05032a3f941348fdd1fc60ee4101419581f63fb407f8fe3002a01bc0bb80111fca07b49858195099a13c427584f31fba3fbc7f58ff30416025476b82dd2502088493f41ed9fca03ec7f680ff1fc6005403781771fe20034782806100223f8404982d90ffa4a0417181ed01de133427887d11fde0886a8289bd1fad07b67f0809d12fe3fac334866d0d8e3fcc3538982832b03ec7f68fe3002a01bc7f8800d1e0a004498581ed21ae13ac3918fe71fd600fc21f8e9481f73f8c7f88741002a139422580651fe60044037930b1fc20b6c07d9407091e05dc3cc84a9096a3fac7f384db0d4e0f1c2378861110a1c1209ac52b01f647da00ac195002901ce22884a50a55005600a8fe902ee3fc40068f0500223fb407f843909a201cc7f592ff256621bc09a8fe101364c1c7ef988104421c8c39b85031fe64bec16e845321ae09a47ee4135b10209dc0398feb1fd200347828fed087200547f8801107d23f7c1f382e114c204d498386c706461a343fd8ff287d305dc0068f0525fe214c40a8ff1042210347f989eb05c64ba2039c07331020f16171832284430044831930a83db0b7cb2f4073802a004404e93071fbe3fa47f283b91fe21cdc7f98fed0e7a1e640068f0505ba114c1348fdd04063f840f68fef1fca134421c80ff02ee61047f383c5283a01cca62420385be4d9a00acfe902ee3fc40068f0501da13341f487970822620420692f106463fcc7f6872304423f7c1f3841504063fac2768fef03da3f84c3880150ec9080e0068f05087203fc00892ff256621bc28385f10b8e080cc318fda84430a74266800d1e0a0b7422982691fba0adc7f081ed04220882229c00d1e0a03fc525441585ce49cc1664411b1025cba1f4c0ed0f326204809422190363fbc35387ee832f10e4458417782ee3f7c32b8ff1310210347f9865d1fd2065ca4082211fda1d04a0391e509ca0c7407d940e84433fc4c40840d1fe605dc7ef865d1fd2195c0cb94811fd6136c037800d1e0a004407f822105be4c2c18d832309e20adc3918fef1fba09a401e83e8881f4d047ed43e9888617cc9e788b0844303fc7f89881081a3fcc0bb8fdf0cba3fa432b819729023fac0068f051fc21a9c1108fe7079a4f54214971701da3fbc80986c317dd088635384f709b600fc21f9065078e0fa4c2e8633271d065e21781771fbe3fc4c40840d1fe60b7422584471fda3f9c0cb8220881b1cdcb724221802201bc9858fe104420f2e04e82e301dd08867f680112b9a17c42ff82051fb5065e27884eb1fde3fac04a84471fce10bc0068f050f5221aa0bbc657042500360068ff0810f0a7c1834063810e5274c30400d87923fb41298fd700c63fcc0068fe9089e19b482e9481006605dc7f597451fde212c7ef400d87963f8cbe883c91fda03fc7a28fdb04a63f5c26881c7030210dc2b08197001a6142031c3cb1fc65f441e48fed01fe3d147ed82531fae071c03184d50e4e08847f4818130c61584b934197830210dc0cb422187923fb437a83cb1fc65f447a28fdb04a63f5c0e38221012602447f08fd90a521e72110c44f04a63f5c20682211fdd10361e48fed01fe13541298fd700c60f2c7f197d11e8a3f6c0e387d3110e3f942068fdf089e1c9c2fb8505091e103c7f59207271a47aa207c3cb1fc60f247f682531fae3d143e48fda881b113c3389895293a4a3c1ec968908550f2ec2194091fce0f247f68f451fb6113c7f48ef12e623fbc3558fea8793115c236435f80265382129cfe500264b220cbc1c70ac21312033c4d108624d82024cfe901b63f7c0338fdd06be3fcc7e38f051fe2) (q (ReplayFast.packedGroup 6 0x3f5c0e58fd900023f7c00280091fc603c406c800d1e0a004c00880231fc2002c50d4023a9be07d4a4b400b841a09ea003c0011fbe00141298fd7002a03c40068f0500c249e4001803d25423f741a88048800b004c0088093012a02447f08feb1fb2087c1c583251d8606ac372859b0f3100061298fd7001a3c1404087bb0fee3f9400083ab07760012000c00d1e0a00440008fdd0416005407880d9000e02043da9291049e0d44005881300463f8c13d8fe104a2094c7eb8065292e09340e58fd88017094c7eb80011fba082c00380810f6a4a441278fe5002a03c40068f0500c205fc0658fdb111e0eec005408180023f740068f05007a001c129801501e2531403d400184a6003478294c50001002e049809100163f847ec84bb049d00061298fd7001a3c1404083ab00021eec05f87f7000b3f6c0e38ff88003001c00a80f1001a3c1403d80730002001205fc3bb1fc902060118fe3000e094c7eb8015001a3c140328005039e071c7f78fdb06ba01cc3df887301023fa47e387a2810300541298fd7038e3f6c1ae81cf1fde072c7ec800701aa034c0068f050026503404080bf1fce621c23940bf80ba0f3492d4081802a094c7eb81c71fb60d7400684431e0901ce00a82531fae071c7ed835d01e200349bd8f04800b008c7f1800704a63f5c00a80f101b600347828061111e215493c91430f6a2004002855b01020944217840b0cae10ac7f4406584a63f5c00a80f1001a3c140498091018a3f847ec84bb1009008e00382531fae0054078800d1e0a04547ed81c7100a3f941a883b90012024c04893188013094c7eb8015022a3f6c0e381191fda03c40068f0500c2223c3da8022800f094c7eb801501e2036c0068f0500c209ac1348fe31fe23f747f28119022a0ee47f68fdb02fe071c004888f10aa1ed4959978700ca3f9c003800325424a94125855b11823fa41e693868013094c7eb8015022a3f6c0e3800d1e0a05fc0498091280a0022032c01501e20034a5b8f048093085c00a80d904b900fe0068f05007e0054078800d1e0a004c008807300f60d742074037842e5292004c01502323fb41298fd701e20034782809300123f840af90d724363f9c3dd97868047110c0c58080802b01247f48023017e005427880fb1fdd00560068f05027e53140248fe9001a3c1400a80371fbe09ac05f813f1fae004403794b51fc203fc03287b5252249ec0ae8a98827f03fc1af406581fe01947f680491fd200347828015006e3f7c135885700e602047f3842f025f0f3421240ff80ca3fb40248fe900de00347828015006e3f7c1358857002252d47f080ff0cae1ff494887b503c24dea07fc0bf00ca3fb40248fe9001a3c1400a80371fbe09ac42b80ff1fae073c7f794c5088602047f893d5027d03fe2ad80651fda008c0248fe9006e3f7c00a8857001a3c142b48fef03c2110c2f985d103863fac437850102c24bea05fc0651fda008c0248fe900de005401b8fdf05aa0034782826b10ae004407f8fe1017e3f9c01f843f025e1f3205fc0ff1fc2008c0248fe900de005401b8fdf05aa0034782885700c200441e680bf10aa04be04a8feb09d652d205fc0ff1fc201247f4806f002252d405f80651fda008c0248fe9001a3c1400a80371fbe09ac42b84f309d63fcc7f58727012a04bc21486570f9d04be2ad8015006e3f7c16a8857001a3c14030802300923fa42758feb012a1f4c44380651fda13c40bb40ff80ca3fb401180491fd2005401b8fdf05aa0034782826b10ae0184049821529ee215432b88850f7201cc7f383cd017e52046e38feb1fe61a9c3938700817f00347828015006e3f7c21781c280e700fc21f88b080cb01940248fe909ca01bc0068f05002a00dc7ef826b10ae004409794b51fc202fc32b91e51fce00fc039885f0f72200403d80cb24f501ce07f80491fd2139405f8657084e0f0cbf680731fd63fcc008806f025e52d47f086a71fe2008c237848f0a564e1439d81631fde07248f48fda82c715a4303958682af071c7ed40bf80e63fac7f980491fd21394008806f01fe04bca5a8fe10d4e00dc7ef82110046005416a800d1e0a09ac00987fd0ffe201c40a885d107e09fc37f837d0e4614ac24784710b16063c05f412f80923fa4272802300de005401b8fdf05aa0034782826b10ae0044097821502c504be00a80371fbe0b5442b80731fd602540068f05004601247f484e504d60cac7f88657025d03fe02480fe80e701247f484e500de00347828015006e3f7c1358011296a3f847f8844b2902195c03987fd1fce4a4401f87b508822842011c0491fd2055c7f68023039a3fcc26d8feb311a52020abc1571fde01247f4806f09aa133c7f994d91fd5073600880491fd201bc0118ff309b63fac95384cd296a48a4c4692068047055c7f780491fd201bc011920282af01247f4806f0022134c27084d91fda3fcc7f582f1254d032e1a880130022055c182404980923fb4065819580ca3fca065c00d1e0a005401b8fdf05aa09ac42b80ca8093102400a80371fbe0b540068f0504d6215c0088fc7009210e42688ff3032a3f8404d82eb01de01ac7eb81ed11de018444788550f9a4de43da8801000a02040ad824e832b00dc7ef800d1e0a00541358fc71fe6102402482f1032a07b47eb93d301323f640e6989a83db073cc4d41978b32) (ReplayFast.packedGroup 6 0xd7627184848657016402a81be864b03641d4432184f201ca185c7550c690c2609695b4860f5fbcc1096b8860b0cbcb2c966885df514c170c23f00910b6e11f970085ab04a40d242d3a016126487e42b580a6575a150c109053f014c05c427fa7ce10a213dc23f01031e5c040947b069909962a3854523b1095607682e505be4682129ce132c723962128c4fb11c9093e019829305320bac80c424d88fe4ee2110c68b14a9085610a82211eb609a486d422184da099c7ac4215a1aa3d5c13590d2842700bc00d8242841b013c0444203a8a619420f6c6e505160b320f0c4fd0e51073e1ee848a839b1ba48e141c98d9a317a0b2c14b02c9070e0a59470832b1bac18a874a831f548432841778ec65a0a0b6c40112e5058630f86892cf5055e313801f003a1a0c12e82e701da468207fd7ab2b1103ee07f876d0ed61dbc3a992c71a9e288473d8a23073e0e646d18de7071e05b42df81571cf25dcc07d8301075e210c41a838104ee291473e82791f4e33aa0abc0ff258e1db43b78d4f0732379c0b6839f074a1e742f185e10e9e288c5108b1f02ae0584675416d8eda03fc9638c7082c305045f24157845e1b6c17c86371136212440892db031609d209fc41f225103fe37a813f01fe1c3c07d81571d3e1b2c3b78d5b073237c40b0876f1ab60e7c6d583991be20e3c768872a82cb08f4a384163883e3af20b0c30118fd055e3b7815702c253ec69c85df083e15c42b581df0a8605ba0b0c7510e3e1c743b68a2114461e6c1d380ef0b7e28ea0abc5bf0e3a1c7c3b6876f02ae28e451b8e7d1aba177c1d3816082af1d440ab4161947603ba0abc1570eda379c3b6876f0732353a0abc1570eda1dbc3a88d4f073e368a0abc6cb0e3a1c7c37a876d0ede0df41c7815709ee1ca4462884902c257dca8b41619a9e288451183a71aae2f920abc76d0c16177c2c38b1e81ff1db43b580fe827f1db43b5871701ff3a743a88e7a81f70e1475040d18bda05b2067cd131a0213f46744005800a406c807829f202d0336854905b02f63eca065c1dd2d650326064903703123cf2064c18302fa3c9a062c6eb0de214aa061c6d30c2e1ca42c68634817f16cc367846b056a550a04ac06d006d024eaab8f5c810f14dcb9a408187e610142a7970080f70cd40a2947480e71b2cb3040678dee1ca2032c3f52fd101263778652807f0f84bb540238726581200ac01b028a599a009c23d02a20d32008c0d524ca045ca9584c6801f1bc4b7b400d869e014c0db85c50171002e17894da8013042c02a80bb23aa4ada003c069028d0016002915b054e448a002c2ad05464462001c2e124e6567418d4001800a0d440038fdf04a63f5c0008015000649cc7ee92270fe1000e00680030002002400a4005801a000c0008015000a00267f1811b05ae0652002c0071fbe00041298fd7002a00147f092271fba085c0644005800e3f7c00282531fae003478280031fb605fc00a80f10026004410f80091fb24be401e8fdd25320adc8bc40098716537c19281ab0b7a02a2003cfe50012094c7eb800d1e0a000c7ed817f002a03c40038fdd25de1edc3fc800105aa3f8c1dc831d053a5152004c00105ba3fcc16a8fe30e6e3fc2003c00105aa3f8c1dc82d91fc20b747f9801501b20adc10c831d0e120a52002c001001a3c140028fdf05aa0b7416c82691fc63fcc7f08ff11fba3f941dc8737056e0c72002c001019e001a001c001002a04547f182d31fc20b5c7f982d5266e3f7a000c01500020014001987f06b900160248fe3001a3c1413580051fbd000e000800d0092005408d80231fd63f6c0048fe904a63f5c782800b1fbe000c3da87dd2522623490394810ab6195c00788d48047136c26c95a880073f6c0058fdf04a63f5c0068f0502fe012400a811b1fc6008c00080091fd203c403d803f311a000c7f391e520be195c2ad97db24362352005c023002a03649d482531fae0034782817f00923f8c011801501e2036400897cd0f6a204c032800b1fc10196011800100123fa498e8264800b01247f18001001a3c1400283088093000400a80d90022046489b844d1fd9008e00080091fd203341298fd7002a03c406d800d1e0a0d440118fdf009213542678ff31fd60f5403281151fb605fc7f8866d30da10b47f3855b30d25e1a032c00106a2008c7ef80cd04a63f5c00a80f1001a3c147f1826b298a2012024c2531fae00540068f051fda0d7408c8fdb119a3f8a011c35100123fa406682531fae0054078800d1e0a00147ee80231fda0d7408c8fdb1fc605fcbe687b50fba05942ad93111fe1008e0048fe9001a3c1426984d51fde3fcc33c82548013137c26e95a8800b085c00a80d904be3fc46bc866f27223fa2000c0011fbe0014003d63f04a63f5c00a80f101b20034782826324ea3f741368fe31fe2046408a86711fda3f6c7f492e31e6500160008fdf04a63f5c00a80d9001a3c14008800502fe3f947ed836325323e5a002c2531fae001c0ab800700e61ef441387b510a2094c7eb81cf1fde072c7ec80011fbe00140048fe3002a0d74011836900923fa40328fdd00ce3f8410f838b064a030c7614067802a03c4c43808680cb00541ae80d901aa034c0098217006e3f9c0688066809300541ae82531fae073c7f781cb1fb200347828255281a478a011c015000e01cc3da881304a6))) (q (ReplayFast.packedGroup 6 0x4c9c0664061a0b642a487980092e5a0d3c1a5876300c2011c8104061838e05e408f8efd1dfe010407a813d0fe61f641d587c50fea028405189cd03d60a7420885b514c6476a004d72d00c20d2c19a803b26720184879905b1f6606141a58335069e5cb401d80f3001100ee0dc81c10b7a5caa004d72d24c20d3c93a914700c243cc82d8fb3030a00ec1a5833500fa00248b592bb0f6e1f5c09e811f024242a486681d9279a4d8a030c3c300c103ce03e800901e60f02004c055057e4ffc05d86ed001101f6b9680d901ae042c084926126d1011e99c92b722d604ec7d980fd069600ec0be811f02a6015404b876304360cd452a807d0f6a1edc42887d7008e461420791890ade158481f89152a56463a030cfb30f3e49849d780608f3f416c7d9803b069e4984b9690a9019a047c079813d0fb61eec93a9147257653348b540f386960cd493081ef02de03cc85443c3a64e0d3a079c34f01e64c9c7d940f3a0b6047c1a79261007604f43ed87bb077a45ac95d9275228d01861a5833524c2416c52592612e5a54dc035905b219a0484048803b00c20d2c19a834f043604f43ea8ab501e203cc07e902122d6015415f800329a200d48a3915f07861e7a55ad05b00764334090813d0fb61eec930953706960d3c03e8a558882295402e918494c7047c07b8041027a1f643e280a105464bb48af4a55887611048c4840f2309292e0c2816f03a643ca524c1190a5d28e62ad96511c7a15e45874a37aed20f0207cc5c10a321d2c263810b01f128ceb288b2b1c52160c7444a238ec219f207cc4c701f21302510d2631a121b4475f49b78c2e26da50ec2890451286e1e3868294235cd43af946093f3468c1fb869e93d720b4bf849c98da6473a4ded3c92fe126e63b48ab4906720cc1c149a5879a212c213498389fa1cba4bfc717284125ce19c80350c5e27524b5c0192fad23be2ef951711db07549b148eba05a061c474c1811e39239e5b483011829237614286c291b71d843af816b027123566cf86d91b81233636986d51b3923066e28a591b8122deb8b9592916301bc23089d6910f14dca474885947607f430648838272419a440c76b30d521ee2da8c0090e70c8c1634871a09a21be124907890db613c92081a290d731a43698c6c90cb2cdc3668b3a90c714fc2f2918b282215b242ec85d168a1b345a648618bca5e5c42fc1db26c5217636986cb1685216658a86d316351e9e3d38bfe90af29e45d881e7179520e641c85a490ab1c24c1448538ec647d2425c5eb297904c6098817290771d843b194fd1d865fcc33e48378e2e46821f4c3e90b5520d62e684fd017d1efe0e287be8e031b5cb3e45998c4e16622ecc5b90bb1002e08b800a8d0b4f1438044458d0a1112413c3792c152096342983c904711ecbe142af8da20aba40dc5b32a8520663b592c2902709b47c7480983ae4f42385c6df0e151f3601787cc900f18ccb2945a78232169a1b7c4d1233d03ee2f880fa82ef05440bb436986de0da2301c60330a9201634595fe90071714af748018c4e44f23ffc3152f451ff636f8a328ff717044d247f78b725142150c1b305411fc637093bc8fdf1b7cbfb47ed8a6e5ffa25bc10d096d1fae01694ca8fcb298c35047e380d25e123eec33b2e251f4637597408f9f414497b47cd80365952399c7970e650a963c182a48f97500452a47c9a872595a386c6df0e191686311963687af0f341eb85568197168406547c380b2496a3dfc0f503d50b460e597d483bb098412f835105a24a820d8c5c10c25065e0ee81290362065a219c7bf087610dc2198fbc8f7f1efc220843d1f891efe8cd84431f711ef6ab591888f73430c0c58f548f570e2c52647a9a5ae18ea3d3ca8703ce2efa3d1c78710f51d762e291f68ea717942dc91912b96514238ec4c50efd1c4e3b4947e8e071bac9f54701a3ae066237fc5e5231641444dc46fd8eea102c30b824b0cc51aee2f393de8d6f107c22d46b388c64dc423046ada67a580496d41e18daa0782355c2590451094636a82508cf30ca4926467582e2049c09991628ce740f43bc45f78b8650b22f9c7912f320f022ecd48510ce51422ebc6172d71002e274800a8bab1da430b86d9241a26da2e9c5392c1e4df22e8c5dd0f39173e51d852b0c15169e274929a8b37179c9e145998e2e508436386e52241163e11f970287970f2c7fa8ff6866f14e4a9d88370bb65234a0197ff0252506c433856d0c224d1ca08856b066e4214a404565822a0812294c56f024e5b7a28ed19130520414a4245078496056c1ad45018d221402282c3710a070bb4bec45018dce193a279c37527b113ae322869a89c7053c5b844e18a961e6226fc57919a1136e180916c89b3153c3cc44d78c421d92052c6e10ec614ec29e91d9014a15341a644d3845657d2266c78526091316a31963300b64fd225ec32f2d2912eea3f88af0bfe58c2256c6e1014912a63c38329119112962f2853f28b5128645e88a12d7111ce30b87710eb911c6337979c88df1784236c71d0f39114e2b6856b02d650d2226c41116de0e3c5b6441187260e445cd440f80de3e0a1f4c1a3035207742d243e79f7a12547dd43d59ffa42c21e5c09f1fea41fc1569096878f4f9c212438b85da4e921c2c0d927610e060a5814520cd0d768f5835d08b50da60ef82ed07510d7e6c781e71af9) (q (ReplayFast.packedGroup 6 0xe44b495e911a2224c30b91a907c21c8c31987770cae01bc034869908bd278e34c911293c301bc03486932d99277e18091b093b71e14bc049d987c252124ebc2af22c526ce05a86f1059d26c642289ad901a46c24ccc06f00d640d42b0905491e73b749ab48b391e626c2458c8b1116622dc47a48b38efe22c449788b320ee24543b683e107f20fd449089112b9e24944e69609124d263e0aa85771229259e36c92d2927701bc03590a70aba42aa479c5df133122c607180d500d601a4458806b00d2024a45bc14f2a4e5fe2459c06b00d222cc049890c9167038c06a806b00d22434458c1fd029e032217bd6bd03f9011e02389d684633cd421a9072808f0bdc4f088b313ce1dac02388b10d3227944b380e501aa0c8c118806f00da01a47b8823f131e1b5c17d9167226a197433948b384621dfa17bc2f71163011c11880e501aa01b4034896706465bea17bc2f7008e2794118868f0d12279c4ef86d3228a26b43b791c90c3227344f1451580da01a47b842f7808e08c407280d500da01a411589b312cd011e02389e105ee275a023c04704620394071921527b20ea2206c5150e8d011e00b802513ae011c34982430dd608ac3cc840d0b8a2762206c9d7008e1a4c4ef88b10ed623ca023c231081a01bc0368046881b10344d682312289103638489e30c3a1bd44eb823101aa01b400b802512ce0aa412596b90d2610343989285113e277c32f8242916322cc4eb423193ae08c44f288b11167490c4f348b19162055483b8a4a9163275c11889e505ee2784034851f11621a4c4ef8617116e279c3b5806f08b60f84a608ed3116508c6118896680cf1b2c033490980de01ac8d7856121811ea636a944f0e5108c648489d70462279c83b89db0eda1de4468889306f60cbc3d4814f12751ea62088a1307c2277c36987a8921308c483b81551496279a118c23106ee24244ed897b8bbe506a484c9d724ce2784072872301aa0c8c036806b00d20dd44d6890902b6092c8449031068e3efc79c423193ae08c44f3896712f658ec4ef497b92f6278430b85cb0462279ca0d89db0f3a1bd41ba89ad1212056cb5c824b298d25ee4eb823124ce279a118c5cb12f627844e689e3289e08c2525c57713b52736037806d133f189c38b8682846325ec4f089d7139a1a244ef89670b9618644cf86d300da01ac034876d239219cc13682670462158c79c49cd92f627842e5872300de01b4035806910021a04894867f0dea277c52786151e5e276c3b69709239219cc136896692f725ec37a89cd02aa4b1c4ed857f121127362e58577133d25ee2e5897b133f506c4ed497b8b9615dc0aa89d70ed61de446b87af2a8e276436a872909ee5d9a45bc9d70a3e01a434b88b0916707344ec48ab8b7e5192441c763038e0a441c6487b80b659fa429c7692b3d205e29c91be8feb1e5c3eb47bf87222e0a32cc7bf1fa219648d647f38ec21d8c33f969f30711f8602e93fe8fb70e445b847d78d7e1b1417597d28fab0ba442947bf933e611c7e447bb8f76362427e8d968f7713e427f8d9e8f6b5aec3cfc8b90e5519be2e385588b3b26942b74545afde5464af44525938a22acb67449783c61e72224c6a722d10db604c94e4855f1d8c1a6407d90420aba01bc0370419018e2ce84ed2e3d00de1b68347009e47ec06c94f501a6085c034803700c619ac33791b9287500de02791fb022600dc03e8458882b15bcac9876307a90b4e169910288270c0417e8b52882316fc2ac43dba372155a1ead6892ea10db694c834b065e5ed219dc4a7215d07763b281c78a8e151401a415f87b65962081c76d25a5023e3af8882810b3ff41ea9001093a42f203ed7b5009e47ec06c94f501a6085c034867708320ce403e834a806f115401b4083a2ce158484e4037a4ea10442248085011e00dc0a980830302040c8d68561025a15bc0a28a7c8207020c094811d011e00dc0e397b506a21124217815f0fc21fd408190d10bfe1efc99c9028820704740e3835102be1f9c42d81030252085c26881dd0cae0cea0eed5072fea077219dc5610825020e02791fb042e01a40698414806f5ed4034833b0106049c1b680d3006d0cee1a390ac811f11249589101010a4414268804f042e01a495f97b523f64ce4876835101a60364078900b29ea023c20a811d0676049c094812d20f2430c06085610396441c16b92c0882b0d14a524411a53249821e1d58f01da29221b7c6d513050b663bf92452c66518c29b837527aa14a20ebc61303ae182a15fc5b30c3a1bdc2c842a3a8ca147cb6b427daede183212fc7850b66567a10dc783112622a445789c5092e25ea108c76b208107ae2da8b6083bf14943a341d984220b6413e41b98dca18bc14486c0827b0a2c40b413b90f62f82031c44f312a19c4019806301b2097a090c36f28524fea08fc09b1f4503f60ed940a81eb035c075852e814722dc8ff407d80d2013445940618a7e15b2023d1972a4a4522001c34b066a000c930800983be05ba001c00920b642a40018047069d000e1a7905b2042010403090a9023e000c14e80a322d603dc03e40a380c25cb400192610582105407a400380c25cb4051916b022a000c07ac1d5077a0b8c8a083a881475cb405180f3843248ea066c11f26ea4a4a051d02100c2457c15180f720b60104854811f00fb02843e287d9027a) (ReplayFast.packedGroup 6 0x163c0c481832069163e035806922a113661818025116201cc1bb82f7068e40c400b840d01c6035410d81fd0b86011c18084d904863ffc2c78a6b0d1e0dd44dd458f80e60c0c2bf94632abd1366039804705f20c041bb86950d26163c4d1421b860622c4035806909b20d1c475821a89b31364181807300da01ac0348963842a5f7c0c581812fba24fe1338f3889b3103417b88ab20c5103617b8377060601cc02380e501c60354037806d00d2055410281e7043624fc10a90630e7a4bc426c845a85ef55841bb80e501c60bdc97890092efd0bde206830300e600e402380e301aa01bc0358069004e005c17b896303fa170c7ff8a0706023cec7d0856102fa27bc792941b0366181c7878fa50f32475c02286ef080e3e7a4b1c07300d20bdc20683030072011c03594c31ffe281c18097df1eb50bde206830300e600e402380e301aa258c180826b140e55a437582f692c70c0c0c18189116201ac4af8347206910361818073008e039406a806b00d20c6cb6d82f92fbe103433fcf5b030641b2206c67f00e6011c45896db05f20354072831b01c601a401281fd081a0d1c0d9895f1e120a5437096bc92bf0c0c039818312b701b4035908110df09a4844467f80e6011cb6d82f901aa039418d8303007201ac0348017004a090c4fe822f1ede060c840440d81c6035420681fc8abf3c240c183ca881b10342e196db01aa039418d830301ce01ac0348027002e0094b8196f32d7a553437686e10176121c14a8721140640cc784440d8b860ddc323879886ef0c0c03988b101ca03540368069081a0c6c889834720a60ddc06a80e500e6103418d855f0072011c18082f91322279c4d1440d8606039433f807301c640242068931127e4134035806910dd24fe1a388b0926301b403490d910cf3d9c13490e2881b011c18181e702aa103437596bd13ce530a33fc40d0dd600e42af93552d7a24fa2afc30300e6011c07180d500da01a40aa820503ce3042206c073116201b403480e501aa0c8c88983470606011c20683010ef629ac2bf90771459103603480e500e60354191806d20a60c0c1bbc06b00d23ea40bd90a4860701cc02380e701ca03540368069004e005c012830312420ddc809840d222608ac12182bd0dd61b94378892b124e121c18090e922f61a9c8ad440d881a0c0c490890d00e6011c34b868f12562494180855f12020e4c330c3892679157e0238073121a103434b892b06021a3c49280e501aa0ddc8098303124201b4034894b0dca249c37b90e9227e09a47d54377881a41dc48a949102aa0ddc2e6956f12311036458807306f60c0c490892f008e24341cf89050f0e0e3c83b89150eda1de446c88492cca0ebc48082f3060224acacc86eb0b5e4b4c36686d9124e2444384840c86072434b1d83032af2163a181c8b100e62434330963b06f60e7c482892f0ece157c0aa8303123216c43c2804701ca0354480831b05f2601c97986c90da224ac49386931481198648686612c7624ba330c98f0abf2434509804700e622c448689e112560c0407280d5064601b4034963b125e0dec1a3839f22262414344838f124a4b641d743538dee1c0205fc06f00da01a47c684dd1f0d02e63b1855680e700e403980b9017e157c037806d00d625f4330867f06a6219c4b8941b2b261e6c3f24867817e00e4039897d0cfe1e362bf88fa8cff2624330c68f12d10d4e01c8073017e157c037806d00d60d4c33089712836564c3cd86828cc341dc514455f92fa1a244b4435386a6157c4e689808abf01cc2bf892486a71db4b83806f00d2116c1f0960912f102fe01c806f00da01ac03483530cfe564c05f855f08c224342bf89ee8abf02fc037806b00da0d4c05c867f2b2627348988a4f0d021bd401c806909ee157c33089ef1456289c22f872907c222ec44989c48cc301bc034876d0afe243449389212c3a117a2afc92b0afe28b205fc06f00d601b41a9867f2b261d7c4e6877b007201a4505892f1462299c22f846107c2219c27b806f00d615e40aa85130b7e287c33085a5147e02fc235855d0abe42d2330c5cb0bba02fc51f435380e625f205cc073007202e4a00877b1402249452f89e7149502e64be868d2e0d01ce4f280730172262210dc06b00d240b479a817d1e3d02e6b838a5501c6035434b88fb12f2185c10d895b0172475c0fe954f2ab1086e4c286d301ca035419188fb008e01bc035806907263c5c53197df11ca210c27b889308b60f848d440b9ae0e25b452a89790d2e2614369804711f622c432b80e701ca009c012837512be02e44c086310e42121c37b821b071e24c44b183310eca14cca2287730c2e01ac034822b068e18dc3c68891113a229c3308b3306a609dc8198f4a8173039406a832301c6005c24980b9027a0ea2249c6e527d5086e369876900de01a43c186f7043622ec39484f708b60f84acf84930a492956039803913ca25a434a898893cb01cc3bd898880e700e44b488fb14aa418c3b589850ef2236442488d11152298c4f2895b047e1bbc164827700e626041fc84ac93cb27944bc4a63808e01ac03482fd2fbe3d4a52ac9e5007229544b4806f00d2117c349897894ab2794b8383f912f1279e03780692d9927964f288fb13ce01bc0349707130a116c28f8a4b8b0a05524f3c6172bd2234444983e11da65c1c1fa896c93cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59e3c387831b2a059c3c28d8d10aa072a0b3c7870f0636543c28d8d02ce086e371924e82cf1e1c3c28d8d02ce17940e5c1cb1b15059e3c387bb0be2149c0aa85f51e0505563c381551afa1e0c6ca87851b1a059c10d839d0586363c17b85270f760bd41dd8efe85ef16ec23f86e328b616a48ea854703450bd63c385270f763b82161c0170f0e05546be821b13861e146c687831b2a166cbb281670ff616dc2e7421b8f0e1e146c685e51b1617746c781cb8af22b5a0b3c0170f0a1e1c6c681551afa1e0c6ca81671b32166c4e183990e121b7c1108d17186e1e746c9839b2eca092c13183191db650943a341678f0e1e146c681670436218c6c581b30395086e3c387850b7236320e5c5771b1d05563c387851b1a05546c781b38b6e177430689b50c1505563c381551b32161456b41558f0e0eac3c28d8d15ae05546c7835f02ce080476f837510c215e46c541678f0a1e1cb558d8c82ab1e1c3c18d950f0a36342db81552a6232c20aac7870f0a36342e887831b2a1c246cb86f50f160bf41d78121908e1ebc38040e7ae860702072c78523a103561f78830818b158c0904091802e052cb87406f822a534a036c12702e101aec4c8170808f0f9c7884017808e005c1bc877f002d01a630e9570807317743064027847e1bbcaa54017804e005c4c4878d12f625c2013c027002e292c47d40279312005e03595bd02aa292c01c806b012226bc3b780e701aa01b403485bf0f32005cacc8fa70dca1bc401380c513fa1a8450189ed2c1218641e9822b22264d7416180258922127481540178d9200e40358091135e1dbc037806d2db6059c503896105f6235c33988a30dea005c3708a032d7656b4500401781ca035418f806b00da01a400b802504861a84889416780721b9c36f89fd2c8a280a0aac90d00d701ac0aa81670aee059c03581550af224ba0b3d58502ce41dc48a40b981720d320d6c14f288a1d8cbfc419382b602120c8c14f288a1d8c2a9402781ce009c37286f1090d059e0358a4a81c7520c0cc406b80d6038c0acc6eb2921038e2df806b0a3e01bc0348027002e00943cc94832a9a090c4f3868d0e7a18c428a845b13ae031e1a180bf8a9a1d92035c04700d60dcc8a2806b80d6240c4df857f1165020e7bb910f227209b47c4406b810602fc071897b125624bc48a89610ece1dbc46888d7119e228c3d7882900d6177448c853502b21bd40b38925008e0e540634167808e01bc03686830c2a0e54254890482b32584467882911ae228c46888790ede25ec48a8159139a249c365881b0ce6244417d85c123ee24020acc351124a4b7ca7896b880d725ec48a892b06a201b403589090f3a1bd40ac892525be424c2b0866482b3011c4e686890776293cad7861081c7011c2e585f711e9031ebf78904817f02fc07180830b7e1e6430986c9018e1044b19814f1289031e27b806b00d20f8422883f9018e518c1a38931031606047a440c780da01a45188a2d144e1dbc67b881310d102fe07180bf008e0354037806903f2181c302846108b60f8432290771462289c3b78779238e031a071c083008e15fc53583b901c5048e299937681c715fc0ad806d00d6038c09183471f86256a091c189206209ac4cc40e3808e16fc036806b00d23ce479d826705f63cdc4d38347058a5d244ab40bf8106011c037806b00d2506c05f8a3102b65d9c2df860d077e038c7a3855d1e81038e036806b0312038c1a38a3d12b61574135909281c710442288158817f506c2bf8a2d2ece258446b87af09ee144c3d48a0c810702fc041892b12c2235c3d788d30ede038c3b3804700da01a42df861309ee144c2f989110daa276c67b891905e6521422896fa81c72584468889300da01a400b80250b7e038c49081231ee208ac12195970f321b944934123877a011a071c06f00d216fc1fc8799291e117c3b186470691020e05f80e501aa01bc0368069010616fc3cc907712c2234446b88930f5e038c1fc86ef08be0c7c3238f7081c728b4364806f00da01a451380c707c2523c22d845f0ebe13dcbc787e4818f2714aa48a2b0dca265a05fc92f2b0a020e00b806b00d2024c2df879900de01b4012815b1276422c79e860704d209ac22d908301060fe4160824281230e6402340738ec6458a02fc5b928ed011e181807301ca038c10d84d92012011c4af826b04da3daa023c0e5043601cc07184d9201201b40358069008e3cec79c82671e6d011e072821b00e6038c26c858f201203540fe81b3035a1034181804700de01b4034805f018e3e047c38f4f1e163dac17f82f50122072c94687c1111e134405f86071dd9031e072821b00e6038c26c858f201203540fe81b3035a0bdc1bb88b100de01a426e82671f423d442b080c706a2092c1bd868f1f2228a2063c123039601a40378fa100e600e40b38191018e1f7c3f3837d1eee20543f4885b0326509c2c58fab2b6656ac3518f0903b23e4a26ec0e5043601cc07184d90b1e402445880d503fa06b420682f706ee011c03780691eea3dbc7a6856106020bfc17a82f90122072c09188eb06f60d4496084dd09a23dec3038f7891d701a40378f750d2e1a3cb5e89a314b6252c32e8f7e8b1f0c0c03980e501c601ac034903111d640242c7896984ce3c82475c189030609a481744d984360c0c45880e501c601ac1a3900909b2) (ReplayFast.packedGroup 6 0x137e4b681bb13264fac2cf86850cca171c38e86c9029e51c411584df07260bf41d78843112618ec1f0866e89bf333426f8aae92db19942cf81bb0d0a149c9f586c90072334c71b8e1505fa16d427e9687063a3bda332c1bb0662053c4b694708b3f06ec2e3859f0cca37522cfc1bb0b8e167c332c6651331167e2cf85e3037627fc4cc83a1134f142c38249a38b9a49424ccc5c7029e0644337916300ba272a4cbc14f2e59264e0dd8331073e5aa24c8c5c71c1a518c29b89a50a51263e6688ca1199a2624557459f8b8e1e74bb3860d04fa28ec37a84e903ca2824295812123ae264a0ddc1bb0b8e053c71687990b3e25c4b9d96f0906734d457f81e710650e0e6c78b051a7638841c1951d0cf125c64b893629313079c80886788b3f053c2e39163032219bc29d805d080e12d425f97670b3e06fa43dc87b080d261613c928686070c0c6be8393196126061a087e092e7053c4b941bb8b8e053c4b881bb2c8e5d1c2a9497d8ebe1d8c50d497b928a07c4077810d283d25c60ed965c837725c4a9f814f0b8e17842ee85e312f20e940f881412e0606ec109972a92f3053cb5889738ec63a6a4b8c5c72a7e09f613e879c92db54fc0a785c723ae08f411b95e507b5257e0d282d5042651c24add8171221255e0fd86128e0b170c3824883845e4cf417c849e81970e8438493b701961e741d185ef01b65cbc38a4017802e220a1edc01707b5047e00b811e86db005c1b64415802e10520eec01703b9071e00b81c6811f005c047427d802e09f21eac01707a9255600b89728f87005c3e1494b802e28da052c0170149002e00b800a85b7005c16d427b802e09ea101c0170405099600b826485df005c1774309802e0c224a2c017138124ee00b90669263005cb514381802e0e02229c01708a5020600b80808443005c1104305802e0c12497c017294901de00b80769257005ca954715802e1c52493c0172239249600b94529243005cbb9484f802e213a48cc0172ed9245600b97829223005cbb2490d802e5da2484c0172e51241600b910a897b005c25e4147802e051a481c0172e19142e00b850a8a23005c2884901802e5c0219cc0170671050600b814091f7005cadb48f5802e5a9a19fc017067d23ae00b94569187005c84248b3802e25523f5c0170fd522c600b94b4911f005c9ee4317802e0c5a42dc017286107c600b81f090ab005c9ce483f802e4c82188c0170621205600b91d8900f005c8ee40ef802e03ba3fbc017238100d600b80348fd3005c8dc47e7802e46f23e9c7090fa5032e384943d05161d849dc838d01961e723efc89f2d711f4e14582f50f391f0627e86d306021cbc3ddc8c511862124446982b0c011ea692896992a651e7e180836e85ff005c17f478d83ca184a3c5c62d2d111e268fb874c8eaf0bdca1e47558db21b4c70d474db0922ec2382c0172da519968fb93c5100d0936374870908fe09341748fd48c0b25fc31385f7a40e1a0a2f9c5bd2905173e1c78bb08b531b6cc25459b8db21b3470c458f8c2e1dc4941458b86ca5e6a2b1d3f90b511576374924e8a8f005cc1f82208a2b1d84199923b0ff91376313975a89b31b8caef407d80fa565a26bc03917625dd45ac44d58de202d4166449b8f5e1b4c24d872a89a34cf411782f900fb01f444d44b185d23f541af92ec85eb4ee417a87fc881b1c243ce43e78dbe189c3f7954123d612140199602877b11ac292437d86be1d921bbd68f100247ac2cc435fae3e018c9e14357a3d650ea181c391071e32f217fc5df04fa4b1a129c38f10a503c636a86d91c8500e6078803928f1055617b8764807303c42dc85390aa2016c01c8253058654ec0aa82ff0b56068417b979285ff005c2dc85390aa254ec1e7847f067e135cb0d42c38b720b0a17bc0172689094e00b85b90bca57443fb953b0a7215448c8805b079e094a161c0170bba254413e85d084a7343ca4041df8a721d92030c5e500c1072e38b89dc82bb13f406140f18f0a2f243c287831c6203c471986df27d503c63c281cb1ba205743ce80f10f0a1e0c718803905e60bf466786e5051650f43cc813d0d8618b425896ea81e31e1439180f11c56072c6e887831c621e243c583af108e1ebc397955d04a505763c281cb1ba21e0c71880390dea1c5c3848e2f1c660e7c17b40f18f0a1e0c7188039074203c42f093c281e303c4a48412182423d4a078c78503be0b0c71a877b002e1e140e58dd11c661e0c71886e5199e0bf44fb803905fe4b1c3ce8e1f0bc60e7c0778d3901e2057217fc7850f0638c437087170d350bde69c8c570f121d54180879f2d7105763c281cb1ba227d44f987830eae1d343c4878b075e2114423882d0f5e0d641ab872b0e5e057416e84d50fa6315c41f824b0e09077e00b8785058638d40e58dd10f0638c44fb80390eae1d343c587090dbe088462b839f074638bc69c80ef0496077c1ab82f327910b0e00b8785039637443c18e3113ee00e43a6878b058638cc38486df074603bc0ef82f30f590b0e00b8785039637443c18e3113ee00e43a6878b0ef2236442482c30dea1e740f180ef075e0bcc17e8ccf0dca0a2c09e943d0d8602b417ac62d2dd50b0e3a68785039637443c486730602315a0e5c3950071059e51c8a3282ab1e0c71c87831c4e15e4585403982aa07943c287871b1a059c6c785b70071)) (q (ReplayFast.packedGroup 6 0x49e3b0875f0a0a049cb8d49dd81b203b429649cba9e6491c29642db815e0b6a4e1c0af0aad270606d86b2937f578416544bd902a188c25e41958c4a02ba005c65b001606524ddc623014526d61c98b7a932316142bb8b24931f0fac0a34973862e1d2a4b8c033003e090a2b9c5370ae5255e51284ed124f14e42dc85f88fbb5eb43ee837090ff1fa43b2486d874e0e94287485789c21d92291c7e9124d143e287852301dd20ce3c7845c8fd7007c3f547dd865e0d9497281708fa71d7c31480af0aa51ece45a80ca8bef15ec2c38a98815f05442fb403b803602bc01d47ab8dd6029c11e82cc8f131d7c33b85728eaf5ff42a947118f2e1d12340c711083a1a023aac7f712ae03ba35dd32f0b3506a609481a88ceb19d4743857f167919d62c28577165110560b584148bef052401a45ab8daa276a2d4c5c30e0a18342f187f68b371f74b8e43af8a8224c21c1c7e901a9066e4e08bc882cb0cc40b2945f03361d5a181c3e1110d06ee2e097c481e317dca1040cb819642fc0dd40e3a9fa0a62065c1bb24be03c418181bb01960b0c07185b92b320cc42e996210b360d3438e89b509c62f343b48bb112e600e45e595f114f105d63b4952c81970c0c0dd80f1075e032cc0b92450ef614dc4c883310746257c598878b243214a4b6f84bb0add032e1d78303037603c419883a32c4205d42d480e312be0e3417380cb2cc649141c140cb8dbe032a2d4c30303760e8c0ba80f12c420e842df9483248a2664b31826307050ebe18181bb01e2566492285c50fa60ebcc0b877b0a6e0cc43b2923f2dbe151e9f39218875f0c0c1d181bb01e20c0c1d0924504c656642e287d32cc61c0c0ba83838cea2f22181c1bb24be0ebc3aa81bb01e2151c29c86bb10fe21842e981750b524d4c1818dd7188e3494b6e8cbd049608bc83e430381e206ec2a386bb10c216a43aa83af0f1221fc2e987b306060e0c37491d510ad16a6387868b0f565df21c1c0f10f12151c43f85a90eaa0ebc43085d30b7214e4181838310da586c2d545a9a6c61c2436f83a901b20b8cb858746870716a43d985b90072053c0d6964707c206341c189bf1066263c2da822f241d1ece0ba8d7d1b1e345c61b8cb115ae362c11782f903ce056c83485652101151e3c483af0eaa03c418187b312e206ec07898170ef6151c2e282d892e325c442b454781e20c0c3aa83af0f121ecc0dd92570e3a26d43cb854692e3171c0a789bb12e126fe6148a95131231523d9c769007235f46c78c371962363436d82f90b62476a3c4c1bb24be1e2217ac7090dbe0bd23c4c0f12c4206ec078877b0f12178c2df89992706184c1c283a88f27127c99e43af8eaa03c418181bb1baa36446698c5b075e497c69e43af85f20ebc3d9884504ee09e44168e412fe25cf471f475581e206ec3c9875492e7316454a857918a921fe2f481db1449215e5d889bf17111f062f793628f271c0c37595990b5e17145ce925f0a8f0c0c2a3876900722f3c5ac8b89178a5fc436c98148f131dec3ce87352ecd1d560788703179919d65e28bcf17122f445e38a7916b211ac0ad824b211d17e60a483e889af362c2bf8ad68377135c0dd8b0e81c71c0c071459f89e20f1a2cdc6c901e24e8cab7859f0b521f4c2cd459f81e21b24ab793a31c2a1b743678cd30fa6390226bc59f09ad173e02e87e881c7171c071459f8b3e03c40dd85bf29062c2c3a88b010eda566455795771529167e0dd8b068a3b1ba43e5430386061c0c2e741bb8376135e07889dd0b8e053ca4195990f320664374859e8963053c4b9916285eb12c417a41bb8ea206ec4f28bd4837703c40e6899881e303c485f89ca81e306ec0788bb089774a7ca3440f183762f4c0dd84d701e22f3442b8bcb16b20c0425d87930bf2239225dc3010ed200e43e089c30975135e0dd84d7139614743aa8bd30ea216fc4a0827d0bc619d42e582c317922f1c3cc8b5906021e243c985b307122f148fb86e316e2581c5e8478986621da401c91db14f2497c5c4815b17921d343c480130dca2f14b31808917a2206c235887f1e8621240c583b493cb15fc5e344d789ae06ec5d849e18a6e24c226bc1bb17a6272c92f89e50ef606ec26b451d83762f3226bc5cf179a2f2c4f087690da6135c28e85b1179127964e581bb0b9e27924f3c763291d27963a881bb24be2f4c4f0cb9d14f22d645c48bc706024f2433c48638b72218a4e5c9cb037627765ea8a790b0a2f2a4e6ce452b7e38da4e5c75103762f545e3857f14f1270e5e285c50f1127062d98bc481e303c43ae97c68eab1b249d18754937f2f2c53c8989178d26ee0f19641075126d65e585b5178926be2ab80b90a7a14ec11e82370069173ec2685cf1af9199606d80eb03f903c607887551c2906ee0dd83950cc9264e2f580ee92f7171ca3c85530a7a039a4b6d7dd1ead0a9e7fd9083054e426243dc18303023d8c7af84911ec9126624c849d893a1254248901c893b460c24e901e808f011c8308491093a3c5224cd021231e12648c246658cca053c43d96b088db17ac236487b8b8e1e6429c853d01ce12fc33740e781ce06fa332c14f0b3f171ca3c85530ab214f429d840710f6015c07344df8e3225ea0ddc5c70376264c2cf86850e3a137c6e98dcf0af22baa26fc1bb0b3e1a149f586c90072137c7218e3b1c361da42da86652d81) (q (ReplayFast.packedGroup 6 0x160453c4197a72e38fc29b876f0f062a0447b8a8314f616d430c96092392554c1f0822b1b1651a4b19898d0662065c90a4d91950215dc53e419782a2065a181cdd30eee0c0c5d0c23f2702275c2ecc65514665afa181c5870606032a091c6cd0c32048c8e483271c890c0e3b783030ef2234444983591ba615fc59787831b222e84443939707c20facaea89c50bb12e863bb8be91c762e82722c22b2d7d36466e987510f2215fc597876f17d218648e4822b1b210c0e6e985bf1f4e1dbc597857f1ba62ed41818bba9ba716142c3857f165e39141ac8dd31c862f2a6e9c0cb0ede1e0c6e98be7272e576caa985af2c265874b194dd38eee1e445fd8dd3174939162c28b2f1771390e11f83f90ca9390653e857b14f138fe36686cf162938ee3668dd38c3247241158594965f1ddc4bc45ab968a2c542d58b2e86b31dbc3bc88cf10520e3c194835903026062464cde9146a374a181c3032c11048e3bc88d10f061d9c30c96090246232271cc059217138de69a834a9c6b24143f0403f807e5bfa719c61f13a938c651983489c572ce427e8b1699df0be46774e2785f645b2710c4232dbd387e17d8cc080df26cc03784d4920b22dca9f83f3120936463bb837b242a15fc6c842cd859a56ec1674e1b87e6240a007d3b31212003a3f0d6ff029e1f8445b4e15af720eda709c4ff00cd37c62e182fe8bb3554c2ec8a2c9bab0ad43a341978eca4b84294856d082e065ca7c80349a832c7c20b8902932717b44c94d3faef210d47da43539a7e32841a98d4097eb0e3c5c24bdb8fd20a1c8064195aa3e3394a30819527c52f665ed8bd897832f040f38c008cab263417780490ec2004a16dd3810dde5d3cacd8655080a0b6a0b6c76302d925164a889449713147c5fa49bb8c3e26ea0b2cf6d02c926261c789888a8b1dac2a249a5934a5b42108c6cb042123ae1b588ea94bb1a4c52e4a3faa7e2e22504d53f147d2096369958c904716f4a3741918b8e0642222c4451241202641289208fab16ec41147cd822e20221c3c0310f990dae3118a08860f0e1c3ea413186d604c2055c773060d004605580109b9f585cc37400780a2001a6e3c6cb2ad907263c181c888e71da423945918b6616423d0c6e530610b7616e87a0814b60cc052427ba70209ea177d38105dd01a63b88068920b24145834d9989aa5b54b774d9797762a0c0f38bfa9b2b461c8c684312325364ebcf977102e52dfe5bf8391175536468bb8ba09b1b0e4c1c78aaa9b1729dc1c78a749b13362c6c48bb49b170e4c538857f16e935fe5d9839316e535f66be8d7f22ee36262bf8a769aff2b542bf8d7e9afb0e3c53a857f174134ee69d8bb29af32efc1c78baa9a770e3c5cf49578ec234ec48148038ec60d0c4014487924e121c075948b12ad03f63b180fd2f4135b600995e49abb0fec1f5898d169a24042a688c29ab7107c6abc5372dbd3556675948e807f00fc45b4d51927621fa6a7d53f035a2d34a224d3d9eda0cc4b96814913c134ee21186829a73103c4984d358ec6200e401816c90bf14e42ee885f2f413496aa98d6282db0ccc057816d1205345e2c08587048917f68db85fd1ea5343e30981e53031223e1d183a1111d33f6969876d0ede35442c28ac899d70fec1f580af0fd2458a0d9c1b31b6133663b388c725a622543a7876d0ede18d46a94cd7a90a16bc5078cd38aa233342ac4cd1883e333e29b852928d1333629d80ae9437286c5aa4b7b974e0e445bd4ccb99962e9a5c0cbad07222e02665c38f177532f6b5696ae827f04fcb3896749903052462fc53b102902a62e3814f0962064420881f92e9228943cc80a9260125162ee846f0f3a1c7c4a245d98bb6500c2ec8a0d090d316e0b9979f0a7a458a62cc537083e2c7c294834a82c309040b04c578bbe0eec3084b5f96be2d6a5edc5b117b52d7e2d98b5e98ab14342908910986f139cbbb4c29a8824b1a5fac5e32ecd29761fc966a818b43d4879900721de43c4062906e94471d8c52e8a2297df0fec02c855897c317b43ce4bdf8ede1dac6b640a7847a029c1674bddb02e256c06b81f511e9296e3b58a5a97a31d841998335179f22cca394bcd9576161467d49b5936a2eea5becb7d07222ea25e4cb5707262d4a5e2cb7d07262ef25cec0fd03b6522c1a54b9b8b8e2cca5c4c14f116e2dc61a58b4d87f60fac4814b33883e14dc2949462966300c42a096de963f1d8cb744b0786920d3c0a58902956b0244481834a83d707ac5ad46818a1e1d241dc83112eaa1a02535cda50afe2b7a533cb8b0b6a2e42531cbdf17fd297e20e85ee94b71db43b78d5494ab16cc2da8e9c907316dc41c49bf937e0b22527d5950195292e6a3842501da0972520c40507e600d251fc5c7029e5cfc0c885530a7a205251ec92728f128e651c8ccb0d9e335a51cc6d10dba386251bcbe10b662fda519c3f3066602ba518c10d2bc128b65fa85b317b928ae376924e9453150c40a4a27881e1fca50fca1f1c8e1b4466c4a25ad8a4c8cba44a1f8d961b5c66b4a1b87222d4a506c6650c2120e63af85dd10721742505d26d27ae1e72504c3f1306d281e52291a714071c642424a01879a351a4ffc76b2f7127f62f2941293ef1fa42a849f58c4614ec91c49f38dae1b5467148558c1a215430949ef825248ca4f6c6ef2df1279632886550ebe48da0cac6230329) (ReplayFast.packedGroup 6 0xbac1494ea18d821b0c04e82f69d3f13c49ef4e9d8ffe0c1c1a44e9b903e53541e696168c8b109432292209d2b47a498d41e9a1fa433c81381e91f8116b624085ac8017446c00549c580b2482c3b287c30c46090a224c44904d62712224d159089245ba743ce871f1610dc7c34e878876110c8a74e7d81b203a40ff4d4d8dee1caa5f2c65901951a9e9f39213078d10fe21f8435216d0c0e02d805d069d0a9e7e98fcd0d4e3e620c9d0bf1c8a16fc15383731a9a316c5f2948f0ab214ec1a38799060627940c98e7ba71239e689695a28327184c305915303250c0e2df8559068e0544a47853b0ebe39646a683730d3e1a846e7830329421ef49c48d93193239747848e3f2e493266220843b22e209b489547bd8b7e35343de843297cb0dcc2df8d4d17ca04bc25b8c99025e3964723911305ce0b1c0028e5d957e15f46784e59954e15f463e4e47877e5f2c273860c825f182c45a84f1025d2f962df843188621a82153ce451c760a9c5f28e47291e14ec9c48e57a25a3ed2723ce3b2f92560c7da46a586e63db4352440b954e31f4619840b02b642ea64cc5bf1932192c3cc4c9980ba0d1c2df8799096a4dfc4b58a34881731f42058c989c7f0e548e64d9382324fda0f9c6f32c52130a0c9c1f3077e4a8c26186f3058e0b9c8898aa718fa30cc0c98c6e9a9b273c106975f01711ef62df87990c8e02e41a183c70c8b13c430544318c8a1e62153ce3b1c8a0a9c21c8431093b464c7da843f230d10c61e6842509e25d9a153ce450b7e38ec3cc869f0d42238c7d386450c8e10c41a493d9242a0d3c903866d0666364c14c81511c7e02f424e8e53163a33a46a6815b054d10c63de84312afe3eca091c3ef0245391672285830aea2caa722cb3f0afa3a2251ec79d073a0e5451e4e4186e62404a3886a49c7f46548c786a722bd38ee4e7820d069d28f690384f1147a17ba718c9cf041a37a6baf8de7869a1d8c2aa47dd81da036c910953888733ed48c9843923190e5eac4832f072e1f721efc76107bd18a63b086290c563776057834a9a8b5264a6a879c9a4b056c63e4d0f98de11ac6434cdf967e056c6b54c81986e292652495a5078110c68c084311f5902ae30e86f701552efe62a8bbe921b5ad44864c55a17e304a5ffc3bb0c250b96172872097eb11bc5f9cc55121a184a5f6c6491c612f962df87990d42191c3228a5593ce0d224f8c6c927463392250c4a103c1245e2df877b0a6e518cb1984470a51243e7ce948123210436a3c810c8673249419c89d48af727c448b857b121d14c688186a7220d043608693e287b7295472b85b11cb908e62da85b317e504364a483ff0b8a1bb4b9f95c100aa0f6c11c80b701b60434246853097af37742bf8aec95e32bc42bf8de697971b34af54b7396e616cc5bb4b9f973e16cc5d140fb8eda03ec2d98bd6971b2e345d945198a3250acaf64bc7971616cc5c74bb7a53a02dc28d8612876735141d94ba197ea2e1a09fc689027d2e362d98bb696eb5aec6fc475babba1d6a597c9250ec929fe321876487bb0e1c0e396d903ba0f7401a4a398476090451ac7e90aa5283ea9d8a0e938b3ec47db86a71f290fb611f938122960d241f683fd120523ae07e87648f4b08dc48046d18f06186431a96350f4909ee13d9381047e1954a3a973f080a240a367c24b11010cf619e828706d70e3480a82d486b30dac40a88ea866f1044675823713ad0c0e37695912ff5065e9c0823f00f651d43b0833311660122091c16d0695008e0118123165e2a1a096c5bf00ca521c93583f50a2614ecbb381d70c264a8c90284c282472cbc091858500461d445ff41238afe008c3bb897917d9008e0118123165e29ca091cb2f0b0a008c09187511721048e2bf8b8c8047065c3b787670046048c19b835909621de4469812d010e1b3c3a983028d9f1b443678ab0825b04b472049b592922844b9a83ff19025fa2096c76f0ef2234c25887830ece0fe4a428a710da2554c2d7855128ce04b429d83031292232640a8a1086b30cdc0118a76866f2824091c023032e1dbc091877911a2224c1ac853724ae0cdc9cb883107c22714adf8751166d0cde258876f1cce0cda258c39314e10d660118b2f1c82065c0118123165e36243b78d910b7e29c436883370a26343a19bc77911a61d9c541960907c25214181ca7f13b629ea091c023032e2ab457a96451525008e0cb876f0f061ddc2bf85870b0a008c0918359060616fc4648887010e28d451c84b10e9a0cdc0cd92d29193065c2bf85870b0a008c091835906061ddc46484b1178d23260cb857f0b0e1614011812306b20c0c3b7877911a61d9c50983f9291e5214096853b119236245ba86d1128e2f9440a89db14222f5a464c77709610c0e3c18303010e337c4648d8f03322f2a464c3f9146a38342d7955307262de2181cda503322f9a091c0230b0a161c2bf81230ea21ddc4bc8bb4824723242e38bb88047008c3a8877712f215fc5f4877700461dbc09140238eee25e418185850b0e15fc0cb8be701961e0c9cb8e67004626d4b098d2480471dbc3bc88d10f0658241f096330b5e008c5bc43038b0a15fc3bb830312f21d445da43039bd2495c5dc41978eee065c5d0819706062cbc3b7877702462a0a6e9c40f163d065e3bb8197047e4e0432a83f3080a240cb5f419786062cbc6c881971502)))) (q (q (ReplayFast.packedGroup 6 0x4e54be28d93237e0c1c10f838d0862350c5878e2919b6056c1e54431807234dc26b87db25a50e5e005837902b21a84312823b0ca61e5c5ff4307872e08a208fc229023e1a0a0b3c00b018200cc1bc81670476087410b86a1060e4dfc6a396d10e1a22d2183c00b06f20c1c0b3c00b01820de40b384310c8a4dfc386c4b523860562322c16700160304019801d1c821534199963c886303041998167001600cc00e8e41086222d4b68863d8a9a58aa218c00b018200cc00e8e4102ce153c1bc843082cf0304019800b06f2059c0ac8e790b7e4e2421fc43f1169059e060801d00160de4350869f1b9e284425680bd02ce18f410f86710866364c2fb8c990b0e3c24937463d80160de4ac880c100661a84256869f1b9e18f41998229072e4e2440f87bd14790e5e71f86828183002c35283970182191402e87e9068e1c32377cb0d15fe13f4582464580161a944c68a410195030600583970d4a0de4060805d068e1fa437740c180160e5c32286a5131a196c06096d1116a1cc4057803522c61004293473180160e5c32280c12da222d41b9826106f20fbc29385bf1c8e1e02060c00b072e19141b980c1003e05441a6876114961fca060c00b0d4a196c4c683970c8a0de43988373121200d449d83cd07de1fcc45a834d096e149c2a78e470f321e0417380c1058e1fbe36386f28f03444c2fb4731872e002c1f984050d4a02bc3f4870d86f21bbe8b181588c8b1a941bc86a1080a19241f980af1c81063e0c7815104050e5e00583970d4a191432dc7630a761966057834c8c8b002c1bc948f02b1155e0a883431aa10e5e0058379060f0d1c2ac81938b7e05620b3c3ab03262efa093c241022f1fa42aa400b9c76002a078c303013a0f3c640400d90762cf427d8b1280170034005958906920d3c3b18761022e1b7ca41949129fe153c85f84ad01e21a746ee40f18dbe1c1c078411780160d243b19589001a045ca1f91a3019653fc3774117869e42fc350983317da12b2005c00d022e1b7ca41812700ba15242a7959d2e5a0d2cc118761066a0ccc481877f12560fcc3f787d70d3a002ca894127822e003436f949102ce1fc40938edd0e0e5cf40a8865b2171059e08b800d0dbe5244b1083070efe3b740a8814902ce0e6439d82f70e1a0e5c11d87fd072a0a4a1cbc69d21725cf20b3d6210dbe52441838709286d045e006839902ce155c02e83970e76045c3c095c5289605621cbc1670f020e5c006455782ce0e6400687f10c8a0e5c39d821312e20564a2585bf24ea155c0a890b905ee3b4c06586590bee364cb7d46458f02059e006877f0d421b840b3451985ce11c452243978dca059ea488158801b0e5cac4834f001a1cec1a48519146642fc06581670b7e1e640a8833319020fbc37983cd0ec21d8ca7f86450ddf449c2fb46458e62619a28cc16714aa0e5e00683970e761bbc0b3864500ba045c02e85bf2b8a4ffc5db85188c8b059c1cb92750dde16fca47875f0a761dfca48954d0c8a351c21480cb0cb217dc39f96fa8c8b5534398869d27061a0c21fc6450c250c4e79f843f06251466374956f0a310e5e37781670b7e553400683968eb3126473946ef801a1bbc02e83990e76045c00686ef00ba4ffc12183450a9a4822377c1670b7e00342ab8149291e14ec1cc873b102a1bba39dcf6d01191bbea47853b0ebe1dfc2df879907324b1493a8d470852395c065421184f20842189d14d1e810c1e39d87412d363a541e04167a17e0562093cedd1bba05441a2823b024e27d40b34127824e48e43f4875904bb037ca7a41679e1a32020acce4502cd045e11d83f31901003608b958906923a74199800d04c205642df8fa70d3650fc893885a82b342fc34f80271bb9003608b834f02a23a741a4800d0f2e1bbc37887632b1242fc2a886a112d6289a006c34906664854bb0800d060e0b22006c34f02a20c4cc16800d23ed045e08b8159022e097411f869b0f02524416092712df6216e06585f78bee396208bc2371dae0c54375951303aa39f491081ff10b6045c165934b0e8d3b5e12e823f0d363776a1f85a79c8a032a12ec25d046e08f404e8c81079e169a640c9031bb9169e11b823d013a1fa42aa8237047a0274259c149068a354212ec23d046e0974259911b0dd6544c3f4800b292207543758e7d244207fc42d811705961d1c18386668967097411e8237047e12cc2d386f112d65efc3f48c8122c60d144614c8184ba12cc2d3823d047e1bc420383cd0a4e1dfc500c6a10f6520ee27c84ff1635169ea48823d047e1dfc3508c810b4e5674b96834b10761fcc1658097081d169e11e8237047e169c3f3c54f07de545405744b384ba08f411b823f09661e5c1e081d51402155c0a483450efe523c35086a707321f9a2abd5270aad28168b08a04940308f411b81ff01a627da259d491047a08dc259823f0efe132635084c7893a032a259c5270b8a5d644fb425d847a08dc11f831505820c3495b8ed72922132425984c72b3a0d2c12e876114021fca263c2c1047a08fc2a784c70b4f101c1e687b28967149c2d397c909660fbca8a98391bb9132695b84c91db63b72722d6511c893b6e29380cb1db622d276ed5270aa93b6e0a483450d4d13262e284c89daf0c5411f877f0d413b4e903881f0d8d3b46b9e8a450d393b3685c8ea09d97481c33691ca85d7) (q (ReplayFast.packedGroup 6 0xd2216ec31502461a7c02b852701820b741988333048e032c05785cf079a127216ec315000605440a4812300ae0d2416e8303046e4f9c7284303ac9225c421342dd862a048c34f81ff8a4e1eca091c05700064b5418a81ff069e0d2c19a81230fe60b7413d95110aad0b761a5852701961274181896b081d048e1a5834f01821a8413d82412a22048a0ffc0570006030418a852702a2052469e81ff068a2784719896b099107fe0a8982d00ae4b5429380c106920ccc0ff86a1098e449c057840712de027424c41ff86920ccc06081e9084624dc05741e98292355c06041938a4e10e2004c79b001215ca091c903066a0024091400380ae000c91083c080070c5429380570182064c1a7834b06660b7411f823d03fe1a840658c81098e479cb7d81e90005131e21187f285bb015c1a58335069e1cec263869f0aae25c421382dc8aaf2054ba787972e7d131e02b834b066a0d3c06085270aae1fcc2118531102a131a2abc34b066a0d3c06086a10482205493a812326760f020c9c05703fe064c1a2833302920c542938057018202bc2ab869f0b9e0f340c784c68b9f05246ab45578a6e38820c9c14902a20c5402b80c10692155c11f86a103fe27848f396fb032507fe06980dd03fe0f022abc0570692052406085370e76271216ed5c505b90c561cc83148a630c0c20743158a620c6406083150e76256a298c39900ae0f040ea81ff01a6030428185310606155c6e9834a8aaf14dc0a485291a721672298c0c100ae0f040ea850324424ab429b85510ada1e5c3cd87468a074d1c9a7443d887a11042219172887b3e9421e8f9e89f3184c30681190e7e139c29540578182495c02b44e9846a032a26bce79019510fe6878c9a80af0ee402b4435a42e14a21d7d50110e1061629890e480af015c0c283472b1603021cbc7652d1228a2189d2c709d230a20bcc17906250c1e3138372830b030429b805706820c1c53f805701820d1ca344179830a4cfc0bc839686e755ec1d78034830b05ec0c28372872f3ca47964373a09210d48254185830a05fc81c843520750c1e02b80c106820d1c1838d6d28d10c1eae2946885bb1a742938be4846b08d4220843d1fa108d67e084432349080e2358bca80af015c02dc7510181015e02b8a1100b504be075928a80b7016c1a680570d4a200a02dc057040617144c680c10a6e016c1bc83e106861a94b1086a113c247dc2819113019604bc54f8aa7151a58b4550420380ae030429b883083d307a427c84ff18d907a664784fb18cd048e4ab84230f3615ca02bc3730182048c1a68b1f06660cd43b0876328e21a941bc94790aa615548f587970102103c1e694af0196015c16787d705320eec96496e32e2e07a410a8d1704063c2455f85831a01080e0c58a8a83d304bc68b8aa68247048c73e83430d4a030429b898d02a22cbc0f441f98aa21e5c32941e982a2263406083430d4a0de41b989e10d3a098c88983790327032c0b3c12f154e160454e412386861a941bc80c10a6e26340a88167017a0ad414f80db1262048c16d80cb116a52fc213416782a22634060853725c20d0c35283791262048c0b389bb0ec9059e29b850322260eac0c985270196059c45a93250aa1059e2dc854f02ce076c16a41938a6e4b840c9859d0aa1064e29b87110f3615b20b3c12f153e2a5c1f181e8825f161c2c18c9082471a7c34e954d0a9e059a060d0bf0182002c09781932a7e053c0914193832604bc060800b068e05640fc94951449064e0c8800a825f03040058a090b8e25ac9bf814f0322173c2a9404380860ab494687c70469049e7248e1d09fa38f2060c00b116e002c06083470cdd03060d6800b9c62080c093805d00160d1c060812f0aa614ecb10954d080d04be00583790325049e06083070b7e080c0938397025e0b721cbc203060e275c2a6800b0686054406085bf131a049c352837906e60e5caa68e47019617dc88988c304c10c1e005837902b1080e0058203068e1044183424984923d22183c00b04060d1c09380c10aaa1d7cab38ddc8407049c060800b0d4a0de40b381590b7e523c29d80cb02b239ec21f412780161a941018347024e0c1a218d621080d049e11d8649024d0c1e0058203068203043528379060e10c4acc80c104060c1cb1095c48863017434e85c50a925efc46143078016080c1a383790d3a15640058203068e16fc2aa80c10ebe1c3c51e92990d050b76aa680ca84070b744c680c100161a94101840507e60e5c01a42dd80161a9406081670407080c0654167860e059a134c26905b9080e4c680c100161a941bc820302b2275c0a883430a9a05642df954d11861a721cbd621003a00cc9bf8e410a9e553210fcaa71a4a30ca101c0c10406087c183c6e70c4a194a10fc203003a030400580331c820ccc1bc821f0a964e0c2198e9f0849087eb15869c8407002c1bc86a50182059c34e865b131a155c2aa41678dce194c3b086230cb103060608167060e087c101816700160dcc06083790196566c1ff91a3143e0564161819b072a10c45ea421f840603041998033003a002c1bc86a10d3e08ec31e8e408407059c060821f04060c1e11d80ca8407002c017801d0d4a080c065421f82ce002c1b980c1005e05cc1998033003a0de4350869f0476373c5088625095a52843298a1f0f2e52142a8819b072e) (ReplayFast.packedGroup 6 0x300a524c2010ed2365c7714a47a7022492150c2a1056a184a31ec8530c79290e3c387831b911fc642d87f094833b1c4dc8ec0947b5dec9648335248128ce3b49304945f2ba45a88abf15a62bf44a68b4e81d730a42ef80ea94532fc42bc8c02944f0e3c5d746b58d6a08a2512d2f31705287e57e8def0af237fa3f0ceaf1d1e15e45a340cfaa661f840674a159b962d447088d7b1d32262475b4a0587f6017a3d0c2e90d821b0c316848483b7076c0d346dd8dba1b5c73a412b825600d2168d09b223244cc7cd90e5219205fc16893e528a906be198947128be06bc0f640538f42014c0f647d7a74a1e720bdca47208a3d6c0bd906c8ddf3ab436c8e60801b003437743cf8e62275207ec7630fae0f3c07e848514ca03ae0759362870705441c180ae94031d0421949f783de2ac24e3d6eb0f39115622a855092471d9c4e389fb272e0c0c50788c7112a18d4491858514852686517857f125926768db872913421bdc4ce473b8292054401a83d10e7527d6a3c8439887202ba4f0c2f7006a262c35f86c50e360a4a4e6c1e716f1201ea9d880693770e2cc00499b8f0e1e145d149959d5a1b5c67c4587a5a61dac2c38581303d22fe45f961092af1e143c38da30aee36aa49ccd650b0a2b3a49bd2d32aa61dac68f45f98a7216e40a785f89233296c4828d8906064b4c45f8b8c920b1e143c38add0afe368a479c53711870d0c0a4815102a922fe5b98ea5146d17f665e8a5b0cea1134369877911ae233c46c87af105221242fe961f15e21e1467e45fd8bfa33f43c28787079a2b7465a8d051b5517f6c1a88bf0b622ddc2fe8bf6917f2f9c5c8867915010bd638482f50f390b7619486172b4104d609a82dc916f32ec55f898919e121c65e1885b83ce300a42cd5d9294d120e4e685870905147e28f85bf0f0120ee36c86db197d089e1b5822705a9207e3b4981c85ab588c14a82d4900f0bdc0ef429581d20a5480a47f5abea0f6a3f8cf5305fa23ca3f0c393117d1f6e5a680b8855f1e5c1578552883f107c58f98048f8f19d44348cbc8f7f362467e46598c4e52c4890867c8c1f12d437944e58ebe25f434184f10cca139430744c7898e2d421d7c52b0f0107d60fa8d130da63422124c3af04923cc2322c6590c891ef636d86d319fd1e2629086128f03075c0fe86128e7f0544264473b82a227da09ac1350da62ae2398c4051c351c369f392132d4902ee05d80e68cdf43dc0c090ac846308c483840bb8176035c0d5465987220e4c6c3464599760e3c664463d93723b121efc76307bd093e316824f06e5128e27e84a28bcf60bc16445ad942a266c4ca42eb8dc64f2c17586be8b431fd41f441279cc6049a2b9c4ad0dc224243eb40f186961d843b185531dba1e5c07887d68a2716dcae842078a261b8c10345038daa1b4c73544c98fd23552263cd7b02b63a62260c8590daa1b645a244bd83a6140a258c3311206093c207449d8ed2570a24cc4b114ed120e5a395bf166d11f6acb94c91d8911d64888c3708ea130a234c911173a179c2d64449967615dc59344398906249a155c719055510863c287871b69103e3b0837312050f5e3c287871b590f363c287871b650f0676396a11d810dce23e93ca86b31e241b943159f6a43dc0bf90ac860f107431391a086070c0c36b86d50da63382181c3031a0e1b7473443038db21b6c67342dd826a2af20fac6d70db63b020f7c57f0b0a392a09ac6d70db62d12060d26d282e116a03dc7610e321e7427686c680b70d24ac48d41000738c40014057aebe273c6f3401fa2fa455c133912e801f4f9c2b74003801e000c02b978c801f000c06092550006015c060805b003e003c11f807b22964e0440396cb160d007e88d8bdc801f015c3bf80032a7e000c02b899700ae000c02d801f05ba003c181401f960e08dc11e8ab4801f015c00181ef03ea032c02d80330062007c1838965001e246409a901901da0a6a183c6a10a4e171c0a783d708710c0e02b83c085bb016c00180572dfe0b049f541f39d6232341258d6680b7016c00180571209016e00180570fc1000e02d80570efe000a0f4c939060d064e29b8149241627144a4824280070e64001412f8f7e2eba07fc44908d1000e0018057018217149d080ff032604bc34f948103e607a41a58531268507a6060812f290217149d0815102920d640f484271ca208dc3ee41e98b8a0fbc4b8842103d2503c056813483e717140c980c1069e0d2450881510a6205b42108a4903d3130426186f10dc607cc967412f884604ba0c9cf6d03260232097c62902da275207fc00300ae03fc78681e91c6d03fe2e293a1018214dc07f920b025e1a843f9834b13aa0544314824303271bc4a8a412fa8da0d1471940ff8692284435087f28007015c3bf80c1000603fcace9589062a149c02b812f065e4f9c29b89d50292482c3e185a11ca2026c04e896b0d4260149f88235140904be18a852700065624060812f2b3a1a7c45a81490196250425e412f8182000c18a832f0a4e38cc500400380ae1dfc0014123ae2e109c097856c80070c54293805702461a7c001834f2e5a0d2c12383350aae032c0c985310939064e02b80032e5a048c123834f062a1a7c1a583350aae064c0654003862a048c34f800300ae03040a8814905ba009ca88892506060d14519818e86071a7c0139511072e))) (q (ReplayFast.packedGroup 6 0x23400185bf165652443c486f313a607ecb7d840b16d107ee42a825503f60c7a205ca1b13e103e616186a5003e255c4b894910816073436f8023091603e45f18b8317862da428f8b891156304c17c80d920121b02205c01912ae007c35285bf00b2479c18e869908162cac3c496fb12322da2205c6a50d320c7400c8957003e25c48f380592f3e032c4e784292df6102c011944b080e2dc24abc01f06911a9600f80190d4a000c046834904761cfa385ccb91a165fc465546a591c6007c01286a50dce51340118be317862da45c195e318260be436097370d6a09e45d746b58d6a4572360d1690d6b11ac5fc46a58586157618e802314862f8c5e18c1516d20c047798bf90b662892012c6e12921007e00c895714520dec001801f004a1574352948507d6121a352c6df2add0096b10837b00061a941a3898d02a21ad401285079516302c5b48c032aa215e47498e97267a141c44846b582a20dec1a3898d00061a9401283d784c61a4c1aeccbd045e0a4e14985850aee2aca149cab70afe33b2131c2630b0a15dc54c426398e615fc54e40258dbe1c24a4182f70d7e1b042a7839b052600cc242835d27821c2a00fc01f00320dec17680030d4a0d1caae83f50b8a0e0c2a8927d2019007e4ab801906f60d1c17686a5003e26340a885f92ade1bcc21c82f70d69007e00c89570d320d1c514979f003e2da460a8c0b2aa20bec1178b1d2782448a00fc01902a2255c1818efb0d320d1c514837b0006296c5a883d70cea24143bc88d111262d941178b7319fa2df441283e117024f048fd80d90226098c22c801f2f5e00944fb4b81931a000c4e9845f00661c325b2c3030fea32625a8c3031697286c4828cfd16c216c4a1c417fa1b2421c0bf8f7c87af0c0c5bd961307ae33f2514ca2906f6000c1dd88aa94530dec0018b2b14512cb610f8c27188a09e484d4a298032255c1bd86a5068e5e7c34c8003131a05442df873f034600cc3c489d314522da45c18b1d95162c741178c0a963b421c0c18f7c94530f841818a2916f629645be4a2994b60f8418189f1120a1de4468889319b22dccaa48a2c93e30c0c4f84789a5621e248fd49f187c2241466c8b73145a58b45b2495780320d1c1bd800312ae26d452e83f9095a27c45148c551322298c589cc15181e187437b8321195a34042508ce886430bec37b872b117622f445488a106425aec6914a63992215e463e4a2994b628a45c08b7d16fe286c3bc86f711ae11dc45187af2d76019c65184fd194928a6a4282119b6233f451b8b73173e298c10883da92af00641bd80030d4a0d1c4c6815129221cfc49286e124fa08a4176c2ed04c519ce52d89570ce527ce4f986d70daa328c2a28cb2940724945e7498585f24a1a45fc6e72add1fee0118d331c163844b5d8e0e8f7b008c5e186b197062da417c8baf17322614609458f884237d47028c53199234cc7058def1b0e384429a87690b1d07d6b1381f50842113460587690f2a1ec46078b69175e5fc45cc458f845e163a2c0c5810f7919ce2268303117e4b4a067c6dd019e07846f2456397f2304c40d8bf08aaf084c766447785f619ca00cc01928f2155a0d1c5dd289a158c1ce86f3034611dc3fd89108ac7158c35885d08ac716dc2ee839d0ac5264658e8b51154e2d2c5698b3f0eab1bdc30e84a08033006406980dd2a6e091c0fe91fb06f6411c47b46dd8dba33a436a8d128aaf0d2c1bd8003069a08ac3aa8a03186e58842ab8693114f28a454546939cce32f40f795f5132107be34995971122229c0f78adf156e2c4ca9e8b2c83df07bc2bf8ced1b4a54f473b46939d0a15fc59d450790521a4c6b08ea31b6a3a0419487730a0d1a4e45386932a7a5a4a349c5791b51155e11d82410d261fa45838556986f0d2c1bd800300ca280c1a5837b13e2000c3aa834d045630dc3fa8c990fea36c40978c551816186424e4c3786960dec001834d047609041fc81169407557417a834d06960decaae80030eaa2ffc1158c37042625c434c8c6d0f2e280c027805d13a5280e17b8a02993332f448295f516fa33f2636c3030fea15641f08c6d025e108490787e098db296c3e347f5ac2a1fd4b094c3786960dec00180a507f21552614c7850f0e30ea5ffc39b299d1d562df827d0bc2178c1cd875481f30dec065869d041a10a47da80f92b8a56025fbc45b22221e025f6c98d1ab5289e5138bc297cb0e2c33e4bd58a7251e4a9d962b015d26564dd8800929b290c5e18c1518161da45128bc716e62e7c4a68c128f7b1ef44ca4bcb8f0a1e1c56e4ba38a1648025cec28b06d5294e52986cd29b91ba666f8e8888fb1ec423943c188fa0f0207cc6e901f248149ef848c96ef10844658897181e524c6054207840e01925b8d18d230e34fc6ca42078b820fd40968bb7040d22de45b8cc881d7512c0754b47a4fa2cd61748ace961f19945874645951619145128bc09657512c0964b0f870a400a477c5c111dd2c1e2c581db02712bf6b7086b295e314dc5b8855481e34ff40784acf8e121f5a2c7c3290b1d2afe3c287871b01033e06787010f0e32ea55cc6c50d7e1c6ca674927890e262c4934951907225440ee4a039d42280c3624ab58606483c6054a7f8a864902322c645260929565a88b1d16962cac59a8b3f169e14d42e682be916f32b445b8d0094972e645f88baf1312) (q (ReplayFast.packedGroup 6 0x1cfc3c48033066608dc0398255058e0a043fb8afd2ecd095618683bf049f1fdc309400ba70209ec721823f00161762012c0250005084611f89f9095907ee11f91a30d3e0dec1f641f98db21b4c6a5418f8db21b4c05b85451cd9007e00c86e52ade007a088c37b00e7004c1a482371901007e00c801f0dca5244039807b0fc103e66d48dbd0af22ba203dcbaf173210841948bf916d22fc4607853508fa5fc2039c01900f601ca03ec07d0b0a3642064c5850aee2b6a05bc6d910d501f66c8857f17cd01ee372949100f62e442c28577159101ee52d807b00fa16142bb8adb0a8a2faa03eca6b0a8a2ff203dc07b0aee2d7203dc76718fe30f46398c8b2bd21e1429a82dc80e7006400f86e5292232f202fc709004b0e6c1ce850f286d007e721823f00160dec00f834880330064012805f0006023403e807300f602da05cc0b91ab21dc46bb40b98ee61dd474940b7ac4205b440183210faa036406b811080f70ccc3b0851505d64d4434c840c80e700641998073031e0a6401280f900be0234001876326a60cd42e985b92ade2d340b980b907d21bcc1a18efb090e1204234839d063223d40878f71184e087c1e5407381f201f403980250a0d01ce02f8019066648ec03d80250a2a1a6407c807d011a000c3b19353016e24444e58073068a032409a40f980be006407c808d00062d34a42418f80be02340018025003204c619985d30b7210e43ed40f981f201f401283d682231f74b5b40f980be0064199923b00f6009428a83030d3201f404680030ec64d4c5a580b71396244403983450193449c08897ea816f006402f8003011a2d343b183430aa901f602f808d000600643b183331aa901ce19a8763069e26044b887e327d1017e00c802500be01f40398763016e16ec3ea975702d902de0118c0b0ed22884226962717062ddc1178b6880e7017c0e68019004a01f40118699063a0ccc14c876326a60dec03983452fd65e7c5968c1280fb017c00c83330ec2093c175809d02d9017e02f81fb00321d8c19a876100fa168404e833313e901f602f80190a2a009433981f480bf009402f802318162f0c5b48b8304aa0be4117807d175d017e1bd80250032145434c831d066648ec3b1935322c6017c1a28efb02a2032cbf5800512ba132202fc37b004a006428a8699063a1d8c9a99163068a5fac2fb402580320cd41998025000602345e888b3031e090440a839b073a017c4718a2b09625adc06d80b708e9017e02f80f903f2063caf38019004a02341a08131073a0e6c19a8815068a000c19988b317a21d8c3ee872113961e742f780c90f2e191c1f497af08b1032600187610f3219342cb83df089e03244c8875880bf03e400c8025000602345e881f9031e0d1419a83331166339402f821083f3063c0788018831f006419a802500060ccc04688b30ec21d8c0fc413594c62a9a07cc019066a00940018333011a22cc4f340258032009407c834504820434c1984b081f31bb419a83330ec21d8c327865308060fc41fb89091206484c34f809901ba431ca1787c0804b006401280f9026a008c0c786e7066a1d84ab7832d12b2578c40a873107be3a6ca4c879c826b006407c80f1868a0d0407840f9804a006407c80230ec204d40c7c02316d2102c12a40f9866a0ccc3b087630a2a468c256857307fa1a7a012c019066a03e41a280250046256440a80fd8b7e5cfa07cc0190ec203f401180f9026b256437387310ca503e607c801881fb1d8437080fd095903e619a83330ec6007c01189591aaa1cc434f818e803f60cc39884ac80330c7cb10831f026a007c00c834900b2023400180f902922ffc1478971048608743fe84870916104c5458c032aa215e47298da91d2e09e435a4413803e04d41a48003011a006402c831f02920a3c4b880f917fe090c10e87fd090e08ac349440d89565ebc253845888171b74589431f803e04d41a4808d000603e400c87dd08160c7c4da83f512e21a64190842d0a2e117218fc019003e04d41a4840b01f21f7400189cb063e25c434c842d1065102e958982486431f74488431f826a007c1a4801902920164046823b124a21fa108c6751696296c1088b7d16fe1bdc23b8292851f08ec50141a38642383a09ac0f9026a068a126c20130a6087c83741358032007c07c81350bf20c7c45f953b02a20524226802314b6093438486df081a10e417b87fd2c36155c2f4828f0a1e1d1c179840b0826584496987871dce30d46c2822f195d104e52d844d0ef2234446c889310920edcc298d972f724cf44e68a708817102c41d8df70aee37aa205c44d0f590c7e18e831f0d32102c50a88b71c4e2da2205c31d0bf21134011847f0606102cb088f010f7d102e7808cfd22da104c09d431f863a54ec0a4831f0046290c7388a15116e102c3ea88c888172f0cb0a864505fa3bca18fd53b087208ec8d184ad07f21a7a12ac023182504d609a80f92c420bd40fdc02303472f0c5258a8a826b03e400f80192f3e08040d18699149219bc5e581350bfa163cb138644834700640d18a11129208ec1c141a38032007c07c815907f205242ae862130661b842568ab91316205207cc01f0d4a03e4001808d0692084c0fd85dd2f22068a0fdc01f01f2023400181fb2f222e242f08311129507ee35286990032007c07c834900b2090c10e897124ea) (ReplayFast.packedGroup 6 0x5a8437b822b003e35da0c7c8632c4d05b600c81a3027603ac025816d16d104ee0258bc30096068c00c813b031e07ee11f8e430d3e0b6a0c7c3010ea22184b0a8503144e300c2108c0b17c613f4389413b96d2012e0d180190046084402580eb02d9012e108804b004600640fd91bb0ea204ec147818f1aea352c6b8876b12cd063e3b795530ef254640c7428f90c60f320c7c8d52fe2063c75c421196ce012e01181a300320234147804b02db084434c86e50a6e17149cb837b26a638eca8a96fb224e08f411b82b71902103c3c5404b82da0a3c0468023034600640fd86990632584401186e50a6e218c9a98abf063e34ec6658bb9174213f43b78cf7177a0bccafa822b0096204a18fc3190ece231c46989612bd234ba0b6c28f011a008c0d1801902da084434c831f0a6e4e5c1bd820126a638ec87b91271b2e134cbdc431f86021e443698bdf0f5907ee0fd81a282db0a3c180808d00461d9c0d180190a6e218c9a981fb063e1a6419083571742601c0b68d1886af0c043b78cf706ae554c69d838f09fa2e921abc7850f0e3bbc1258dae86431b5436988cd1cca15146a4428f96ae023401181a3051e084434c837b0402614c87b428f811a2d6c36a81eb061a1d9c00c8863051e1e1caa988c72c4a30ba18cc6d50da6377a186c38f16a907d636a886a834707d40118c1503ea008c7388b69061a382c0d18cc8861b07d401186b083eb0234186801910c603c40fa430d811a113400c8767061a2d9c18c84a5079a0d5c19088c7172e587c3b78779119e236441488492cca1c2a1abc019063202349cb80f10b02032a18cc08d061a1d9c226813b06320c84463878717590c8646995e918190c6600c80f106050c3600c8861061a023418e844d0032266c19083570632587c9cb80f106f61a7426d43578642023400c86d3272e03c42414321811a0c344cd844d00320c7c4f9831981e20c6218fc3db178e1514c1a43198ece231c4698961061f4b4c3a7876b17be12741178ca8861b0064430808d061a0c3c0f5430d861a0c3e0468019272e03c41bd820130a61a7487b430d889a02345a986d7051e1e1c5ab87670dae22bc45d91b72aa630b427e8c2a81e314dc3109833079e1d9407884ac851f60d461d816d8f0a24da046c75100330064046816d149a1c3cacc81e304aa0ea4c11802484ab1bac06c830f05d226fc16584b90e8d05b612a816d114d09560b682550632289a12ac019011a05b48e282550016302cbb18baf011a47141868307051d0c6600c85bf000625645fa430d8a7220e4475430797f216cc5f1428f97320064046825506520a3c3ba8bf0851f290c3b488c7112a237c2df86d1182502e638b80b90a3256b212ad1c50c4e1b9438b980112fe5134031835682db023400c816d00f903260648a6a82db16fca4886e50046000c5fa88f70afe251a0b0ca4523961a2417391f0825f1c5c313830c81fb1a34afe40b99d961a82046c019011a2934387936f03c602e4001839b0d1a1a0205cc28f011a00649b78921149a078c1c583a901da0b8c05c85ef0ba60decba6824d2fd63dc4a3c868d139d02e60468019149a16fc0f183a905c603b406c838b26de2484387828f06f6147c4be808b16d23dc44b8821324161f0ca818034811b0a3c05c8a43025e006473880fd02da0eac001808d02c20c643f09627026a55445df8619045e12720b6c0fd01720a3c18e837b0402285445b8a2f02da0bec43890e682db32446198c4518fa2624629412d8a4e049cb7340fd803216fc12a80b9051e03f409641318dea1c7c0778a6d14d226a44f496c314ad04b693e885f16d20c741bd894d025a1a8460a916d02620bec65d4131982a45b4180816c81fb006442f846f0172187c098879d17ca0e2c3448683084a0f1c07e834311c61572098c6f5051e2da40988c1482db332470782fb2ae504c65e18b830e025a74b3240b9803205b405c8307003205b405c828f063e2da205cc7170172369c3138130863f1c5c05c86271376265418e86830d421064223841d089e521441b923b04322472147c019051e01f218cd56f28f217e4379815108f6240c5ea41618d1205841fc89ab2cde1e5c51c823b096504c6001879d073a04c42f7830d883a13b42cc8682826304c40ef4307968e5cf2147c5bf02da008c12ac003011a2fd20b6c6270e2e60042f180b904aa2f941d4816d0d1a0ba476842558e2e369c2df846f17e6000a0b6d8010bc61c5c2e8862717ca26ec1d486a10d060ba420c830681731b848e584dd1356481a03dc9612bf25aea00fc8af11be210c44f92bd236a1fea00cc019003e56642dc828f001601ec605401f803e0a3c00c800b0d32095405c83ab0eba0bb4bcd8135022205b46ac8d6b0af22b4a0b6cbbf132205b474985791d6905b630b824b212a1ba426386f709425f02088cebf1d823abc75d8d730eaa39aa05cc00b01720c345cc80ab144e290c5d783192c2a589ca9d87d502da044218cc76914a622bc463882b1086227c44a87fb0eb60f02055c0ab1b850c366488c33188a31f46298989154d095600c800b061a091c12a430d8032002c34c828f16d22e641bd82eb05ba4522175c26123ce602a16ec24b181d02ae75f8ec11d7602ac6b942998c32197c3ef428f8032007c011800b048e01f412ac75d000652442df86eb066e0a841ce869902a2))))) (q (q (q (ReplayFast.packedGroup 6 0x16485c82d50c4202943b2405ba4164fba013c32b2ccd00562de819d0029007e38d871901dd00264c88b4e800f0024b558009003e04b4004801f011a04e405580070e06051a003c009003e02a40468139034602ac1238027053a000c0a785c728c64fac38189af14aa1a641f08b4d07f60fac02d94450f4a044411591e705820b1401a80070c76414c78c811d1136010440881430fb21f14050807501ee09d2055c0031f4e065c05583ec834700242498139803e04e4004418f988a309c21f8c9b04f2459209cc14f0b8e282409c40a98012007c054812da912000a054c01f00060024046812d073602a4c11870f0d1a0e7405b8a230a1e0e043a483b9069502a60468009003e02a409681478006053c5cd953f0b8e4fac09786f3135e35741fd83eb046e051a097d801025e602209fc6ef0daa396a096c08d0152007c004814f0b8e4fac09686eb02730e7409c80e7035604eeb33968100aa06b209cc213131904b600193eb0d92171c0a7946314b6091c09689af07c22d34a22822b0f8d04b652d877911a2233c46988931052032413182930f0e296c3b3839119fa0f6c1d9824b267a0ca41ad85ab1caa056c74140b78f3a59b433d81e314bd02ae0db83b913d902a65048008811b02a4004405b993a31bc6488c8718fa20d464d4027abb253b2012c0b703ea324a00fc9790011006636f950c8013007c00c802510c60022012c0dd01be608c1d44009803e006429b8751302e0024526870f0bda53fc012837b0752316406c82e3004e1d1cb10970a809308bcb5040278a6e1e5c31489d50d060ccc29884231385009600183110d1a1c445994009803e006429b8027000601249cb805b00f6002409c8409004a2da46078b9918262e0c605861d00bf1dcc125822d267900967338db10ea2017c055812d02760234012413b804a2dec3678b7c81572d845bc8bfb17220e4419480aa82732c7c53f96de815708bc05582792496565a055c1f31d62206495c933c804b0094533830e804b1dbc96983db0d9e28b2004c95b0006012429b80250f561ffc6a082370eca29fc01a83d90011017e5d48ba716aa2eac5b6876b2aed016e02f82f4804f007cb10801906f6007c02d8023144e1ef40138c0b0ed221645d78bf916d2303c5cc8be32fe220b44ed407ba9fa5c8a013c027229618fc1e7405b85ea2b3c38482552b31007e00f801900b64e5c001405b8032007c02d846d000602ac3a8853702c64cb420f8b331ab62fb43a98cd10bda054ca9b87970b5e00bc115821307c25c8c48a82cb013e01ec62a81391cea3b041018ea68273302c60184a317c501ee03d81392a462e5a09ccdbb0b0a2b9a03dc07b2a462e3c5ca8b8b04062e4a03dc07b10d21dbc68d8585158101ee57085851b6d016e02d8c15003e006402d853726a602ac123807b16d22e6460786990496300c6058be31516185c27e84a122ae452437a86f713ba1e7460983b9077644544798c11030e414a02dc019003e02ac34c805a81d739b436c8eb880f7000c96385df05e20e743fb8c570c2212f4486405b8ea214dc03d805b172e04ec0758eb30b0a2d22075d35304960aa451e8c090ade1024440405b8ea2218c00181db00f604fc09d8537048e0aac075805b11e651a41f08b4d07f61d941a6861505ee08ac09c81531182068c0c78d7483471dbc0d18e6d07a63ae20d1c32904960d6c604882b1126563209fc6ef0b0a130209dcc8f0b0a2a9203dc8630a6e1d4409f813b00f624e46b78b91171e2e545c586f708d613f46e3407b80f608445fe416d834636e203dc961119e20a49a9824b055201ec51e856f08125fc44408dbe827f1d4409f8247055604ec075816d00b623cca3483e11272063e52c8b9280b7000c29b8af1139605440a485290a9e118c02d84170fc505b6123896111a2233c414816d031e5fc4108c5851509068e2c28ae2831f161453a416d912614dc9a9875102da5fc45fe416d8ea236dc6dc958d05520f84479946881d71e6437280ea827f1b5436984c10b0a396a09dcb61025b161453740eb800614dca3196330eae05244798b4d138a016a055c01f00060064055813f048e0122055c02b009102365c2839116d5012e29f85e530520bc4390884b09de600a024c0030a6e51ac0a881491a822cba00fc019003e01240468019003e04ec024801f0032012c046c08d0155012e024801f0032012c055c0231829012e30f87171376472c0258682809303ac5e180ab01d6012400c816d272e0dec10086a121ee216c54540ab81d62f0c00c801f01d601243a8808d0156049e3b48c0a8157289c521850316d20c04b0a88af118e304c60588bb112a18643978637024e08ac5f6408d8c4e1c5c4dd98128093007c00c813b011a03ac02489e90156007c30f8019079e0b84629812d05f63322024c01f0032012409dc61f28c251b41a289d4809304ec07580ab003e187c00c808d031e08fc0249381079d063e180812d863a5854bb18a430c3e289c4ea8333027e04b20b6c8ef003104ee0758b688157007c30f80190e2e26ec52291cb01561a0a075c01f0032008c313871713761a0cc098a45239602ae02582e90752035c19180ab0a6e4bb2055c23f009212bc4f6404b88461c5cbc5401f8096305400c804b034604ec075818f03f61bc4513816d1486294c5d78b6901561da460988cb0936) (q (ReplayFast.packedGroup 6 0x1a8400290b31cb90336052853d0a76001c0818faf102a01f44ac4041a0b2406c86590a5008205f40664103809e202423780a5000e567429d853d0b7e284c081881501a60eba081c0a502ee284c29e8007009e02e43af832f0d563544060c57b12b1013e05280b9000e0cbc0279475069a040c11b823d0ebe001c197853b0a7214f43f4870d2426034c06e85ef23f606dc3fe95992a5e1e742a480c10b4d06de11e8007065e1a640db852d2b9235b2081c04f000e02943af83a700d60cbc1a68237047a51d414e959d06a214ec29e85bf0fd2524490985592b320b1406980df0582014434c81fd14c2092447088fe809f071c08180072b3a1134052875f017214e402787fd1b62399c004822b0fea01d40f981ef1516302c3b48c030af257c46f741ef997a07bc2c296a10891047611487e8809f029429c853b038e001cace8103065e1a64004822b02b2013c1f081fa809f274c027811c83f70c0c3fa844d03f6108455a41fb889a32f44cd92110ce907d600281f3852655420e3c0a50ebe001c19781df020602943af81c7065a05620e3c0a50a7a02e429d8a0702ee001c197834d0476205490980dd01be5ada081c007058602940e380b9074e07ccace844d0b7e22142ac85cb07c207d4733800904565714a3281e50206302c054863b112221dc2b141039b62040c31d889b112e212446b944907622ed2081ca2d02062fa20fac5bf2a9a071a0f9c3a705861d7cace835f0d8a1b1c3cb879b1109071e0e38007014a1d7c1d380b92b3a16fc44280632aaa07663799490838f051c052419d961e18420a3c75f142616fc34f8559028e192ca484147855e193a05bc70f0d1a02da083d80100c647e2054cce91cde39cc6378de509a23682052d38b028e001c05c80a500120cbca51962b2b3a4984a3c91630aaa154c02e84070f2e090c0ce81a30cce1c7c9f8870f020e11840548119059505860d085ef0636038438a40a5800e00249059163028e0cbc3b280b92b3a51e42aa855307a2017420387970c62090c05281a302c21a640838461032e0b2a0d1d339034506de003832f0d32047422f813483474afc16541a181ae593a0cec79d160e0e9c90985ee832f2774ac741618c5a1c244e393b882af0804c2990e321ca49ec95a81d8828f001c197876501ef567407b411d841a03ce8fd80db022603ca07bc5550c865c0a079d6a508b10316b9c919d107e184a028c05123fa5eea05cc007073e001c197834d04325c8c05c8007065e0d3411e821901361fa405c8007065e0d3411e926101361d9417b9479160d02e6003839f01e60022050c79b04f90026003959d2e05001e003814f0189001e0038009014217941ca853f06621d941bd972d26b247fa050c007066202841ca836b01ed0286062800701720a0c143828b00120cc47b6935901420e8cc0b86eb062e03bc1ca80a706f60c2490a823f023a10d43e5411d801e016a050c007018a02e4143828b072a0dec0119215047e0adc08e8699014245b2062c007018a5cb20a1c5670d0504d634f8111819639e49f084e88173001c1988f6d01720e541c6837b242a5cb41b581290a72271205cc009000e02e4062c39506f502e61988f6d242a5cb402c8219061242e43b289c50c4227ba055d45f14fd00260038395001101d6131813480e73c6c7c382671f41002e55284fd152d002600383311eda002c00496bf033e16f41c69235065607740e394592db21af434283dc80130444062800b000e0cc47b68009028601cc1f794848013044400585b92b3202ac06282370172008c03a8007028e5cb408e82010d3243dc4388008828f002c0628143868e51e2055c0071eda0444062823d001608dc0e383310bba16dc28985a5006a12040554139863a278a05cc0750016001c198811128be1b940d0821b025a08f405c412d80a651c2088c00b00ea174c06240b9800e0cc47b6980f05ee168c3624075800e0cc47b6800b018a0994120823f00ea48cc0d08b2e815728ec447407580161b84ab7400b92f2002cb1080748143239c5e1400b800e044403a8f6d00160cf41c1400b8016001c198811106d602ac05082190b2902ae003837b304d002e05c800b015502e6003811100ea07ec198836b0b2a0864aae82d4814b5ebc0524075800e01d405c8111067a04761988f6d002605246a84111800e03de1bd972c817301d4003833101720dac0558e39018b165400340ab800e3db449080ab0b2902e603a800728e202e42228a4d0e1e0e8404683e7246102e600392750156023410c90b90142200405c86a081430cc4050962281731c5c0ab91eb17de1e5c4bf40ab800e49d4198861f04761d9405587171002058405c40abac460a548df40a9864626fa052d26d0d85028614a895e811b0cc41c6901512bd01d600383311eda0dec90a972d06d601d40468283057a0adc050874b0746144428781588143001c198837b2e5a0dac03a808d0516008c90a82b7057a0a0c15d823f2b320a7410c979f00b23db434e80730a9e1cfc3f493e7040209341d1850f0e2a1d1c91286f5018a1e9c5e18c0b10b65ee414c8ad2811b001c198837b242a5cb41b5821905aa016485c86210e120df48e54075800e0decb96979f06620dac175921500ea08fc14582b70d32008c8b690ad2292087c26382dd2c8501d6003837b242a0cc4b96836b0432) (ReplayFast.packedGroup 6 0x722079d175017f01f451396150206287a03ac2011b6245d403a82151b2e1da405f807d144e5854bba8a1e817f19d460a40a1800e0cbc02080890fd605440a480472b12027c18285391276148c12c8a1d00a245d435582810a960e9c23780a101de1394290861303ca02941838a2702062f0a052cd7d0ece36c405292d3260a1db45da40a581f6511c5c6409f8136025c06980df10e50226023875d0082011c0288149000e0cbc05280bf000e0cbc020804700a202943b280890d3205440a4958927b203cc03d85e70f2e15446b683a506c6027c07e90132b1e270207ed11300e903ce37282f70136179a05fc3472e3a1414a7a80e900d9027e99c93c1058d0226020804700a21a640a88149000e0cbc1d385bf292205c43728399074a029444282a10192523c282807b0bc235b41a386b32b1e0b1a028c1510292001c1978a47017e0bba023c04102a2001c197804700a2022407980fd0ebe027c1a386ba813f001c197804101121fac02380f317aa027c93e805101fa1d7c1cc8201063a05440a486ab015e484c04b80d301ba47ec0b885ef0f3a4f6437a836300ea07cc09882150abe32f44d087a72d86242a04fc041008e014404480f301fa15343af8007065e1fac5ea85c50732080418e844d02a2052438b86e309b219642ab84dd04ee44843509395089e132c04f927702e201d40f982151b2e1da436d822f05665f744108bcb048a1e542d887c881fb05440a48007065e1d94418962b24d6189cbaf87e701961a84353860f116903ce003832f008202243f58051008e0e6407e875f0a721534083927d01e6096435583470b3503ce22680af19ae03ca083c377025e1a8207ec08900a2011c0038399089a01040a88149065e1d9449886272a76283c079c95903de0d7403a408980a2001c1cc8047063a01040a88699014a4df4044926b02b1029634c8151000e0cbc29d854d014a273c09a40a581e6274a044cefb25da07d2028c0070732011c100804102920cbc04480510fd6187c0528347102a166c06e803702e2024e04988f6814b01040a48007065e02240288e5f0a9a187c02386510d120562044d7351422252462f4051808205440a48007065e0144403892680a301040a48007065e01443b2853b01120d1c40a825d0b3502260208149000e0cbc02887650a7615340448ce51b62011c1cc844d24fa4f641b18229015e335c49e89592e6619d4180826280a3001c023804102a2052419786250c462494386921301a625648fd852d13f60fe422d4047800e0e640208151065e0e9c2df88850bc203240528047040e0f1c06586a11cf23dcc45a4047814a01442df82c3008e0ddcb644047800e010419783a7029205c402880a501fa15343af81510b7e5b2400382c3065e01043f58399074e22142f084851df603242cc87170fca184c0f2804717860c1c181844d020710840939304808f0c0c226890502062e345eb92d3010a011c3b6818315dd040e3b39305146e03ec7528b7281fb16fc3b286272d910296003832f008201443f585bf058605440a48e5f0a9a02240528bb70dda5702052c0410292001c19780510fd60b0c72f854d011214cc0a885bf01920e641d388850b9605c422680a52cde0d1c40a80d312b207f43b38315122624a48e9891a814b01040038149065e01443f58e5f0a9a022493e861f0d12029435580c1015d0296323949080a301040a885bf0192001c1cc83a7110a178419796a5014a1a64028854d0a7602e2028c699000e0cbcb52948f2922014493584b50f65014677d805081931e244e740b988be0442028c6990b7e001c1cc831d02a205241978765291e4df41e8840700a21acca48860f25da18bc17b80052e3202de09c931e814b238c00385bf07320e9c44285e1065e5a9402081490586054405b875f0a9a14ec04483a5014a33940d985bf089a279434f8bf709ee1fdc4ac893d0ece26846f9899d16e6543a05bc765291e24941fc80c0814b0d1c938859a811360cc40a84ac80d70014889931e809f00ac01686308083001c1cf80412c42001c02780410de2470c197834d046e08f405285c500ca54543f4404f809e01040e6806a809f013c020806b80ca0562027c0a50082001c1d3959d0b8222142f080b90ebe013c26c810d063a0cbc29d97e900ca1004baf80cb0d420f1c45a8d47096e4cbc081404f800e56741d380410b8222142f0832f2d4a02943af806b05865fa4032814708021a740658089116a12dc8f084b50c0e092454583a50af62e8a020c0a50ebe001c197804f24c201041b180cc8083001cace8041065e02dca3a80b9014a013c0839175069a08dc11e822b0a7214f46a88db1012e034c06f8a0f0646445c2ac83e10192289c9078a56819332f433a87c7019248443b691768083001c19780b7014a013c3af959d06a20b0c1d381db00d60d3411b823d28ea14f46a885bf2922025c0698559058207f43c097bb1ada11441248041125a23fc180890a819b1c3c526867d0d061a342cf40b7800e013c0bb83a7149a0e9406680a50ebe567429c80fd02c202dc3cb82af2b8a156207ec007009e05dc1d3870f149a0e94066959d0b7e156400492612b8a031407e4177800e567418e80b9014a013c08380cd1cce11340bb820103e601f4b0a8a8b182a287c09387f082ef02e4052804f020e03340ec41038196))) (q (ReplayFast.packedGroup 6 0x5c2c6b693130cd205e447b4047808200b40108051047e011c11e82370456001c19792ab13aa1d4430a806d068e02bc04d8097013a034c06f89d114a20e6419191fb05961bc4507895900ea058c3cd807d1af2362c07f858512ed01f624e894e80eb01043a889fa80db001c020832f005a0084028823d046e4aacace806b28f2024a035c09b012e034c06f8323222e518a028c021005a0104027c007065e38cc29b937d02a201b2025c1432dd9011e3138717302500860039589005a010419789d5300a18ac0108013131a354404b87d1013d0086003958900821d44100802d065e275431586150a6e601402392ab01c600240a48151015e484c06995092e7247ec027804b0d1a0084065962113a21134733858712b1012e35093970095013e04b806a8097034c22689590a5a248c4fd83e10d6d011e0208007065e38cc016c02d0082001c19789d504465c62016c041000e0cbc023802d074e0e94c0b804b068e0dc41cc816b13aa218c29b87512c42087403a848905360144375823f0c62013c9f383172b4e0b2c3cd8dd480a3080410e834700b227141218efb01a65ce4321864123f65becc2982d312dd012e025802d008e010429b815100f60144375875d0bcd0146003958900821d44100804b005a14dc03d981710c60cbc4ea95b10c2a011c1d383a500a24f64b108e67009e03bc06282f3312204649708085015201f45458871031e219c0bf407d9cce11346d8807d07c20292054c1eb2c261fd41178b72814b161c23180ca810b011c00393d925c2010401683a7074a605c025832f13aa014402780ef018a0464c4882f32c423becac487510402218cad8873d0f3216bc2a780a51516302c054887b01090296733844d1b6202e406080b701490316025800700820cbc4ea8051009e00b4b108e67008e3bec9ec95890ea2080429b807b302e218cad892e1019e03342268db10189033e1d383a5302e03bc34e886d2b26113c08d40cd951621c40c790ed21c6099c86c40c5800a2dcc06040b98ece1e5496988490ed6385205bc7671cce11346d888cb25a6225c3b58bbb2c0e381a052c76730a607acb7e87a316ad01f63b380c5017101460039589089a01043a882010096218c6d8804702a2052419789d5005a28444928a5d0b5a00844ac85871281012e0038041005a011c197878b276e0cbc4ea862f015d00b60238041000e0cbc025805100b20d1c11b823f06e21a641cc83a502d627543a8807d0c6200b49f383d1014a1d7405140a58a6e114c22f84590226264a051c9cf03fd01f603e82f680a3001c9ec804700820cbc4ea853700a24e5c06a92e101450146003832f008e010429b80a50096014434c807b0ea2562410088631b6206a44ea861502a24f6414e855b06a245d40e785e70f2e154426283e107a202dc17993c1032e1e3c20d82e50f3a488c16880cd144e5854520863d1815033652482011b62031405c8ccb1b1629643dc837f02d903161ed8a592c2502e68ed88cb25a6225c3b586351c0102de100829d058e4ce414f911301b2036cc2981570e420612052c0072b12011c025809f27b223cc020404b808e0104003832f07320c740258059068e0dc41d2816b13aa14dc3a8819326fa271407886410c86034c07091fb0a5a1c84b7d823508c631748cb404b8082029405b8007073202e4023804b272e273c065813902cd012e02380070732029402080b9009602dc29b807b0d3229246798db1063a113477d800516e622bc45d80c11a2634446868d010dee033a060d2d30ed62f3205fd3390792130a05cc5df0626067205bc0a5000e0e64226804700820cbc4ea88630ea205240a88a11032a18943118db1006a256449e8a0f0ece4c144ff92d2814b001c1cc804700820cbc3c580a50d320c740a4815112aa026c04b80d3000a47ec05b40a581e20102050c20d09ad024e01a80a107a901f6069807c808f0104003832f13aa218c29b804728ea0d3410e80a1012651a41e8892b125e250c02d4093800e024c02040a191b60e9c0d34093865e0d3400994750a6e218c4ea959d28d20f4402d81db11b6255406980df00fb0c8c3a140478082001c19789d500120874023824300db0174a344047808214dc003832f01ee2752020c007073e0104003804700da0d1c02c83a5065e0524b10971d00ea53d410b83a7124e29343f592130bde16fc4049599048501b60239621000e0cbc94a8007008e01b41d3832f00821fac5268075124e05440a49589019a18ac49d921301a617bc28f80c080db001c197929500da01f44534089823a1d92036c0410292001c197971d008e01d449381512b120e941d3985f292216fc03696a50d921b9c3758efb052e02243af8093291e1ccc1e88407018a22ac0f280a51516157c5c14093a56222ac4e74089a9221b9c2df8151000e0cbc3b2853b0a9a0324151869d017101d60a88149276e1b7c17b8856808f011c3ae8007065e010404487eb008e05440a48075068e08dcb8e8c81006e034c06e8171073207f40494075800e0cbc02080890fd6011c02881510292562404f83051276148c29c8259143a45d4050807505e602fc6cb876900fa03e4b0a9807143d01d6003958901420cbc02080890fd605440a48047013e0c1429c893b0a46096450e80510d5609dc03a91fb03421e7437a80f31b2e1e9c03e8a272c2a) (q (ReplayFast.packedGroup 6 0x5f74bef82ad1e0d03ce02188e300060dec0008347095a0bb41619663139e0d0c3bd86911a8a10cc2df808f2ece1ceca4781950c260c743a684e30b96593429981e504ee02f40798ddb1bb237446eb82bf1b9903ce0cd82f9075a210c40e82b117a60be401c80f325e6239470c84951de902f662e80bc81e755944218845108e21e445087af06a65aec70b8e2f1036389204ccb0b16122c045818b0d01322bfa021c00100060dec3bd8043048208ec320834110fd031e07a8081a6c606848f9404381021562000c00306f61dec31f80c700060dec2c5827b00010106039911e8003000c3bd864928e21a44275804300025af422682c30c7e5d7c1768d450b7e1cc420283ff22c60224309927d03ca010437a80f301ee03fc07d8aea81ff3a1c07e80ff1586092c57b40ff860204841288ab081fb2b441258b4881ef2a345498121154903ce0019471089a0c7407980f7176203ee5e99565024221146588cd513d6328207bc0791d0e25a407b40f9860233ba07bcf2502fa427a079c003017a15f46258c1d024231ea05ecc61188e048460c400184f61dec32481910ef61a44324863f0006080418e975f0c661cc420283ff0eca02f43f4820900022a0453c80f18aea29f2077c7cd0c1209f2021c77b0d2213ac17680ef2d7a12dc32494710c7e5d7c31980030b7e1cc4202827b22c6022413e87e9063a09dc3e68209000229bc5398a7714e2261453a400182f640b44b68043000205f478340ef8ef619243488a110a4d038e2a6845a81c313d499440d581aa0be492c40d598460bf464940d1954a2a3417e8a92819f51043ce40cd8f0a268a062c5cd0b2103062df824e8177036cb1740b99df25b9a05bc717133e52c4c0091f908465e2205aca9d153215d454a40b3829a2812056d38b080e1552034ce13117201a2054c6e502be5082052c0ed05e2109434140a3931e213a050c6330c7218ec30b86d301d501be05a86e30b9201bc26a89b3292a06f414282892b1e04a4191954512a6132a04bd2e10ad901f6371828b03da02cc056807d012e0cfc80a888f003e11e4361409f85220daa020c75f0081027627e88e481371b4c37740998a6a0afa02fc61700bd024e11c8bd8803b00743d24091865e2c7a047c23f0ca9021692f800480fb18b41b940758a760352036c76904bd01ae1d597b880c718ac3e9405594122662028c78704a5013e6458c9703c231aa025c8bb03c1005e19881c3033e005c0aa40478f36018c35f404186be1afa016cf1b00e63dd2013c53707e65d4c20283f3067100462da947e8013114430540078eee0016003839f005a001c00280270b9200241cc964a80130014013939b0012001c1978399008200440a2814b1262011c0a2832f046e0244497815f2ddd011e4d984d505be563c2a693b28023009c0028041016a1bc400383990b9200b4b819495037e08dc0e8820501b2004408a813712ca4f148fa4041800e00141978037000a053c0038399000a009c2e4802d2e06012c10983a700a100dea228a090ba500b6003839f000e0cbc01691c5006e08f411b8951005a0014004846f000e0e941d3953f028100de002802d1ffe00242378007074a0e9cac4809f05860502016c04b001211bc00383a5074e001401680370426010404c81ab0a162512020c5c3065648f4121802b01dd00b6023802c8013001c1cf8005029e001401385c9001200dc003959d009e010411b80b5292a06fc0e8820501b2045414d89648083013c003959d000a009c02085c9001200dc197897100b60e9cba39646809f001c0138005074e17249f683a5134d0106013934d0009009e002814f000a00dc013804b00821c0c1094041800a171c0258005006e009cacc8040804f00140a78027009d01460d59646809f00142e3804b00125b22025ca0900090026003839f000a053c00293c50012009e01b8237047a0014a9f85c7146900260028007006e00242e98007000a00dc00482130b8e009c073805501750026025832f2d0a08fc11d862130660e6400481dd0eca00c40a2813724760e9cb2385c9140d012e19785c32d7a512c37286e10426012c0a5834704864cbc01582ff2e39012e1d385c327da009cb9585dd0ba21c6c26f40478426170c0a780418ba6039cb95813a806f0014003802d865e5112010ce790e6a10ca004c6e130662782002c007073e0104003832f005a00841cc800506d20d8c004804b006e56641a489d50a6e153c33b866b265a028201bc007008200b401080090096388c003802106c64f62004c00700420d8c93040058042001c1978041005a0964002804f047a011c7618009006e012c12c825b065e4aac4ea8751029202bc33b866b2426034ca9486f10a5a1e3c22e80a2809f00140038041005a00840048259065e4aacac4809f015d00160038399063a00848908009005a0964020832f25562754057804f0cd6025c002893480970cbc71940478dca07a2004c0072b3a00b4010825900820cbc4ea85370cee0024068804f047a4984035836706b2023c2f281a680430104003832f005a4aac0108051046e08fc11e80472d8e29343879599262a0834065804b068e0dc4884816b006a58842a780d32e1610ca025c02100a208fc020802d008e1c3c98a80cb041a2934003804b0bca0e64b63823d046e0cbc955926101260d9406982012c42) (ReplayFast.packedGroup 6 0x51c403e81af00a504a6014802f0829049e5468a9325e62a9205dd81b25ea02ea091c007154d0416082879c80b300143729801301a1c5c0e5954100b2125c07388b0823f580499e411da17e001208dc2fb045e1e4a070c8f12679037e5e08a88818f171c0a789ae816f1e7400097550efa1a6c31380b7133e031c07083c7304e089491d40578c16170c308925f0ef61dfc02b80df0ad615c42a1933a8233001405ec0bd0ef5037e06f905d0efe00c42a0856d03a60d840b7411595962b1c27e8ad082271f3406e40c58a6a0312088c111087610dc7b24111a1fe110c7b0410d8dae5a2a085d2571c5a00044cb41078b8e1c72081c5371c1a5ac41f981230a5103fe0c1818b06aa494c1da40fb97a6282406540f9817203561ba800081731dfc00240b78dca6044173860481533f2c065405986ea189c93081b9015213cc02c812a816303547018c4f05f63312045ca6523c2182a030cc4f03ce3222006c005001a1dea01dc3932c190036a388005069e0d3419a92c901f203ec3b0876306f2195c347868b0d0e0004065809108da01842b694a920ba19c4b9585ed00c6039c4588205011614bc05b94b301ba607c05c80b12eba00ec006843d00e6040a05cc85d1b62362c53782150bfe1e9c6cb8a890bf60a9c05c861904da127207dc379307e240a07cc3350ec6001407c8e21000103e634784190fe503de02e83f9217103ce2b3921881e31b343b489b92d42232c1f0822b115a3662076c96b2f7e4dfc03b40e781b2035c1d440df8cda535205ec691019502ee2678491236501ce05d80bd1559010602080df01ce099c03985611e71039e7ba85611e6d037e78d826d04d6558a06ed02d01ba05f40c38f3481bb40b44748f1e817b0c0417c8abc81770bec17c8afa815b4f9c505404180821584840886f1e75029622d860b09e25a9204ac57918f50236bd28b2080c752e4010c2e301ae0c8a000c00306f600047e5802100060dec02b80010b8e209c3cc81912d62018cb2d96ab068214ec29e805d080e025425a84bf038206fc07386852ece07dc05280e106d9015e001837b0ef6015c1a0800306f600040108687011a032c05e80030d0e083492280dd00ba0f4420380ad0eba55743af932f01761a0c37a8a8314ee2a245438a6f2d8629c206ed2452fd2149c21980bb8cda3b3c1e3408d80060dec000868700ae0084a3c9163082214ec2df805d0f32101c25a875d0362075c85c8385011a0ea2040c0f91c3e37b202bc00306f61dec0108de900060374040833502e60ccc3b1837b00021a1c9228021019602ec18e94af00ad02eea389245055e52bc00180df00f602ea06fc7170c09037601089d6818f47e4903899e81770b34164810b07890206010834c80af031c0794021829e000c0108f6d307d0086001837b0ef6000c1bd8001248a273cbcf834706861a1c4c6815112761d940ef8ccd0a9a14ec27080cb0042015c040836b067a0b9c14886f3017613dc9c48201018e614c08182310b0603f2063c20101f6085412285752f4902ee2199207084a02ec2614081800649144c681511276077c063898d02a224ec4e787650a9a14ec21986710cda1094070879c80af0f0c15c84330ce24032010c00306f600041a183470d0e26340a8893b0eca077c66680cb09c2153492289cf00ae0dac19e828d05221bcc01083a30a15015e4c6815112761d9429d854b0a9a33344e7800300ae183430993890102146c2f1850b04ae047a040c7650a96184c30684e7000614acbe2832480af199421280ef0865010e0769302804310cc02192070985000600080dd1eda000c06f83a88003015c1a080f7000258840788057068e51e407b9621068208340008e91082210a40658021010103c6bdf937f125d015e0c8805701fe379c078947923c20abca38810700060dec07b810d0b8a100440191f727161d7c3bd87350d7e0bb493e8088821b5a6c086936281ff03c4001837b01ee03fc2a793830ef503fe07880f72c42041cbf680ff290a0086010811081e3000c08380ff01ee000408994711bce0abcb6888b501e2171420091f727161fa408a8b472019045699a84710e8d03c66f396d126fe098474397b70b0603c2089c34302a20204b1095e4820f275c07b8115000203fc0018107022616fc9c18e78822b000c07b85bf020e03fc000843303ae1e0406c8f1302270d0c0a883d1039a101a088c79d021b0684b854107a93210acbf68a0c81eb1ae431840e98aca03a407a40ff8002032a07ecc2d02b631ca07bc0010d36000c3bd837a81eb045419140f3817a2a742ba8a98817b15f42c18be6813303649d6408184fe10ca021d29d03623bea000c043029e00040218347095a0d0c001837b0ef61a442c580f30132149c07a86ed0ca61e6425c85bb28320b3c11380808133273c3bd869105da35142198003040212b44e7808f136a521418e8efb09c6026405e85f501ee2c1205ec31d017903ce0008043068e000c1bd858b11c603cc27b80ef056a1dec34884ad0586238c4e782ed1a8a000c2df808f291e09f427c85330b96026407f80fd02072a345498df3154903f60818afb16522d2455e80fd05f257ca081ca7105f637cc84f80410ac22bba07fc57d01f6318c63b8c7b18e20afc63c40fb842a01e40c097dd127e5f7a04cc9cf09c6026407b80bd842a02f207bc18b0302)))) (q (q (ReplayFast.packedGroup 6 0x16bca2180ca802f02a41a886d7000e0c0401c8b0904960bb4775803a802b00fc5628027000e046407d8017155e001408688bd11425aec00a80ca807f00fc013c027019500fe00b8aaf000e046407d810d118a2124002925d2cca2baa00bc003002d009e08c80fb000a1bdc00a40178196005c08c80fb000e2bac18086cb000a1a1c58486f70e5622f445096bb158a007611f84f2802f046407d800715d60c043658005149e2c2437b877d0e5622f445096bb06ea2b1200acfcb1611002e29b80f8801358ec2df81912a7e053cb55965b17de0cdcb58877b011642e43af869700121e643cd87ee800f001c55390bf14de001c553803f09e62a3c00b80bf012a00540058027153e1b4c00e87691526015455187830c3203c43ca8a8d033220f47e78a9080ab29bc9e2800a807f005c0058027153e29bc00e822b2d424f1a00bc015153a29bc2d880cc802b29bc00580bf012a009c54f88ff029e49540328d35069a2a641a5822b01aa2a9c3b6886907c2596a005c0bf012a29bc0138a9f152e001400a8a9d00161dec02a868f1541005654b811d002a2a8c3c180bf000a29bc00b8101007e02d406a403fa4ae29ba00bc01d004e2a7c05f80950da61da454b811d002a2a8c3c185b5118e225401f8a6e802b2a5c0138a9f017e02543698a6f003a1da454980e501a200542e180c505862a6c3c28144802b02fc07280d1152e02545498027153e1b4c5378769153a16d405c9807152204043c28a9b002a25d41a38016820316d40138a9f0ed2049a072c49314dd03160728a6e817f001453780bf018a2a5c072c5b3019b5aac54d40c5a73629ba05fca6f017e170c9218027153e520c55186190d9a033406293a1152d03160ab801d004e2a7c1f18174817f2a740668a6f27362a5c2da80c5154239fc05f40cd94de1e143c18a9b0be62a8a062c027153e2a5c00e85d52486055a05fca8f153a29bc9cd8a970b6a009c54f876911fe08840ac86eb15462a340cc8a191521007600280bf11fe29bc2e38d4f147e596c0a78bef06f20fac0518a93003a0e4c54640bf80062a4c1c78a6f1522042c00240b5804e2a7c3819267018a2a82013c123004e58ec07c40278ea2048cb1d8157153a23fc2ba8a990ef61a1c537963b1c1a009c081400b891e18cc47f8723016a031454c8aa300162a742df877b110e1fb438e844707d6245c05f895480171c8c0628aa3016a2a6436c848f0c2e1da400580cd2352030c44a86f50f3a1dfc09485e513b62a6a066c723016a2a640628aa311fe0f84a3488f30efd031605a8a99012a123c30b86f7018a2a7400580c31b8e0f842358160818b123c31985bf0ef6221c38e800907c2176c1de8a9a816b02d455180c5020a2a72062c095091e002c06240b5820a123c30b87710ab6025436c876911f22a7405a85b5001605ac54d87850a6a17343bf812910a6033400881632a6612744e480e507ca040416b887d041e164c09281c508cd05ae30b88fd0b7214e4a42947907c246a406188990dea1be437d888d0f3a1dfc3bd858b0b9604a41a3845508a218044298ee91d92487c76a40c58c2e1bdc06180c507c20586a428a9a82530de4549839314de124c5464105812a18cc47f8657058616fc3bf877b153609f434d85350b960afc55181052a622a341c98379152504161618a9b0a6a23fc2df827d0b960afc55187710ab603262df827d0bc6172c2d987850db21da432b881f1196272407283e10f5e0c9c2328491291e104439480ad0ebe032437a86c708b60ba43fb40ef820a3af204ac0ef191e025407d85831549025604a800702c2327204ac0ef191e025455240ef81de2d9a05fc01b02510166c1d8058805761cc05f401d8056007200bcf6d002d009e1fc8026808f1d7c02340c9809a0322007c541001d059e36a968c82c716d4a8d40ef817204744c3816318620b0c6428785000a37c463d853502d600040b392670ef61a543d880ef192e324c2398705065205ba0b5c16b02c630c44c380051be231ec3ba82c3190a14d40b692670ef61a542d48c9719261da430b84a902df0e84621416d82c6261c6f8800082d720ac0b3c98702c637c463d8c310b860004552827d0cf2178c2f08c43074207c4127416386ea00120b0d24324ae2d9a0abc1570195057e92b8703000238d20abca0916b10536002813b8efe00140a6877b0bbe4b1c09d8056829b0354002401189fa00420a5c79b03c652e43a2413f8c060b2a04dc09b027d034603980d0813f0cc47b69445013e196a031c085000e36f40ab814b187a42fc031414b9b7254d46db877b0296366c68d8697187a363c4db8891113a1bf40a68da48297001c6de814b2486363a0a5cc3d000e36f43ae8cb7045e49140a541598d161b7c3838805221a1d120abc0050efe0534933800080c72b7c0a68dbb1b060c0468d8da502b636e412582ed2f36018c844414da4ae2e920a5cd1b1b72052c4499575136e58846cd414b8496202c138807915bd01f6556884d00fa0bcc4c18aec828f185c12586630ac20d520a2c79528fe212427b878d076d050e2eb92b92b1905060a0877b0f3a4d8c30687350375050630388ec82771dfc2ef813b259204cc018905d0ad504ee2b896e30cda46aa09cd535000903ce079879c826f1dec0024135893e5322098d243000504be37b83010f6904ae0c18f5880a7) (q (ReplayFast.packedGroup 6 0x15c5b180a10096224c45d804e8097028402888931892012c626405780c630fc620815d1871006600c8063119a2ea402b814321f20c0468a40579a3a12846ce401981260064bdc80570142301202bc89b1126212445d80571bc207846fc4057871e559200cc78700322e849088d971a5a358c6a483010daa027201dc7a10fad00663c382010652092c3b9835b105620bc449880f1146532413796b91b2e332c3928ed9115d005e002877f2322024492f83a31eda005cae381a5246a01da00bd2c9275e02ac1094003800a497c3bf800124ae000a006d2ab08da19b4079400b800a1dfc1bc925f03320ea2001c0050efe0de4100800d0016000c00780050ef61a6c92f82ed0efe00041bc80690a6e005c2aa808f068e4b8418e89628007002c001800f000a1dec34d925f0efe00040348537010e149c00b946908660d0c4258546802f003c002877b0d36497c3bf8001134a18fc04889d4801700143bf925f00021dec343800b00020d1cac580ed28d10036002877f06f2080492f80010ef6001c00b8019001700341a1800b08690066002877b0d0e497c3bf8001068e083406e84bb2591005e002877f06f208040078095000e614c5ac80170ef61a6c92f8001010e160c6334017800a497c3bf80010ef6003c24784fb0a4e01a40888f65134a110487d400f800a04c405c8375015204e409b86970d160004065981700760804007800730a6005c02b80190b060b640428c67191232343cb83e30e8e55bc63f86f50779015e00280b9026204dc1ba8697000200ec39a80570fae588404c4057800a02e41ba81370d2e0004053833128e2028c005852880771a5c2ef92c70e6a015a007c005017204c4054820106ea04dc34b80010d160bb4053800f002e01a410a40178272001409b8697019602e41ba81310e82022cc2181110662028a007c00501720dd409b869700021a2c09c80a90262365cbdc803b11ee29cc53b824b003a02cc3759599002e1e9c00786f50e6e0a6201dc187000a02e409880a904020dd409b868b05da04e434b80cb0002029c01d82f300f24b844e7896280f301e42c180692f6e3c8a01dc00501720dd409b868b05da04e434b80cb0152029c098803b28e2022c82785832f6d00ee09c8005026e1a5c06580b906ea00041a192e1139e00ec0518a012fbd02ce53889cd16dd02a6002877b000a02e41ba869702bd008e0118b38814f02e400280a706820f44921805d2a6a10c2053c005248602e41a3800506ea51a400040a3800a02e41ba8001302e4f9c922842681171cdc17187d6810b1dfc2e2958b0a6e58cc970859c80d361cc4e7946880b354fc06340558312062c0c1905721d64d1c850403b86860f441ba96192c42002c21a869a806f001401b806300aa00ec3b48ae12c7604ea02ac03700c600143a8877f01aa0de46c58b2b001100ee01b8063000a00ec5739243027500ee01d8037029a018a01dc03700c60b0c56e8005120e58ec9338ae115c600ec56d85350ee216fc13e85cb16562b648e980c915c900ee01b875100c500de53a803715ca4f14002803b0ef61a4492180030aea041c56d403b807601640028ae700aa0214555806901162b6405190bf15a9028e36b8d8d05fa00444878bca811700dc9e28ae4810b00dc2498ae480ab2b6c02a806995ce00dc5728069278a2b62034c03b15c600dc57280050b8e58ec57080072a622aac99e858d02cd00ee002803715ca499c2e387171f96520c7169257016d00de01d803715c501663b48a0915c100ee002890724ce000c0428ae10d9a01648eb8aab0076224c45d806915ce1a2c28e4059810a001402c8adb24ce041a042cfcb000901a627f872f05f6001a02cc00524ce01562ba8002806f001401b8add0b62015456d85350b9a01a4570805915b215d415f800324862b9a034c03715ba015456d85cd0a6a04e457382bf00d1015601b8add0b62001402a80852a6a2b9a042c005006e2b742d880552c76000c30e84ff0dee371c2358069a69a2b6202ac00515c2016456c846b1c1a041c1f092430a4a1bdc57340378cae1a8c00289070b7a00dc56d89fd0bca57ec067959924862aac37f877d17ba1a440038ad5002a2b8201bc055006e00cc48385750146000a02cd1d715560a949cd8ae680ab15d40598002806f015401b8625000a14e4b1d920b000614040348ae6806f16f457080371556475cacc8ad915ce13f437b89d9018500de14e8907120600da02ac6570d46241c01a8387269a18c419a81dc807f16fc6758cd28077581c00340398efe177c96383750282015a013c6cb025d008e5798acb0496008c59f8b3b123e2cdc432801d156e009c0978b3c804f092c32b82ed01721874375800f0dea050cb5c8299113e229417987370e7222a4408827322ae02ec354400fab321bac3ce81e3001e1f5ca5c814b05d21d1c34b813e801f003cacc401d85f208bc070400f8f2e0e84198879d03c600740008a7f302e264c9648317014e1d1c0078603006a08dc167401d8f2e1a5c287967312e5005e92186eb302e1c243ce8be1062e1d1c3019117027a2cd200ac11f2cc9000e0028003017a03ea001c0050006005c5578015158a00740654015802a2c2c0138ad7019608fc029402795d6001c180801516160e3c4de80591611005e00b80851589005e391829d063a2bac00a8b0b002e) (ReplayFast.packedGroup 6 0x3b94008402b98360bf4624401f800a000c3bd844f003e4abc02692d101a6036406d802080530c046614021800a1dfc1a1800b0ef6000c347925f001e52140a480210b9e5adc04f8154804300141bc83a8803f002c6f3401b83aa5ec200bc00b000a000cb1d877f002e4b849648335259a0014b1d877b0d1e497cbcd877f25920cd453f86e30a861d940b48031003600a49d792e106f2517c48093630ad2008422d833b0a2e23ec00f88dc80431b8c01586bd0345005e002801700161dec01595fb290a01d42e293510919005e002877f06f2005c100800b0ef6000c347800f0042001c06e8343290a4e5caae80ad08b61424c0480ce807759e46104023825641aa010d3a3000a1dfc1bc80170402497c3bd80030d1e0bb4b1d93990dc6008401180dd068e258a010c6f10dc600143bf83792732005c92f877b00061a3c176963b00420d1c0324021840208544b18d9701661e9c2fd84990091005eb2d800b80060fd4002925f0efe002c9708343068e000c3bd8451088e61cc1f0868f05da58ec2178379001e053c2a6854f040214a43b287990c2a005c010803b00960bccae98215009e3cd4835906920e600f403f826904161edc83d87f90d5e08cc14e86f2809f03f40c185791eca13f4631404b8cfe1b24002877f06f2497c007831d00861b94172804b0c6a013c02b8ea90dee3aaa02bcc070dee15e4745404f9ed2060c83d404b9122226c449889d109222ec1da804b06de1cac6f086f71bc5012e6fd8d2b16ea313201dc6c90402614c6cb97b912c618d4179831d11261b9445d8d4d0f4d008600b80050efe002c001963b0686153c3cc86c90a9a1d9430a877b088e497c294814f25c20d1cc3983e10d1e0bb41bc800f000e00846cb808d0c6a010444982f3063a22ec372802306de29ea010c007002e00143bf800b000658ec1a1854f0f321b242a687650c2a1dec223925f0a520de40a7820125c20d1c228987307c21a3c176800f00b6085431a82f3063a224444986e5113a22ec011804f06de045471596bb1631005e002877f0016000cb1d83430a9e1e64364854d0eca18543bd844724be14a41bc814f068e61cc1f0868f05da003c06f801905e62a2400b83b51086224c31a8c08802f37f42bc8dec8017000c002877b08a261cc1f0925f0d1e0bb4b1d877f06f2003c00b979b004200ec06e81e503aa03a410296f501b20424005804b00ae01a404a897b28e225d409e822b0bde0c0c050879d11361bd4424806f1c125994685406f828634c43568caa80d3001492f877f06f21dec00b802130e65e6c01d80dd03aa0814084897b000a497c3bf83790ef6000c3478017004261ccbcd803b01ba0754b7a820501b2042402b800f2c760bb422880e90016012c0f283e1066251c44ba813d045617bc07b80a10f3a0e34448889b11261bd40c68877109222ec03781e100d243e40408c6280df1b4c0378077028637e47a98cfa80ef31347a98c2080df32940908d2a80d3164c0f08cdd21f1015e00796b710460ea2025c04b00ad002e8eb93c50015015e74685791d59012e0258c751d063a2c6a98deb1c9a092c18084fd2275012e02585791d51012e2bc8c891ac637dc0ad824b0602422201dc021000a497c00b979b00061dec22884470d1e0bb4b1d877f06f2001c01d804b166e2d045918acd15ea092c0138b43278a2c5427e90910ac2453a025c03b000e008400b83e1000a1dec001868f0efe0de492f800f00d22094025889b11262c845648aef102222ec1258301004e0dbc02b801d164e2c44115806f156501a63698769000e00143bd80030d1e1dfc1bc8b3915ee0c040348e2b162e556c2da822b300e51c401b406980ca000a025c03b000e00841f080050efe0de492f8825112622ec0258ac315960c043cf8389158e0e4c8eb8aa8809700ec1f08825112222744148771028e001a01dc0070042005c002877b07c2497c001868f2c761dfc1bc800f16522b4457d8b4516921dd4125801d157a475c260958d112220a444e81468043001492f80172f361dec001844730e61a3c176963b0efe0de4007820101ba001c01d805b00422ca4568804b1691016e5a08b23159a012e125906b0ac2437a010c03b004208ac002877b30e6497c00b979b0efe0de410080dd000e000c228844707c21a3c176800f0da618ec44988bb009e01940254057964a2b244ef8aee809f43fc8708f6520ea09ac2b0872d0cba2c9201dc0050efe0084115877b30e6497c00b979b06f2080406e800307c258ec00780df1b2e0234369863b1122224c414889d117600ea025c6d30c76226c4088e2b022a092c0a1872704dd00ee3698007000a1dec001868f0efe0de492f804b0bfe1cbc1808af700762b0a025c007000a497cc0f8acb00771dcc0a34021800a1decc39925f002e5e6c3bf8379040203740038003088e1a3c1768021042a01040464021800a497c00b877f06f251c40078043004251e43e04017800600143bd84470122005c1a640198402025406f8214802f0014001963b0ef6111c048919124ae497c59883e10d1e0bb43bf8379001e08ac00b853700ca518c07789d500b615bc04987970bd618540a9803b0dea006404a83cd2376012c0278d9f1a42370436c8142809f003c604800f0ed20284448889510525fc46a58d5f03f2276a025ceb901d6483a00cc0930032))) (q (ReplayFast.packedGroup 6 0x5600d84fd0016005c0038011002a003c00280032c76009402c948500260c3461487a88027001c00580050efe0cc47b68013003a0d1c11b8116803b001c19880131eda0e841d1800b290a016400b800524be1dec001868f05da1dfc1bc800f1bce2f6c19e85510eca02bc3cb83d90042036c021861a8037002c00b8007002201645ad401580b207aa008c007002e002c00880150036079c00e401b8022001c00b800b0036007602c8a7a8037004400380170016001492f801b00b22e2a00dc011000e005c00580050ef6000c347925f0efe003c2bc801b0496285c72780592c6651a42e788f3082e1e5c1a3814902a2212c067803526e6179a00dc00b000a497c3bd80030d1e0bb43bf8379003a115c99c844f0036438480290df008a437200ec0150602001492f877b00061a3c176877f06f2003c00c80e901fe3e0200cc0231eb24b840c49042802b00143bf83790022005c003800b00b22eca008c011000a1dec00a801d09fa001c005925f00061a3c176963b0efe0de402c8201003234b46cb824b21c215e42258ccf1bd50066002877f06f2002c0038059040200443bd8015003a005c92f80030d1e0bb430b8019170e24f425086f50dee1e743d386e5008e230c2aa40198c2e1dec00a84fd0b6a1dfc00f86010af2172c3ce86f509420064694401f89fa222444588930f5e53241b7822b04ce0bcc10a845721c10076003800b000a1dec001868f0efe0de402c8bbc803314dc04b9468802b13f42da83010f3e079c3dd4011800e005c00580050ef6000c347963b0efe0de400a822b00222bdc180879f118a21241da805900d50046002877f06f2497c00c88bd105a00445668af5004e5fc45a18053006d0046002925f0efe0de400c88bd114220b436a8769003a0c0400f80370f0e0e3c008401f80a6007c013805914e5007e02c8a86803b2b0cb5d97f100b22be40968036803313f436a829d0f3e0dbc0f0806705e61bd457c935b0f3a01f414293a4802b13f436a829d000a1dec347963b0efe0de492f801d002a0064a6483471122224c41488bb0f3e019c5618af92fe201f401b401d80b22a1200cc4fd000a58ec3bf837924be005430b94c91122226c4498829113a204445d879f06de07840338ac305e61bd457c824b0ee65fc41388663006e01c42049471027a0594518845a802b2b3457a83010075001e00b800b000a497c3bd80030d1e58ec3bf8379001e0c7400a822b068e084c9648019003a00a400382fb005600f427e8167117622f4449880d299209bc13a824b003e2b3201ec03d15da2b1c4418b14807b0bec01e8ddf0236349a01ec1e719ea1ab442289ad1a9100ae00e800f000a1dec92f877f06f2000cb1d868f0016005c00a822b068e084c96480190052001c17d834106060c740158b171bc239941c98cf50712210c31b950b0c2a077c1ed402b85f616d427e8167117622f44068275003e2d0457b83932a15007e038801f00a9001e00780050ef6497c3bf8379000658ec347800b002e00541158347003200740148303000e00ac6288c6b05fa0e4c0f3809c8057001c00780050ef6497c3bf8379000658ec347800b002e00541158347003200740148303005600f4a648c4f18d201841c9809c807b226c4498849117633d41b78c488057006400e80150456005c0058005000658ec3bf8379001e02c401594c90b6a13f444c8893111a22ec0f086f50f3a172c300965b30a500a601480070af251a460e4029860600a467080b11a06329c01dd1b106de204446240298052338c55d8cc709fa0c040f388e52cb62f12014d4c91136224c40888bb0076092c137802901a100ee651879f193d00a613783010af251a4660401d8032001492f877f000658ec00a821325920d1c1158017001e0c0c005877b0d1e0de404a801d1a1632ac55e8d070c2e524c12587731122226c44e88110bae198c13886f5081201c43ce811308b5007600e8e031a62382457d824b00be4b74204807108b6007eb4880dc803b0be400e8b451d7235c44d88cf4803b0e4c17c801d1cda2d242da8cf52a16210a00ec01d0d5a092c0f38ad0803300541158005000658ec007877b0d1e1dfc1bc925f003e00647568cff1d6635a44418dfc803300143bd877f06f2000cb1d868f002a08ac00f801905f600a200cc0050ef61dfc1bc80032c761a3c00780150456007c92f821325920d1c18e800b05da00f400c8cfb026a329200cc0050efe0de492f80191bf20e4c1c4803a80334cf444d881104de092c00c8d2a807b358c59b8ea90496413c0be908880775324b2d8bfc803f003c04a803b191230846268c8b299200661c98388802b00143bf8379001e0c74005925f0ef6000c34782ed003e06b46f3820100324b84024803d002a001c01d98530cfd0056024803d000a497c3bf800b1bce4b8400783790ef6000c34782ed063a007c0d682012c76258c59b981f15e6005455b4049800a497c3bf800b1bce4b8400783790ef6000c34782ed063a007c0d680190402005cb1d8d7f0092258c0398b1715da2ac43308b14809308040039853005619fa01ec00f000a1dfc1bc925f0ef6000c34782ed063a007c00581ad0032379c9708017290a024c100963b060600f40039853179219fc05887690092305c2668c1e80930bf45ab403d8402258c10a80730932365c0598769045e) (q (ReplayFast.packedGroup 5 0x1a6c7b68014801b004c05c800706820014001877b06ea499c000800d0369002e05c800706820d1c00280030ef60de41ba80170c9201741e884070b7e11448b1800b03ae14f440b80d3002224ba00bc0b9000e0d1c2088002802b02e40038341000a1dec1ba963b0c820e5c00040138172001c1a0800500061dec1bc83752f364b2409992c7005e00c43b286670f9e190407a4011a46a039a005c0b9000e0d1c00280030ef60de43a8841101aa0fd422880090f01001e002800301721dec003837906ea0b0c2f887770b7e1d440c88c5b01aa10bc59580130f020f24228844b0a1a002ca47971f002224cc05c800500061d4406a877b06f206442df80130f021144a47875f1bce05441a1850d000e09f404485e31161004e00280030ea202e43bd80d50d1e2cacb1d842f06ea316c0c88007058617c4007877701a6036406b80db007e030401991ef021e282c242801116c600140078003058602e41ba83790ef6001c0c8875101aa58ec3478b2b01a600fc2df852101ae0364060810f066602941f087770be2316c21791ef0066282c06d84850022025400a801317922d7c012876916ae05141c4830a80272f240128095066602c40098b56802b000c3a8800501721dec06a868f01a600fc0198a0b01ae0364060810f0212003c8f78521032216fc16183372a620b1c19e80e300f5004e5af85bf05fa26e400a881f00261e146324015984a54c464a401380a201b460f8c3b19062e7419b4011805a01042c4887510a240fc041400b800a02e4a0c877a800f001405c837500060bb42389267258e0002001c00f000a1dec3bf8379000658ec347800b002e001c008809b002a0164a4280130126018c3c38019071e007400d8c8930a628ca00ecea92f7228ca00dc38f2fe220b442288411801006600880050016001c02c877f06f22ee200ac00524be0044003800b00b22e42008c0070016001492f800f0022005402c8b96802b0044003801700160014001963b0efe0de4007801509822c6c57d8b450b6a0164009876901be006c01b40158022001c00b800b000a1dec001868f2c761dfc1bc800f003a005475c8e6d01d638243b485b50026006c6e24015801e004404a824b000a1dfc1bc800b000e007400c8014803b016406f4019800e002c002925f0ef6000c34782ed0efe0de402c82010032115c99c844f21c2401402290de802b003c00880070016001492f877b00061a3c176877f06f2016410080df21b900460088007001600143bf8379002a0164c294015802200740058007000a1dfc1bc801500b22d5a00ec00700160014001963b00b22d8a00ac7690029006e3c3838f2609) (ReplayFast.packedGroup 1 0x172001c1a3800100ca001400180010012002a000c00d000a000c05c877b06f20dd400780010072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40877 : (runProg 6 (evenMask 217) (s40877,get4 s40877 0) p40877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h64 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40877 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6911,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z4494,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 Z1756 106),(R Z5039 u14 14),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2478 u64 64),Z5638,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z166,Z3750,Z7204,Z166⟩,⟨Z1050,(R (R Z4744 u14 14) u76 76),Z1050,Z1050⟩,⟨Z1908,(R Z5167 u84 84),Z1908,Z1908⟩,⟨(R Z2664 u123 123),Z5794,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3982 u76 76),(R Z7472 u52 52),(R u7 Z342 7)⟩,⟨Z1200,(R Z4840 u76 76),Z1200,Z1200⟩,⟨Z2052,Z5296,Z2052,Z2052⟩,⟨(R Z2849 u63 63),(R (R Z6563 u28 28) u52 52),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4174 u84 84),(R Z7741 u28 28),(R u44 Z553 44)⟩,⟨(R Z1469 u31 31),(R Z4934 u14 14),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u44 Z2259 44),Z5513,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z6807,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3534,(R Z6996 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4590,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z5066 u84 84),Z1802,Z1802⟩,⟨(R u121 Z2538 121),Z5673,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3787,Z7243,(R Z268 u14 14)⟩,⟨Z1078,(R (R Z4763 u76 76) u84 84),Z1078,Z1078⟩,⟨Z1949,Z5210,Z1949,Z1949⟩,⟨(R Z2718 u84 84),Z5820,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4026 u76 76),Z7516,(R u1 Z392 1)⟩,⟨Z1232,(R Z4869 u76 76),Z1232,Z1232⟩,⟨Z2074,Z5428,Z2074,Z2074⟩,⟨Z2874,Z6734,Z2874,Z2874⟩⟩,⟨⟨Z644,Z4240,Z7802,Z644⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z4970 u14 14),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2336,Z5540,Z2336,Z2336⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7052,(R u1 Z40 1)⟩,⟨(R u90 Z910 90),Z4650,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u44 Z1833 44),(R Z5110 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2590,Z5694,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R Z7290 u52 52),(R u7 Z305 7)⟩,⟨Z1115,(R Z4799 u76 76),Z1115,Z1115⟩,⟨Z1971,Z5238,Z1971,Z1971⟩,⟨(R Z2767 u125 125),Z5860,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4076 u14 14),(R Z7589 u28 28),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1316 90),(R Z4889 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2123 121),Z5451,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2923,Z6757,Z2923,Z2923⟩⟩,⟨⟨(R Z704 u94 94),Z4364,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z4988 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5574,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z6861 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,Z7155,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4704,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u108 108),(R Z5135 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2635 u52 52),Z5735,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3874,Z7418,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z4820 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5262,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z6331,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z515,(R Z4132 u84 84),(R (R Z7650 u28 28) u52 52),Z515⟩,⟨Z1370,(R (R Z4914 u14 14) u84 84),Z1370,Z1370⟩,⟨(R u44 Z2198 44),Z5486,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z2962 121),Z6786,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4450,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5009 u14 14),Z1712,Z1712⟩,⟨(R u127 Z2435 127),Z5603,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3508,Z6939,(R u1 Z12 1)⟩,⟨Z811,Z4504,Z811,Z811⟩,⟨Z1765,(R Z5044 u14 14),Z1765,Z1765⟩,⟨Z2495,Z5644,Z2495,Z2495⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3759,Z7216,(R (R Z191 u76 76) u84 84)⟩,⟨Z1056,(R (R Z4748 u14 14) u76 76),Z1056,Z1056⟩,⟨Z1921,(R Z5172 u84 84),Z1921,Z1921⟩,⟨Z2695,Z5800,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z362 71),(R Z3998 u76 76),Z7489,(R u71 Z362 71)⟩,⟨Z1206,(R Z4844 u76 76),Z1206,Z1206⟩,⟨Z2057,Z5301,Z2057,Z2057⟩,⟨(R u127 Z2853 127),Z6717,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4182 u84 84),(R Z7749 u28 28),(R u44 Z561 44)⟩,⟨(R u95 Z1485 95),(R Z4954 u14 14),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5521,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u62 Z3181 62),Z6812,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7020 u52 52),(R u65 Z28 65)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨Z1815,(R Z5090 u84 84),Z1815,Z1815⟩,⟨(R u121 Z2547 121),Z5678,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3803,(R Z7252 u28 28),Z287⟩,⟨Z1084,(R Z4769 u76 76),Z1084,Z1084⟩,⟨Z1953,Z5217,Z1953,Z1953⟩,⟨Z2740,Z5838,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z418 65),(R Z4036 u76 76),(R Z7530 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z4873 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z5434,Z2078,Z2078⟩,⟨(R (R Z2899 u52 52) u64 64),Z6740,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z650,Z4248,(R Z7821 u52 52),Z650⟩,⟨(R u95 Z1600 95),(R Z4974 u14 14),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2345 u125 125),Z5557,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3326,(R Z6837 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7074,(R u1 Z45 1)⟩,⟨Z924,Z4662,Z924,Z924⟩,⟨Z1848,(R Z5116 u84 84),Z1848,Z1848⟩,⟨Z2602,Z5705,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z312 7),Z3835,(R Z7341 u52 52),(R u7 Z312 7)⟩,⟨(R Z1124 u94 94),(R Z4804 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z5245,Z1975,Z1975⟩,⟨Z2772,Z6011,Z2772,Z2772⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4092 u14 14),(R (R Z7595 u28 28) u52 52),(R u106 (R u90 Z476 90) 106)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4895 u76 76),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u106 Z2167 106),Z5458,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2929 u128 128),(R Z6762 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4394,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z4994 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z5582,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R Z6867 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,Z7188,(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z4716,Z973,Z973⟩,⟨Z1876,(R Z5142 u84 84),Z1876,Z1876⟩,⟨Z2642,Z5740,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),Z3878,Z7437,(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4824 u76 76),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2013 71),Z5266,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2812 126),Z6383,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z532,(R Z4142 u84 84),(R Z7691 u28 28),Z532⟩,⟨(R u95 Z1378 95),(R (R Z4919 u14 14) u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2233,Z5491,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6792,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z779 u14 14),Z4464,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1735,(R Z5023 u14 14),Z1735,Z1735⟩,⟨(R u127 Z2443 127),Z5618,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R Z6961 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4526,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R Z5051 u14 14),Z1789,Z1789⟩,⟨(R (R Z2505 u108 108) u128 128),Z5650,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,Z7222,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R (R Z4754 u76 76) u84 84),Z1067,Z1067⟩,⟨Z1925,(R Z5176 u84 84),Z1925,Z1925⟩,⟨Z2703,Z5808,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z366 71),(R Z4006 u76 76),Z7496,(R u71 Z366 71)⟩,⟨Z1217,(R Z4850 u76 76),Z1217,Z1217⟩,⟨Z2064,Z5308,Z2064,Z2064⟩,⟨Z2857,Z6723,Z2857,Z2857⟩⟩,⟨⟨(R Z620 u14 14),Z4206,(R (R Z7757 u28 28) u52 52),(R Z620 u14 14)⟩,⟨(R u62 Z1509 62),(R Z4959 u14 14),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2316,Z5526,Z2316,Z2316⟩,⟨(R u62 Z3192 62),Z6817,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7040,(R u65 Z32 65)⟩,⟨Z880,Z4614,Z880,Z880⟩,⟨Z1819,(R Z5099 u84 84),Z1819,Z1819⟩,⟨Z2556,Z5683,Z2556,Z2556⟩⟩,⟨⟨Z291,Z3821,Z7266,Z291⟩,⟨Z1100,(R Z4773 u76 76),Z1100,Z1100⟩,⟨Z1959,Z5223,Z1959,Z1959⟩,⟨Z2748,Z5843,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4050 u14 14) u84 84),(R Z7568 u28 28),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4879 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2082,Z5440,Z2082,Z2082⟩,⟨Z2905,(R Z6746 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z685,Z4334,Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z4979 u14 14),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2351 62),Z5562,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,(R Z6842 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7100,(R u65 Z65 65)⟩,⟨Z940,Z4680,Z940,Z940⟩,⟨Z1856,(R Z5122 u84 84),Z1856,Z1856⟩,⟨(R Z2610 u122 122),Z5722,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R Z7381 u52 52),(R u7 Z317 7)⟩,⟨Z1129,(R Z4810 u76 76),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5251,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),Z6191,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4104 u14 14),Z7615,(R u106 (R u90 Z486 90) 106)⟩,⟨Z1341,(R Z4901 u76 76),Z1341,Z1341⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5474,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u57 Z2940 57),Z6768,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4408,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z4998 u14 14),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2422 u63 63),Z5590,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3388,(R Z6876 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7194,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4734 u14 14) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1895,(R Z5157 u84 84),Z1895,Z1895⟩,⟨Z2649,Z5747,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3918,(R Z7446 u28 28),Z334⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4830 u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2021 71),Z5283,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),(R Z6455 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4154 u84 84),Z7705,(R Z541 u76 76)⟩,⟨(R Z1391 u123 123),(R Z4925 u14 14),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5496,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u57 Z3032 57),(R Z6796 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z788,Z4480,Z788,Z788⟩,⟨Z1744,(R Z5027 u14 14),Z1744,Z1744⟩,⟨Z2454,Z5625,Z2454,Z2454⟩,⟨Z3469,(R Z6899 u52 52),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z6982 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4540,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R Z5061 u84 84),Z1794,Z1794⟩,⟨(R u57 Z2512 57),Z5659,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3782,(R Z7228 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,(R (R Z4759 u76 76) u84 84),Z1074,Z1074⟩,⟨Z1931,(R Z5185 u84 84),Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z5814,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4018 u76 76),(R Z7510 u52 52),(R u71 Z370 71)⟩,⟨Z1228,(R Z4855 u76 76),Z1228,Z1228⟩,⟨Z2070,Z5423,Z2070,Z2070⟩,⟨(R u127 Z2865 127),(R Z6729 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z628,Z4226,Z7797,Z628⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z4964 u14 14),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2325,Z5530,Z2325,Z2325⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6824,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,Z7045,(R u1 Z36 1)⟩,⟨Z897,Z4636,Z897,Z897⟩,⟨Z1825,(R Z5104 u84 84),Z1825,Z1825⟩,⟨(R Z2584 u52 52),Z5689,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z295,Z3826,Z7275,Z295⟩,⟨Z1106,(R Z4778 u76 76),Z1106,Z1106⟩,⟨Z1965,Z5232,Z1965,Z1965⟩,⟨Z2758,Z5854,Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z4068 u14 14),Z7582,Z436⟩,⟨(R u121 Z1276 121),(R Z4884 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5446,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2914,Z6751,Z2914,Z2914⟩⟩,⟨⟨(R Z699 u94 94),Z4356,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1637 95),(R Z4984 u14 14),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z5567,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3353,Z6856,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7126 u52 52),(R u65 Z69 65)⟩,⟨Z958,Z4696,Z958,Z958⟩,⟨(R Z1865 u108 108),(R Z5131 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2629,Z5729,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R Z7409 u52 52),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z4815 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5255,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),Z6297,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z500,(R Z4116 u14 14),(R Z7633 u28 28),Z500⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z4909 u14 14) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5479,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u57 Z2945 57),Z6780,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4426,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5004 u14 14),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2427 u63 63),Z5594,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R Z7200 u52 52),Z161⟩,⟨Z1032,(R (R Z4739 u14 14) u76 76),Z1032,Z1032⟩,⟨Z1900,(R Z5161 u84 84),Z1900,Z1900⟩,⟨Z2658,Z5790,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3977 u76 76) u84 84),Z7461,(R u7 Z338 7)⟩,⟨Z1193,(R Z4834 u76 76),Z1193,Z1193⟩,⟨Z2041,Z5292,Z2041,Z2041⟩,⟨Z2831,Z6515,Z2831,Z2831⟩⟩,⟨⟨Z547,(R Z4166 u84 84),(R Z7716 u52 52),Z547⟩,⟨(R u90 Z1433 90),(R Z4930 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2249 44),Z5503,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6801,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z800,Z4486,Z800,Z800⟩,⟨(R u106 Z1752 106),(R Z5034 u14 14),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u44 Z2465 44),Z5633,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3489,Z6906,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z6912,(R u1 Z5 1)⟩,⟨Z808,Z4498,Z808,Z808⟩,⟨Z1757,(R Z5040 u14 14),Z1757,Z1757⟩,⟨Z2482,Z5640,Z2482,Z2482⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3754,(R Z7205 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R (R Z4745 u14 14) u76 76),Z1051,Z1051⟩,⟨Z1914,(R Z5168 u84 84),Z1914,Z1914⟩,⟨(R Z2665 u123 123),Z5796,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3990 u76 76),(R Z7477 u52 52),(R u7 Z343 7)⟩,⟨Z1201,(R Z4841 u76 76),Z1201,Z1201⟩,⟨Z2053,Z5298,Z2053,Z2053⟩,⟨(R Z2850 u63 63),Z6679,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4176 u84 84),(R Z7742 u28 28),(R u44 Z555 44)⟩,⟨(R Z1470 u31 31),(R Z4935 u14 14),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u44 Z2260 44),Z5514,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R (R Z6999 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4592,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5067 u84 84),Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z5674,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3789,Z7245,(R Z269 u14 14)⟩,⟨Z1079,(R (R Z4764 u76 76) u84 84),Z1079,Z1079⟩,⟨Z1950,Z5211,Z1950,Z1950⟩,⟨Z2719,Z5830,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),(R Z4028 u76 76),(R Z7520 u52 52),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),(R Z4870 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2075,Z5429,Z2075,Z2075⟩,⟨Z2878,Z6735,Z2878,Z2878⟩⟩,⟨⟨Z646,Z4242,Z7803,Z646⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z4971 u14 14),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2339,Z5551,Z2339,Z2339⟩,⟨Z3319,Z6833,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7069,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z4652,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z1836 44),(R Z5112 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2596,Z5695,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z3831,(R Z7305 u52 52),(R u7 Z306 7)⟩,⟨Z1118,(R Z4800 u76 76),Z1118,Z1118⟩,⟨Z1972,Z5240,Z1972,Z1972⟩,⟨(R Z2769 u125 125),Z5863,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4080 u14 14),(R Z7590 u28 28),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u90 Z1317 90),(R Z4890 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2125 121),Z5452,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2925 u128 128),Z6758,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z705,Z4376,Z705,Z705⟩,⟨Z1659,(R Z4989 u14 14),Z1659,Z1659⟩,⟨(R u126 Z2390 126),Z5575,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R Z7156 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z4710,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1870 u108 108),(R Z5139 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2637 u52 52),Z5736,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R Z7421 u52 52),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4821 u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2007 71),Z5263,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2806 126),(R Z6341 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z517,(R Z4134 u84 84),Z7660,Z517⟩,⟨(R u95 Z1372 95),(R (R Z4915 u14 14) u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2207,Z5488,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z6787,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4454,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1724,(R Z5010 u14 14),Z1724,Z1724⟩,⟨(R u127 Z2437 127),Z5604,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3509,(R Z6944 u52 52),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5045 u14 14),Z1773,Z1773⟩,⟨(R (R Z2501 u108 108) u128 128),Z5645,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3761,(R Z7217 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1058,(R (R Z4749 u14 14) u76 76),Z1058,Z1058⟩,⟨Z1922,(R Z5173 u84 84),Z1922,Z1922⟩,⟨Z2697,Z5802,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z363 71),(R Z4000 u76 76),(R Z7491 u28 28),(R u71 Z363 71)⟩,⟨Z1207,(R Z4845 u76 76),Z1207,Z1207⟩,⟨Z2058,Z5304,Z2058,Z2058⟩,⟨Z2854,Z6718,Z2854,Z2854⟩⟩,⟨⟨(R u44 Z564 44),(R Z4184 u84 84),(R Z7751 u28 28),(R u44 Z564 44)⟩,⟨(R u95 Z1487 95),(R Z4955 u14 14),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2295,Z5523,Z2295,Z2295⟩,⟨(R u62 Z3183 62),Z6813,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7025 u52 52),(R u65 Z29 65)⟩,⟨Z864,Z4606,Z864,Z864⟩,⟨Z1816,(R Z5091 u84 84),Z1816,Z1816⟩,⟨(R u121 Z2548 121),Z5680,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3805,(R Z7254 u28 28),Z288⟩,⟨Z1087,(R Z4770 u76 76),Z1087,Z1087⟩,⟨Z1955,Z5219,Z1955,Z1955⟩,⟨Z2741,Z5839,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z421 65),(R Z4038 u76 76),Z7539,(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R Z4874 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2079,Z5436,Z2079,Z2079⟩,⟨(R (R Z2900 u52 52) u64 64),Z6741,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z651,Z4316,Z7824,Z651⟩,⟨Z1606,(R Z4975 u14 14),Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z5559,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3328,Z6838,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7075,(R u65 Z62 65)⟩,⟨Z926,Z4666,Z926,Z926⟩,⟨Z1850,(R Z5118 u84 84),Z1850,Z1850⟩,⟨Z2605,Z5718,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),Z3841,(R Z7351 u52 52),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R Z4806 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,Z5247,Z1976,Z1976⟩,⟨(R u62 Z2774 62),Z6029,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4094 u14 14),(R Z7596 u28 28),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4896 u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u106 Z2169 106),Z5461,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2930 u128 128),Z6763,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4396,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),(R Z4995 u14 14),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2401,Z5584,Z2401,Z2401⟩,⟨Z3384,Z6868,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,Z7189,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4722,Z976,Z976⟩,⟨Z1879,(R Z5143 u84 84),Z1879,Z1879⟩,⟨Z2643,Z5741,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),Z3879,Z7439,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z4826 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z5277,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z6405,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z535,(R Z4144 u84 84),(R Z7692 u28 28),Z535⟩,⟨(R u95 Z1379 95),(R Z4922 u14 14),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5492,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z780 u14 14),Z4469,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u106 Z1740 106),(R Z5024 u14 14),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u127 Z2444 127),Z5619,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,Z6964,(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z4528,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,(R Z5052 u14 14),Z1790,Z1790⟩,⟨(R (R Z2506 u108 108) u128 128),Z5655,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,Z7224,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z4755 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1926,(R Z5180 u84 84),Z1926,Z1926⟩,⟨Z2704,Z5809,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z367 71),(R Z4008 u76 76),(R Z7499 u52 52),(R u71 Z367 71)⟩,⟨Z1222,(R Z4852 u76 76),Z1222,Z1222⟩,⟨Z2067,Z5310,Z2067,Z2067⟩,⟨(R u127 Z2859 127),Z6724,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z621 u14 14),Z4208,(R (R Z7761 u28 28) u52 52),(R Z621 u14 14)⟩,⟨(R u62 Z1515 62),(R Z4960 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2318,Z5527,Z2318,Z2318⟩,⟨(R u62 Z3193 62),Z6818,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7041,(R u65 Z33 65)⟩,⟨(R Z885 u26 26),Z4622,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u44 Z1820 44),(R Z5100 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2560,Z5684,Z2560,Z2560⟩⟩,⟨⟨Z292,Z3823,Z7267,Z292⟩,⟨Z1101,(R Z4775 u76 76),Z1101,Z1101⟩,⟨Z1961,Z5224,Z1961,Z1961⟩,⟨Z2751,Z5844,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4052 u14 14) u84 84),(R Z7576 u52 52),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4880 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨Z2907,Z6747,Z2907,Z2907⟩⟩,⟨⟨Z689,Z4342,Z689,Z689⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z4980 u14 14),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u62 Z2356 62),Z5563,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6843 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7105 u52 52),(R u65 Z66 65)⟩,⟨Z942,Z4682,Z942,Z942⟩,⟨Z1857,(R Z5125 u84 84),Z1857,Z1857⟩,⟨(R Z2611 u122 122),Z5723,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,Z7398,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z4811 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5252,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2783 62),(R Z6195 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z493,(R Z4108 u14 14),(R Z7616 u52 52),Z493⟩,⟨Z1355,(R (R Z4904 u14 14) u84 84),Z1355,Z1355⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5475,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u57 Z2941 57),Z6772,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4412,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z4999 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z5591,Z2423,Z2423⟩,⟨Z3390,Z6877,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z153,Z3696,Z7195,Z153⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4736 u14 14) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1897,(R Z5158 u84 84),Z1897,Z1897⟩,⟨Z2651,Z5748,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),Z3947,(R Z7448 u28 28),(R u7 Z335 7)⟩,⟨Z1182,(R Z4831 u76 76),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5286,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2821,(R Z6493 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R Z543 u76 76),(R Z4158 u84 84),Z7707,(R Z543 u76 76)⟩,⟨(R u90 Z1421 90),(R Z4926 u14 14),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2241 u123 123),Z5497,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3033 57),Z6798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z794,Z4481,Z794,Z794⟩,⟨(R u106 Z1746 106),(R Z5029 u14 14),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u44 Z2459 44),Z5629,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3470,Z6900,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z6990 u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4542,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,(R Z5062 u84 84),Z1796,Z1796⟩,⟨(R u57 Z2515 57),Z5660,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,(R Z7236 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,(R (R Z4760 u76 76) u84 84),Z1075,Z1075⟩,⟨Z1933,(R Z5188 u84 84),Z1933,Z1933⟩,⟨(R Z2715 u84 84),Z5817,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z386,(R Z4020 u76 76),Z7511,Z386⟩,⟨(R Z1229 u84 84),(R Z4856 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,Z5424,Z2071,Z2071⟩,⟨(R u127 Z2866 127),Z6730,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z631,Z4232,Z7798,Z631⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z4966 u14 14),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2330,Z5535,Z2330,Z2330⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z6827 u52 52),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7046,(R u1 Z37 1)⟩,⟨(R u90 Z899 90),Z4638,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u44 Z1827 44),(R Z5107 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2586 u52 52),Z5690,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z296,Z3827,(R Z7276 u52 52),Z296⟩,⟨Z1108,(R Z4779 u76 76),Z1108,Z1108⟩,⟨Z1966,Z5233,Z1966,Z1966⟩,⟨Z2761,Z5855,Z2761,Z2761⟩⟩,⟨⟨Z440,(R Z4070 u14 14),Z7583,Z440⟩,⟨(R u121 Z1277 121),(R Z4885 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5447,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2916,Z6753,Z2916,Z2916⟩⟩,⟨⟨(R Z701 u94 94),Z4358,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u95 Z1638 95),(R Z4985 u14 14),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 Z2382 126),Z5569,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z6857,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7132 u28 28),(R u65 Z70 65)⟩,⟨Z961,Z4698,Z961,Z961⟩,⟨(R Z1866 u108 108),(R Z5132 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2630,Z5732,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),Z3866,Z7412,(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z4817 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5256,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z6299,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z503,(R Z4122 u84 84),(R Z7641 u52 52),Z503⟩,⟨(R Z1365 u28 28),(R (R Z4910 u14 14) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,Z5481,Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z6782,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4434,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1703 65),(R Z5005 u14 14),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z5595,Z2428,Z2428⟩,⟨Z3417,Z6886,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3738,Z7201,Z162⟩,⟨Z1044,(R (R Z4740 u14 14) u76 76),Z1044,Z1044⟩,⟨Z1902,(R Z5162 u84 84),Z1902,Z1902⟩,⟨(R Z2660 u123 123),Z5791,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3978 u76 76) u84 84),Z7463,(R u7 Z339 7)⟩,⟨Z1195,(R Z4835 u76 76),Z1195,Z1195⟩,⟨Z2042,Z5293,Z2042,Z2042⟩,⟨Z2832,(R Z6527 u52 52),Z2832,Z2832⟩⟩,⟨⟨Z548,(R Z4168 u84 84),(R Z7721 u52 52),Z548⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4931 u14 14),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2250 44),Z5506,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6803,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z804,Z4488,Z804,Z804⟩,⟨(R u106 Z1753 106),(R Z5036 u14 14),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u44 Z2467 44),Z5634,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3495,(R Z6907 u28 28),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z6933,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z4500,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1758 106),(R Z5042 u14 14),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2484,Z5641,Z2484,Z2484⟩⟩,⟨⟨(R Z189 u76 76),Z3756,Z7208,(R Z189 u76 76)⟩,⟨Z1053,(R (R Z4746 u14 14) u76 76),Z1053,Z1053⟩,⟨Z1919,(R Z5169 u84 84),Z1919,Z1919⟩,⟨Z2693,Z5798,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),(R Z3994 u76 76),(R Z7481 u52 52),(R u7 Z344 7)⟩,⟨Z1203,(R Z4842 u76 76),Z1203,Z1203⟩,⟨Z2054,Z5299,Z2054,Z2054⟩,⟨(R Z2851 u63 63),Z6713,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z557,(R Z4178 u84 84),(R Z7743 u28 28),Z557⟩,⟨Z1472,(R Z4952 u14 14),Z1472,Z1472⟩,⟨(R u44 Z2261 44),Z5515,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6810,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,Z7009,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4594,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,(R Z5068 u84 84),Z1813,Z1813⟩,⟨(R u121 Z2542 121),Z5675,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z3792,(R Z7246 u52 52),Z270⟩,⟨Z1081,(R (R Z4765 u76 76) u84 84),Z1081,Z1081⟩,⟨Z1951,Z5215,Z1951,Z1951⟩,⟨Z2731,Z5832,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z404 1),(R Z4030 u76 76),(R Z7525 u28 28),(R u1 Z404 1)⟩,⟨(R Z1234 u84 84),(R Z4871 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2076,Z5431,Z2076,Z2076⟩,⟨Z2882,Z6737,Z2882,Z2882⟩⟩,⟨⟨Z647,Z4244,(R Z7810 u52 52),Z647⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z4972 u14 14),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2342 u125 125),Z5552,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,Z6834,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7071,(R u1 Z42 1)⟩,⟨Z917,Z4654,Z917,Z917⟩,⟨Z1845,(R Z5113 u84 84),Z1845,Z1845⟩,⟨Z2598,Z5696,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z308 7),Z3832,(R Z7310 u28 28),(R u7 Z308 7)⟩,⟨Z1121,(R Z4801 u76 76),Z1121,Z1121⟩,⟨Z1973,Z5241,Z1973,Z1973⟩,⟨(R Z2770 u125 125),Z5864,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4086 u14 14),(R Z7591 u28 28),(R u90 Z472 90)⟩,⟨(R u90 Z1322 90),(R Z4891 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2126 121),Z5456,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2926 u128 128),Z6759,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4380,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z4991 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z5578,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3375,Z6864,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3671,Z7158,(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4712,Z969,Z969⟩,⟨Z1871,(R Z5140 u84 84),Z1871,Z1871⟩,⟨(R Z2638 u52 52),Z5738,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3876,(R Z7432 u52 52),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z4822 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z5264,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),Z6359,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z518,(R Z4136 u84 84),(R Z7676 u52 52),Z518⟩,⟨(R u95 Z1373 95),(R (R Z4916 u14 14) u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2209,Z5489,Z2209,Z2209⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6788,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z758,Z4458,Z758,Z758⟩,⟨Z1731,(R Z5021 u14 14),Z1731,Z1731⟩,⟨(R u127 Z2439 127),Z5606,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3510,(R Z6949 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4518,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5048 u14 14),Z1787,Z1787⟩,⟨(R (R Z2503 u108 108) u128 128),Z5647,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z194,Z3762,Z7220,Z194⟩,⟨Z1060,(R (R Z4751 u76 76) u84 84),Z1060,Z1060⟩,⟨Z1923,(R Z5174 u84 84),Z1923,Z1923⟩,⟨Z2698,Z5804,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z364 71),(R Z4002 u76 76),Z7494,(R u71 Z364 71)⟩,⟨Z1210,(R Z4846 u76 76),Z1210,Z1210⟩,⟨Z2061,Z5305,Z2061,Z2061⟩,⟨Z2855,Z6719,Z2855,Z2855⟩⟩,⟨⟨Z599,Z4200,(R (R Z7752 u28 28) u52 52),Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4957 u14 14),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2304,Z5524,Z2304,Z2304⟩,⟨(R u62 Z3190 62),Z6815,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7038,(R u65 Z30 65)⟩,⟨Z868,Z4610,Z868,Z868⟩,⟨Z1817,(R Z5095 u84 84),Z1817,Z1817⟩,⟨(R u121 Z2550 121),Z5681,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3806,(R (R Z7255 u28 28) u52 52),Z289⟩,⟨Z1088,(R Z4771 u76 76),Z1088,Z1088⟩,⟨Z1956,Z5220,Z1956,Z1956⟩,⟨Z2744,Z5840,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z422 65),(R Z4040 u76 76),Z7547,(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R Z4876 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2080,Z5437,Z2080,Z2080⟩,⟨(R (R Z2903 u52 52) u64 64),Z6743,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z679,Z4318,(R Z7825 u52 52),Z679⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z4976 u14 14),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R Z2347 u125 125),Z5560,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7080 u52 52),(R u65 Z63 65)⟩,⟨Z935,Z4676,Z935,Z935⟩,⟨Z1851,(R Z5120 u84 84),Z1851,Z1851⟩,⟨(R Z2607 u122 122),Z5719,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R Z7357 u28 28),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z4807 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,Z5249,Z1977,Z1977⟩,⟨(R u62 Z2777 62),Z6031,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4096 u14 14),Z7605,(R u106 Z484 106)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4898 u76 76),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u106 Z2171 106),Z5462,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2938 57),Z6765,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4400,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z4996 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,Z5587,Z2402,Z2402⟩,⟨Z3385,Z6869,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,Z7191,(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z4724,Z982,Z982⟩,⟨Z1893,(R Z5145 u84 84),Z1893,Z1893⟩,⟨Z2645,Z5744,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R Z7442 u52 52),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4827 u76 76),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u71 Z2018 71),Z5278,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z6407,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z538,(R Z4146 u84 84),(R (R Z7695 u28 28) u52 52),Z538⟩,⟨Z1381,(R Z4923 u14 14),Z1381,Z1381⟩,⟨(R (R Z2238 u108 108) u123 123),Z5494,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z783,Z4470,Z783,Z783⟩,⟨Z1741,(R Z5025 u14 14),Z1741,Z1741⟩,⟨(R u127 Z2446 127),Z5622,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z6969 u52 52),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4532,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R Z5054 u14 14),Z1791,Z1791⟩,⟨Z2507,Z5657,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,(R Z7225 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R (R Z4756 u76 76) u84 84),Z1072,Z1072⟩,⟨Z1928,(R Z5183 u84 84),Z1928,Z1928⟩,⟨Z2706,Z5811,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z368 71),(R Z4014 u76 76),Z7501,(R u71 Z368 71)⟩,⟨Z1223,(R Z4853 u76 76),Z1223,Z1223⟩,⟨Z2068,Z5418,Z2068,Z2068⟩,⟨(R u127 Z2860 127),Z6725,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z624 u14 14),Z4212,(R Z7762 u28 28),(R Z624 u14 14)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z4962 u14 14),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2320,Z5528,Z2320,Z2320⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6819 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7042,(R u65 Z34 65)⟩,⟨(R Z889 u26 26),Z4624,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1822,(R Z5102 u84 84),Z1822,Z1822⟩,⟨(R Z2581 u52 52),Z5685,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z293,Z3824,Z7272,Z293⟩,⟨Z1102,(R Z4776 u76 76),Z1102,Z1102⟩,⟨Z1962,Z5227,Z1962,Z1962⟩,⟨Z2755,Z5845,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),(R Z4056 u14 14),(R Z7578 u28 28),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4881 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2095 57),Z5443,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2910,Z6749,Z2910,Z2910⟩⟩,⟨⟨Z693,Z4348,Z693,Z693⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z4982 u14 14),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2362 62),Z5564,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R (R Z6846 u28 28) u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7121,(R u65 Z67 65)⟩,⟨Z943,Z4684,Z943,Z943⟩,⟨Z1860,(R Z5129 u84 84),Z1860,Z1860⟩,⟨(R Z2612 u122 122),Z5726,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3861,Z7400,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4813 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5253,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2786 62),Z6215,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z496,(R Z4112 u14 14),(R Z7621 u52 52),Z496⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z4907 u14 14) u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5476,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u57 Z2942 57),(R Z6777 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4416,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1698 65),(R Z5000 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2425 u63 63),Z5592,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3412,(R Z6881 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3725,Z7197,Z158⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4737 u14 14) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1898,(R Z5159 u84 84),Z1898,Z1898⟩,⟨Z2652,Z5750,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3974 u14 14) u76 76),(R Z7450 u28 28),(R u7 Z336 7)⟩,⟨Z1187,(R Z4832 u76 76),Z1187,Z1187⟩,⟨(R u71 Z2023 71),Z5288,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6509,Z2825,Z2825⟩⟩,⟨⟨(R Z544 u76 76),(R Z4162 u84 84),Z7713,(R Z544 u76 76)⟩,⟨(R u90 Z1424 90),(R Z4928 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2247 44),Z5500,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 Z3034 57),Z6799,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z798,Z4483,Z798,Z798⟩,⟨(R u106 Z1749 106),(R Z5030 u14 14),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u44 Z2461 44),Z5630,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3471,Z6903,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z6993 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4544,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R Z5064 u84 84),Z1797,Z1797⟩,⟨(R u57 Z2518 57),Z5661,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,(R Z7238 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z4761 u76 76) u84 84),Z1076,Z1076⟩,⟨Z1937,(R Z5190 u84 84),Z1937,Z1937⟩,⟨(R Z2716 u84 84),Z5818,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z387,(R Z4022 u76 76),(R Z7512 u28 28),Z387⟩,⟨(R Z1230 u84 84),(R Z4857 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2072,Z5425,Z2072,Z2072⟩,⟨(R u127 Z2868 127),Z6731,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z632,Z4236,Z7800,Z632⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z4967 u14 14),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2332,Z5536,Z2332,Z2332⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6829 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7047,(R u1 Z38 1)⟩,⟨(R u90 Z907 90),Z4640,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u44 Z1829 44),(R Z5108 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2587,Z5691,Z2587,Z2587⟩⟩,⟨⟨Z298,Z3828,Z7278,Z298⟩,⟨Z1109,(R Z4781 u76 76),Z1109,Z1109⟩,⟨Z1968,Z5235,Z1968,Z1968⟩,⟨Z2764,Z5857,Z2764,Z2764⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4072 u14 14),(R Z7586 u52 52),(R (R Z461 u14 14) u26 26)⟩,⟨(R u121 Z1279 121),(R Z4886 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5448,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2917,(R Z6754 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R Z702 u94 94),Z4360,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u95 Z1640 95),(R Z4986 u14 14),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2384 126),Z5570,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z6858,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,Z7145,(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z4700,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1867,(R Z5133 u84 84),Z1867,Z1867⟩,⟨Z2632,Z5733,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z3868,Z7415,(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z4818 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z5260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),Z6307,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z512,(R Z4124 u84 84),(R Z7646 u28 28),Z512⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z4912 u14 14) u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u44 Z2194 44),Z5484,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z2948 57),(R Z6783 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4442,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5006 u14 14),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2430 127),Z5599,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z163,Z3739,Z7202,Z163⟩,⟨Z1046,(R (R Z4742 u14 14) u76 76),Z1046,Z1046⟩,⟨Z1903,(R Z5163 u84 84),Z1903,Z1903⟩,⟨(R Z2661 u123 123),Z5792,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3979 u76 76) u84 84),(R Z7466 u52 52),(R u7 Z340 7)⟩,⟨Z1197,(R Z4836 u76 76),Z1197,Z1197⟩,⟨Z2044,Z5294,Z2044,Z2044⟩,⟨(R Z2847 u63 63),(R Z6549 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4170 u84 84),(R Z7725 u52 52),(R u44 Z550 44)⟩,⟨Z1447,(R Z4932 u14 14),Z1447,Z1447⟩,⟨(R u44 Z2251 44),Z5509,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z6804 u52 52),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z805 u76 76),Z4490,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1754,(R Z5037 u14 14),Z1754,Z1754⟩,⟨Z2469,Z5635,Z2469,Z2469⟩,⟨Z3498,Z6909,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z6936 u28 28),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4502,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1761,(R Z5043 u14 14),Z1761,Z1761⟩,⟨Z2489,Z5643,Z2489,Z2489⟩⟩,⟨⟨(R Z190 u84 84),Z3757,(R Z7213 u52 52),(R Z190 u84 84)⟩,⟨Z1054,(R (R Z4747 u14 14) u76 76),Z1054,Z1054⟩,⟨Z1920,(R Z5170 u84 84),Z1920,Z1920⟩,⟨Z2694,Z5799,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),(R Z3996 u76 76),(R Z7488 u52 52),(R u71 Z361 71)⟩,⟨Z1205,(R Z4843 u76 76),Z1205,Z1205⟩,⟨Z2055,Z5300,Z2055,Z2055⟩,⟨Z2852,Z6714,Z2852,Z2852⟩⟩,⟨⟨(R u44 Z559 44),(R Z4180 u84 84),(R (R Z7746 u28 28) u52 52),(R u44 Z559 44)⟩,⟨(R u95 Z1484 95),(R Z4953 u14 14),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u44 Z2262 44),Z5519,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6811,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7014 u52 52),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4598,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5071 u84 84),Z1814,Z1814⟩,⟨(R u121 Z2544 121),Z5676,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z285,Z3801,(R Z7250 u28 28),Z285⟩,⟨Z1082,(R (R Z4766 u76 76) u84 84),Z1082,Z1082⟩,⟨Z1952,Z5216,Z1952,Z1952⟩,⟨Z2735,Z5835,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R Z4034 u76 76),(R (R Z7529 u28 28) u52 52),(R u65 Z415 65)⟩,⟨Z1235,(R Z4872 u76 76),Z1235,Z1235⟩,⟨Z2077,Z5432,Z2077,Z2077⟩,⟨Z2888,(R Z6738 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z649,Z4246,Z7818,Z649⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z4973 u14 14),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2344 u125 125),Z5556,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3322,Z6836,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z7072 u28 28),(R u1 Z44 1)⟩,⟨Z922,Z4658,Z922,Z922⟩,⟨Z1847,(R Z5115 u84 84),Z1847,Z1847⟩,⟨Z2599,Z5702,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R Z7333 u28 28),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R Z4802 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,Z5242,Z1974,Z1974⟩,⟨(R Z2771 u125 125),Z5869,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4088 u14 14),(R Z7592 u28 28),(R u106 Z473 106)⟩,⟨(R u90 Z1328 90),(R Z4892 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2128 121),Z5457,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2928 u128 128),Z6761,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4392,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z4993 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z5581,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3378,Z6866,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,Z7181,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z4714,Z971,Z971⟩,⟨Z1873,(R Z5141 u84 84),Z1873,Z1873⟩,⟨Z2640,Z5739,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z329 71),Z3877,(R Z7434 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z4823 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5265,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2809 126),(R Z6363 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z519,(R Z4138 u84 84),(R Z7690 u28 28),Z519⟩,⟨Z1375,(R (R Z4918 u14 14) u84 84),Z1375,Z1375⟩,⟨Z2226,Z5490,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6791 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z777,Z4462,Z777,Z777⟩,⟨(R Z1734 u42 42),(R Z5022 u14 14),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u127 Z2441 127),Z5617,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3430,Z6893,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R Z6957 u52 52),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),Z4524,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1788,(R Z5049 u14 14),Z1788,Z1788⟩,⟨(R Z2504 u128 128),Z5648,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,Z7221,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,(R (R Z4753 u76 76) u84 84),Z1062,Z1062⟩,⟨Z1924,(R Z5175 u84 84),Z1924,Z1924⟩,⟨Z2700,Z5805,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z365 71),(R Z4004 u76 76),Z7495,(R u71 Z365 71)⟩,⟨Z1212,(R Z4847 u76 76),Z1212,Z1212⟩,⟨Z2062,Z5307,Z2062,Z2062⟩,⟨(R u127 Z2856 127),Z6720,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z615,Z4202,(R Z7754 u28 28),Z615⟩,⟨(R u62 Z1504 62),(R Z4958 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,Z5525,Z2310,Z2310⟩,⟨(R u62 Z3191 62),(R Z6816 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,Z7039,(R u65 Z31 65)⟩,⟨Z877,Z4612,Z877,Z877⟩,⟨Z1818,(R Z5097 u84 84),Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z5682,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z3818,Z7265,Z290⟩,⟨Z1098,(R Z4772 u76 76),Z1098,Z1098⟩,⟨Z1957,Z5222,Z1957,Z1957⟩,⟨Z2746,Z5841,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z424 65),(R Z4042 u76 76),(R Z7559 u52 52),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4877 u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2081,Z5438,Z2081,Z2081⟩,⟨(R (R Z2904 u52 52) u64 64),Z6745,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z683,Z4322,(R Z7830 u52 52),Z683⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z4977 u14 14),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2348,Z5561,Z2348,Z2348⟩,⟨Z3335,(R Z6841 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7096,(R u65 Z64 65)⟩,⟨Z938,Z4678,Z938,Z938⟩,⟨Z1854,(R Z5121 u84 84),Z1854,Z1854⟩,⟨(R Z2608 u122 122),Z5720,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R Z7375 u52 52),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z4808 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),Z5250,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),Z6189,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4100 u14 14),Z7613,(R u106 (R u90 Z485 90) 106)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4899 u76 76),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u106 Z2180 106),Z5473,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2939 57),Z6766,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4404,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z4997 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2408,Z5589,Z2408,Z2408⟩,⟨Z3386,Z6875,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,(R Z7192 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4733 u14 14) u76 76) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1894,(R Z5146 u84 84),Z1894,Z1894⟩,⟨Z2646,Z5745,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),(R Z3903 u84 84),(R Z7445 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z4829 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5282,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),(R Z6443 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4148 u84 84),(R Z7696 u28 28),(R Z540 u76 76)⟩,⟨(R u95 Z1384 95),(R Z4924 u14 14),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5495,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z787,Z4478,Z787,Z787⟩,⟨(R u106 Z1743 106),(R Z5026 u14 14),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2449,Z5623,Z2449,Z2449⟩,⟨Z3449,Z6898,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R Z6980 u52 52),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4536,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,(R Z5060 u84 84),Z1793,Z1793⟩,⟨(R u57 Z2509 57),Z5658,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,Z7227,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,(R (R Z4757 u76 76) u84 84),Z1073,Z1073⟩,⟨Z1929,(R Z5184 u84 84),Z1929,Z1929⟩,⟨Z2709,Z5812,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z369 71),(R Z4016 u76 76),Z7506,(R u71 Z369 71)⟩,⟨Z1224,(R Z4854 u76 76),Z1224,Z1224⟩,⟨Z2069,Z5419,Z2069,Z2069⟩,⟨(R u127 Z2862 127),Z6726,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z625,Z4218,(R (R Z7768 u28 28) u52 52),Z625⟩,⟨(R u95 Z1585 95),(R Z4963 u14 14),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2323,Z5529,Z2323,Z2323⟩,⟨(R u126 Z3207 126),Z6822,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R Z7043 u28 28),Z35⟩,⟨(R u90 Z895 90),Z4634,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u44 Z1823 44),(R Z5103 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2582 u52 52),Z5687,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z294,Z3825,Z7273,Z294⟩,⟨Z1103,(R Z4777 u76 76),Z1103,Z1103⟩,⟨Z1963,Z5228,Z1963,Z1963⟩,⟨Z2757,Z5850,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),(R Z4064 u14 14),Z7581,(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z4883 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5445,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2911,Z6750,Z2911,Z2911⟩⟩,⟨⟨Z696,Z4352,Z696,Z696⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4983 u14 14),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z5566,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z6847 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7123,(R u65 Z68 65)⟩,⟨Z956,Z4688,Z956,Z956⟩,⟨Z1863,(R Z5130 u84 84),Z1863,Z1863⟩,⟨Z2613,Z5727,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3862,Z7404,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z4814 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5254,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2787 62),(R Z6255 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z499,(R Z4114 u14 14),(R Z7625 u52 52),Z499⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z4908 u14 14) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5478,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2944 57),Z6779,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4422,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5003 u14 14),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2426 u63 63),Z5593,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z160,Z3733,Z7199,Z160⟩,⟨Z1023,(R (R Z4738 u14 14) u76 76),Z1023,Z1023⟩,⟨Z1899,(R Z5160 u84 84),Z1899,Z1899⟩,⟨Z2655,Z5789,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3976 u14 14) u76 76),(R (R Z7451 u28 28) u52 52),(R u7 Z337 7)⟩,⟨Z1189,(R Z4833 u76 76),Z1189,Z1189⟩,⟨Z2030,Z5289,Z2030,Z2030⟩,⟨Z2826,Z6513,Z2826,Z2826⟩⟩,⟨⟨Z545,(R Z4164 u84 84),Z7715,Z545⟩,⟨Z1427,(R Z4929 u14 14),Z1427,Z1427⟩,⟨(R u44 Z2248 44),Z5501,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3071,Z6800,Z3071,Z3071⟩⟩,⟨⟨Z799,Z4484,Z799,Z799⟩,⟨Z1750,(R Z5033 u14 14),Z1750,Z1750⟩,⟨Z2463,Z5632,Z2463,Z2463⟩,⟨Z3472,Z6905,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R Z6995 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4546,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z5065 u84 84),Z1799,Z1799⟩,⟨(R u121 Z2535 121),Z5672,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3786,Z7241,Z247⟩,⟨Z1077,(R (R Z4762 u76 76) u84 84),Z1077,Z1077⟩,⟨Z1945,Z5209,Z1945,Z1945⟩,⟨(R Z2717 u84 84),Z5819,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4024 u76 76),Z7515,(R u1 Z389 1)⟩,⟨(R Z1231 u84 84),(R Z4868 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2073,Z5426,Z2073,Z2073⟩,⟨(R u127 Z2869 127),Z6733,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z635,Z4238,(R Z7801 u52 52),Z635⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z4968 u14 14),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2334,Z5539,Z2334,Z2334⟩,⟨Z3317,Z6831,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7051 u52 52),(R u1 Z39 1)⟩,⟨(R u90 Z908 90),Z4642,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1831,(R Z5109 u84 84),Z1831,Z1831⟩,⟨Z2589,Z5693,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z304 7),Z3829,Z7284,(R u7 Z304 7)⟩,⟨Z1114,(R Z4782 u76 76),Z1114,Z1114⟩,⟨Z1969,Z5236,Z1969,Z1969⟩,⟨(R Z2766 u125 125),Z5858,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4074 u14 14),Z7587,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R Z4887 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z5449,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2920,Z6756,Z2920,Z2920⟩⟩,⟨⟨(R Z703 u94 94),Z4362,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1649,(R Z4987 u14 14),Z1649,Z1649⟩,⟨(R u126 (R u106 Z2386 106) 126),Z5573,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3359,Z6860,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7153,Z88⟩,⟨(R Z966 u84 84),Z4702,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5134 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2634 u52 52),Z5734,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3873,Z7416,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z4819 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z5261,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2800 126),(R Z6311 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z514,(R Z4130 u84 84),(R Z7647 u28 28),Z514⟩,⟨Z1369,(R (R Z4913 u14 14) u84 84),Z1369,Z1369⟩,⟨(R u44 Z2196 44),Z5485,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z2961 121),Z6785,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4446,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1706,(R Z5008 u14 14),Z1706,Z1706⟩,⟨(R u127 Z2433 127),Z5602,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z164,Z3741,Z7203,Z164⟩,⟨Z1049,(R (R Z4743 u14 14) u76 76),Z1049,Z1049⟩,⟨Z1905,(R Z5165 u84 84),Z1905,Z1905⟩,⟨(R Z2663 u123 123),Z5793,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3980 u76 76) u84 84),Z7469,(R u7 Z341 7)⟩,⟨Z1199,(R Z4838 u76 76),Z1199,Z1199⟩,⟨Z2047,Z5295,Z2047,Z2047⟩,⟨Z2848,(R Z6551 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z551,(R Z4172 u84 84),(R Z7732 u52 52),Z551⟩,⟨Z1455,(R Z4933 u14 14),Z1455,Z1455⟩,⟨(R u44 Z2252 44),Z5512,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z6805,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z806 u76 76),Z4492,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 Z1755 106),(R Z5038 u14 14),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u44 Z2472 44),Z5636,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3500,Z6910,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40877 ok40877)
