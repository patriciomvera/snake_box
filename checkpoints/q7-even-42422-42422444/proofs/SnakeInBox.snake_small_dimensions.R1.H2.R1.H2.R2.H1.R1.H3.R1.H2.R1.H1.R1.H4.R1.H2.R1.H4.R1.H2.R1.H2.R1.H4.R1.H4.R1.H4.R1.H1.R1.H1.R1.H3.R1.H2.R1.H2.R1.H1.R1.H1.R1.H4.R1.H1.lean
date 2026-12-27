import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s37004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 7674737338654227218470) (lf 90117)) (node (lf 12819095703) (lf 139653278580760) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 1867834) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712016101) (lf 891794094777597960) (lf 16712016101) (lf 16712016101))) (node (node (lf 352267) (lf 11543863392) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 1026937273742688284) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 14631403610) (lf 1663051) (lf 1663051)) (node (lf 17114783959) (lf 6272559594774731063308) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 116557293027412) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 16644407416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 138001863180296) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7674638249566820237332) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 1144013269854748696) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719541) (lf 8043645207327418089526) (lf 106115288719541) (lf 106115288719541)) (node (lf 119861130412190) (lf 1130500274499485732) (lf 119861130412190) (lf 119861130412190)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597573) (lf 9060171800) (lf 882809992917844030) (lf 1597573)) (node (lf 864779649745649808) (lf 6715425576528734748700) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 116561118134336) (lf 14161633475) (lf 14161633475)) (node (lf 7449944145) (lf 891797393312530440) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552835717) (lf 125356406300724) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637881009) (lf 1035953269090598940) (lf 15637881009) (lf 15637881009)) (node (lf 114912724082829) (lf 1144030862041153620) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854497302812360888) (lf 7010456379322219577356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 136347495694347) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 1116991671687921716) (lf 3557187603) (lf 3557187603)) (node (lf 14295802005) (lf 1130507969470382092) (lf 14295802005) (lf 14295802005)) (node (lf 3424537) (lf 7305604289999667413014) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603027) (lf 15301296152) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 828753601639006240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 126452897726488) (lf 7674728344649111994430) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 100066027552796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 1117018064799334464) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007219) (lf 101166210138120) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 117653516009483) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1035927981396901942) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1117012562409160794) (lf 5302214727) (lf 5302214727)) (node (lf 17114783983) (lf 891813890684928012) (lf 17114783983) (lf 17114783983))) (node (node (lf 117110136283283) (lf 819740897712504856) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 8043735278220454035508) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 138001058545686) (lf 14430036119) (lf 14430036119)) (node (lf 3277089) (lf 7305703369191469744150) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 6443040792) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 9150620988537844842550) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 138001461477438) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8781532972581023940640) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 864776896805077020) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 14630469704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023543) (lf 882809985133166600) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 125358554054740) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 17047519358) (lf 6510223439) (lf 6510223439)) (node (lf 3449251) (lf 7674539170375017906196) (lf 3449251) (lf 3449251))) (node (node (lf 47832446984211) (lf 13691617304) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 1035953270701211700) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698504347) (lf 1130517866014703642) (lf 14698504347) (lf 14698504347)) (node (lf 3211569) (lf 7674755344256643710998) (lf 3211569) (lf 3211569))) (node (node (lf 8117414155484147122316) (lf 1144030862041055256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926222913568) (lf 139646433034298) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 1130534361910591562) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506545) (lf 7674737337554715590692) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286727) (lf 3539327) (lf 1044936280029069354) (lf 286727)) (node (lf 53330676293663) (lf 810742501396086812) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602263833815416992) (lf 16643981370) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449927727) (lf 720658405899026440) (lf 7449927727) (lf 7449927727))) (node (node (lf 1400971) (lf 139649520484363) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 8043744272225569259548) (lf 15503646887) (lf 15503646887)) (node (lf 1486237360290619402) (lf 139651667968096) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 117656804655190) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 7084369478396991160372) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 138002668584968) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 909828289731313684) (lf 3326223) (lf 3326223))) (node (node (lf 50029859676187) (lf 981884780365135896) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 9150449851752004452406) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144034166482518174) (lf 1130517866685792292) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3375425) (lf 891813891624452122) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 105557411430411) (lf 891820490707484740) (lf 1597575)) (node (lf 2617548835) (lf 8043591149838238384156) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 981890278326222912) (lf 46734143692867) (lf 46734143692867)) (node (lf 860209) (lf 765699900402040840) (lf 860209) (lf 860209))) (node (node (lf 7527046280383705464964) (lf 864791193073483830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127555698213028) (lf 9150620974244193681436) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724033677) (lf 136353669906516) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056413) (lf 6272613637970259607564) (lf 2056413) (lf 2056413))) (node (node (lf 29139004497941) (lf 136354743648267) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 1540295949585891350) (lf 1130534357749841932) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195163) (lf 828750302432985110) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 105557948629016) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 981884780768084022) (lf 12684992669) (lf 12684992669)) (node (lf 128108474179749) (lf 1130512369530224682) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490121) (lf 7305703374689027883040) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 136347495104523) (lf 8781695118660283990078) (lf 2483200005)) (node (lf 160531180961796) (lf 85766739279900) (lf 160531180961796) (lf 160531180961796)) (node (lf 1630279) (lf 9371981922920320254016) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 1071947978161569800) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 1105978) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 15302230074) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 126458467762266) (lf 14027448519) (lf 14027448519)) (node (lf 17249067201) (lf 7674737324360576057356) (lf 17249067201) (lf 17249067201))) (node (node (lf 117110136283269) (lf 112160655245336) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16644751572) (lf 1130514567211335702) (lf 16644751572) (lf 16644751572)) (node (lf 3260709) (lf 891813891356016662) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230797) (lf 13690994712) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200551833775) (lf 954868679756480570) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608643271) (lf 138004682702958) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 8781541979780278698016) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 1035913685262712860) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 9150449837458353291292) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 126459138850888) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147447) (lf 936856480001851400) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 117656804573256) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 125358688272470) (lf 7449468967) (lf 7449468967)) (node (lf 114912791199888) (lf 137998104625160) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 126455380754456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 136351522422836) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 1130494776672829472) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 828750302701420570) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 125358956036120) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 14227767354) (lf 106115691389105) (lf 106115691389105)) (node (lf 8781695141208057757862) (lf 675616911396012040) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 9060483083) (lf 936849889374634032) (lf 286739)) (node (lf 53330676293657) (lf 112161730035740) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 981890277923422272) (lf 5033746499) (lf 5033746499)) (node (lf 139654017630382) (lf 792716001010696200) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9887580933094851559428) (lf 98960878764043) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416508069) (lf 8486484144393913319452) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 1144040762880540774) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307161192) (lf 8559955859918876213260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 819754094670823476) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 1130484879725854732) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277077) (lf 7674728321559367811092) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 1116992771199516696) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 954875283403079734) (lf 16711622837) (lf 16711622837)) (node (lf 193520556703776) (lf 134702523793446) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522881) (lf 7674728324857902694426) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 13691314200) (lf 936857586492899398) (lf 1335443)) (node (lf 11476967587) (lf 98966515908636) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9371927879724791709760) (lf 117111747289283) (lf 117111747289283)) (node (lf 974931) (lf 882793492458504200) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 100064618610742) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 981883686356729908) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936861435992506508) (lf 14362083414) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 7453205258689818394636) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465157) (lf 1117019160754192486) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 1103489670777962516) (lf 14430134423) (lf 14430134423)) (node (lf 3375389) (lf 8560009908611962896406) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 125357210992664) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 125356540166198) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099004218327990436) (lf 1130534359763107882) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 882806692772347936) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 94568470110236) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 15369281699) (lf 10469457948) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 15302492232) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 891809487940616200) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 136347495383051) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 12886310976) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695947) (lf 1867872) (lf 1695947) (lf 1695947)) (node (lf 3187075) (lf 7674521155976508391444) (lf 3187075) (lf 3187075))) (node (node (lf 954862087049461892) (lf 85768349646872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680279) (lf 981883681256456244) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638221) (lf 136353133035544) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287656606) (lf 1035933474257109050) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407277777063) (lf 1130517868430622782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 828753601907441700) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 11543199755) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003266595) (lf 125354795139100) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535120453641) (lf 16643981384) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798679) (lf 1071965570347876360) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 126452897726536) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1117012565899018330) (lf 12819243183) (lf 12819243183)) (node (lf 14027423888) (lf 137999446966280) (lf 14027423888) (lf 14027423888)) (node (lf 3293449) (lf 7674566191972782178324) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 98959939239960) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 954863182198292534) (lf 135802505322647) (lf 135802505322647)) (node (lf 995415378645057692) (lf 1130507970812559392) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3522869) (lf 8560009910810986151962) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 15301607448) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 125358956036154) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 891789696731021320) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 11542921227) (lf 7674728336952530599984) (lf 1106053)) (node (lf 106113677893777) (lf 94568469757980) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 13691781184) (lf 15235326147) (lf 15235326147)) (node (lf 1144045712428351662) (lf 909809593067159560) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112710479126669) (lf 954862082686615563) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637880999) (lf 1035913683048071196) (lf 15637880999) (lf 15637880999)) (node (lf 981896882577490058) (lf 119860995244116) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130745) (lf 7305586270103599759372) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403111059) (lf 15301959776) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 954862082686664756) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1130494775330652172) (lf 14295916693) (lf 14295916693)) (node (lf 3277079) (lf 8781587009179482718228) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 13690683416) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 1117004869988712502) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 1130512369261789222) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 6493992592248802672672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 6442647559) (lf 1044949475108126800) (lf 1089541)) (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1116998268757999680) (lf 117111747289221) (lf 117111747289221)) (node (lf 1666396739890462770) (lf 1044923081459761160) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 105557411708939) (lf 647199) (lf 647199)) (node (lf 783720904639398026) (lf 112162401255478) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1144039664040001622) (lf 1695823) (lf 1695823)) (node (lf 210015244697710) (lf 828753600296828940) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 83418980732527781374738436) (lf 17046683659) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 12080185396) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 1130493676490096662) (lf 16577650887) (lf 16577650887)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 1144019866924613656) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 15302311990) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616103) (lf 1130514568956166192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 1071957877122252832) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 85771235573788) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 918839887569354780) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 981901273039798344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 108863999754248) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 954868683179196480) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 117661435789398) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 17046683744) (lf 1958095) (lf 1958095)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619))) (node (node (lf 30238247673875) (lf 1116978477548142616) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 9150566944242804670516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 138001058578458) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179))) (node (node (lf 6936696433977169445004) (lf 125358553333784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 116553870278714) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 1130514570432561222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539297) (lf 936849888569327652) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205143287027277830) (lf 13691617419) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912192639614982) (lf 1035940074951065628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 125358688534614) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 139647037456456) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 136354744074360) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 138000520839176) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 828753600833699860) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551422750854) (lf 98962489376792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 12214288438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114554527) (lf 1130517866417356832) (lf 17114554527) (lf 17114554527)) (node (lf 3359035) (lf 6494019610548032061466) (lf 3359035) (lf 3359035))) (node (node (lf 1319071) (lf 139646433230872) (lf 1319071) (lf 1319071)) (node (lf 141300197695665) (lf 1144034160575987770) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032777) (lf 720657306387382280) (lf 8121032777) (lf 8121032777)) (node (lf 3187075) (lf 7305766428382346068006) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 8560181054193896308774) (lf 155653)) (node (lf 1302679) (lf 1117019159478976536) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595545760) (lf 136354743648314) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080093924) (lf 936830091722391560) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 614411) (lf 1409163) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 8486457122796149047324) (lf 15503515811) (lf 15503515811)) (node (lf 50033081278531) (lf 1117012568046501978) (lf 50033081278531) (lf 50033081278531)) (node (lf 17114783927) (lf 6493920523659648335884) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 1035944471588290644) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 17047060606) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 134703462531080) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 855785094202769428) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527685140) (lf 100059450884120) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416639157) (lf 864791190456238134) (lf 12416639157) (lf 12416639157)) (node (lf 139652608213150) (lf 1130507971080994852) (lf 139652608213150) (lf 139652608213150)) (node (lf 3244351) (lf 7674611231267590848538) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138823) (lf 3892510731) (lf 891817192172601406) (lf 1138823)) (node (lf 105563922088080) (lf 810733698726395932) (lf 105563922088080) (lf 105563922088080)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 7449944113) (lf 936833390257324040) (lf 7449944113) (lf 7449944113))) (node (node (lf 112711552966797) (lf 1035926879402246196) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 15302098972) (lf 101166882275492) (lf 101166882275492)) (node (lf 121509793849541) (lf 1035953272848695380) (lf 121509793849541) (lf 121509793849541)) (node (lf 2089211) (lf 7305604284502109274124) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 1867911) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1144013269854797876) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490073) (lf 7674539171474529533974) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 475160) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559197) (lf 9371900852629469298742) (lf 12953559197) (lf 12953559197)) (node (lf 128108474425541) (lf 138001058709546) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 7305658338692754096160) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 1105944) (lf 7674737351848366751806) (lf 1409392645)) (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1144039662563606592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056439) (lf 882796790993436680) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 119855827861562) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 12215222326) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1035953273251348570) (lf 7449731147) (lf 7449731147)) (node (lf 17114718399) (lf 909828289194442764) (lf 17114718399) (lf 17114718399))) (node (node (lf 99516339626117) (lf 85765799510040) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 954862083492184116) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 1130507970141470742) (lf 16711868629) (lf 16711868629)) (node (lf 3178789) (lf 7674638250666331865110) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638235) (lf 15301410840) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117047) (lf 139650191573046) (lf 140200686117047) (lf 140200686117047)) (node (lf 65427854647335) (lf 138001998348358) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490135) (lf 7453376406470775062560) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 1026926278626246684) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 1117012562409111624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523817079) (lf 891817184522125320) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 12885426187) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1035944474071318612) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 136354877866086) (lf 6510223433) (lf 6510223433)) (node (lf 3514795) (lf 8559982885914686996500) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 116559775957016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 15302295604) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224362949183415074970) (lf 1130531060154433562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 8560226081394077073430) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615890572) (lf 981902372551442456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421881) (lf 1671226) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805189808295) (lf 1130531063778312272) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359091) (lf 8560226089090658467876) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 9059893259) (lf 1071957877793341482) (lf 155659)) (node (lf 35736342732825) (lf 819749700650844188) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 17046683706) (lf 1597507) (lf 1597507)) (node (lf 8523735119) (lf 738672804676943880) (lf 8523735119) (lf 8523735119))) (node (node (lf 1663115) (lf 864790093561856052) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 963856088607408156) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 1867980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9372063017957162926262) (lf 7305577262904345001996) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1812127763) (lf 117654187327499) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 918834391621746740) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 138004279394312) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 936849887495585812) (lf 3178773) (lf 3178773))) (node (node (lf 32437539397651) (lf 100062001020952) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 981884780365283382) (lf 16711622839) (lf 16711622839)) (node (lf 23623114832) (lf 1130534359360454692) (lf 23623114832) (lf 23623114832)) (node (lf 3408193) (lf 936849887898239002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 105562444922904) (lf 936856486981271620) (lf 1204363)) (node (lf 2885984291) (lf 810733701276532764) (lf 2885984291) (lf 2885984291)) (node (lf 11953868501719538221060) (lf 1026940574693539904) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 663601) (lf 792721498568917000) (lf 663601) (lf 663601))) (node (node (lf 7527046286980775231620) (lf 100064618414134) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127555698294950) (lf 136349911810076) (lf 127555698294950) (lf 127555698294950)) (node (lf 121510062301325) (lf 139652204838996) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056381) (lf 828750301761896460) (lf 2056381) (lf 2056381))) (node (node (lf 46731190542357) (lf 139653278687358) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 8043645206227906461748) (lf 12282388643) (lf 12282388643)) (node (lf 1540295949585793046) (lf 1130494775867523092) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3244315) (lf 7010483406417541988374) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 954868679756480536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864795044384964764) (lf 1026940574022451254) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1099005867797004484) (lf 1130514568553513002) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162443) (lf 7674638256163890004000) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 136348770959384) (lf 7674737355146901635140) (lf 4630683653)) (node (lf 160532187619332) (lf 954848888547131420) (lf 160532187619332) (lf 160532187619332)) (node (lf 56629748359235) (lf 136352327729216) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056419) (lf 101166478606344) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 475147) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 1409082) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712335) (lf 136354072559706) (lf 1712335) (lf 1712335)) (node (lf 17249018049) (lf 6272568606372032331796) (lf 17249018049) (lf 17249018049))) (node (node (lf 810733704834072708) (lf 954848888546885656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 9371900851529957670964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16644751572) (lf 1130517865746268182) (lf 16644751572) (lf 16644751572)) (node (lf 3162407) (lf 936849887629803542) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 15302492184) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551833759) (lf 981890277923356730) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108608643239) (lf 1130511271360757822) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539291) (lf 8560199065293870940192) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 1116978478555529244) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 9371810766343270563868) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 1867848) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523800679) (lf 1044942872669356040) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957257) (lf 119855827861576) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 119858310938714) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199888) (lf 134700240912392) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211529) (lf 7010483405318030360596) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1409048) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 139650057355316) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 1130496975696117792) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 7010483408616565243930) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 1035947767908483096) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1117009263874179130) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076843046387410583718) (lf 693631310173929480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375481) (lf 855785095410728998) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 85763786211339) (lf 1071957878195994672) (lf 548883)) (node (lf 87045020344130017658339344) (lf 954857689472204828) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 12885491776) (lf 13356277955) (lf 13356277955)) (node (lf 131407076245678) (lf 101165136265224) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1206973497100812292) (lf 112162266054667) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637733541) (lf 119857237147676) (lf 15637733541) (lf 15637733541)) (node (lf 8043708269824413548682) (lf 16644669560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924214) (lf 8781316788803793485836) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 14630469643) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 9371765743541136310324) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 1130485979237498892) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 7674737328758622568468) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 1144014369366392856) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 981896881167351862) (lf 16711688377) (lf 16711688377)) (node (lf 193520556703776) (lf 138001058676774) (lf 193520556703776) (lf 193520556703776)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 116557292929048) (lf 1044943977549987910) (lf 1597587)) (node (lf 12013838499) (lf 9150395794262824747036) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 125357211254848) (lf 125907840311491) (lf 125907840311491)) (node (lf 974899) (lf 891800691847462920) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 100062001020939) (lf 253963) (lf 253963)) (node (lf 1342097980609806346) (lf 125356406571060) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989769868) (lf 1144031961552781398) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810621) (lf 7674566187574735667212) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 16643981323) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 9150449850652492824628) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761479) (lf 1130534358286712852) (lf 1761479) (lf 1761479)) (node (lf 3391773) (lf 8781370837496880168982) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 1035933474257109016) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 12214599734) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099005867796758692) (lf 138001058758704) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178833) (lf 891813892027105312) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 810733698323546123) (lf 8560226107782356140102) (lf 13221601413)) (node (lf 99517413499043) (lf 1116978477548388380) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 126457528238152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 936845484885409800) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 116559775957064) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 136354743648352) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 8559964871516177481748) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957683957892) (lf 125354794778648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1026940573888233524) (lf 34638307581975) (lf 34638307581975)) (node (lf 190221619183690) (lf 1130494776270176282) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309863) (lf 7674701301061115166742) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 139651667968024) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019871287591070) (lf 12885426234) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 135805324288199) (lf 1130531062570352702) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 7305658340891777351716) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 11543863354) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 10469572636) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 17046683720) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798647) (lf 936859778536783880) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 126453166161992) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 15302230112) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 137999715434504) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 8560009907512451268628) (lf 3326217) (lf 3326217))) (node (node (lf 963857191810515078) (lf 864790088797028376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 981884780365168694) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698602703) (lf 1130511269347491872) (lf 14698602703) (lf 14698602703)) (node (lf 3359031) (lf 6272640667264605274138) (lf 3359031) (lf 3359031))) (node (node (lf 10805829787) (lf 126450683084824) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 1035947767908483130) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032807) (lf 936825693675814920) (lf 8121032807) (lf 8121032807)) (node (lf 3473785) (lf 936849888703545382) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 98965106622488) (lf 7674737344151785357360) (lf 1138821)) (node (lf 864779649745649808) (lf 125355869569052) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 1117004870659801152) (lf 13624729795) (lf 13624729795)) (node (lf 909417) (lf 936831191234035720) (lf 909417) (lf 909417))) (node (node (lf 112711552868493) (lf 954862086377865268) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589989) (lf 10469769244) (lf 12416589989) (lf 12416589989)) (node (lf 981897982089117834) (lf 9150566961834990714964) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018089) (lf 7674521151578461880332) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013723795) (lf 126452897726560) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 981883680853540916) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1130496974353940492) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 5903651740395191353366) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 116553870163992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 8043735279319965663286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 828752502127362080) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 9060483096) (lf 1071971072872398928) (lf 872488965)) (node (lf 15235080355) (lf 7822239228152575868956) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1144019866924875840) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023669) (lf 1071944679626637320) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 4832313355) (lf 647215) (lf 647215)) (node (lf 95669055742090) (lf 954863188104085558) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465227) (lf 126458199326806) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 7305658327697637818380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83418980840616371454885892) (lf 17046790270) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995733) (lf 1116991671688036404) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430036119) (lf 1130494776001740822) (lf 14430036119) (lf 14430036119)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785))) (node (node (lf 1279038238836817932) (lf 13690798104) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 1117018064128245814) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 1130517867491098672) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7305793446681575456800) (lf 3490133) (lf 3490133)))) (node (node (node (lf 882795696851353733) (lf 864776894657298443) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611185285) (lf 7822284264148849655836) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 14227767368) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007269) (lf 114361557975048) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 963875882433953856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 13691617376) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1117019166726881382) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 7010456383720266088468) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 1144000075715018776) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091763) (lf 125356405948468) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733373595) (lf 1130507970409906202) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 7453376400973216923670) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 1035944469373550616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356162593) (lf 119852807815226) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 1130517868967493702) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 7305766427282834440228) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 116559775957003) (lf 1138699) (lf 1138699)) (node (lf 10847144912193109417990) (lf 13691486236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 1117010369023246422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130775) (lf 5903624713299868942348) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027071633) (lf 116561923440651) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 15436447846) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 16443179016) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 7674593213570546450452) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 125356405587992) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114521807) (lf 1130534359092019232) (lf 17114521807) (lf 17114521807)) (node (lf 3391803) (lf 828755800259641370) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 126459138850840) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 786490) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 747678904554258440) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 8781505954281794551846) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 8560226090190170095654) (lf 286725)) (node (lf 1564831) (lf 16643981336) (lf 1564831) (lf 1564831)) (node (lf 9445602264933595480224) (lf 139653278580794) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 1044916484389896200) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 136350985674872) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 116558702215196) (lf 12282355879) (lf 12282355879)) (node (lf 12175256455500754599946) (lf 15302492256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 828743704692031500) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 14227767307) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 1144050656337707128) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 138001997414408) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 882806691967041556) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527668744) (lf 864791188308672536) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136901614297269) (lf 1026926280371077174) (lf 136901614297269) (lf 136901614297269)) (node (lf 139652608147614) (lf 1130512369127571492) (lf 139652608147614) (lf 139652608147614)) (node (lf 3309887) (lf 8781415875692177211418) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 9328607256) (lf 1044939579503476798) (lf 1204359)) (node (lf 105563922071696) (lf 7084360458003596869660) (lf 105563922071696) (lf 105563922071696)) (node (lf 8338874188302428700867) (lf 9371900858127027437632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449747505) (lf 738678302235164680) (lf 7449747505) (lf 7449747505))) (node (node (lf 6346382602072256233604) (lf 1116991671687872523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936280432230564) (lf 1117018062383415324) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 112713566560397) (lf 15302557780) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 7674539165976971395084) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 1867787) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 864790089333997620) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 3522841) (lf 6125039690877872898070) (lf 3522841) (lf 3522841))) (node (node (lf 8043492070650799079562) (lf 136347495383064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058221) (lf 8043744286519220420662) (lf 12685058221) (lf 12685058221)) (node (lf 128108474425509) (lf 1130507971483648042) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408201) (lf 7674593220167616217120) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 136347495104519) (lf 8560181067388035842110) (lf 2483134469)) (node (lf 1315079680977813508) (lf 9371765730346996776988) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1026937276495052932) (lf 126456722931776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023651) (lf 891803990382395400) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 119856096297018) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 1116992774689718326) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 15302606938) (lf 7449731143) (lf 7449731143)) (node (lf 9445881521099734106302) (lf 936849886958714892) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117108525670533) (lf 864776894657298456) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 1026937275353301044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644751572) (lf 1103489670912180246) (lf 16644751572) (lf 16644751572)) (node (lf 3195173) (lf 855785094336987158) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 589848) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117039) (lf 9372062982216054931510) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798886) (lf 138002669437008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 7674737335355692335136) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 85770967449628) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 8486367050803601473564) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442438) (lf 786504) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121147495) (lf 936853181466918920) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 12886040640) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 14228488276) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 9372063008604333998182) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3547567) (lf 6125039689778361270292) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 11543511064) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1144039661758300212) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1130534358689366042) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 6272613645666841002010) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 117654187327512) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 981901273039798330) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 1130534362313244752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424627) (lf 828755801064947750) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 85770966892555) (lf 8560226092389193351210) (lf 286731)) (node (lf 53328528777241) (lf 94568469446684) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 1144050653250650170) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291535) (lf 747680004065902600) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 981870487116922908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 136354744336504) (lf 113813212455107) (lf 113813212455107)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 14362001419) (lf 3422740499) (lf 3422740499)) (node (lf 12953460911) (lf 7822239241346715402292) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 138004682096648) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 1044936278552674324) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 125356539822104) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 12214403126) (lf 12953526453) (lf 12953526453)) (node (lf 23623114784) (lf 1130496976098770982) (lf 23623114784) (lf 23623114784)) (node (lf 3440961) (lf 1044936278955327514) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 9060286488) (lf 1044942878038360132) (lf 1335435)) (node (lf 2886000675) (lf 1026919681556381724) (lf 2886000675) (lf 2886000675)) (node (lf 1459205866317692932) (lf 119859653066816) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047094321) (lf 101165807435784) (lf 7047094321) (lf 7047094321))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 127555698294948) (lf 112162267037748) (lf 127555698294948) (lf 127555698294948)) (node (lf 121509793800333) (lf 981902372954128470) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105565) (lf 7010483400919983849484) (lf 2105565) (lf 2105565))) (node (node (lf 46730922074117) (lf 15435874315) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282388627) (lf 864790090944610356) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 1130496974890811412) (lf 1761491) (lf 1761491)) (node (lf 3277083) (lf 7305631311597431685142) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 963875879145439256) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 1130517867088445482) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195211) (lf 8560081971703559094304) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 139647037456408) (lf 8560181070686570725444) (lf 4630814725)) (node (lf 11611185315) (lf 981870486714007580) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 139650862661696) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056403) (lf 891806189405683720) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1138746) (lf 1695883) (lf 1695883)) (node (lf 846773498580123812) (lf 105564659777600) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040730831) (lf 139652607492186) (lf 16040730831) (lf 16040730831)) (node (lf 141304291852480) (lf 828744804740546580) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 954848892909928580) (lf 963856087935844376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 8043744285419708792884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2031830) (lf 1130534358420930582) (lf 2031830) (lf 2031830)) (node (lf 3211559) (lf 1044936278686892054) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 126457528238104) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144030826654) (lf 105559559241786) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726957799) (lf 1130512370872401982) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 8560226086891635212320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 1116978477548142603) (lf 40133852209157) (lf 40133852209157)) (node (lf 8412526040113556504708) (lf 112160655605788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 136354743648328) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800663) (lf 936857579513495560) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 9060483144) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 125358956707930) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 137998775795720) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 136350985551896) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 864791188308705334) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 1130500274231050272) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7305631313796454940698) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 14630469656) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 1144030862041055290) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266164902) (lf 720652908340805640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408249) (lf 882806693175001126) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 85771235328024) (lf 7305766433879904206896) (lf 548899)) (node (lf 87046200935750735069642768) (lf 963864888726962204) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1116998268757803072) (lf 13624713411) (lf 13624713411)) (node (lf 139654017433774) (lf 882787994900283400) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 95117487743109) (lf 112162266767412) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589991) (lf 9150566931048665137180) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 17047322750) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924200) (lf 5903633720499123699724) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013707411) (lf 14630871130) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 864790088797077556) (lf 12953460881) (lf 12953460881)) (node (lf 186922681532436) (lf 1130491476795719692) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211543) (lf 8560181044298291658772) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 105557411708952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120780468) (lf 125358017265718) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6913024035) (lf 1130507971215212582) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 7674737332057157451802) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 116557561364504) (lf 1071965575314260038) (lf 1597603)) (node (lf 15235063971) (lf 9371756723147742019612) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1035933474257371200) (lf 125908377182403) (lf 125908377182403)) (node (lf 811091) (lf 909815090625380360) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 1035927978913873974) (lf 647179) (lf 647179)) (node (lf 1342104577880973322) (lf 1035926881885274164) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990904631520952460) (lf 15302574166) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058959936684220) (lf 8560009903114404757516) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 46732801122309) (lf 16644137080) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856916) (lf 9371810779537410097204) (lf 169328347856916) (lf 169328347856916)) (node (lf 2023639) (lf 1130488178931875862) (lf 2023639) (lf 2023639)) (node (lf 3440925) (lf 7305649325995941199894) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 12885426200) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 1144014369366736950) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 936849888300892192) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 810733704162213916) (lf 8781587036667273412678) (lf 11074183301)) (node (lf 125905692565667) (lf 1144000075715264540) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1671240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 104465953177608) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 105557948629003) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 15302230088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695943) (lf 15435874400) (lf 1695943) (lf 1695943)) (node (lf 3219847) (lf 5903651739295679725588) (lf 3219847) (lf 3219847))) (node (node (lf 954862087519248516) (lf 1035913683047514136) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65425170161687) (lf 8486484157588052852788) (lf 65425170161687) (lf 65425170161687)) (node (lf 190221619183642) (lf 1130496975293464602) (lf 190221619183642) (lf 190221619183642)) (node (lf 3326247) (lf 8560145016600784257046) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 981901273039798296) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371810785588483047582) (lf 1116998268757737530) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108608413863) (lf 1130534361105285182) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490145) (lf 882806693040783396) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205138888510980100) (lf 105564659515403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 1116978477548503068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1144050653250650184) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986667575) (lf 1044949469739221000) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 1105992) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1409120) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 137999849668616) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765))) (node (node (lf 963870385950048390) (lf 954862082686615576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 100062001053750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114554583) (lf 1130512368859136032) (lf 17114554583) (lf 17114554583)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 786456) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 14630469690) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274569) (lf 675621309442588680) (lf 7047274569) (lf 7047274569)) (node (lf 3506553) (lf 1044936279760633894) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 98965375057944) (lf 8560181059691454447664) (lf 1204357)) (node (lf 88521290514576) (lf 11544002588) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161600707) (lf 8043735284817523802176) (lf 14161600707) (lf 14161600707)) (node (lf 909393) (lf 1044917583901540360) (lf 909393) (lf 909393))) (node (node (lf 95118293049477) (lf 963869282075574283) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815461) (lf 1116978477548699676) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 14227865684) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018041) (lf 6272586616372495335436) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161207443) (lf 1106016) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 98962489425972) (lf 3959857203) (lf 3959857203)) (node (lf 14832804037) (lf 1130500272888872972) (lf 14832804037) (lf 14832804037)) (node (lf 3326231) (lf 828747003898052630) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 119852807700504) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 954863183003811894) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1130517866820010022) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7305649331493499338784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 6442647563) (lf 1071984267011932264) (lf 1409359877)) (node (lf 12013887651) (lf 8043600157037493141532) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 1035953271506518080) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 101166075904008) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 13690683403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 981884785868357686) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 125358956085338) (lf 5436465223) (lf 5436465223)) (node (lf 210015244697662) (lf 7453250294686092181516) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 99516339626131) (lf 94568469200920) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 981896881033134132) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 1130496975025029142) (lf 14430134471) (lf 14430134471)) (node (lf 3211553) (lf 7674593214670058078230) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305586188) (lf 116553870278680) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 1144039661892517942) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808365639) (lf 1130531061630828592) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 7674728328156437577760) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 864776899690758172) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 7896071240443822080028) (lf 15369347237) (lf 15369347237)) (node (lf 127008023109831) (lf 1117009263874179144) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007253) (lf 127555697704968) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 105559559241739) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1671340) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 1144040764491153510) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 47830836387863) (lf 98967589650456) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 12080382004) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569931) (lf 1130512368456482842) (lf 14698569931) (lf 14698569931)) (node (lf 3309867) (lf 7674737329858134196246) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939732) (lf 14227767320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028272) (lf 589882) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 1130534361642156102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3285391) (lf 8781505953182282924068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 11543830624) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8043735265026314502172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023300) (lf 119860458422362) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712130743) (lf 6051198665889813790732) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 15302492295) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1117019162968784998) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 16845832200) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 828755799856988180) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 1035926877187244056) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1144014369366425654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114521759) (lf 1130494776941264932) (lf 17114521759) (lf 17114521759)) (node (lf 3440955) (lf 7010528444612839030810) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 1867800) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 136347495694394) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638257893) (lf 101165002031112) (lf 15638257893) (lf 15638257893)) (node (lf 3416479) (lf 7674728331454972461094) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 936849888971980842) (lf 548869)) (node (lf 1318945) (lf 1144050653250650136) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 15435874362) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523735143) (lf 693636807732150280) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269899) (lf 136350985551883) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 9371900838335818137628) (lf 15503581351) (lf 15503581351)) (node (lf 1486230763019452426) (lf 136353133035616) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1117009263874179083) (lf 3422724115) (lf 3422724115)) (node (lf 1369129474381430800) (lf 819754092120686644) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134419) (lf 138002265882632) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 954863182198259736) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 139652339712158) (lf 1130514568150859812) (lf 139652339712158) (lf 139652339712158)) (node (lf 3350935) (lf 7305703371390492999706) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 105562176487448) (lf 1071961177267748926) (lf 1335431)) (node (lf 1335331) (lf 810733699665920028) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 860241) (lf 747685501624123400) (lf 860241) (lf 860241))) (node (node (lf 7526974222789667537028) (lf 1144013269854748683) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127555161342116) (lf 1144039660147687452) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301381) (lf 126458065109076) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105595) (lf 8559982881516640485388) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 1867915) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 918839889179967540) (lf 12148170915) (lf 12148170915)) (node (lf 1540295949585891398) (lf 1130517865075179532) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3162395) (lf 6493974572352735019030) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 139646432919576) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058205) (lf 9371909859828724056118) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 1130511270018580522) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 828755800662294560) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 136348502523928) (lf 8560226103384309628990) (lf 4630618117)) (node (lf 160532187619362) (lf 864776894657544220) (lf 160532187619362) (lf 160532187619362)) (node (lf 1026937276964839556) (lf 9150620994035402981440) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023635) (lf 936839987327189000) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 15301959738) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 11543314490) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 1117018066544164954) (lf 14027448523) (lf 14027448523)) (node (lf 17249067257) (lf 7674728317161321299980) (lf 17249067257) (lf 17249067257))) (node (node (lf 117110136348821) (lf 85766739034136) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 8486457135990288580660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1753300) (lf 1130512368188047382) (lf 1753300) (lf 1753300)) (node (lf 3227941) (lf 882806692101259286) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186381) (lf 136347495497752) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117023) (lf 105557948629050) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777123) (lf 138004280049768) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 8560181050895361425440) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 85768349646859) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 136347495694408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147479) (lf 891820483057057800) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 116557292929096) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 117659287683158) (lf 4228243495) (lf 4228243495)) (node (lf 14027440332) (lf 139654620758136) (lf 14027440332) (lf 14027440332)) (node (lf 3383707) (lf 6272613642368306118676) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546404981246148614) (lf 15302230040) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 126455917625396) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 1130493677161185312) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 6493974574551758274586) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 119853210615832) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 116554675683386) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 666609712007053320) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506547) (lf 828759099599880230) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 13691314187) (lf 891813893100847152) (lf 548875)) (node (lf 53330676293661) (lf 864785696924631068) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 954868679756546112) (lf 5033730115) (lf 5033730115)) (node (lf 139654017630414) (lf 765694402843820040) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9887580933094851559428) (lf 98965106786356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879637157) (lf 1026940572277620764) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 15436709990) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307161192) (lf 7674512144379207122956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5570224147) (lf 119853210615819) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 8043600170231632674868) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 1103463281961631756) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227925) (lf 7674701299961603538964) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 12214255640) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 1116992771199664182) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556703776) (lf 1130500274633703462) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506497) (lf 7305793443383040573466) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 9328721944) (lf 1071964475802632260) (lf 1597579)) (node (lf 11208532131) (lf 8486313007608072929308) (lf 11208532131) (lf 11208532131)) (node (lf 1459212463588810756) (lf 9150566950839874437184) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1657385142991847472) (lf 855771894291628040) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 385041) (lf 954863182198259723) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 954862088592457780) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 125358687649878) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105533) (lf 7305631306099873546252) (lf 2105533) (lf 2105533))) (node (node (lf 46732801155093) (lf 15436177510) (lf 46732801155093) (lf 46732801155093)) (node (lf 819754100241744018) (lf 1026926280236859444) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134471) (lf 1130507970007253012) (lf 14430134471) (lf 14430134471)) (node (lf 3293467) (lf 7674566193072293806102) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 105559559241752) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 9371927874227233570870) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003056068993060733092) (lf 1130531061228175402) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244363) (lf 855785095008075808) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 94568469200907) (lf 7674755369545411149892) (lf 10000375941)) (node (lf 12148056227) (lf 85768349892636) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 9372062987713613070400) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056371) (lf 101166881308680) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 136347495383047) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 125357211877440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 126459138850912) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 7010438369321756573716) (lf 3162371) (lf 3162371))) (node (node (lf 954862087519248530) (lf 981870486713761816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 2031828) (lf 1130491477735243802) (lf 2031828) (lf 2031828)) (node (lf 3227943) (lf 1071957876451164182) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 1671192) (lf 121506840682645) (lf 121506840682645)) (node (lf 1144019871287656622) (lf 125357210992698) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 131407277777095) (lf 1130514569895690302) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 8781587015776552484896) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852274697) (lf 98967589650443) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 85768350007324) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 15435874376) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523800631) (lf 1044943972181000200) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 15301926984) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 14631141466) (lf 11879702695) (lf 11879702695)) (node (lf 14027440272) (lf 137999044263944) (lf 14027440272) (lf 14027440272)) (node (lf 3260681) (lf 7453205263087864905748) (lf 3260681) (lf 3260681))) (node (node (lf 118209782210711) (lf 819754091852234776) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 100060390441014) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 138001058627616) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 7674566195271317061658) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 1117012562409111576) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 119853210615866) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 101164465094664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 891813892429758502) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543830552) (lf 8781505959779352690736) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 981879287236476956) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 112163071721536) (lf 14161584323) (lf 14161584323)) (node (lf 1144045712428351662) (lf 891795194289242120) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 95118293082253) (lf 954862086109429812) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637815463) (lf 125354795335708) (lf 15637815463) (lf 15637815463)) (node (lf 981897982156300426) (lf 981901273442500692) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130793) (lf 828744804203675660) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161191059) (lf 15301927008) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 98960878813236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 1130493675819008012) (lf 14295916741) (lf 14295916741)) (node (lf 3227927) (lf 8560226080294565445652) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 4832313368) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 13691699254) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 1130511269750145062) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 8560181047596826542106) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573208) (lf 1044946176573243466) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 819740897981153308) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 12885688384) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 936836688792256520) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 12214255627) (lf 385055) (lf 385055)) (node (lf 10994520702000933650442) (lf 12081004596) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989720716) (lf 1117018066275729494) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089087) (lf 828752500785184780) (lf 2089087) (lf 2089087))) (node (node (lf 83417800140907063963435012) (lf 17046757502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 981883680853655604) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761431) (lf 1130491477466808342) (lf 1761431) (lf 1761431)) (node (lf 3490077) (lf 7674584207470803320854) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 1116998268757737496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956087) (lf 1035953270835429430) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029942616135) (lf 1130512369932877872) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 1044936279357980704) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 85765799510027) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 864776895194464284) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 136353133035592) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224480056518695862450) (lf 107764488110088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 105562444988480) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1409096) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 16643981408) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 6272586620770541846548) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 119858847760436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 190221619118106) (lf 1130500273828397082) (lf 190221619118106) (lf 190221619118106)) (node (lf 3162411) (lf 7305793441184017317910) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 116554675683352) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019320927797406) (lf 1144019866924613690) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 131407143526599) (lf 1130534361507938372) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 891813892295540772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 13691617415) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 112160655802396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 125358554316884) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 5534689831825006821388) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 136348770959432) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 1867948) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 138000118136840) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149))) (node (node (lf 963870386419851398) (lf 981883680853491736) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 125356539854902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602655) (lf 1130514567882424352) (lf 14698602655) (lf 14698602655)) (node (lf 3522871) (lf 7305658335394219212826) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 136347495694360) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 1117012562409111610) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 693635708220506120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539321) (lf 1071957877524906022) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 100064618266648) (lf 8560226095687728234544) (lf 1335429)) (node (lf 105563922088092) (lf 1116987276057837596) (lf 105563922088092) (lf 105563922088092)) (node (lf 15235342531) (lf 954868680561950784) (lf 15235342531) (lf 15235342531)) (node (lf 909361) (lf 720660604922314760) (lf 909361) (lf 909361))) (node (node (lf 112710479093893) (lf 98965106982964) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637880997) (lf 1144000075715575836) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301387) (lf 1117009263874277460) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712016057) (lf 828747003226963980) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013756563) (lf 786443) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 12080070708) (lf 3557187619) (lf 3557187619)) (node (lf 14832803989) (lf 138001058463756) (lf 14832803989) (lf 14832803989)) (node (lf 3408153) (lf 7010456384819777716246) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 6442926104) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559221) (lf 1026937275487518774) (lf 12953559221) (lf 12953559221)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 6494001599448057430048) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 15301926936) (lf 7305793463174249873470) (lf 2483101701)) (node (lf 15235113123) (lf 819740900531290140) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 15302393920) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007267) (lf 936838887815544840) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 116553870163979) (lf 1187979) (lf 1187979)) (node (lf 95668988559498) (lf 125356540788790) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 14630518874) (lf 7449747535) (lf 7449747535)) (node (lf 17249067199) (lf 882806691430170636) (lf 17249067199) (lf 17249067199))) (node (node (lf 117108525670547) (lf 810733698323546136) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 13691682868) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650887) (lf 1130500273559961622) (lf 16577650887) (lf 16577650887)) (node (lf 3244321) (lf 828755799991205910) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 119852807815192) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608588390430) (lf 126456051843126) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 56631493189671) (lf 1130534360165761072) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 8560172043696106668064) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 112160655245323) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 8043645193033766928412) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 14362001480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007221) (lf 130854232637448) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 125357211574336) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 981901278542774356) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 16644866168) (lf 5436465225) (lf 5436465225)) (node (lf 3326211) (lf 7453178241490100633620) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 105564659515416) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 1144013269855109172) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569883) (lf 1130514567479771162) (lf 14698569883) (lf 14698569883)) (node (lf 3178801) (lf 8560181045397803286550) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615939724) (lf 1117009263874179096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028256) (lf 136347495497786) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 1130517869235929162) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 7674728330355460833316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 11543511051) (lf 221195) (lf 221195)) (node (lf 11745419427) (lf 954848889352650780) (lf 11745419427) (lf 11745419427)) (node (lf 12101532530700077006856) (lf 125358956970074) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114783975) (lf 6124985642184786214924) (lf 17114783975) (lf 17114783975))) (node (node (lf 936845490254913676) (lf 1671179) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040583343) (lf 1144040760733057126) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 138001460477960) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 828759098391920660) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 12080021528) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652608213198) (lf 1130496975964553252) (lf 139652608213198) (lf 139652608213198)) (node (lf 3506491) (lf 7305676349792728727578) (lf 3506491) (lf 3506491))) (node (node (lf 1302683) (lf 136354743648280) (lf 1302683) (lf 1302683)) (node (lf 7121298999747529801888) (lf 139646433230906) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712016103) (lf 855765297221763080) (lf 16712016103) (lf 16712016103)) (node (lf 3359103) (lf 7453376409769309945894) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p37004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c1ec830722561d7c6f286d10952128436787571bae37841588041081e062c00b514da29a1d2a898c6a50d4644c28a1c1ed02c544ee17d837a9a6744ec1a7911507a20b246df8d0d01d2017c8aa8d7b058a36c416c83130d46450c1e9821b05f6072c6cf8d33227a00f43a586d10dd201c46e4817d06c235328a1d1552285455e0e09162a27745546bd86a322760f3a8aacd0d222a0f441628db122ee0bec6cf822d01a20b246df82d901021a8c89a83cf07b2455a89ad11507a20b246df82c51b6208b416c834f22aa44d28bdc307215609d28bcc7f90e9545de103911507a20b2435586a70d460f5c1e98387081145d63fd8728a22b0f448b882f10d4644548b9c20507a544561e8911522e31aac88ec2d105aa022417b916c86270f4435586a3017e030c06283d306264474168916f85aa45b611882bea23b0f4406186a3018a0f4c1898dbf07b2447406380bf0d561a9c352809b01ee03cc24b8de51af610246868de122820d7c02f80831b3e0b6c89547998ff21e628b5c72922d31fec380516783ee1a8c178916587de0f4a8b1c6a522c3021c0d35125a24a06c40428d28a2bf0f5c1788408a23f193c321806700d20dec88f515d8d4607dc1f583d2a2b707f48895157a2ae06040bf8d331a9a45660888170a2af03b48a0806304261cec39f86d10db21bfc3a586ed017a09dc03c80710b6a113c26f80411bba379483d8dd6a2ab018c13a874b0da21ba4074914122aa05fc0018070a2ab018c0bf816304ea454e38c87dd0ea145460b18071229f1c4c8a6c7f90dd11cf639e914b8ff61c328a1cd7b22770fac6e443d190a20f446d8511587d23722428c08922850f461e89115040a44e404083d900ce1a8c1eb834f06da367c031822d05c209d43a5874f0da21b643af870310a236fc8a5830690a344ec18a83ef1af6214406d84b9099602f40778de490a335ec35586a9010a021c69481df1aca06c4428514b9b7e03a468651498942125a1e8c3d1222b081489d86a50d4635348a583d301b20bdc2c48db10a4a4524080810b2229452e1029139040a1a8c8a55091811642428a5c3d7070e37228a4c0610d460f3c1e9834f05ae0bec0b58d9f0e3608b413a91478dba1d4a8a2c753017a1b7438343d18d460f441e751338d4a44ca8a1c2f7057544ee8a08d7b227635940f68d4d1b921a8c1b083eb079d44ee8a08d7b03ca02cc05686a5010e069c0df81ad038234cc6948043011e1bdc36a8761228235ec0f280b7015a1a8c89d83d307b20fbc1838dbea283079435281e703d235946a6913f810e44ca89ec22d04e944ee0f291398d4a1a8c89bc0d90b0944d61e88d4ca26704640d55131a25641dc6f2512f860e02f43af912d8ff21bfa895c6a501e20c1c3af86d10dfe02f425d84bd224144a635286a30b09449e10283d6a24b06b40d781b11a6634a4891c04f014944866ee90af1bc1447e35180cf01a20f5a88ec6a30186446e06283d6a23314840a8511788120f4a832d0650d1d44568898d64a15b098485651138d4a42fe04381aa87a30d846e443cf87a203541e7477789c617e485f46e58dca1dda888c2390476195a863c3a30ade431a887c4e30b151b8e37187f48dcf198c88186e70ffd4436106858ca217026425b51098cca17dc3475107831e06da882c7bb063a1b8c3b78334a207198c35e51018fda1dae3fe876aa1ff197c87f46e18fde1b843c683dc8dcf1b9c3f586928a4f19c42288526a1ff0c941a350fd840a0f4c06c8586a1f718dc19a50f98cc61a4a87bd095006d43d6107858ca1e708442c647898dce1e22878c7b90a2143be3ea86e30f1e0f7a876c4f30aa943ae33786bca1d308441ef50e78dce1e241ef50e58f121dce4008772a1c71edc3fe87d0a1c308444b3476d8eda0f7c370878ca1bf1ffc4008768a1bb0c6c19a50db8ace1ad282ac60708a2415286cc15f06b1435e39a87b98fe21ee286ac6a30cee1b12391c6e30e45434e3da87c590021f12868c6e10eea0d623f2c6390f921fc43f247bf90021efa867d0c90cad433639a90cb8fe21db2864c03100661682863c2190132077a862c67502be14a2861c2f5057143062b58437095d42fe34790bd8b1613c63f787f10fa5139e27380c709e116ae32d85aaa1771b1c35050b9803a00cc22050b785ee0ae2858c4d5216142d62a0853d024542ce35686b3043e08740fb8400a0fb106c83e50b18a664222857c08b099e106c24d50ad8cbe0e341cf8344a1571d2c854c7f90ebd429e26a82030a821602852c6a30d920e8435a50a3818e035c10e50a180d61184342845ea13f1e7c84ec7dd0e31426e03584cf213311842e4c5c90ba6195a84bc0cd01a600da84ac233046a195a849c06b099e117a848c4d10935423e34f854ea11b136406d508b899642260fc8580a10f1a8c83b42258222053210fc2250186087a842c4cb09dd420e3518c0aa10303e418b507f85e6185a83ec08b099e124a839c08b082a41ca83dc4c90b0701ac20984608aff160c06b857ea0f31324277507783f241d62658584a0e712742638492a0e3132422f506f84d6095c01b506d8ade0ea435a506b8ade1ad2834c2f90575419e2f09058a0cb1fac831c8010ffd418609081a4a0bf19a4349505d89fe140401b505b8d2618cc199439986460ebc1cc5059846e0bd4146505789ea154a643c4e3190d) (ReplayFast.packedGroup 6 0x483e18e8332a41b373c2618dd4a40f021c903520b8d464804904c1fd07ad481e15e82bb0062035488952058ee21e4c3fb8692a26707ec8995203810e1a9408981c50351480617f82f11b1147fe303818aa3d307f4899864f0c861a8c1818d8905fe47141eb91e906f547f619183bb073545060799140a207133430a47ff90021ffc881470d8e1a1fec37551fb860647e66c491f785fe47b28fac6a30c2947ce26680daa3e30b6416d8d8ca3df16d430851ed8d4647ae26c8614a3d30a2430851e78d4608041b083d6a247030c0649122a3cb035c30a51c58d4647128f0c067040247828f1c3031b1147861b08170a36b46d469a81e71a6d477e3fc8756a3bb1a946d590af1b51476e01d8090a3b308b42e0827ca3af020405e9181227947563f4874ea3a71cfc8e8c7e90dd946ce03191b2a39f05fc10951cd8d4a130c26291cb9b3642bc6cc51c980c202f48c1816aa38f20043bc51c587a60e1c1eb46d5845a1b528e1c6a322e5470606b83d6a37f1a9404590af092e348c2508ddaa37b03b40748cf08dab1b5489e51bb8d4631143038c4ca373440434851b78a4a16228dac1e903da353a8d9c03d00e146c66cd85c11bb11bde3fd86f6a35f463c6ae4d898316187c6c451ada31e376a8d5c051014946960408063234946a63fd8758a30346043a751a780c644e28c7c4d5231d469611691390dab1b543a651a3a0ee376a8d0c1e7036202f404891778dfe1fe437a4dbd898e36f236ec4c3098a3762368c74b0ea61b4436e86e90f4245da8cfc4cb01b5467638180bc8db302f437f87030da21b64374879d22ef45dc03a519b8fd21e728ccc2c50575465e03180651b31465613b9171844e0afa89cc22d04ed362689c8d88a29317042088458a2731a943518cf901ce03ac893cd6d20ee36ea6dec0850d4a45226c4cd89010a062c8b180091b1e0ba4031913901aa079410081fd03ee355c03f80bd0e061b643a78db3224e36f42dc8277044e08b415f8da0a27344e40048d8f031636248ca8da1045a02148b8916305d2018c35286a30c9e192c32183d307ae0e1c1a7911f07a20dec13a80db22661d3c6ab86d90e0602f426a85ef1b6e170460381911991465604286a305ee0aec16283d307ae46461c382a2a2e301fc0408d571b42444c17b8031057d449e14f9190a10f018c13a913d044e368417b82be9b13062c8b180091b1e0ba403186a50d4645c468e88511b4236248939087226e0f5a8c7c6a50d4646262a08588a24f08b403e82e90e021b5636a8759056536260048d8f22e221446d0822d1a3a062c8b182e900c60d3c13a874f0db21c0c6c4908780fa07940fb80bd01c235b26c4d1271b76363c8b888511b4208b41748063069e09d43a786d90e06347403e91631b1202f407090871ad9458e35284c3098a36e48578db6a10f1a94843515581f6088a6c4c6a50d4636248998d5703ce41dc6b651279b1e45c44288da1045a0ba4031834f04ea449c68e5133810e44ca893c06300fa12fc174874f0db21c0c07280bd03ca1d3436a87ad2252134426a8db91b6e10442434d8983ca1a8c327864306f634fc1c381e907a635b468fc0c5044500260c586a305f645548c7800903ca0f4c1eb838706da36cc35386ab08120f6417280810d4a1a8c68f907703ca18943118d4b1bc607b41498d611b12458c0d691888013062c8c7915522e2214417d86a3224e07dc8ae83d307ae0db46d98d1f07b21a943518009232712e42c2512785f61aac35386a3224e10248b9512785f61a8c89351919ada360467c91171a7d002604080e30011463e8aa917110a20bec3518da3224f0d7c893518d821645fa8c5c0710006058a8c4c0e3008a461e04783070dee1d863fd8760a2ff45fc05e51858fd21c5a8c1c71723031fa4381517f8e0a42740b1517d8c4a34223b3c6dd0ecd45ee3128d60a2ef001c22a400985be0c1c897875f001201843688d3d0eae0aca8adc07f010235528aac2fb010a44d4034818b0d561a9c351820507a60f5c1ec835f06da0f4420480db22ae368c6a08db31ab20b940f6807f0972018489780e919f9450604281cb224544b63fc8712a22f018401f80e702fe44560388dc9817a44b4374472d8fba1cb21e8c6ab0d4e1a8c06180f3222d062e35583d1222a02140c5831305f637241669135846e0afa6e4c31322563722898c22b010212a42508dd71bc201342078016a2571a8c1f490ab86be0f3a189c18b1b16367c114806307a21aac3518313015a02dc0f291411af6459c6df82cd05ee0f5c1e9834f07b245ea699d0ab060d0c4e0c58d8b1b3e08a40319115010a0c4c1e886a31a6636fc17882c31b620204170912b040a0f5c1e9834f07d209d43a787e9223e1c0c06d84b9017944ae6998dbf22ce35ec0738d0c9a67062c6c58d9f0452445404283d10d560c0c16682f7057e00c48ad8d6500fe44ac69980ed1af645746e4512b85ee445404282bf004e0c4c25c820501b534ce16d80630d4602f4897870307b21b641e7874f069e09d20c5c205222a0f441648dbf058a36c416c80810d561a9c3518d33035a458c6b2818b05f60f5c1e9835f06da0f642048d4d00c207b4898418b9a6606b41898dc9031635ec1f5821a831744541e882c91b7e343407482c51b62367c11680631a6606b48b18d6500a20c4c04280a705b202043519141226a)) (q (ReplayFast.packedGroup 6 0x8c4160522d81b213ba915c067040614dc0b95229872e36c28ffc1ef00fe47fa913c23105a1489608891e08f471e1c3d15223810a0b0c15d52218d4612e48e68d9f242b0bcc30a51ff877a06543c291e78f9a1cba8bbd1770179471638080bca2d70e5c05e916b032904de01e805f01ce06bc039870d026d470e6d083971b6942ae35190aaa37702245e151af9ab20f82160c08905820af28d5d1d3042546961cb8194a2f7474437c51578216058a89ac3970561439e17883d2a15302041585083a226044c0f14db3876a0f723bdc7fd0ef5358e02f80e703d2084c0b191850e7d358604280f5059246aa6acc74b0f192f0e11b82f5057d23263f7897f169204ac51847ef8fde04a40978a848fdf277409989568ebb1d7400b86db8f9a1b6a371c6e30f751f1e278858c8f6f198c348478990061de63fe87c68eaf439c3bc474b8fe21fba306c70701790c063fe87b683570c7419a41a78f1236cc13781ff226618346a1874b1ae207a40308db511921aac35486a50356069c01880330226078c3ab8da5060247b46ea8bc30972130c24d8dce97870b6404080ed017a1c046e086230ff6374c3ac8299056608b46ca43019b6a369416c86a301b20c0417e8d95242e4692180cdb51baa0c0449dcdc10c460a646e94757a266350c0f486a5240e0afc16280a301b20b5c17c8d83092e37546e780830986445c67f474b919218346da86a50d4607cc0d581a722ae00c408981ad1a4234bc03e80e30086023c37a87f90eae1d2c15f82f91baa189483b8dd08e97348403e8db51b4a0b64159822d045636546c182911b811b5615f8da48c1b44cc46486ab0d4a1a8c353860d0daa1d2c466840503e606ac8ab803105a244dc15f46d591921aac327864306fe0de4142913505220e1c16686d48c1b2324355864f0c860f6436a893706fe0de414291351ac509be6d98d5b0c1a09bc49bc3d917864884841426f9b66356c30687891aae0b741378d5522b624ec6a9822d19de0acc074875721520c1a137c6a70d561e246d98d5b0c1a2334202826f05f224da306c26f01aa1e246ab8db31ab60b743278643069e0a146a9837706fe018c1c3860d05f2359449b8d4f03d60f6c07688e3225e13148d749379aca355c35286a320ee45ea36ac6a315962c0c1da8ad08c1b018c6aa915b0da909be6d987890d561a9c49b8d530c1a09bc0fc8404926f356c46486ab0d461a9c89a893b126e2b2c58183b515a20e1c20049378d5624da49dcd5b0d561d2c49bc2cd05223562466cbc317a51d2e3519225159509be3c488c91b661aac353826f0c1a0f642008405070e1d2a464c6ab0112021416888828e971e246ab8db31ab60b7435286a3119247143a587f90ebe0c1c07890771ac1232646487891b66356c35586a307760d4c58189371a6a05c401882bf059a097467048c98f1236cc6ad86ab159623245bc83531a6a05c401882bf059a0974600460d9aa61e246ab8db31ab60b7435591bb0c1a353c49d9083159623344658bd3076e47143a787e90eb60ad46aa82bf04620b54079821b01462f8a49dc60d1a9e46ec6d991c300ce354c3c48d571ab624ec0748cee92772f0c1a7806305ba1a8c8f383b5076624ec8e287530f9a1c1c8ff8939017947fe35184b901b6185407d8d65097e35828e2c0632389479e03188e5060e1d8c3f4874f238b44f413a91711aa918366d98d5300c61e246ab8d5b05ba1a8c0f583db01da2f4c4718c4d060e44bc1dd876309721fa43a7827b23ea18346b251bb9b66470c8dd81f51a9d470e6a98d5b0c9e190c69a837f06a62f0c5bc51bb8f12355c6d98d5b0c9e190c1ed8bd31786080c1bf4db38f1236cc8fd8d569ac70a4416647898c9e190c3518789240246ec31e9133241607f48e283d306f60c3c144861123fe2bea31ec7890d4618f41e783e91ab118f68dd8789240218f432186a723860c3c1f488511aaa479c14b82890d42358c57d85f31601479e3518d5305c246942da86070c220c4a8e1c7892402470a8ddc789240218f4327864b0c861a8c581830f079e0f4c100922724460dea3c4d1e70c7a193c32586430d461e246ad9215061e2f0c8dd83b5244e0ddc911c28f052e488a913c63d0c961a8c14d82a1244716b467051bba3ce1e246ad9215061e2f0c184864f0c8646ec144922306ed46ee35186112376359290ac7891ab6479c31e864f0c96190c3518b03076a0eec5688ac3070e0ddc14782970b5a2bda3c4d1e70c9e190c3519133242a0a541bf878917860c3c912cb0307762b0a5e1c6a317860ebc1dd8c4c97871a8c5e183b5170d1e26325863d242a0a6c15085ad2266193c321829506fe488c5dc91e706060c8c3c4839aa447192c31e829b054216b490d8c3e8f130f743c48778a4370c3c57b5215a266479c32786430d460de490a830f1606486c56152158c9e190c1bc91e70d4648545c38c4d24370eec6e052158c9e190c1bc91e70d4637041da83af1785479e327864321062b2c187830917a6479c9119133242a0de490d52158c7a192c90a52238c7a192c6ac921585360a842d68c00a3cf1a8c1e981fd1ab2459c6a7920123ce48544d15221876e2de290fc28f06ed48768808332a4372de41db8dc0a43344e490bc5b50c1d485669a817f19dd47a6100837a9b6748040fe91e9238a36ca909c66d0d79484690082052389) (q (ReplayFast.packedGroup 6 0x1b7636e8ddd098237825c0c2031a851d9637f80bc8e33490416e8da48e0f1c1c17482eb1b291c1e6cf82e71ba91bf62e0913886a3451413b43418682080c1028d430c9e190c1bf89370682080c69d871903fe34d403f82051a860b9c0fc8d3701ce193c321837f03ca035c06a805f0d4a1a8c37e82770b6a1c1c30c8d3f1a9a17046a390af1a92130c05e86ff0e021fe43fd86f50eb20d4489a8d3c8e0f350c35586a706061c1a38cc0d50192089c11682bf1a791bf61a08203040a350c0fc864f0c860dfc35586a70dfa1c1e20288cc8dfb080c1a081ff1a6a01fc69d82051a860b9c3a987cd0e9e1fa43ad86fd06a234f4116913486a307fc1018d3500fe07e469b80e701aa488c9108d128683079406a805f0c9e190c0ab83410e322e045fc83ad05ce0d4c1bf87650e0e037c0fc8d5122e234543a792230fd235ac3c183508e0f07941a982e70eca01fc06b80d500be1a8c0fc91710ea61f3438380bd2472356e35284c3098a48da6a8c353075a1aac35381f9080a2e1a3b2c1ff0ec9353e06a86149863035c06a91f497f30d045d74b8186822e045d7c1f9040a35c25c0c1570c9e190c1d6837f126d1d960fc8d4e8e330d040fc8d688e271a943518baf075e0edc5fc444d8d4a1a8c5c08c3107762f2a1a0c20506810d5602f924886831c640bf80e703fe079402f834106aa49542268d5b1b6a042c8ab8d630e2606b40d887f91a5e348437480731ac200fc6c1444d83ca0d041aa817f01ce0b9c8a84355868207fc38c817f01ce079406a805f1aa63654085915723b6358c38b8d19035a06bc3f48d2b0f06448c9228d8d05c60d461cb83bc8683081c0ff871902fe039c06a805f089a354c6ca835506a2476c68c8765035a06bc6959123248a35440ff8d531b2a36341cb82e31a56364c03f81e500be1aac3538d8f080a0b341a08b15066a1dc43c988090d462f5c89791cd0d71491602f9223058a363c6be82dd007e0c1c03891d10ec51d968ed8d1903fe354c38c817f01ce079406a805f04261b543a083b9072e1f746c6876524460c1c6c751db83fe354c03f871902fe039c0f281b104261d043ee86fb23b5354603f81e501ae035435192231ac236346be82e3072e08ac15886150eb2367c3fd91cd23891b56085807f248e0652226c20703fe05fc07381e501ae0354067805f0d561aa435383531ab6370436a807f021635440d681df24a6084c202873f0e82488c3f487dd1b4a1b5c37687170e0a0b840b280bd0a4a49140398017089a102c92c5245807e0a6c6c14d5183fe0d4c6ad807f0daa039c0ab81e50186032402f8d2f248a374492f8039007600fc0208d211b06372c0538d61094a48d46e782db097644ba38cc17f01ce055c0ff81e50186032402f86a307b21c641a783cf1aa20d4c6ad807f24a634bc36a92451ba2497c01c803b007e01046908d831b96029c6b084a5246a373c16d84bb1b9201e292fc1ff1ab6042c03f817f01ce079406b80cf0192017c35280730dd21fe43678713002e059420585250936373c208925988be3732922cd2f03fe356c085817f01ce079402f86a50d46496403986e90ff21c4c92252598186032401c803b0082348492e8dca8dab03540648227045a1b52697c6a50d4649646e88d2f1b9611b46e685330afd4966238925924b714cc6e64d2f83fe356c085807f02fe039c0f280d70186017c92d81650e261fe437a8d2f09d212a48ed8d209a5f030c06481af036234bc690804f24bb12a4053525b8d4a1a8c8c5525981ae033c23884771b9a372c209845ea4a71aac354820703fe077c351834f079e0d4c6ad810b02fe079406b80c300be1a942bf852502ca1c4c3fc86e924a614cc6e6846d08e2372c6e89257895213a2929c17f249f039c925c05f00f1491e35286a30e561fa438b924582ca462e292857e9aa30f643518719069e0f3c0bf8d95075e0edc4d3471982fe039c0ff81e500be49146a88d5300fe455c38987190ff21f743748705231602f49238d7d249300fc038524781ce030c064805f00e200e401d8d191ac202946c782c523e1488601d924ea31708146ca83db2442363a6a8c17f01ce07fc0f29255248e355c8c58d51058249246aa518b82fe039c0ff81e501ae035402f86a3045245448c582e90f9a35943a99252a48f079492a924702fe039c02f91570e261fe4374924b1a3a00ec038525582fe039c16d9150a497017c0bf81e522ae1c643ee87510e261fe437480e701ae0354351924b22a201c41748005007e4934929c27924a316d430c524f8362023a926cdb10582362a925c17f03ca039c924c2e122a1491692286ab0d52081c0ff81df248f017c0bf81e5248e455c38987f90dd21c643ee875102fe039c0f280d701aa017c351915100e20b6c17082e9000a00fc6c08279244616d430c8db0a48f05fc07381ff03ca03548a882db05c2355c9118d54a48b055c3278643040a0dfc49b8d94a487017c88a524185c60b646da523f8bc2186291ec2eb1b6148ee88b8d7ea2e30354064913d04ea45c46b5515180be462c3e6875304ea00440029150a317017c378871b231546068c0827aa47318546bd4baf8d4a1a8c5d783b516e548de6bb90af1ae948d66da83531a7d48ce8c2872aa46324dc5e95169802e02f48b486d2a45f08041bb4d819b0236848b6c08922d948a69148d648583) (ReplayFast.packedGroup 6 0x35e46de8d77068246ec6b58d7103260e5c2078d7309522f8a0c9c15701ce0d048dd8d6b01d235b405781ff22b635c41cb82031a6e042c0c9828f1acd064e02f803f04561d7415b4157834e07e40c9815703fe0d048dd915b03ca035c06a805f0d4a081410187b31862182c69290af0daa2e0439487fb0e02355c05e4b81832e066408583971a851b5606a80d70682055c10287b303fe46ec8ad81e500be2ebc36a80bc8c1730c4102819302ae035c35281ad1702182c69790af1aaf483469cc39717e934be6ee8d750dba12fc0d891be8c1706b45c080d501ae0d040ab82050f66080c0c9860b03fe46ec8ad81e500be1a9405e86ff0e021fe43fd86e90e521d643d68d39215e355c085819b072e35c46e78d2f02fe122c00380729aaf350c6a48d3f9ab6122a69ccdcd072e44825c0cc3101aa035c1a08157040a1ecc10191bb175e355a49dd1bb1b451c2638480bc832707e40ab834103ca035c06a86a5040a080c49d87b303262e0469290af224648341cb8d611a7e34e26b0cd4d0986352269fc05f22693496101820502ae07fc1a091bb22b6079402f8d751a8e3494085817f248d2e068dd8da922462eba3d9c7b305c60b946e691231ba91ece8dd8da51b52448c8e64193927607fc1a091bb22b6079402f80bd0e021fec39487590daa1ecc49d86d50e061fa438b820503ca1a943518193072e2e046b846d58e061fa438b86ff0ff21cec102834123761b546d24d259a8e36a46e6810b234924ee101893b1862349469ccd3f1af534961a091bb02ae2ebc05d818d031e06b430581ff22b6079406b80c3019e017c0d88d39097e130c8df8d491a4a37646b08d87007e08ac158875b0fd21b5c38b8017246e102c292845e9a7306c405d818d031e13948928d2909760b246f28be3056a362c898875b0fd21b5a5d7d1dd098636c249dc203040a0d048dd893b175e344e8e6923c975f0814101818f035a055c30581ff068246ec8ad81e500be1a9405e87010e061fec3f487590f5a1c5c6ab9121215e344c5d78d771ab6121a689c18d031e06b4101860b03fe0d048dd915b03ca1a9435181b11b06344c6b08d38a24306b46ba81b11a4635848b18d849aaf07fc1a091bb22b6079402f80bd0e061fa438b86ff0ff21cec3058da51ad634f48ed8d61247524ee0d681570c1607fc1a091bb22b6079406b80d5224635d46a38da91b9a06c41718d231ac2445c6c244e58d4a44820abc1a71aae055c27281e500be24ec1028baf226a350a6abc93b09ca451461881ff068246ec8ad81e500be48e491f815709ca182c0ff83412376456c0f287010ff61ca40cb810b1aae350a91cc4e5228a30c40ff83412376456c0f2805f032648e491fc0bd040a48f66d282e51ba948e627281e50d4a1a8c38187e90e2e08145d78b819702360e8c5923682af13940ab8201170124ee0fc8205035a13948a28c310c1607fc1a091bb22b6079402f8da51baa35c417281b1017a34843808d610ff6360c3ac893a89cb069c0fc84e4a44302f46e3c6ff0ff21ba403a44e583fe0d048dd915b228a079402f8c31239a02f438187e90e2e1bfc3fc873b09ca1b5427281ff068246ec8ad914503ca017c61891cd017a1c043fd87590e520e5c3d9c7b3032935fe290854e8dab1b546b544e59b8e07fc1a091bb22b645140f2805f1862473405e87010ff61d6439484e51a5b0e5c0cd87b380220ac2272c1ad1a5a07fc1a091bb22b645140f2805f1862473405e86ff0ff21ecc374860b1b5a35ac23881b11a3635846bf803f09ca08340394dc7868246ec0ff915b186247348a281e500be02f438087fb0eb2063c30587030fd2371c0c687170d4a1a8c101857f0a4a07fc1a091bb22b6079469c9237244134e669e91631a7148de02f817f02c948866b58d6722c708ac1584dc7851e0d02696c1ff068246ec8ad914503ca017c61891cd017a1c0c3f487170dfe1fe439d81a71b8e07e46b591db0daa1bfc3fc86e90c160d048dd805f035a06bc6b08d2d1afe013c01f922122c6369a6e3cc31034e07fc1a091bb22b645140f2805f239a02f438087fb0eb20e5c1588c3103fe0d048dd915b228a079402f91cd017a1bfc3fc86e90c1600146e3847300e9371e14a82971b8d488606180c924b91b560ff8341237635540f2805f0da9476e1a091bb1ad607fc6aa81e500be346c0d886d5840634f40bf91570daa0ebc10951cd85c648f28b8c04122c711b403a5145986211241a091bb03fe079402f84c5097a1b746b28db1031637946de8dd503f2080c69483971af635340d8913582fe1b526abd12b1a81182e3058d57040a36d26abc60b01ae03543518d5722c618546df4d57868246ec3058da105c607fc6ab839722b6079402f80bd0e021fec3ac82b4a2471a8c91f4d5b85c60e5c00a82b68c17035c06a86a30c2a182a6a8c4730db3017c36c460b8c1635440fc8d7a9aa3017c0ff83410c1600248dd8719175e456c0d38d5103f235aa6a8c1e5072e0ad43ac87fb0e0202f469fc1f91ab524ee1a091bb1b4a07fc8ad822b0565182e1a080d701aa1a8c30a80090c160f6c49d8dd48c170d0406b86a301aa185400486a70d56081c20291bb0e3207fc69f860b24522f4a305c1ff068246ec8ad81e500be182a69fc1ff068246ec8ad81e500be3754305d12f0d46182c6264d3582fe358a5fcc17f22ad)))) (q (q (ReplayFast.packedGroup 6 0x1344069808f1a4a376489b84849a4b01fc0f7805f017a1c0c3f4879d0e021fec394808f02ae1a946b3839703362fcc0808013021617042298d251a99359e03f81ef00be02f46b3920ca4bb14ec0b9525980be02f437f87f90dd201d40028350a4a703e410e51b18892114c22b840b0822447c8d88de0a49b07bc047807f002610440cd839722e1492635286a30b12193c32182f107a60f5c1f4853706f5460e05e918302c9491e3518bae811f1a943518157011e1612922c0bd0dfe1c0c3fc87e90dd21e74039800708a535c635286a31ae11b5635186d4a26b02f437f87030ff21fa4374879d226a114a6b8cdd120ee35c291cc471097a017c8fa82d705fe0be46d28d95045a48e4229840b0822447c6e752398d461e843e68753242e09da8dac1870d46079c8da8d7106da0f5a8d6c6a50d4641dc8b38dd0a23f1a9424dc08b093535a688f80da980f1a8c603408f811e13642658d691ba236240ab86a301b2023c2658d691ba20f4c1f48dc4a34718946da4c07980e181c6054d378e061fa43ce8d371a5d35a604784d90c3a360a69bc5c10c4a363a0c6cd15031a18946dc4d1585be0ba46c742b5a362301a047c1570d4a193c32186a3075a023c06e80e701d2037c07591271bc60e5c68a8085056a35ec89891a320ee35d46b4918f06fe48fc69b51a3875a193c32191ad234648e46ce523f86a62de26bdc4cb09aa376a15ac08f01ce037c0758d15010a03a48938de3072e03740ab82b51af644c603482ef01b50ad626882b49a2b1a943518d2720ee34526bdc4490d4a192c32186a3242a17bc89890771af644946b45131a2623792893c6a50d46449a6f1c6a50d46375483b8d6b224234526eacd27224236b215ac08f01d6037c07480b100be132c26c8d231bbe36ec6938411224236b41cb9131056a1fec3cd8dd51bc611526eac0e901d636ec2398dd4a263112432586432262367291ec4d10b09476e35184bf23b6139291dd15b0a6e351a891c2fd2245023e8c9808ea4730d4c1bf8b7897a70f6c5e952158d4648528c9c6a50d46055c8c952238d46476a8d2c75d0c1d468e8d68d4a8ebb017c3ae515b83de01fc8ad513780be44d60038074811f023c171807f03de017c05e87010ff60ad63ac839705c601fc15a511989b2476a691c4cb09b237925e1c05f0d4a1a8c238918b08a5023e04784d11af9023e0ab91a5011e361c36e408f97860bac0f7807f02ae017c35286a3017a1c0c3f4879d011e46ec6d58d611a4636a26b0d1bb1afa132c6b08d979b5a18946d04d7d82ae44a26b0d1bb099636b469785b7052e36ba047cbc305d607bc8cc808f1ac207bc03f8d7c9b0b055c35286a31a4636626bec2eb00be02f40ab86a50d4635f406c85890a661bfc3fc875f1b6e0bac35286a3060e0f6c31291a31ae935f604481570d4a1a8c15f82270462348c37f87f90e86361401f82489ac30224175807f03de017c05e87030fd21d3c3ce8157089206346cd91b104ee09ec1138015069e0d4c15f84591a9203446b0418d80fe017c05e81570d4a1a8c208818d226e34ae04487010ff61b4c37f87f90e861ba403f805f057e007c0188227046235f401f8017048a01d4082833108da34ac88c8d96831b1044044805f017a1c0c3f4879d02ae1a9435185c108b214942c480d9057e089c1a8408f811201fc02f80bd02ae0bb41609121057e089c047818d1b0f1a943518d2389aa34662998588831b1bfc3fc86f500fe35cc691408f80fe017c05e87010ff61b4c37f87f90dea063401f8d171b363464208808e9a2f017c89a418d8e021fec36986ff0ff21bd403f805f1b0e345c208803b011f0634047519985d601fc0f7805f017a1c0c3f4879d02ae1a943518dab1b1a488c6d4918f09aa466469e522382ae017c35286a30822170422c8d2f0a4a36b42658588978746941d681570d4a193c32186a31b6237840448bc31b3e488c36e84bb231e37941bf8d4d20ee24dc08583531af62de40c78d34a44736c40448bc31b3e0eb438381ef00fe055c02f86a50d4602f437f87030ff21fa4374879d1a5237748c784d51a9a46662c4810b06a6362e29291c89a53055c35286a3082234a423890751bc934a6044815700be1a94351845300ea149401d803f0b1234a46c580d92331483638187e90e9e36c40448bc31b3e0eb4383815700be49341768229057e09d40138031069e0d4c0b88d4ca3b70bf430a51cd86a645428dfc2dd05ce363a8cac05f1b3236a404482f92329469635286a302ae13642c251719b56182c15b51638d46136490a515b821645161a991c8a26b17041a851318bde44962e08c06a2430bb4911418d831a005a6f1c5b71bab0a5c6f14dc7869e0f5a618cc310935360e0c58dd49aef017c6ee91711bad35ce01d80929acf170436c4d618a4a05da6adc0e909823542697c4bb00be10446974d5780be34be23884549a3b03a406f8d1c9703022415f80270d56022415d82bf01b608c45c04d258a4a05ca618c02901b52ebe17f8614970303dc16a47b381120be415f80350d4a134c24d475d8b6a0d4215bc05f1b56377c0448bc305f203ac15b46d585ae1852305c4cd06831a8c17c8614856f0afc2388d9b04620b9c6c380bd007e371a0abc1a703f2055a0c9c0d7018613ba0abc15701d2039c1a08d6d032644ac6b7419382ae039c06f8d1501d6) (ReplayFast.packedGroup 6 0xadc189806b17f213946cf8d1500ea11dc6eb841308be345e292853b22b6353268ac07f00be02f438087fb0f5a023c003848497f30adc0c6800909aa0c4a48ac07f00be02f438187e90e9e023c8978275069e1c4a38bc4e51a7e36c2189c6251bb90ade0c580091b6e13540ab86a50d4634620c6d1f70012023c352818d2376488c26b9248831b00240ab86a50d4613640c681ef03da373415ad1891a850636004818d09b201fc35182b51b2a0d0416d80791b490ad603f805f0012063416e80bd0e021fec3d6872909b2023c35286a30c1e0ad41cb819b002600443ae848523950ad6351800909b2183c2da861505f201fc02f80bd0e061fa43a791951786173c23d8dae831b062c03f86a31b6a36dc0f784d70682448c6d08d8f237e01e611691a48013062c04786a50c96190c2248079031a002418985ef0c4a46c46c7418d831601e4047818d23761c5c5fc8079031a46ec047818b056906360c58079031a01fc02f8707056e02f40f791a31b050ade0ab86a50d461c0c3f4879d236e349203cc18d0d462ebc0c6922302ae1a94351807903de1624292923880f30634238818b00fe055c02f86a3056e490405e86ff0e021c0c3fc87fb0fd21ba4394879d0e9e24541cb8d9524b244f403a80790b6a0d3c003861908a60344292815f02ee350a15bc18b056e34548df82db1b2934560c6847100fe017c35180bd17861ecc17c925124752f0e03f86a31b1a485c92c42b7831636d46d087b3056d06360c5808f031a46ec26c80090e2e2f0c5fcc1ef12752f0e047818b031a46ec26c8009056b1c5c689847100fe017c05e86ff0e021fe43fd86e90e520ad448a8397127718946c14915811e01fc02f8daa8e2f1a948e18bf4856b36843128db0831b11c40c584d9122a06340f78d830c4a36d402f8d8f0e2e1704368418d831613646c4818b09b224540c682af00fe017c05e84490c86192c2f78471127636546cf84d1072e34dc15a493b80fe017c05e87010ff61ca437f87f90dd2023c0c3925900ea17040018d832452066a48ac7071a2a0c4a0c6c6ab0316036406684db09b224ec15d82bf04620b5401a807f00be02f437f87030ff21fa4374879d122a2f0c0c68d291bc12f0e22486a5093212943128d769277365c6d849159b1e36046df82291a2d1c5e0ab86a301b20f5c1a780cd210e363a15bc4db0316023c03f805f237e35d415b418ba3262f0c17781571276062c0f791ad2369062e49d8bc305de46ec034808f00fe055c02f86a50d4635bc6b0916707a60f5c1ec834f06da351c8fa818b1a360b9405e87030fd21c5c5fc80fd122a036a68dc1571b5a35ac69e80fd02fe042c06d8d63010a06c468d4d4780fe017c6d48ddb05ca02f438187e90e2e2fe42648d4697f3017c6bc8bf91a9535866b7893b17860bbc034808f02ae35ec6b08d239ba203f469180da9bbf37442648dcc9bb7370c6f284c91bb936a66d684c91b51370e26684d71bb535be0ab91291ade2f0c49d91bb011e01fc02f84d90316132c2688dad1bbe0b946bac0bd241a37643804d6f9afa2f0c8dd807f00be136468980bd0e021fec3d6893b011e01fc26584d1241a377a6b0d1bb011e055c35286a30b1234e42998da8927735f45e182ef2376055c3518d61075a459c1eb912b236a0d3c1b6893b1b8635bc0c54d479a8e2fe46ba4d6f80fe017c6d182e5017a1c0c3f487171a82455c0bf8d6e9b87135c6e1493b9ac22f0c0ab86a305de0f5c1b6834f075a459c8da807f00be1a9423884d90316134449d82e5017a1c0c3f4879d0e2e462c2298013082205ac6a4493b978644ac49d4d619ac2497c0f784d51b99497e6b08bc323761364689808f00fe017c35280bd0e021fec3d6925f24c3373485784891b9d497e5e191bb1ac2023c3528d3909aa36a26b0cbc31ac207bc92f4d61978646ec26c8d13011e01fc02f80bd0e021fec3d68d6109a2373c906c411090935865e191bb09b2344c03f805f017a1c043fd87290dfe1fe43748471011e35841cb8dab8336000c03a4d6189a21c0c3f4879d237648346b08daaa4bf0a546e052499b9a34e46d4523b8e061fa43ce87010ff61ca46978d57249a373a5e1c157178648ec25c9248a47748ec5e18157249148ee91d8bc305e2055c35183d307d2361c6e1525b82ae1a8c17883d307d2459c6b7523b9786055c35182f107a60fa48b3923b03ce35ba91dc4d91786062c17881570d460f4c1f48d9302ae1a8c5e182f107ae0d3c03f805f05d217048c0d181017947be170913c9a471a9448a4bc3978635f404786a50c96190c26584d509b2348c6bd923b1b3946c62e08cc89acf1a8c8f74bc39ace2f0c6ca808f02ae1a9435191b10b1248546c1925b0d4a192c3218449247717042f78cc8a363023c03f84d509b213446e68d831b9e17042088d2f090a44de3cd8dd98ff61eb25e1cbc31acf12e425e84bf097648542724bc382ae1a943518bc30b12485438385331acd366604482ed01b5359e35286a302ae1624292921500fe07bc02f80bd0e061fa43ce8d252476366224bc08b092d349602f847123612f0e0f7807f00be135426c84d10e0e02f438187e90f3a34946cc8d9b08222f0a692c07f03de017c05e87010ff61eb426884d5011e349423884891bb1349603f81ef00be02f438087fb0f5a1bfc3fc86e90c86136432584d50bde)) (q (ReplayFast.packedGroup 6 0xbe435191e48dfb1aac18982b101120be415d82bf04620b5437e80f3004e423237ec313056246fc0f7807f0012062c67c800919ea33c48de806307b644ba158c6a30562112606b8d4e8563112415884cd225118f638280bc85630c4c8df81ef00fe002467a8d0919ee33e403180f109760e5c11682b08627069c189860a88930024683431386261aac354864f0c8618f41bf81f9089244840ef800919ea33b46788ce906a606c452044498c9e190c31e837f08911b760048d0c8c7b080c1894449801233dc1cb8448862718f4189860b801233fa189cd870625139607e84c901b50c4e30583132242022416082ed057e009c03f81ef0dba465c27286d581fa467a305c31309b20bb48fa44e5801233d46848cf319d20b9c02280e5090b45dc0494313801233fc15b81a7072e193c321831306fe1122226ca37076e291a224c00919ea48fc676434182be3502189c1a722c60c4c15b42b1817a1c043fd875905610c4e004864b0c8633d467f8d0d072e463c2f791251a090ade0048cf6856b1f74388419980d64972004c009034d055e04091c8811f1e643744079899a4852004c1570012037407380e901d601e40478d1d1ada36ec0428d8905fe13348ae8d68811f01e400480e724b501e600480eb01d2039c8938157011e002407480df01d601e40cc86a50c96190c15b806905de0ad46c18d230992377c14b8dd30bca16dc66442b582ae023c00480e901be03ac0cc82b7056a03743528397118a132c89842b782ae023c00480e901be03ac03c819901ba1a9415b8d21010a244418984c901b60c2457743139b2a360c352864b0c8617bc8d88dcc856f121415ac00901d20ad407580e7224d0ad600480df01d6039c6f141998d4a36ec6e88d391ba901e600480eb01d2037404781570d4a0adc266921500f234746da8085072e230c06d82fd1b1e0c4c6db819916e60ad491a4313856e133490a800901d2055c06e8d1d010a1a9404780eb00f236d41cb88c301b60bf46c78dbd1b7202c4056807f00be10440cc8b73246a05dc4ce81710a4a01bc0808453033645d43cd419982ae0adc2669215001203ac07480791b6a0e5c04786a501ba347404288c301b60bf46c780e71ada02b4057807f00be193c321834f06ee44f41c381990ea50ade00480eb01be03a406e808f02ae1a946dd8dd11a4e37541798397010a230c06d82b7052a371215bc4d705e61a9432586431ace2fcc2f582a11b890ad629d817683331f3410d872f035a0662004d1930011062e25c834080f336ec6d082f9170100260c5800900f236220c6c4d9244501e6351800905fe47aa004c18d0012062c047807f00be1a94189807923761c6405e87010ff61eb415a82b70892498215bc009062601fc02f818d031601e48dd8719017a1c043fd87ad0dfe1fe437a808f056e37449068dcf1b7a35cc69042b7890a0ad603c91bb1b460ad403c91bb001236b46d28313031a062c38c808f02ae1aac35286a30d4e0adc389844d20ee101215bd1bb00fe1a94351834f06ca34f42c4810b1b150ad603c91bb0012132c6d6407980120c4c047807f00be1a9403c8707017a1c0438187fb0fd21eb43a782b7056a12146e88dcd1b2a42bc6e79139091616d4207907b1b95121604784498d4a34e215ac2b700120c4c03f805f00f21c1c04786a5056a37346ef8d9500d642bc6e784490a661192224c0bd0e021fec3d685b5090a0d4215ac2b71b0a0adc004831300fe017c03c8707031a023c35286a309ca0ad422480d101b216d430586071999182e6ee8d1708c9139615b80791b6247742409198889302f437f87f90ebe46041a78713060d0ad604482b503190ade004831300fe017c03c8707017a1c0c3f4874f056e11241cb8d950dfa360a224c08f0d4a2fd215bc08f001201e415b831300fe017c38380bd089236346be80d9098e34ac2088d9a8893002403c83130e0e190c32584490bde023c35291b1011e002415b844900fe017c05e87010ff61eb437f87f90dd21a946bb9073241a378215ac2b5057d0ade321864b089217bc3528d9d2362379203cc0090626062c03f86a3056e370c27292410c1601e46ca460b80fe017c05e87010ff61d64394808f1a5913960048313056e370c27283411b4913960048313056e370c0c682dd068247746c6807f00be02f438087fb0f5a00246e1808f0d46183c3ae8485802a1212189c1ef03ce35c215bc2b70626062c920808f00fe017c05e87010ff61ca43ac84e51a5a3652272c7030fd21d3c266805f0d464862189c18b248206340048d9d1ba208b40f78914856f023c03f805f0d4a0adc266860b0daa36940f780bd17861c0423687fb1b4e1ca43d69073249a12148b842b7831a00246ce8dad1ba20b9c04482f9057e07bc15ac227122906360c580091b76055c35286a320e9002600484b9097a12fc25d84e523b6491c25f84bd0976139425c808f02ae1a9432786430d46185417c91dd031a42bc8c78dcf1b360dfc6a4839706a62dca0c6c4bb097a12fc27286a30972185417c91dd011e1a946e6839709be2f6a004c18b031a362415b8625031a0ad48dd8d1300fe017c0478009056e24ec0f780bd0e021fec3d687590e2d0ad65fc82b7031a00240ab86a50d460c4c68a81ef03da0ad268ac18d056e24ec15b8625031a1c1c03f805f017a1bfc3fc86e90012) (q (ReplayFast.packedGroup 6 0x1acc2574dcd8ace158a6e5c41308bd370e02980a69b7f10442398dbd88aa36ee04780749b7307e407d919e8dbb010c03080e11b6a1b746dbd12d0de936d60da8090877b0b741ed860d0e0e0ef26d8c04108da11546d7c08f00e536b62af88cc9b57031c06286149b53047c0d14da783f605c26d2c3db03d61d726d1c1f106a6058a6d0c11303e606fc0d14d9f8826150469f4d9d8db609da6cdc1d10d69175e2eb85dd0cad365e2d086569b2b15b435a4d8f883e107432b4d8d8f46114a6c5c08105c645aa6c3c14d1b0b0e9c1a24d83a29a09da1fac3fd07ea1ad26c0c1510ada077a6bec22906aa35ee8a682749af319143504d77864a0d126b9c53b126d35c601d847700e645ec0484d6f840605c26b6c2f3062d35ae1f483cc8e03019c3804d6981aa086a6b3c0df007601c26b1c0d909d1358636486c49ab708141e64d578ad61ad2164c0f505920c5a6a7c39703de06526a6c2f1040a1b526a1c2051a8533de11582b319ee09226a5c14d02aa04541a24d49881a114a6a3c03b03621d72696c4d91a59350e17f908c8e1f1c3c37c4d41a3a6085269fc4d508bd34b63618d2c85970b2c35a4d3d81ee075c25580a687db0fb435a4d3b8a66117a69cc413088134de01a84429a5b0bfc30b4d2b806209b2694c1652466065a693c2011a4b14dc0bb4d238826119a690c34f0799347684a826c9a371b0c1e94d19881a115268bc0d90799345626b80da87ab1b0c17f83d49a272fcc8a98bd28f8716a422246398f8618e2686d12d17a5342e1ec83cc9a1347440384d0783ce06bc01e875c9a0b104c2224d01a29e01c267fc79107bd33f620c84170cad33e6038914f17a533de3a3875a99eb1f542c54cf385b633a6071804519d133c607d84e899df05fc5e94ced8a76117a1bed1d504e90dd61ba864906f933a603e9186890b01f4242435180c60d42664c0632301301e07091a0900301ac84c47fd8106356a368c0650da11fee0f491168ff3106c84d47f1810648323f4c2e722b51f9e03291d8826f041409b47e38ade42ca36ec1e90db9139603584e48fbf07a491b47dd83d249523ebc4bd1aad1f0603e8d7287a303141e8407580be01d2038c05f00e101de02f807680e7017c039419580fe065213ac06304e9024e03e809285670204159419780fe065a0cdc07f033511560328454890f020c243445380ca114a22cc06508b1115e032845684f3018c13c427d80c609f213dc06304f505ae030816a82cb01840b2416780c2059a0b4c06102d1058e03081628913020c244409180fa0242245c08309151eae3f887c08eeb1fc43ba47218fe21c82399c7fd0e651b5e3f486d68e8f1fa43a3470f8fd21c3a3b2c7f90ec91b3e3fc86ce8f271fe43d547918f261e423c0c7930f011dc63c987708e731e4c39c47258f261c923eac7d70fa91f0e3eb87c28f771f5c3dd47a98fae1ea239bc7d70e6d1f6e3ef87da8f4f1f7c3d346df90021b7a3a0c7dd0e811b4e3fd86d28f2f1fec3cb47458ff61d1231cc7e70c711b7e3f18638802f1b7c00b46d78dae005a369c6d3002d1b3e36780168ebb039c02f875c97f30e5c0f782e307792fce03191ee97a7042c03091428ea7079c3a94bc38112430a5c0c089216d24ee32c90ba926f01ac838491581f64212249c08b092502ae04280aa8153021405445ad8cb616b21a4c65f06910d2e32f834a922301a483344958116125224cc08b09310a36034828c857f022415f42b981120ae215ec08905791b1635186c48ac71a942b1446180d611820b8c06702e105de033817682f3019c0bc40a7810a029a052c085014905d6033817482e7019c0b945b38cb616ca2d7c65b0b5d16c632d85b08a47197429143478cbe0d1a1a6c65f06990d1632f83448d43196435048cd810e41820d2c0870349068e04381a28353021c0d4446380d6118a232c06b08c9117e035845e918b106c84948c380d241623e6c0091a111ec60048d048f5b0024680479d801233d23c3c00919e51e160048cf08ec30024676475f8012342a3aed1ab00e11d6603391588ea701fc08281af03291d3e36686b48ddb1bb43f48763060d1cbe07491b283b71fbc58f41d983b61acc0ec4729874a0b32393c727036206bc74647279d6206cc777471985ba03b41ed83068e2f1d843ac471383f20872233c06b08cd1c462c285870a06158a383c7cd0f09101e8f3875287ff101c35783fe8e0b1e1c3d84703831a02f417886a307d245ca37ec7f90e4d1b6e00b86db0ea51b76081817b02c50c4e04381ff0da906360048cfc817b063405e41a780c2018c69d418d830e069a05ec00919de1bf418980bd031a1b7237ec6fd01791c060fa80da8dfb002414a8cfc8627182c35580bd06261a9c20291bb00121bf467c4313801233fc18980bd0012343400491bb19ee0e5c35586a7180e0a5414484030e050c4e05e82ef23d902f605e81a68563022483440bd8c160c4c15880bd0dbb1a9435190770e021b72381c39724611c0637f800922f902f605e86a70d560c4c202864f0c86080c1bf8937119902f60048d0706260ac400486ff19e246fc0048cf50dba07bc03f80ed00c6130c05e87030fd21e7400486a50d461c042c4852522b633b48c791491a091c0600484cb22f91bfe0048cf884ef018c13b42bb81121aac8b782ba8dfb002467b8cf1072e2f4a158c6fd0562) (ReplayFast.packedGroup 6 0xc0c15352c984124a6c33b869f24e64a36476882d0422234a104c02500324a6c1c8883702a2033c06086770d3e49cc111838b0a8e1494964891b019e030411180d300d601a42778209251a3f142dd8fcc8413034c06084ef00d601a403380e7258e20ec4058827103e08242fa900520a63d8c78b8273089e040c8c152c981a60304033802900324a9422284ef107e4b14963c17f03023b42962cfbd08f23f3248dc91b1082238445188b512060844961c31b025e1644960c335257f432c3e94837818219dc94d869f24e60e2c069854309de20da955c9090422236a41bc0cf0182088c03392ab106e23b441688d3115623a4108815f1e5d4aae035806900ce40148298f631f9a05fc40f92ab06a617b43619046906f143406780c1044601ac033847308f23d747e2904b01ce05fc290883b104e207c41b8f13041e058401e870d82721c3403852bd9eba11cc7b152bb88a2385a95cc12f1bf54ade952883ea56b0e9c83552b3a41e4ac63b792af8faa164294fc5690d6920ce41989010422236294dd29f0a8619dc49d80d3019e030403580670bfe13bc7a590311cb64aac953817d1e161484815822308da4a6c474815f11554ab603580671e9239640bf8fb2a55721044168451106d4aa61339127a24e0d1294fc677127600a400c8601088a034c06084ef00d24a7c7f952a780ce3d2c72d817f1f694a9603580692547165c2f552a18c02111294fce5b00d640c406980d1205611b42ff88f10b82184c81d529d81a60304277529b80d2019c1e18374a5331bbc3cf847108a6001c039529785b60d4294ac6d104ed439687283dea52708a4948c2e904ed425e84b8460a51f135c230528d9f4611c47d2528b81ae031c1115289818e03143618618a50f129420a84928eb71a0c36246d78dae1d6c159528583da042c0b552838a0a4a062118656a0fb158483e527f85c209f293ec1f102d534a60f6810b035e05ec694527b822642fa4bdc97b145a254c0978a80945b04a409989d892f725ec516812b168949e627d86890cad49de3188633248149d60fb91aaa4e70e4c933512b8b5a16ac02c912aa4e30ca40a0834aa4df0ea405182d0a4db0edc1ef40ab80a602aa935ce411fda11b47f752698cf2499e36586a0a4c7498c4415265810a022413382d2a4c70214044830f04b20b3a930c2590699360e6c18074a4bf0e7c1a2525da4ba12c26a3c1e71a8d497606680bf09dd48ce06680bf01160214919525b8ade12ca92acee91db206c4742524d8fda1dac0d55249825e48169028334a46f09741674ed7863604a419a4ea98fda1dac907489b81123b5c44d81b103663b9a44dced7010a022474081af1d51218e279851090ab022c0438565246d207642a8863103a04cc41a4863825604a444d4855902a215409788628ceb19d486c524789e604bc920c511247f0cd491dc7710f793606042802b0036021c6c081d8a473021404482d0a46f13f42b15235810a022416945c78b8e195a868c3a521a13b5e0428089010e3a747b281b51dad36fe2608dbea42f0c3c16850d184b20b4a372cead0dc90d6633483589d5b485c77581b31d593a8686888048dcb3a847b5435986b21a4c37287f6a187197c861523389de12ca918c08b010e48a62818562a44700ac06481709d4b06d40d78ea4a2c70e848b152198d661022750cedb036a3a8290bc1af03623a1a90ad14f02c508fe11e823f0cad44de260841108b244dc245520d80c608a43675209898610442e08458a3ef038c0768dec848b08a412251f581ea0b0c05451ef83fa068a8f6c66b0d7547ae07c81f701b5479e07c91e583f2036a8eec4d708c9416e0fb82f107de0f3280ac3f707d640523c6c3df0f161e343b5874b20b51ffe3ff87eaa3b7141429f841f0cad47660fb8222a0b3416482f4daf9b5e114a3c4c7890aa9005e3828016a39703ec0798e8ea38712f42388dbb08ad347e1f5834f1a3d46fe02a81509a3f07dc68f83cc8df71cb437d8090832b07b40858194a36f150c0a851b585e20f328d9cd090df146c66808164a35b0a7c73a51ab81120bdc06d51a58206042c73c51a3823e42fa8c1c0612305468602c8036a33f16748ccc6870cad465e06380c50d86185238bc2d9060e1c5c854519585b208ac1595193898a16dc22a518f83f604640bc518b8a66462626a8464a2af133c8ab5187864a0e9c1a3518183fa0bdc1e6517da1961e328bbc403039e1ad28b8c56f0146078a8b7c2070b1945ae90991678b1a1f544035163861e10228adc2590689456636586b482ab044c0d1414f82aa00740a75157883611828a4c6a50d69450e05182d4888f18042d6443f887e0084223513d81ee02a289cc053094a44ae20a8440a24f194c2d8512589fa148a891c4370a4544863448378a22f0e7c130834ca1e30c6c1db8358a1870e7c35a50bb864a0d2285bc39f068d42ce21b85b0a1371df486581aaa1331f442c550938b3600da846c07f0106375c27990f10f91421e17b83d2a0eb08442c95071828a148a834c59b0b3200da833c5110a1e049421381e3096e081c26d8592a0c3196c35a50599ab20f7a777c14706953ac609981ba9bcb471c3984de3863a0e726f0c30f0801377e03f807d1bbb083c0dc4ddb8e961a4a6ebc4f30ab1375617b92089ba7018c3d0919b228e467400682769ba3021407980da9b9f))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c8e648858bda138c44288e708f204b406980c100d635fc277904a91cf034c060806b09de414a442c4e301a603042368473110a13bc82848858bda04b46bf45ed89c6034c06088850bda11cc2778f1691571dac19b45ed89c6034c060806b115517a62f686450bd1221627180d3018201ac44288ab89de3c4a442cea309c611b4698929d1e22239c28e8885053e3bda442c5f11e0201a477d803f00ce22ac09682db1da222141ec80e907420c1c35a876307f6474477892c700e13b460348efb05b603a411480671da2033c8918ef1258e07a43ee8355239a0d3c3748f0f22f20f5413b85c11e31448e06780c104453c061508f00910b3c944424d318052006432e865b088a34c2751c4e301a6030475184ef1e153a8e271812d00d6153c2908ea29e673d1c0bf8fb09e4b42f434a4ea3a53a40c470fc46d20551f0e01480190f8537de29285449bd746cc04846d1836a1b426decdbd1eda06cc7574dbd836a06bc751493ba25a058a48bc12d0a9923e6035806711e33cb40be8eec91df040c68087de91db13ec2b5912291d7198c35c48e9814612da473c12d0a9d237e3e386949163033c01290be9157034c06791289153493434a482d905a37e46f381b11bed20b64168ded0366387a416c1b5035e37aa387c0cf0182088c6ff46d181221c3c09c412d819e03041048917025a1a7c36888a9044620b423884691cae14846ff8dfa905b1a7c956882c915301ac014801911523964950929a915300a400c847108d245c244fd29b1cb1208627188b08da304b430088ee867f1db40d5412d922e082406780c100d601a403392c304460cfc292867b0a86227c45486d111da4a34473858d0fa21f3c1809063104203ac455857511d6218c0be812d1e623cb479285bb238522ae47c88df21d5208694680cf0182088c035806900ce38e47138e331c1216ec1a9882111e11b4606780c10446009400c92c9258a4b2c0bd86d102a20e440358e5908de3972368c06b0da122a606780c1044622ac45492c925891b46702846f1c010cfe96192ab067e1b4244fc38b257a227a368c8e92556033c48b80c10446082494680eb01a6033c035806900ce3cc47968f250b0e12f42dd86d119ea24ec13b4cf5802a00146de493b85d20b9c79986c31e5523a695580cf122e0304111806711d24a3470448e9a5564b0c19fc33f02be23a2410c8211c5d0cfe95580cf01a60cfc2c38cf512754aae067891701824b0c111820901a60cfc2c3893b25924b1495592cb02be0e2c45452cd8d860dfa965c06b00ce38742378e16a59301ac033847b08e23d7c0bf8fc6a58b01ac71c846f1c654b0e4168208a57b19dc49d52bb808201cc95cc42d254f1e5c375482d9bf620b28b8d2a11cad37fe0338dfe922f45c430089170412180427188ee82b3056c0ac9168a53711c423b9028a4cf1ba43cc8452a36f19f41c49266a2e30cfc9394dfb89c620ea6d8c3550dd209cc3b248fd881a36c2410c3d50bd90cfe06980cf0cf619dc2c3420981a6033c03382091042161c2a188fd12360cfc6fd8dff909a37fc6fe806721b705ec7094dff80ce21347164dfb804a00640a683a702a12136426817f03023b32426cee902fa3ca219fc2091042033c06985870a8623f4060891b067e13bc42648a384fa454c0b5486991464ad4434484d8d3e019c1c9884d1c6e242670d817b1c050cfe0128019067e0542426c067004a00648db8f2f02fa213477848fd81a6033c2c286a50b0e150c29a86591bf6242434f869d1bfe0e4c86d806b00d200a400c844122e246dc7e68fc51f4a4b142dd88f1254a23f28dbc06b00ce05fc95e928ca2e301ac71b8e751cda39a4235928c9bff1a9406980c121b613a26fdc0d3019e161435286590182088c10e86cb253d37d60be8f4a99eb0e2c455491b819e030411183a30439242606980c109de4a9a426c39102a12086410820910762134480c66b0b161f3c83188e18c0e1ae2410c821108217ec41f48df91f20edc46948db91b21af2410c20901a6033c410889f11b6499c33d858691b7207c41d8209109a209c1db90eb11b333d4403489f81a2033c034806706ea19f493383d29043082442686991041225e1ee888b8f222022410c069072249cc1c5881b104e207c18d83b70cde1af440188090ed61e4419992cb07b9082633b929b0d3e0e44939838b041220ec4138821103d20ce1d491709043206c18d80690b161f443ec876b0f220ccc12182a706060f741d788208413225c104929b071619dc34f9273072201ac03488a91066084444f888b11b6240446c891b0d8617b246dc0d30182019c2a1890902be13bc70d488b80d2019c01280191c1a05ec0af8dfb236e2422419c67725361a7c939838b112e22a4104839100d2009400c888b11be238446d81511066240495c48db80d6019c2a188db11a6057c95d490180d6009400c8151106604bc70085bb1c09237e94d86770d3e49cc95288de91b3019c012801902a220cc0978df506a637fa454c8b1042222a244bc209019e030433b929b0d3e49cc11180d3106f13bc71b4209a5360e2c33b869f24e60e4403492c9041220ec413881f259a206a104d29b0d3e0e4433b9273071620dc9648897041223b445592c3111d22b63b58334912f01a444b8901115a2364966c59106361f443ec876b0f220ccc1f092cb8486) (ReplayFast.packedGroup 6 0xfac1e6478d80d6019c40f8d7d04ea0e1c1c18f350022209c40d8da30f1911f605a84dd085201ac47c929d123a1a7c42385f1084e1cfc0349001203611f416d80e90f4e1fcc14f868f1fc219a46be491d8e7e24740be8cf31a830fac8914cf3923a01ac0348d412006414c80e904505b603ac6794d4180d601a423d90012036410c16d80e919e5247603580671eba11ec7af48f989ba01ac47c929d101d23e621480b5024a033c060869f211e08742a6856d22e1203e407847708f2414a407d04b08f6413239fc3f7224510a626e80b500d635047d984291f521cfc40788f900d6034c060847b09d23f12407c06b101e23e61508fc68e7f01ac01e8eaf01be1cfc47c86f9012123e60358eaf01be049447c891c8e7f01ac0d6873f1b791f0e0f888e68e7f009406781a2885302d40358d411f6613740678025085206b439f80b509ba35040358fb3085206b409288f900d23e8c39786eb0e8a00f40608019014e1f0c7e3880f88f611e47e284a91f751f0e034806b1f46394414f8f9c885301ac0338f2d0206049447c80691f461cbc37486eb0e8a452c37b80e9007a04e428687c31f8a37247dd847908523f1c0488eaf053e3e749068083101e12847e14dc980d600a400c84410952024475747c380d201ac7d184db08ee11ec4068fc70f8639447ce4d41816a137401e806b00d2019c0c0929d1b9237c46a080b703d207ac7a48f3b1eba3d0423b847b0e5e3d5c7af86e90dd61a7c8bc914b0e8a3c3c28681390022041c13a8359108d3c3e033806b00d23cec3e18f351ca308a41244d4189ba02d40c0803d00d601a40338d4120023d7480d81031ca21cba6a0c4dd016a0604073803d09c635026f8cdc909ba039c05a803d00d6019c78784e31f0e37c47a44f879e1e138c26e847b1b9202d4073803d1be201ac03382a11ebd3dde0f4875c9e1f372494e84dd016a019c0358f5d02060604073803d00e2394637486eb225a452c3ef81390a4a14342a34dc9a53a02d4067806b004a06b40d78dc903463e526e4c025035a033c05a84dd08ee11ec0d18dc89c9b14742204dc9835e06b40c080e700d60304034806700ba00646de8f771f123c847c78f97014e07a42528f930542020c25d8f870e5e0b6c6e44df183d23c3a684c4e310c9340e0678025038e068a48ec03d1a1120468bd872e8e7f068c6de44dd80d6019c70b80b51cb246cc6818e3303d2040c0bd8165230a1cfc94e8e6d01de138c10a81ad036a37c4077806b00ce385c0f4810302f6059484e80691c8a030402e8019014a137472682c309c6137c728881105b618f226ec0ef00d6019c70b81e9020605ec0b291850e7e01a472280cf004a0204170918309ba247410a4e21836a03840484d0380d6019c70b81031a061ec406980c1239a448c48d83fb1c4239b483584e89c43448c03580671c2e0fac73181f100d239141fb8e5105b60d4c8e680f109be47243f4807d1c4207046f851cd81821c4a48ec1af12391b4602180e10da1470e3288522a367149448b51ad8a9e15348d3c56b22e313ec291512980d640667188e3708d238ca7efc6df1cd611a473a4fd380d601a434285ea9f7b019c70a84691c351b7e23786de9e330d4c3ee4f0f82fe35066a080709e03165c2d54efb8a3a1ad277bc22904e93b4630383b723d93b263de8771066d3aee6fe8f0708e23c2a371c6e30a1d3a8e07482db0eca460c374800300e139ce06980d10052447c729d15d0179390e0128019074a0ea40a54e3f845a0d42711c2e1234d37ce074806b00d23f4c75d803f23661f02679c1f123991ffe3ff87b6923b068c710488585b608a42428093089e1be48ea827690fb19a48dc90dc908300a400c865d0cb6111241fcfb508e23eca406cfbb08e23ef205ac0b512391ea61d4887c8bdb1fb43b590dc816b034c06084e30bda02d42778e028b7f1e7c8cd909d233a002c0b240b58bda138c06980c100d602d42778e6c816b138c2f680b50b7e04b406980c109de38fc6bf8e6908d646b236fc46b1cd116fe06980c10bda138c2778e5a8b23211c34991090d2a198442085f1256d02d62f684e3025a02d42c887d30e961c840c286df0be211ac2df85bb108e2104349883f0cc24a9236fc5ed025a138c05a85910fa61c840c2874b0d2a211a05ac5ed01a6030427780b48b87165c2d645bf80d235fc7214159829a043e32f92b4821b1a5423f87a90fe902d62718e5b025a35fc734840d009a11ac73a810f016a0a8472940b580ce386c0f480691c8e08a407680b50219043e03e807f101637cc711820d038a2032086c2db00ba471430692970da6451c2e185bf021a043c13a86df02b21fac3478846816b01a472382db00ce386c067805d004a02d422784c104ee39cc3a686d30216388c2b090be8bdb138c096806900ce3a8c2f688851afe3b44764846d19e6039c94e8ffd1eb208a40bf835510161ba4150917920320b6c3fd844f04ed33ce0968d7f01a6033c060806909de3ef47fe82a1224608740e5901907b206b46798ec69d93034c06780c100d601a477b84ef20023f141509123043a072c80d83d9035a33cc7644ef78be204b406980c100d6019c2778f5d02fe3c944234ed19d4622142718ed108da0a7c06980c100d613bc7f04ed18bda04b46bf84e301a603047688ea3053e2212768c4ef1fbd34c66ec874c91cf)) (q (ReplayFast.packedGroup 6 0x13a409d8f3d1ec6110c2d48f3704520d54124c6eb0e8a0922138c56f03c50746086806704124a7470d92cb054218ac7084027821a091406980c1004e109c23684ef1f79009e104891b00ce043412280b501a60344060806900ba009c1388e0d1c120b1c70a81d11c3613a423e849d1bd2386402184c10822388437a8793091615444588e07180e0b8415f8e0e83a3043403380691c1a082412280b5097a4b2c27180ef053e382c02482290542384416d844b1bd2340c0e88e07075206bc432444b89c602d40da87a91a1109c648d8067024a00f42388473253a3d8c14f8f371e5e4b1c07383550dd21bac37b827122f2019c0348f3d04520b6c13b844b1b6a3a6c6818f2300fe0414906459180ce21046a244a38df21d1c12441d1858e0304033805d0032340c05480a51c0e12940e881051c32382420881e722d10b1e0688067004e020403e8e0f058e37a2138c2a11e8504ee0338fbd08da11c47ac410d8412091409d846d08e211cc086929d20a21a7c05a817d024a245c2a7859109f61fd429187d504e21c3a1bec56b0a4504ee05a824504120434421817b02750c1e0e080a682770c1c09d854c860f1a7c94e8fde8277049406980cf018204b42a784fb0a4615b42b5821d09d244a2086c209016a109c09d83070be21a7c1be817b108e043410483070d3e02d41be817b03d2040c01e80e70a9a14948d8437d816a0914104813b060e1d8c1be869f09451d8e1048763060e210434f854f103e246c77d474989e6143a387c59310750df6034805d02fa389c71b847d054237b4715804323ee0df2183c13b0412091405a83070e1e05f43a480d30182207c41b4749908205f43a4851d0ec61ad406980c1123620da3a4c763108200a400c844508821e343a48597254a3f4c34c854a8f1b1a742a747639ce61e123a4c0690e921d8c2dd929d1c8d1d8e481812f025621a23a4d29d1ce91c3e09683070276128e41d8591255e1fd2183c307016a05ec09685910fea1f5409d858a860f02d40bd883a827702d409d817b1bf50b1e16382b88277091423880b50206082409284a310164b146f6869f054215342a78e2b0a1a03c409d84a511da38d404184110e1e091423880691c4e0b6c10492c50d3e02d408180490f1904ee0348e2705b6030401480190886029c2d481ad1c4a012411482490e861d243a39179056a1d8c13a813b060e0d3c19883d90729202e42080cf018200a400c8e73043a246c40f880b1df61102405ce73108241aa3c6c0691c4e017430185b5053e1e3471244a3848a02d408182090086128c405851d1082205c739891b1037207c35a48178a3a11c401480191042110c40b881a9043023426d84b2901702d412282090946147402184711082034c014911f1016246c96282a1104238aa405c0e508e21ad440f92c505420a7c71580691c4e023402e8e2505aa202a410c471258a01a471380e500ba37ec1bec37d0e1d207e1fd9122903700640148443011a4b142d482a105aa21da40bc07d08e201a448d8e27258a16a41508e251c5608a416d82490e8645e4906844b04ed202e40b837d84520b6c04988850df2056c1be44a3811a11c442080d300520064220880b223e128c2a7869f0d3a4b1448d86b4901700a400c844109b6033c060880b0ade153c10e869f2589202e014801909661102370c6e10d291e361148d9c8e7f15442c0471d8ac20692387c29f1c491b8e0f480ed2305124e1a7918084e302d408182710a3a124c3ef812d1bed124e073803d1a0109c6122847308e211b410480b5019e0094828869f04e215bc2b3856b034a15147c885251a5206bc43588610d2a13cc371427184120914236847108e6414434f80691ffa07a407380b5007a040c069805d00521c3c2b4856d0926151482785250106130420887df23061c5438e86d30f4609c422c470f84120914236847108e6414434f80b5018200640538ec7036a2194792886a89bb0f842c987d50f1d082605a8209048a019c26e8e1308e24a746fa44dd816a08240be84dd048a395c234929d1cb5137610480b5024a1c3c10480b502fa4a7472d802900321cfc220851d09b91cfe10480b5024a37fc06780c1043a15bc26ec069041202d40be8e4119f604946ff818d00ce246c35a83f306ea39541a988208413082494e8dfb1cb511f606980c124ad10a60148019095a3932104c24508e220ec10490bd0b21091626e80b500ce01ac1228f4902fa4a746fd9030848b23e405a84dd08521cfc0358067253a247434f829f08fa05f40378f411e6a35047a882451d3247343c681c1020a3c82122c06700d601a40be8f3b007a030412281ad0e25091611482db19d202441ec86f90e8e4754122827506620d3c1ca478d80ce01ac0348f3b05b64a747ae805d239a07043c68f210e5a01fc0f784df0c791e36033806b00d23cec16d80d300ba06b40e08f2100fe07bc0cb8551250e3d6c25d912f07b2448a23ec4dd016a10a439f806b11f24a7448e869f007a019c23e80eb00e21ba4896880b0f1a3d040818da3202a448a405c06b253a247414f873f007a01a47f4806700d601a479d80eb1016017403886e91a823fe416e81f10eca12ec4188df3094a3ffa3c6c0eb108e081c01e82db0e5e1ba4375912d22f21d1414f878d069e206c728806b00ce3cd47ed81031b45206e06880cf0f4f) (q (ReplayFast.packedGroup 6 0xc40a852d989a2160296bc4d31f86126a68ac06b1a294abe95790eca5ab363c23352d383ba077c0278150a5a30c6c92352cf818e161a965c0d905f24b2640d858089db035c27652c58a0a195a961c7c50aa94ade0a1826b06954ad6350867b0a8d4abe3e487b90e914ab605492ab80a60782862c4f521894aa63009272a54b134424a52a18a0646ba94ec12f10c54a6614185eaa52b165c2d7529184220f8285ed0bd0d2502a60ee81e101e602a2946c01f006a11028ccc65b0b2e4662943c4330b614a0e2b78021013e10ec79e4c9f998213cc64f528189a2161a93fc0fb203549e62cd82510b6149962688496a4af17ac2f282870c2949360fb81dca48b17e459c523f817e03241118d80a41b031c2c051f7810e02140f051ed8446077a8f5c1dd03c203cc1114f3d9e7a12d28f0c4b523b303dc27751cd85da0ae239ec1390e7a08528d9c415092946c614886a09e033c0482b518d80c24632475c8d911d5225e34382890b2e17f42f346bb912e1aea8d7c5eb0bce45c626b845ea2d717fc35051698bfe49a274cc4f31d31456633f844aa253180495e5123882a126288bc5f918d5442e7a08336a20308340db50fb8d0e167c32b50d5809e03d405250938f8e1a4a418c31b025220c40dd508f80ae110a838c59b04a216b2648c6630cca3242833c6850cad4196343844aa09f0164822c0550a45407685e87b69fbf0c0c7ef501b8ade442a80ac12f0a21400e02c8444a00304bc7104e11841e38427ffc0f30149260609589809ffb48fc28a4ff98b6616b421d90929fd31a1c1bd4f978b2e1a1c7cb4f879f0e417a7f0c08d03793f7e10383e09fb70e2c3504fd386360cca7e1c42125013ef60998e209f4701440534f9d86060b327cbc2890bd5388693b8e209c230edc7084f95884616827c9c6450b553e4626384949f1f106c267849499ff33fc4044f8984ba0b327c3c31b243937966f288429ec31a8c34086569eb7131c2774f5983560cd418d8b769eaf083c10589f09ea30c3c1534da78742369a455c8ab0d253d0e09f80369e83440434a4f3d8936131c25b4d459a8a298a79dc20f12ad3cde019849a9bb715ac21c90708efb1df43318dda9e6b0e1c1ba4f2d874237a2792c20f1e470ebc82c48d38032234a790c03100660afc06c849a9c9b035406b8e4c9e1f07f41e94f018ef2426277dc0330042054274cce990d293b261d480a31aa53b1e8d786929d5f19bc1db86ba9d37108c24d4e998ade1fb43fa83010faa419a739c4ef01f6077a728c1ab22021eda726c2bf006a126a723c5f90d1d38ae3bb8b389c431a4c67dc7ed0ed60c0467d4e1981f613ba70ad21d0d2938463b690dc9c1f4a0c24d4e0d8bf6165c6ff4e0b8c023572704c5fb1e01381e34f8e2c9aa70c3c6a948e18cd623826ffc6790bc931163038c449bf704cc097895a915722ac3f64df78a0e195a6fac133025e25126f9c7c50f9d37c631d86b49bd319648ac4de381aa088a278c59309e21a526e4c3b5041e45aa6dac45f0bdd369e18782d49b4717f42d64d9d80b212da2f6c5ed20bd362e13485b09ae3181c8f64d6583e6036a6b0c12f026625426afc25d0b61223e00c888e9abb09742d94d5584ba16b26a9c25d05a9351610689b09a833b2428a4d3d841e06da684c211127d341e0f982209a070c4416a4cfba1f6144267ac1ef1b1533ce07592988b23136c2c84ceb808a024a36fc4730dbd33a632e927899b703940484c6d85e247aa634c1f90b0d301e0728d709787060468347f189821fc23f3c2e50fcd04de0c08136841312ec104491d83fe1c7248dc0431c4123a62b788e8922f07d40b94903876e43aa1eac20507a923e608c8da691630e3488b488581be1f021e8c0f507a120ee03f86a50106357c8578d5d010235548dd8d530f6635943258643107506a635281a90066458406b849b03fa02f2410c6c9104121de1d2926490d7013c69e48698d8e4352432c05104d921862e08746908701fc0408de29083136417c80da907717042f7892c906f13542998dca9063433419a48278bfe4af2410c3c30eb5207e9228001001e36ba40dc6811ac1205e67a82789023194c2f5480b82fe239a3d4c0e90e8d1e361f591d88ec7134c17c86128e8f33d494a474589b2081436185848e5f08b493f470f875e083c775461180aa054a307c5f50bf2336a2c8c471101d12ae3038c6e891731b42f98c6888fb08a4173827482ab07fc0aa444b8cae33f4214c59f006d0b1e33190650d71091620989368413103c24541d18b9e4a3a09dc2371785043608c91e081a70e9495440b5845e0a3202ec60f01b21842014c0530149009e2e092908033019c086876104120914013805d003233ac704929d103e04ec70d92cb1df6423a00cc0670ec2034c0608029003211b42388591016a13a409d8f2f0882207c77d40b581a60304277846d08e202d42c880670ec2206c79740b5819e0304033856f253a0874797405d804e019c0868209048a02d403481d1007a11c4239818100ba4a7479e8f631d360a8471088111e850176163805d085212ac09d405d81a60304277846d0b220604073847308e2019c3b080d3019e01a402e813b1e7a3d8c25282a10d6a3d847a180830982104416d872f0dd21e4c3b2848b03d615447a986bf0b090b1e0c080e708e611c401e806701a6030403480290032) (ReplayFast.packedGroup 6 0x35fa7d5c0eb01ce3eaaa18c6ed06a950be6a688688e7b040c0f4873ca8531acc1685417a69a105405e5415a8525054a0b542d8ada148aa15c3831aed50a60da9416a84f197c1a386ab0cad5096342929927c600da430c4c510c1508e06f8074a8431364309541f85f20afaa0ec4c908c9506e445926ca8330e1c1ff4eed9d163bb40d88edca82f3aac0d78e9ea82b06cc7b44ee39de63a440d88ee2a82706d40d98f70894701142518ceaa82300fc039540f8062052aa06c10b02c9502e98b814aa8130e8c0ef5407847e0ae2a02cf1708e23c528d9c49d2365500e2a881a4a80316a49f253ff898e13aa78fc1eb1e3d4ff601d8072a7f704740bc51b3898e46ca9f9c01d27e50e6e191839aa7f307fc0d153f7840605da74ec08100fe3a729fac5a727c91c5e1158716a7e700cc22153ef806a00cc9f753f18c4a3a4a9f7c32f19f92a6604082d9225d299654c8955042229929f6c5970bf616b29f5d1eb03ea07720fdc11903f54fa6267841b08cd297600789ad802a0d424a6c9ad0422083c4a649ad935a083452e495b92b630ec4dc820d14d5256e4ad8a9f041627e24adc211041e256a6d1c5971b454f9e0888174a7cb01641364d79872209849f283450d5e35e42d653e58ca616b29f1c59d08b617aa8c3c147230d4f86328856308464a92972c32525c94f761cf93dc854b4b9c1c98601236e230c15253df870243fa9eec3811aed4f6e02c9352a7b317042dc90328f530b6c3d44ea18cde3a84875450fa1c6143a9ebc1f30345366e0e98d9aa2cb07dc8b2522180be48829eac5d50b050fce260841108a50f9e1f983e70d694f2e9e5878aa7a70e8c32e8d94a7a303a403a53cf8cda3a8490950cda19a06da294c88b268d13de08184f70a514f36346854ca7971dec8e953c98d1a15229e3c13321b94f1618d9204a3a70c741cd421381ce084c8e98072a78715a46f453c188da41429dfc7c722114ef60bd83dea77705f40bd8e38a773194c322837aa76f39042e08e58a76b0c8c1d78356a76701ac03480670d0e4dac329837ea763470c2d853af847e0afa36dc2290db611f26a9c3a11aa533ce25e8cf2a75705ec9d5531181464c4295bc3a7256d33ae0718ceaa75b42bc05e4db180c636c28bfc06122fd45de1d19176877b07ac1de45bf80c216fa9d5c1e926a14ea623b804100e54e9e3a886ef00e2001413b4daf82fe33cc238909d0fbe004c0018daea74b015c85c814ca747082c86b53a184ba170a8adc3a522b54e7e27a818f0aa94e7609981aaa7370e9435a51f381f647ca9ccc62907c14e5e8839395a19a06aa9c9c31d240b04a490250d789e604ac28890d7220d4e4617991e6a71f0f1c1e280daa2fb45f49a3430b85aa0b4c18582bea71b014c02b81d8a3db021c04291eca717021404584b4a713021c0458562a70f05b41bd538586f20a441bf5383a65a4ce2986c087010a02fc064930ca703191c3248122a6ff10dc2d5537d8d0e0a248d7537b8b3210d42d55379a6a6158a9bbc5b30b5a16642205375852a0dfa9b9c6530c8a0de29b8c37b06f20a141e9536f8bbe195a9b6c3b513054dae34385eaa65710f499553698b3609542d64de3818a378a9b3c1e303be044c8df536580ae0542627c32d217d30366068c4ea6c3141421252c58d124b12837c26b20dd04f61d381e303be04f49b050db909a38b486d8dfca6c710d427f85229bef1a146fb5361810e00da9afc1f7267a088a9aec6af03c547b605f80c923d94d4e0459352a6b70ed41cd51fb8dfe47ec05e53598996161a950c6472541420e35a908303bd13b606184ec83f707ec0b9535780b216aa66dc04719b54d560fe90bea6a7105401b44998932166420a85b0a6a3040c0b2534f85ee0afa9a6d11f01791db61bd8377040205ca199c76d066516260618588a3ff0b8c8ff506f874e41ba940d2810ac547fe1cb91fea69713542305349833a07740fa8122a1e319bc8784c0d981a0ebc5e25347876a0f7a41fc83f1c594d162b4850b03424c6e9528562a0df41bc998934497134c6c5c45345827a0d1a5b7c3b516dd4d0e2099330a6830dec99fc11d0cad4cf606280c307a54cee237847b1cb14ce63448df6a66f16b43298344a66b16b432985990b360d2c999c13d006d4cc61938329006d4cae1d3843526554cb6195932c819f01a406880cea65f03140638618a65b0cb401b4ea380c63a8a995c14726514c4e98991ea97132f541dd8b88a65349c41a58327006d4c9e0a3834ca64b1a24283832d0cad4c8e051925aa6430ebc4d3531f865e195a40fc065103d4c765e483bb16fd4c6e1db83b516f54c660cf8562a62f045408b8656a62b0cb41bb531383f20772988c56f09694c3e18e831b16e94c3611181d89d533aa43db530b876a35c2067c067019e0f4c1ba5309812e077a983c3a901464c1612e82d2a5f700ac97d53038d0a179a980c603054d4bfe2098462a5fb4bbc1a252fb803605448fb52f985260dea97bc38f08051e2633684f50f121ae22c4c0c70b1147fe08291fea5eb13fc8d752f38d0a195c214c59d08514a662cf9298a5e310c429152ef849e097c01b52ed8a0a167483352eb8a0a467a972c38525c94ba604f82709863022c6185167a2ce1af2973c39322d14b960a38346a5c7240c86f8fd2a5c343a48bed17d06694b7e3b5871ea5bb136443452db803e)))) (q (q (ReplayFast.packedGroup 6 0x31c0628d111a1e50447458239051a0d3c03887fb0dd20b8c8968e8702d20da41b7852525a9504607c8e7b1bce05fc0f4808100be03f474780dd08e2504437491d10eca51fc1728e870a7f34b4749423981ba379c07e8e8f01f239ec6be8e7f047208ec01a80c71a22343c29f84668a7b344468784bb097a3a34745853d27d135f6040817f03d20b846be87fb11ce0d3c25f8e851d0e523674983d587d20f52a45c17f291305c473b4d0b85b2342ca18533985f634446878031023e522432b93390d0a0a32a44c03105f61764a0d828c88af1e64a0d891111863a2c2da85d108ae11cc74854879d0a0a4473e5485802209daa41c1ad034552060f582dd0ec951fe04082e3233951f605880b9097a12ec25f8e8b1d1a3a4c04593e92722495474151a199fa4682a3dc0691a22343c1aa80711cfa00e41178041006e33f474454799d0a0d9473b5477840605caa3ad1cb1bce51bc01f9470a8e700fc6df52939e8a17043d09147252551c60758074a8df11c46f3546d86ca3a12a35d2d51d1510862688420a8370d7c7425415918a3a2a71fc0811c7d4e8674091811cf103c607882e908e221829b6d1b31d11496674785b505b6360c30c830324b212f425f8e8b1d2601ac92a8e7b01fe350c7438f191cee15044624d83800200346c152558b6a01ac2f085cf1cfe3a4416d861924aa36e47478de708f648dc990c08309764962982c6c318d149562f08e7f05b616d417c8e81010208b41a889151d1e12ec91bd43f1d1944fe0f28d2d1d0e07bc0f88e791cee158489f51f785223a128e7ce83239e188474851cf85be03c423888611cfe45f614c8e84a1a307946924f97804e3a2a7a2c5c1081a131422c45cd87522e022e3c5cd0b8d3bfe1d4809703c53bd6a0a9254980b2ef462183af18092dde5bb8b8507762f3a5bbc3b7076a2dda29fc5390a5e195a29ec53d0a7e44424dcc993264226e25f6c0b50559264e5f68992981b2e246064b3397060eec5e64aaf81ce473a509cc2314d204cc59949e193022782504d32d224125764ae8aaf142604bc5044aaf825204ac557495d92c624f4099895c9ddb15bc2574ee782fe05a2772c2e11af92136040884c82a7015c0a94dfba30616fc0098452984b2554541812f145d2fb69b68984930337ec4c08a3496eb0ed41db8b748e23161438880da96df0edc5b74ba397462fb41d78c249dbf084442c4edd88e211a47354edb803e00d42224ecf841e441a765c4fb20cd249e0a38eca8c33249c30c888291e70a2415546198c3217c476785f3274223ca767c5f90c313b2e1d3856d23ed3ab61308da29c9313cc09585109c8b021404490d0926315ac21b938a925f3c2c77a8eff1dfa03c438b413da836240a011c85500460214017802b003600b40a681510ad204f2388c6a5019a032404580870e21235e35686af23d91866066802f1a76186244dc08501121abc169484d85c645fa393c6490ca6179230cc619010a022486888828c3318643938934905f3ebc0bf8f448e4f032401588d702e21c9c90b80cb017e006c1e6884d0296086c417808b010a01ec043889b1cf23b7c76d8edd1daa037c01d82e303d611cc2609220909b00ac042801b010e213246bc5f100120334064808b010e3f6c35686c70e211c9e042802b0036021c393884d909a076447b8150909b485c4264859863a45f2426c0c9017e088a407c5f108e6203a393d217019202fc10d8727105f23dc40e4727803600ac0a5808b010a021c42c8dbd0e4e11cc41785f1109a11cc46b80cb010a00b41058e7b1dd2037c01d838b1b7e16d42dd828d1dc9216600d802b029617c440a884d125e2162426c0c9005646dc1c98171109924be06580c9005624bc0b883cd126124be044838b125e3bf41cb8f029263226c1cb8e449137022444d8ee712623b2a722c0851d5a3bac767893182fe2052497c0cb01924af41e948f7819a032442a85430b01186672286190be223dc8db893491ef249c30c892f0be2392449885f511ed392606580bf010a02247ed86af260a0c5a497c619124e17c47cb4619924e17c430c85971aaa220a30cc0bf019618647229217062d186649380cd0196032404280890be2354c6aa825d0c8a0b4c30986af079a1b1430c892e9b7b36f47764e45924e48dc44146198196033430c802d051a39142dd8e48a46f02140449236902319244084e498196033430b80cb005a0a3472485b7125d51a629084449ce31a1c7385217810a022444183a1242d37861d08de09ce30a242f5865306ed391673885b91c89519e01a8033065d470e2b58437238642caa32c0330a124fe46e64d8b887a362aa31c2d328c303d4053545f8b360954859545d874a0964166545b876a4f2c9a35459a2f62212a2ad45500e1515e4b7898702662502a2ac103229e059aa29c56121115146081816684f308a413c51b98cd246e47e9408f811e0fca9ffc4a101ee4ffa6e1c4a91b85513e14682a2a89b07c49a8544b81d64ea2a24c3b71d41511e07a81e2a88b1a1c1bf54439fea3d341a990249f3b0e4c6f043dd875e0e641ee82af1f39365632e83a91b2951061b48656a87f14cc46244218842157424d543d824a22a2a1dc6c907420f0c6f04d37803e34daa1cc0e906a950de4f885970bfa35544b25383a70600da9c8c4d927213f6e33e8fdaa86b0c7c19a54338d3e) (q (ReplayFast.packedGroup 6 0x42d42da82e51cee07b403f8d251d1609246a88de68e4f4e0439385e50ca2048a7cbc2f105ee3a0c74094a91c7d35ce74391ab1d0135361728e77004a00ac0f28d4d01fa3a1c89883531cfd349e312853e9a4b13540198d3a99eb4f54748472b8e5601d249bd3d10e57001413a47179b0633222f1d4991cfd150607c8e7b02fe4542233c72b23aa08b4203c35304e90b9601984671d26101c2a082e51d1515062f184671d260bf473f854105f23a041168249018a0bcc74182770b763a4417f8e871d0a046473c83972952079414f8e7d0e2e0f641ed82231cf515062f184671d260bf473f8063023239e417f8e8705f23a041cb82f31d0652a42a080d900fe092408080330e9a47548ba94bf2339101e2f184671d260bf473f82f91d0208b41798e8329520bfc74380d9023239e408e811b0492344468785b50bae3a2ca61840704ed119e2f184671d060bb41778e811cfe24dc3a68cf50b6a388a67ac9370e9a178c2338e8305de39fc1768e81045a3e5c2f180d90066118249bc1191cf2178c2338e8305e23a1c1768e81072e0bbc73f822d049246a4854446799ea3a2c49b8e7f0bc6036401982870a76119a67ac9371cfe379c02f81191cf2178c17d8e8705ea3a041cb94a9018a04040f284c519ea06b469283d907b6086c73d4d25a9521c5c31194bc99db010499f4937806624dc25f84c51d1e35cc7454937a952150408c8e7900fe09242f180d9006607946768e8b0b8233241a78d248a83178c06c80c5023239e408e811b0066009401581e703de39ec7438d4318da0bec7498de71d0639fc2a08e8b01e252aa2a0c1e51a22343ca4b85411d22172423345e3806624dc2f18ced1d151cb62a8849a8bc7531c749802b004a079449b80db01ba1cb474385e31cfe046473c82490b821314a648e7b03ce349aa64c0dd23962186a3788611bcd531ea6389370c29349e03f8cc9069e349aa63c72d0d863a1aa62c5b50c2524de49b91a589aa3a2a49bc4cb1d1e178c73f91a51d0224dca5cc4d91d2524de11680270b821d543d18937082251b62688e8c926f1f5c6f3472d926e1364a36872d126e42d408c8e790bc639fc08e811b0062344468794b90b6a175c74594c1298707bc124810100660e5c71f94bf833613042a8849b1d1952e6309893685cb1504172546d926e046473c81ef00fe09242f18e7f00c642d431e84b90ea200c430985b51c46530285ac0250056079406e94a301b613347474937804a00ac0f28937135b0374a5194c301b524de74981191cf207bc2f18e7f00c601fc124946d216a46748cd89370a4a14ec74585c1135a116249bc5e31cfe00cc49b85c108c63a2a85ac11b023213142618e8b1d1a42d49f4546d8b6a3a4c49bc1191cf207bc2f18e7f049200c415f8e811c7e046c08c8033097e13147478e8b216a24da2f1d46d0bc51b662628de7239e11c414b86d90b6e3a422f1c11d023600c46888d0f051a52e474585db8bb6178c32b54b9823a046c018828d023239e412494bf2972528ca61c4cb1d1d530615f8e80a97352e46f354bf9bce00ac01281e501b6037408e811b00620a3408c8e79049252e2a5ece91052639f2a5ccd0f1a224dbc74984c50b6a01fc0f281770d0a195c2e58e9108e6434436c416583ca52e40b254bb83ca05aca5cc5250b0d524e8e58e7b1bce05fc239924aa8e73a2c146828f0b6a0a5c73e8de728e63a42124d49304923a4c16f94a084931364a4982d7004a00ac01881e501b60afc74086130492521a9b7c5d926dd526e2928dcb1d15524e73f82e11d020b5c8d2c031057d35f62e08d7c8f0712fc26284c31d1e3a2c746808b09c90efe35b8e7b03d20d3c06e80bf1d0607940bf80ff1d0a0d7c743949307b60efc3c191d10522526a3aec17f03d2040400191a529061d72a5bc1f100c2528c374800b0eca0b9c16e94a11cfd52d601f94b3851e39f254cc3db153116fe2df8452a963451c39741e583ca379aa57c477295b20dc74454a7a87e3a2a0f2c1931d1e0794a51c0eb1bcd52762348d4890170b0474041e5a93a39fc0f28203040a07e473b8e87101639eaa4ed4a31bce529ca4e54ab89de3a3a276c49d09d952a60748de6a93b0814a4e54a782fe080c73b54a59d1616d42325237898a130c91b8e8aa93b5274a51c1f91cf55286a4c8e82a93f45f4748549da9323a0ca18cde71d0e0f6c16e80e723ee50c473e549b86aa39f2a4cc2951d09525e035861901b60bc43118e82a92b03ac91042e589ae119a11cc2e51d260b647418249047102be23980bb015e0b5c0348619082252542da88c3051a02d474080311cfa0b6401f8e8300ea1ba43cc84530a4a05e473b82391a8505e61008178a92b02bc6df803f290d524e16e82eb1d063a4c07e84cd2261205e23985bb102d524607c8700a91f12ec2078486a8ff0a84742541188f24cfe23084131d11454e2998c6884fb07c40308353114646748e491d5002209f2451c00b001a228a8a6c2d705de0bc473f8e87045a0d4c6bec27d22a64a121b6c1e903d639dc1b68e868493379c11585e11d16174474880dd007e11cc12480748a7b046c99f436fa29a01d211ccde7007e03e473d80fd1d1e037406281e902fe35f473f8239097612f429e8e8d1d160a349f4834f0a4a01c48a78ee6847303746f380fd1d1e03e473d8d7d1cfe05fc0f4803f0102) (ReplayFast.packedGroup 6 0x39fc6928e8b05ca39dc12482c102d6055c74985c104fa3a1c17882f71d063a043128e231d1e1d543d192091e8a3a348398e8882d7036413d815d1cfe349474582e51cee040405694a329523a3c7418d4d05e60bb40b58e931d021c6c2e094b082af09ec0ae8e7f05ca39dc124810105fe0be47438e8103e20d4c0ab42c184f6057473f81651cf20b9473b824902021584746808305820d4474982ff1d0e07c48a2435182ca39e42b08e8d0aa209ec0ae8e7f1a4a3a2c2e091368583036413d82e51cee040405694a329523a3c7418d4d02d61c546ec846684f7057473f8d251d160794292827b294652a41df8e8f1d0603646a682f305da16047498e810b821cbc698846684f7349474582e51cee14940ae8e7f02ca39e4012802b04f607a40f88e7b1d0e18346f38e93058236e474780f11d06479c1f7928a8583031406c8c6921120f140d08d0684f714fc1728e7704f6057c1a787071d0e34947458061049246748e8863d02ba39fc0b28e7905ca39dc03082491c7e0d447408229230239f416083d9225e3a0a31ec4512496379a13dc7071d0e09ec31e8e93077a136436192510db11c1e6928e8b05ca39dc0ae8e7f00c209241a9827b077a46748e891d50db211443958de68db309240ae8cc91cfd18f60ae8e7f1a4a3a2c12485c1199214fe0b28e790066020c74682f589a20bd213dc1651cf200cc06c827b0106116674682f58ac2126a13dc15d1cfe0b9473b8061049246748ea827b1d260be45f98e8084f7349474582490b8209ea0aec15d05ea3a04040824905de3a0ca5482e51cee018417d8e8703e21c243828467233a461406c810103ca116473d853f0fbe379a29fc5250b01119e0b28e791a4a3a2c2a885610fe23a3222ccde702ba0bbc17d82fd1d26036406281651cf2349474581e50e26473c0d082231d1e4b2483b415d82ca39e4090811f05ca39dc1248101006207946888d0f077e057422c8e9326de0ef426c828d069e47240f88e870d864ce42c3445988b2379c6928e8b2932473a0aec459077e059473c8d251d160b9473b82490a4a119c0ae853f1d26379c0bf8e7b0b123a3404186d88a7f0b9473b846702ba057c22c84db077e059473c8121023e3494745806104920404012802b006207946888d0f26de0ef426c828d0eca18f406d86e9213a52ec3618683270a0de473e829528ea03fa233cde71a4a3a2c1728e770a4a11641df81651cf2092408080310a7e119c0f481f11cf63a1c2c48e8d0c1a3a4c6928459077e00c4a0d862528e63a0a306c4d92609162626894528a7f059473c81e501063a3426885610b01119e030917f0e12490c1a787a3000e0a342da87d688b30efc0b28e791a4a3a2c1728e7700c20924012802b03ca3a3c6dc84cb1cf607a46f3817f08b214942c085510ac23a340418d7488b3059473c8d251d160b9473b82490202460c40f808308da3a34744856120e50ef601880812981066e6e98a5d08b105961de8e87005618347418467004a07942c480db03363a4c0b28e7f05ca34947458e770d8614fc25e91cb1bce39ec6e387dc8a7f066c74983bd1d0e1b0c3068e8308ce07946e3807f02ca39fc1728e7703da183474194a90a7e16d41248cc8877b183474181651cfe0b9473b8353077918360cd8e9302ca39fc1728e7703da01fc6928e8b04920404012802b03ca0bcc85a858901b603e407e8de71cf63a3c0bf84bd1d0a45fc1a7835307aa3a1a2c4c19b297114fe0cd8e9309b20b9473b81e503363a4c74184670a7e059473f83531d0e00ac012928901b514fe74183bd1d0e066c29f43bd88ce52a40b28e7f006216241de94c08b13349474582e51cee009401581e5097212f406d91cb1bce3c6473d4467a952066c74981651cfe0b9473b81ed1a4a3a2c12481010066036417f82f91d0e3a041a9839708ce52fc1de419b82ca39fc1728e7703da349474582490b821314306819b1d0652a42c483531f2e3a1a0cdc60d01b2349474581651cfe17041728e7703da04040f282ed05e23a04743914d072e0d4c29287e70e9a45d439f819a8c1b0efc6928e8b098a059473f85c105ca39dc0f6807f00c209243068709228e1e8c2c480271bce0054002845902be44522c4cd251d1613141728e7703da092403f81651cfe170466443bf804a00ac0f289ac82cb009401581e502ca528ca548e8f1d060bbc36a4165830e05941df82e51cee07b403f8d251d1609242c48e931d0a0a647488de70b6e35422c4c07f05ca39dc0f68249030e05941df81010062079417e828d069e0cb48e481230a4a142c26c8580877f349474582e51cee0094015803103ca12e426284bd1d263a3c17e91f30daa0a3406d832d0246379c2858507077e16220b2c18705ca34940b2917d0e4d059699f8e8f030e1c1c17d8bf905ca39dc0f68d251d160404012802b03ca174426691f31d22036c73d94930dd2379c896817f0d86059299fd4991d06061c38382fb17f20b9473b81ed00fe349474582490db23a4c2e88d4f8c5a3a425fccd2505ca52a485a8e83052e1c9a383d33f293d0ef61728e7700fe07b4080824900c2183438391c522ea353c1cb8bf9035a0ef41ec821f1cf54cfe0c38d251d160b9473b8025005607942f8872705fa4cfc25c84bd01b63a3c8e580fd1cf63a0c9c0cde702fe50c299fc2e51a4a061c2f8872705fa))) (q (ReplayFast.packedGroup 6 0x548e583bf1cee0374745847109ca15841fb401580ce3a2c00a8069033239dc0f88e8703da39e4043806b1a863a4c0ab86251d1d01a60ab8e8f04fa019c745806b002a01a473f82db1bce52a401281e505f23a041b28e89008211dc12492210dd2020c00691791d1a09d4267834f235614fc743436580ce3a2c20980671d1634ec0ab8e8f00ce3a2c00a84d727e10be60ab8e8f04fa019c745801500d239fc16d8de72952017c0408e3f233a16d48e882491d12104c94793f08493010423b947082af019c74584c900d6379c00a80691cfe52a40f28365049246ac74081570b6a41ec744804105f21ebc8e891d500e2056c5f942f980ce3a2c26481570b6a118420582f91d1a09f4243419183d239ea0abc2f91d1a019c74584c903ca01ac1b2824923563a040348e7f045a09f400a82db004a388c3a691a91bb242a424485510322055a1b2c2f91d1a020c0338e8b099209f4035801500d239fc16d94a903ca0dbc71f83651ae50dbe00a80691cfe0b6ca5482f91d1a020c6f3805f04fa1c2438280671d1613242da84610816121a1b2c27d002a01a473f82db295200940f286231991092674381eb04910be603394a684fb48dc74981991cee02e40338e8b002a52a441b85331d1209f474780b124aa477213ecde7008202e40338e8b002a01a473f84bb08ee51c474686e9077a4fa20ccc06703323a2a0adc34f004a07940ad94888493245473d4067849200540348e7f05b6379ca5481e501e20d9423884bd1d261d1c2da827d1d02022417c80db00ce39dc1b7845909cb017c3b2919d244244d437491d5000a492c0af827486df07c41b7427d80d239fc6f3801505b612f4a5484710e8e16d40788e9304fa0dbe6968e8684fb01a473f822d010212f46f38471002a0b6ca54805f004a079413e919d226a4754292827506a605cc73b427d897a379c238801500d239fc16d802503ca07c473b827d04ea1d548bc86e927a2001c0b985251b1909f60f88e77069e434213dd1df232901a603482fd1d2600548be846680d301a4124d0851d1d01a6034801503ca45f4748861906ca036a00ac0151d0505762389470802b005413e40d1a91639ea00ac5e3002a18640f285b90b763a4c74582f31a2900566f3827b00ce01a40358e77049239fc745847301a2057445a83531d0e3a1414d8e7d007e01d437480152919057613d8de700d63a2c23980691cfe09241a7815d1cfa0a6c74240d19bce09ec0358e8b08e601a473f8067049217c440880d1069e1a1c1bd829b1cfa057613c803f06dd0346742827b02ba03440f28d6a82bb379c0348e7f00d63a2c03382491cee17c401281e51d0e4ecc17381f10daa239c25e948b1d0a3a3c0ae8e7a84f718f474986190be2379c0f286e309ca39fc2f482e90db2036c13d82f11d0e1c1c0cc8e7703e20d4c91b87168e0f379c23c94ac89cb18f474986191bce079489884e51d160a3c73e82490e0d1396177861903ca13943108e8e8dc71b8c2f147079bce00fc6df946c8dc718f47498de703ca0ba436c8d991d0209ec71191790dd21b8c74584c50da91b8e6f394111bce33b403a46d985d2379c25c827b234a1b5623987468c7b18646f381e502d60bcc74780db2946135c2698e8b1d1a34bc3d091471b7e00fc73e828f1cfe388c4054623869e14fe1a9948888cf188c74843bf804a48aa1b6c4bd08d234621b2c4d927e1009e013836d069e3a0ca54802503ca506c74383db077e3a141b2836706ba39dca3d875d24290efe7438e81010e39e41cb8824804f05fca3c4015a2f21e64013801523250ef626d82db2952017c2da93211b063a343b29259097e0b9674885cf1d25066e748827d1d063a1416082991cfe0a7c6f38e7d018a0b9473d84cd0d3e0ef41df819b1d1511663b183f781063a321dfc5cf0b060744301841f0b61066ea62822905b652a401281e504ee45e4374835502fe522c73b836102e63a1c29281eb03350ef601280b1245639da1a8c07f035a47bc73c42e581f60b0626684ee84fb51fc748427b8492379a0ccc02503ca0662124c0e71cf652a474194a31d1e0794742815d87ee45520abd0bf1cf102c673d8de702fe02c405c80bb02ba01a40ab8e7f1d063a141248e8707aa0d3c8a84249816202e4034816591ce39fa0aec15d03ca05940b5c2f30da90576012802d003600bc04586191d1a3a442608e8b0b9e425a0abc15703ca01a40ae8e7e82cb39ec6f38e8302ca39fc9c08e7b1bce059473f81e50d86055ca0d83d682cb055c0f2815d8fba3c641a78e870d860f5a0abc2fd05fe39fc78c8e86804b00cc6928e8b02ca39e401284b909821162012c1651cf20b9473b82490202009401581e504f6055c0b58e93077a136406d815d1d1e472c1898e7b1d06379c0bf86e282bb055c1df827b1a4a3a2c1728e7702ba39ec6d78de682bb055c0b58e93077a0efc13d815d1cfe349474582e51cee0184124802500564e44a378de71d0644d413e87a10f46451c379893702b6492a13ecd251d16057473f946f005600940b58e9327223a0c6f387a90b6a0b9473b824900c209ec0ab83bf077a44d41f9913f1d1905ae0ab802502ca39e40b58e8306263a3c6928e8b02ba39fc1df824910c105ae6928e8b02ba39fc2e08157077e09ec1728e7704920094015819b03d239ec6dc8de701e23a3a0abc27b02ba) (q (ReplayFast.packedGroup 6 0x400a80f91d060b7474382d91d020b7c74982db1cfe02ec6f3800b0dd2115c292860c8017005407c8e8300063a2c00082db1cfe51d4a43400380020b7474382d91d020b7c74982db1cfe506c4884001802a0304000800d1d16000c03491ca80070004008801501fe002c7468e7b001a3a2c1df8e771bce019c73f80030dd244b48bc88c522ae14942da94850fbd002e1df8e770986002a001ce7b00ce39fc1df8e771bce05fc008801501fe009c000800d1d16037403880d100063a2483d82450b6a14949d3909d0fbd019ea4383bf1cee379c0bf80111d06009c00a80dd018a07941aa86f10ece019c74087191a163a1a033c0111d06009c000800d1d16230c48885d508ce3a4a008c027000202e41df8e77002a03740628de703ca03f407c87831d1e39ec749801102fe39fc74283d511ce3a1a013c00101720efc73b801501ba379c1a780271cfe1504000834f004e39fc03384db001a3a2c00a80c101fe01a6299947c80cf0efc73b80151bce3a3c8e580fd1cf61f747414027802a379c0088e8f239603f473d91bb004d00460068e8b097e3a4c2f0918a801b0efc73b8015097a131474791cb001702c47494001801a39fc00883bf1cee00540628de703ca00040bf8e851cf60d7c3d34001877e39dc00581910022003473f800100ce3a0c00a91cb002a18948cb8e92801700440068e7f0002019c74183bf1cee005406e8de700be445401c8003008200fc8bf8e891cfa0d3c1184001877e39dc00a80dd018a379c01281e51a22343c040808300fe02cc000800b1d023a3473c8071046e47bc3748b81217e44b42ad81631dfe0f9c690400d80220efc73b8de7004a03c473e81650dde1d04742800d07b20fac73d81e9155e0d443fd400d9bce07940788e7d0452005406e80c500220594374917904ea0d3c00680691d06342c7408277077e39dc0ab91811b6207b473c400d877e39dc0788e7d04520594374917904ea3a14008801501ba379c02f817f02b639ec3b283eb001905960788e7d0452379c01f8011077e39dc00a80dd018e01c403a817f1d0a39ec8e580f9049205747418e891d1609f46e585830a4a16d494b8d1f114503c600a83bf1cee379c078817f1cf6472c07c8e831d0a0a7c6a7400d810201fc0068e811cf2124c13a40f1802a03740348e8301e20f64376801501ba379c038819900020592078c0691d0600441df8e77002a03146f381e502ae05940f48e7b23960b9474580f11a363a4a172c015077e39dc0f48e7b23960044316862505ca349a13ec015077e39dc0f48e7b239652bc6f34199802a0efc73b81e91cf6472c06e8de72752492c744946f106e3a2a0b2c0691d060efc73b801501ba031c6f3805f0eca467488a8ea30dd247540028525249609dc22894a482af0efc73b801501ba379c040807f01663a0473c849322a101a600883bf1cee005406e8de701f239ec0f491511d0a0d3c1f48067010201fc9d04067877e39dc00a80f91cf607a407e8e8f01ba031c6f3805f0eca445437480030082492c8c18e8908e2526a008c3bf1cee005406e8de71d0e07c40088e8301f239ec0bf81652942004600a80dd1bce017c1df8e771d0e07c4034919d23aa46143b2873b0dd2019c06380d11d12055c73f835311ce332449b8407033216d4036801102ba49f474585251a45055e03383bf1cee3a1c0f88de700be005406e80690eca1ba40688e8902ae00e401f8e7d046308bc00a80c5018202fc6f38025051a16d401b935308263a341498e8b0ffa3a420abc067077e39dc74381f11bce017c00a80dd00d21d9437480d11d1200940f29115291639ec74291cb0522055c73e40d19bce0104068406980ce3a1c1df8e77002a03040128081010600040068e811d1a01a473e823127b63a2406886e922f2101c8fb8e7e81a3005406e8de7004a0794124807123960342034c0831d1a002c1df8e771d0e00540348e7b04fa39fc1a9847d0ea245e484e86e924fa51d4292941484fb005474380691cf609f48e540699bce01fc73c8001077e39dc01281e502fe520c6d24067877e39dc74381f1002a03740608de7004a0d3c0338e7f00d20204041800b1d023a3411b82f91d124f6c73e8365239639ec0bf835c86cb00940408e81046e020c746801501824f6c73e807f1cf2002c000834f077e39dc26d949901fe055c374912d24fa14942c441579bce005406e80c700ea51d40ab435d82c6453c1aa42f980d2002c000834f077e39dc0f8801501ba379c17c8e8301fa03e47478e7b08ee05fc90a807285f301a403f8e7900160d3c1df8e77002a379c01281e504fa472c73d83db290634d213ece850532353a034c34f077e39dc0f8801501ba379c02f8765233a1ba439d9185033201a41248e8883330efc73b81f1002a379c01281e51d1e472c07e8e7b1d0633bc1ed8e7929062aba034c3bf1cee07c46f3805f002a03743b286e9018e030405f80251a22343c26d949901fe3a141ae836700d239f401f94752442055e745847b19e901a611791a080cf0efc73b8e8703e2005406e8de711ce0d3c1df8e771d0e07c400a80dd018e379c0bf8e7b239603e4741806700d23a246e58e8b08e21394000800d1af64f42034c041049211dc91086e9001a45e413a40679bce00541df8e7702fe39ec74381f101ba00940f285250fd239e485f85331bce) (ReplayFast.packedGroup 6 0x138c0348b670bea1a743638b6b0c0e1f3c31783030c02097415647cf96ba11fc59887e10faa164c108897e8e0f180421f428b85162cfa333c43726f616ac328859b285a376c7a1428b851625fc59c8b5d09c62c7c32c847f1662084455b906d0d462dac2c787070fb10a2e5b18ab714622d7423f8b31041e2ce427185930fa20c044bf8667169e150c5a4812b1c9214445ab86310aea0a2a333c5250a8e10dc70542c7858e187480e447f88fe2d3c3338b6b0cda24da333cb3f0cce2da432c87cf0ade159c2b58a3116ae2d2458f847f169e4e7c3e487b91015199e23f8b4f0cce22d23a5c3870bc511fe5ae847f16d249143a586a316d6198c715474b88fe2da459f874b14621ff42ba8b57156e2d7436483a30146365474c8b488ffb11fc4d68b688f4b0e8c18a8219081111fe40b86cb0cb21d2c5188b3f0ade0e8c2928b390a862d2423f842716c61ad470486a316ce2dac335828a88ff2d7427186cb0cb215bc1d187fd0f4a11fc0048de88ffb0c043a4914916ad1d2e59f8b5d0e961f44557474b8ffa2d243a58b6b06022d8c32d8ab7214a159c5ab880b9c9225fa3fec74b16d6197459f856b0f9f429455b474b8f9e2da43a58b808f9f202c5c087cf20c61d2c5b486b90cd61ff240bc81716711d2e3e9874b0cc624ea5c0cb5d155f25fc1068a5d8b26138c59c48e782be239a4dcc6790b860a4495149ad96d6198c49b4993a10a132c06185869277391c59c493796720a2c5ae89370eee2da249bcb3916ba138c292857f16d6151c27e85651276161c26c84d5099624da49dcb3916ba138c292857f16d6030c0ff8449210a158ca1f8937a0aa2d9c7068b6292233f3434f8fb483cb07e40f248e787760c8c9e7413d841e04f2145cb4f16c60a2c5b488b59c562d72145cb6b05162d9c47088070faa2d748878b38851719ec29985970bf64a8c88c8dfe84830a2c1204675864619d2451c66d076a36cc44586bc90c30a141448612905f165c859482585123cd240fc6790b2e17ec9f691b1235d205e2fa87fc9017181c3fed2e716cd1fee0348ab68fd307f48b0438184a20e023f3c3a1061e3e223eec5fb236d1f5e32a832b03464de23d4c133036d1e9e3038ce28f4320bc72a47839f723d3c0bf8e5e8ecf159c248843309691d8e08f93d68ebb167c15f45d58a4217523aac05728d11d462cb90668e9b03e41114747a8ce363a39dc6a5253d0fde106815f07ed1cbe02b852121720542395c601236d1c9e7d08f3902fe390238dc2a30e330bec1464385870a35da38bc3a725c91c2634d86b48e0f1e449a347059d42200c404876b0ef61e440d593471a524d6a37dc0b10bcd1bc61da92128ddb14dc0fd45df8512177c9b79111065d1b8e23a8c508db312f46d746d582fe3dda31ec53727ed188e094812f14b5183e13e85a12192007c0a5460d8d960e7c97b45e38d92100c20085e1a7221b12035c06b2685175602b8efb0889156e6c7845e8aa7007c018814c8a830bec6ad453f818a35a228ac031006a4a347fc844489cb17fc7ed44cf984a130e261812b026625f2261c9db02522d1a25fc4b70ace126c258448988da1222249c15d097a499a245c05500a20782244cdbb07e5088605f80c9044111f60aa922888cf41a413385b088b30e94133932888af03cc203c04f014d0fde094818325be43721eacd8f08c50efe5c48bc4877b16346f98552857b183c24540e1806a0af2023c04701c206c437d8196870341a42d7436f9fa6437c7574367874a4cc41a5436588720df21b1c6ad096d0d7e1cf93dd00aa4f7a1aac3a903b90d4e2ce845b0bc90d468129009072e3e3217cc3a504b250aa172c39f064a4f741c0921f080109f60198021029509e6095812f145509de13b8a7d02522d0213bc12b025e28a213ac4c70942125a132c08b09a24792124cf4b1e1605f472d42398d66100a11bc1ff25b108c60ff90be83cb428c2c3419b8c8e19541bc419983f6153433e8378832307cc10e416981fa42120b2c13302b7441428a41578cbe4e6a078c6a324020f4a068c3a71ddd03061328149069502ee01b905d086250b205bc4af096a02ce07b80a48163194c3228376815f1acc92f834d022a013c0eb80a70ad60532034c25d1b45019e0a790da804f12948914025932626e41db83bb132900561d1840480231ab49ae400d894244f40108f9080170e7c9ef400380a64d4a000c001001a39fc0018e8705ba5282001c00d1cfe5264008834f001a39fc1df8e771bce002c73d817f000202ec00a80dd1d0603fc16f82d900063a4c7408e8b0336230c05785b51d1a23f49b64011801a39fc1df8e771bce002c73d817f0002005406e802503ca009c74180ff05be0b6416e80031d263a047438e8b033608dc239924b00221ba46868e78804f003473f8001077e39dc00a80271d0208e4a594027804e3a1c0068e7f077e39dc6f3800b1cf605fc00a80dd004a079411b80111cf252d467c4027802a03f4747800d1cfe0efc73b8de7001639ec0bf8001017602dc06e94b500e21ba4a5b893a802347bc5c090bf0ad23bfa006ce8500020b9c74382e91d260b6c74183d500020b6c74182a11d220efc73b8de7001639ec0bf801501ba003473e83550dd245e489682e71d0e02ec05b80c71a22343c1a7836306b605a413c88170a4a16d4a35400d80020b6c14d8e828017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc4bb477d965625cc86b8b28890b12ec242470f8bf21a52382d10510c511f60c784f30266144496187b4888f06ac10590cc877f048c21440939b6e024a1cdc0e70f8504f61d7839a825b0ed41d78a44819f3bcc9dd8f3080eb15dc2b9813d0aea1a2403a85030d664e241d08537077e153c096838b26e2346c06743bf877e322a07fc68d0a9d033e1d080cf0752309499680ff0142096c16743bf80ea153c35983a900ea140c1df80330b323094685860122550efe09686b30a6e15dc09e85750d12140c9c483a1077e4cb41c59370877f1acc1d485370aee04f42ba86890a060e8400e82691a16111c3299371254a1a7c21d85b282cb1df4687413d8aea01d41d483a507421c144d3813d08fa0ebc1da8a45174604cc71083bf02ca109c7058b7688fb1c3c1d083a912b61c3c09e89a707420e941d480750e0a154429287cf041e084423e89408f9f1544292847d147e082c4c5470f87420e941d480750e0a04f418e89a70aa214941ef878b0f1e1dac3ea83350b1a1c3c0998a9f08fa28fa387cca108fa2e7209ec9a707420e941d480750e0a0f3c09e8b1314420ed4588820f14422c340a7896f043e260a09ec9a707420e941d480750e0a0f3c09e8b4b146a053c4c0821f0e1e2d7a09ec3a5075201d40a789a707421c141d783cf043e04f44bc8b431456082c13c8eea827b0e941d48075029e269c1d08705079e14dc3e7813d134d1f3e58483af127e08443e78f2a96130ebc775870f1a11269e1d083a5075201d438283cf134e2cd45848a2516520eec0a78973043e2cb4095820d1dd5269e1d083a5075201d4382831d134e28e45bf898502662e0c5b4c20d164f4b042c649a7874a0ea403a83a10e0a15444d34b23826625124d3c52507520e844d38c4c960f18046aa49a7863a0eec87588030ef647f487588070faa200c3b58ea1066a188c694858d135d1c163828bd716da19bc5e48b15148e04cc18d814f132a481486e8bd50ede2f1c5e6821f041a248c774869f1de51c161e787051646288c58e8b19160e0edc107814f043e25c44c1c12b1dd51c161e7814f043e1b9c38283950d3e260c5be8bff17c2269c4ad8a59a1ba3bcc491876e93071b9c52c8983133e38444a14a598ff23bac7798b6f16ea248c3c7939892471c8c3ea818508f6164a3fcc2110416293a382c21f079e3ba4781895b004a08445ba46e78dce292c09789428dcf04cc094899a88fb0ebc1918705120501d62a1857500e903fe84391bb06e901d635983a908fa14dc3fc8075184a140c35886ab01fe158c68585771b5200c499285a1051251141d68cdf0dce338207fc47d0a0629641be849d094a0ea459383a1043e03fc35883a90d6611f4612850306ca1fe49c4807512464cb429b837d0ae61aac2bb856101b6048c142935320ca09349804b278ae61acc03a850327120c2418889230aee036a52cc3a1024a01d41d28c048ff30e941d083950aea1fe2368c1030da11fe61d083a9043e14dc03a89fd079e2ddc3d0461f852e46ec167447d80ea322a173c2e705c63f9203ac075086e1acc1d485430aea10d428186b10d5615dc29a847d0cae36a4952922888fb10dc2cb89cf07420ea41d28c9319221a4c3fa87d508fa32244ad858c88fb1a4c3f590630d7a2f8c1da8b272726296203ac5350d660ea42a185030a4614dc6ae847d0a1a149435886ab0b4a194c3fc85750ae615dc03a45a587520e9435886ab1b16502a03ac3a902aa17c41d0821f0ca6165c2d28d1f069e4dc4150829900ba0dfc1d6933d07a613bc16b8d231a4a2da430f8fc11f9e3f2423480748c3f187c7cc8f671f3e3ea479382291af934967188e251c7638cc9498e269a47256c3ff8d218c5e335a68fc3a9074a09f495283a1043e390c359839500ba346c15191bb059e128468f8d211cb6393c3128e5e9a43039c690807508da1ff2690c3cf20423ccc0124075808210bc95380749a3f3ec47d98e2d1f363ed441f840d009a124a68dc30906221c4254dc62f186e2a6c10589f494df251c52b821114dd34660d793469a2b109c0b24d1183fa36a2602cc01187e0a2c6688ce11dbe27f25bbcb771809343e1da91d28c831924320864f0caa4eba0bcc11b02f1343632986490c9e195411f91bb283e179a685d3f90ac533e61dd921299eb10f46454cef83d23b9a676c66d0d71338e2378edc999319747654c25892251925fcc3a11f392fce0fc82229463249c91f49ad8ca228c231fc0d513590f5631f83d497db03f41604bc5897a52721a9c68506a52e2626a915281830e940604b818ad64bc25b5c387287508d611a93f496d303a47d54b6781be4ff25aec03b28452d5e1789164969f1a149f144578396115a5a4c07d1d392cfe3008d7896731a8c321864b00ba17ac26b86a5215e2ebc05e4b3181ee370a58fc6a322b12ade1d39334955f0cb49a0430b87420c2a52ec6791b6928c628492a0935b0f14965497f865643ea49dc413083a148a49bc8c5048a12ca45acbed05550c1e0798306846f158411b489f80aa43da40bc1ed2819202e0298415094a110a1f8c3e507e21ad23fec89f20610f5632286530c960f523f0c145027e10a23e7c17d1c5d18be317820d0422299a317cf3b136911fe10784dc85170a2c5b4924512fe0a2c5b48b5d08fe2cc410886950fea1f5452e428b85162d8c55b8b3916ba) (ReplayFast.packedGroup 6 0x1d5a3bed3951d9d1d5e3ec8cc08aab1c3c0b280750b1e09dc60481ab0ed21dbc3e287370aaa063c1ac8cc08aab34f46608c9f0aa91c3e0b2858f04ee04cc6548277025201d40b2858f024a27bc4d2818f1096211c4fb820f0752516c3198a071322188c4ff85371331163e3be870f04ee163c1d087570fe604cc09487da8fe71fcc2a18705183d1fce38281ab0ede1cdc883820d0fb7150c4d547578b1e09dc3be818f0e1e1d5c3ec93951a791f660d5876f0e6e441c10594368eaf09dc38781330252150c4eb85430e1e09dc09481330b1e1df40c7807507520e8410789bd08fe1d5a3bec70f04ee163c1d483a507421df43ec81330252150c4cd47d98fb617fc2a1814f17ce087c4cf886304161ef43ec8ef28fb7083c2ff8543029e087c779847f132e2f6472487bd0fb31e449cc447f89c611fa3bec357179e4fb470485430486109c6a08bc88e1f09dc2c783a507421c3c58e8b15162e1df43e8830112e239242a18b188efb083c3e3470f84ee01d41d283a10e1e2cb42a18973041a1df2387c3a504ee163c357870e8eaf188c10f8f690d3e3dc2387c4e50a861c3c4bc93a316851c3e0c7820f0c6625bc86b8b0c8c670ebc3ab813c8b1f1abc13b807507520e941d084e50bfe01a410f8543029e1f3c2c7863316362d4459b8b0f12ee083c1d78ef307be248c3c746338c662fbc5ed899d16e6083c52c463383561dac3c58cbd13d22eac2fbc3af21d117b618e89d5192e2e6c1d792e08b1f0e842f6427782ca01d41d483a507421abc2c78a4d152a297c5468a29063a139451e894f0a860ebc13b92e08b1f0ea40b286330d5e13941d083a5075205942fb870f0b1e288c510893f075e084451383df0f1e1f543e3458f87420e941d481650e1e17dc2c78a53148625641d7821121d21e3c3ea8a750f8f138c2c9458f875201a42a1858f0f8e28dc9688a4a8f8f0c749238a808e1f293c5158a9d12a2150c53f812f0e0918ce0348aa48bef291c5128a69063a28944a292470a86296a2f6c0691855128e209857b08c1059613c8165094606ac3b887f70e1e09e4251816507520e8463285ed06b206ac3b787d514de16321acc359035517b603a83a107523194251816514ae30442fb89a889472fec13c81650742128c31985ed16d918ce1d4816504f20e842518a470a4a0d3c3198bd10cca22ac34987ed0fea1ccc39187d50eb72654049c20d030a060c0db81bd0b2603ac01f8093250918ce1d084a300d22f3a2d2c5970b49128e1d4827902ca128c31987f9128518ce3198b268e632a1c3b746338c66424a251c27902ca083c25183e11d8e1e2c31988ac8947128c1ac83368947083c25186930c661b6e19a835986b21dba251c7ed0e661dac0de943509451b5e43190d321d918d639c87d921e911fe314847e8bef083488387390fb24432159c6231da909e61d2828a82cb17dc1d283a902ca0acc13c83a1165225d410888df0be62d1c0348b448bef0e941d48165056609e41d0863512e624fc10788df07520e942f985f712f918d60b283a507520acc13c83a10256289410888df0c6a17cc517463587520e942fbc06912f509e65a1827912f10ace1d2816500ea0ea435981250d560acc2fb8b628c0b504c75a81af1d4d17de44784fb0a464d8c476843d1616225431a41658566049403a83a907421acc35581650bee181427d852326c610f436b88d30c6a28e409489848daf2174094882a8c6b4cb46749069147e188e0ff91608c0b0e840b286050752188c4d5460587420ea40b281330c4625122fbc16507520e844d8812914c517163e890f28b1f0ea44ab44f98b2e16c2261c31d0e6a1cc486587c5238e483c2aa839d09f208ac36b4485841e1e2c3c787330ef21f546ee85570b1e039424241dba7960f7a0b2c3a902ca076c26185c50f8e1a542fc8a708b8b130c097816503b617141088665212517161d481250b8a23b40348a788b8b0ea40348a8289870ea44ab81db825227f40928165026604a40ed820f074a4efc0348125098623b44e641db938626f447689ba82cb076c18e82b300ea0ea435789a1131620e441e89e7138225440c78131024e05944fc943713e619942fb91091c2a1fb43f9877b0ef21f6c8e983ad0eb618142aa863509f21b6c2e249a18752358409286b3025229fc27d8523152e10dc53b49998d6613ec29186b1087a4d8c9968f61024641a20edc3a9074a0e841ab8a6b03b6293c094899e83b70ea435983a1074a0d5c09281db14d613ec29189a10bf226624d0ca490252265a4ccc6950fea1f5454f89a1086e266254fc2110252164c2718a4894d70e941d48b1d14462c5c10784f189c617e427841db874a0ea40ed42b387420e941d482b306ae29ac527894320be1f1e10887c6950f1f542c64a6b87420e941d482b306ae2a1c5358b1c950f0e841d283a905660d5c094899f14d7417c3fa83598faa43d21abca47162a04a44ca42b387420ea415983230cd20e944da828b240a299a159c3230cd214941d7905f20b20d643f687eb27561dec3b9871507320d5c8d482e1045a0aca4f0c085059d1ede1ef8d590f6d26064c089e1150e04a45a54a458056052a51fc6530ca228d60b681229307032c9968982934f01642d48d04889b04b4226495b849a096c01b412d825a256c53549838d1244ec504495b877628e23e7c27713aa)) (q (ReplayFast.packedGroup 6 0x640ed447d803211f2261c01909850ece00c83b2876300641d8435780320d5a1dec0190779223e00c889e8263006409845e18032178242ec01912b5213600c89828fc300643f047d780321f5a2f1c0190bc5199e00c866688b3006422c436780320d9a233c01908cd099600c82648a2b006428a4429803210a2425c01925e5000e00c8002909300649ed416b803205aa05dc0190175211e00c8a08908b0064834471180321c42420c019285d20e600c9424905700649c747f980322ada3f9c01926a51f6e00c906e8fb3006499847d380324caa3e7c01926511f1e00c932c8f8b006497747bd80322c7a3ddc0191ff1112e00c844a8f6b006493a47a98032479a3d3c01918d91e3e00c8dd08efb00646dc475b8032350a189c0190625036e00c80da806f006401b47578032417219fc20b02520cfa39cc6c70e711d2e1d186a327851cc634187308e93199485e42f7857e507c17b86c48e731a8c087473180320f0c3a5472581460b4a391c6850a991c8610789c08e1f006497e46e7a1de164a1c0c01907010d76074835c8db700640a193328daf04440b9453d8a7a05ca00cc01911e919ce206842a8c67099c99b45a58b4a0d2a068c14701a21954a16461188da3f122f6c565224916fe25e84528b4b195429145918752450a056c0ad00e5163e0a383a7285a19541a3451384324c22284c057255513ce27e88cc89874e3c2f14495892a39d49e0905289470bdc32044958b22338c73744858cba4c5c28d889e845f166c11785ac8907120c0d981b11de1120e00081af1d6511fe8dd82cc88fb021c6b2444f808a0b52007cdfb001e16fa226c07f2319111e06483d2877f417429143bda58a4e0a1d9c6a50cae0ec62858509006d0d5e32883be866f07c4426432181f20fbc18b431f8c22054c2d842b38c023f6a13cc27903da07a40f88f6a84f309e40f381ef1e5509e678f8f1a84ef0e94930427389a61252100c50b0245076e0448840825b11340968a54837b19746ab41b9a07a4f647fa4171840205c20dbc1d903c615a49aa4189807a039c0c080708307020416c919c82cb03f427741358f4e339a098c65509fe140497780d0824f33fc6b840938c92194c2f3407581463cf2022c165026a0ea4555816500ea04d41ab8279008a2ff4049812913ed024e66081ab0ede1cdc883820b13ed01160228165026a01d4665404581260d5c1078165026a063c02283010fa21f1c5ef4045808a09e4071c13310c5024e13c804502660d5c107816500ea04d43d4873521961ee4431939d17ed01161ab816500ea04d413c804519362fac23f8165026a277a022c04509f60d5c1078165075201d409a827904ee14941d086b3043e188c04989ef108a280c42489c7031e1df40928131024e148c0ed945b07660ec450384a30a6e3db426184851e36113c0dc83e101c6460a049c1290eae06aa022c075026a05945fb835704f214944d282730c6e0c6c18f83210252083c3988337008a024c3c740458252083c3988337119e234487483e105ba43d43e887d30e661c840db81bd030606240718045250a472438a83bd09061b4a049c7230e6e1f54049427382521b6a09ac35704f201d41d483a50742150c223847d026a083c10f814f04e604a4774838b056611fc5b8875721b911fe094877c85674a7418085c484e71abc107827308fe04cc2798997031e0aca279c4f3041e144418087d10f8d11fe4c38fdb0c022762139c20f063609cc1ac899a84e713cc0999240826b11f422383a90d5e0e9413b854306ae09e41d0821f029e11fc289894b128625543398705026a163c3da87bd0ee6471c3b893b507323f4c1398cf68b1f1d242138e0b12a5144e18d8211248e292c1d790e9150e1e3a23fc47f14763f6c3008a8088ff144c923831d08fd144e4a08fdb0c02254a23fca3712861b9c1c582111dd111f61ab844700ea0ea41d2854304f20e8423e8a4d063a29f410f814f129e084409792e11dd20ebc1c58a3c88fb111c1d283a90a860d5c13c80750742083c23e8be5043e053c3e785ed07163ba223ec2790266111c1ab820f074a0ea42a180750742087c0a7847d17b626fc18e92e11dd20ebc1c58b8a88fb0e941d48543029e09e4099844706ae083c1d0821f1dd21a7c23f8ef2888f01d41d483a50a860d5c13c83a1088e2a3464b8bef0b4a32f2223c543088e293c5f38133043e053c4cf820b1dd20e2c987858f0669111e2238a7f1ac21c12223c18f08fa111c09489d6888f111c4eb435784f2059403a83a907421acc1ab8bcd1852298461c818f0a86307c9ce813309e61da43b787c50e6e1eec6eb8eb10a2612040468427096a305a1abc07507420d5c615835700ea0e841d48165185e150c60e8bcb14be09e42d2cd151c150d5e1d0816518960d5c1d0854318410d5e1d083a5075209e41ab8df50e090d5e292835710c61ef418087250fa2265496885a50f7a1ce43b88df503560cdc3ad8a468b4b4a7459188628b1f48ec4314555841a435a1acc18f0c6509de1d2828b02ca0ea403a858f04ee0e941d0835917aa30bc0c7855514261b5c6114555874205942c783590d0a310460d85a511d90d660b2858f0e1e0d645fe855516f643743ab89a48aab163c0b283590aaa269427d86ab17fa1c3c3ab83350632466460147578ed617121acc70f02ca01d42c7827706b2) (q (ReplayFast.packedGroup 6 0xf8418183dd00d22c9a1eec5f30cd21a3c3f6876b153d04f609e8a4f0be619a434787f70f2217da09ec13d01fd0d562068492827b293c2f986690d1e1fb43bd856d07ba095c0a38c01027a3c8c0c3835487bb15b49e68045149e17cc334868f0fee1e443f6877b0ed61a341ca828b11ea3f4c86e8243024a22ac645806907ba2c9c18183e1040e436c4d14a4f95a226d42f986690d1e1fb43b58a4f14ce3b5c145868d187e153c12c84bf18312d7e8648f60949f1a345278b4b187d293e9e689b50be619a434787ed0ed60a2c61f90dd149e306409288ed184117de57a896b0bee2b2a5a8c9ef02990e76095839c9697095c2a74b43824a0e7259cc4e3190924fe2be893e966f11b472e4a5990ee296259ac53f0f1d2cb6177828c965716445cb4b2984ba18a62b685b1276249e42cc81450c51095e1308256964f0b34591c8c3054512fe8598931097e470a58fc9cb18f2431463f4467874a49c423385b10ca6030222cc435087a148422c4a2590ee4dec9b485b3087a289254fcaa313fa3b5c14547bd8caa2a7a37dc2ef0df5144e1d085128a2b00b428a46d981ce1b6212bc7bd124e095a08bc51b022d0c861788320963b1b2c5fc4b1581f62fca4fbc03326890dae2cc89f682f30dac0bc44ff89fe2e02589c1cf0a3e053a584c6ab05291f5e19687d6937317ec4dc449388e2124a244c0410911116643b845894d719a49e24515803e14523edc0ed2901199e498866688cf21dc23341438fb6050a531c5fd14d5254e4a98f571a8a30da4a9ca6312a6084454b4a71a05a40cc23490388fa7015c6a54175a7ce05d419490b68f7b249c3e947b398022a8c61f8bb91e4a3342394c09b1a05187e01080a100ae3cf22f7c20b24d9034658b833901a11696027861f05450ce6187838d0bdd034634680d10a9d0c463428653162a1f62169c259074a09dc8ad83270612352c050829585aa0a5416943098e4a164414ac309057d034658b8a711c8a16943468259074a49c49e684fb052a1a8c3de80d1234e0524214880f06722a7c612845b084a12342f78311061215f461845ef84b21ca48dd87b2852b0be41d283cf052a456c32786cd03790a5627d86850ad60e9412c92711c8a197c14a82a116121ca40608b130852203c9d685ee9613195419c8b088f67096415145ef8cae1ecc2f7484ba83e17a22d2c0ff162e0964034868d18d6197c2f98a711c8a169413b915b029234343ec87290862153422d835317da12523dec3a524e2197c21884390fb21ef428d83668b4b0a54722856b074a096434692710cbe2c7c2d28149067210a42a684fb163a212a14ac25923760a543944b1f9c8a096421884390a420d9a58ecb39260529c65388b179d5a2bda3e2c6550a0213fc3e28348888f0e9c99340cb8196111a58ac45b0bdd2c4e35292310a06212a343c3250d0e0e0c144837b0cbe05b497587c49623097c02b834c96171954584cb81153d2ade4c287c506992a7e193898506ca1f6254ec48d24ad206e40d857b10552a561878adc84d71abc1664257828e0344a16826b04ad2a1e3518a818d921a4e0de8c8a873b1a4c76387ed06061ccc7f082d486470c8c1ce4a7f80d22b7253ec20d0b2529de30c85f10c8e4a643ab4a7180d2322a23fc47f054d18ce1d286329447194451188448db7050c12f824f0db5050e1d38d85069a050c3ec46db874e1b6c3ec834686970c9c1a54a598ff216b432992b68be717e42f98a5918dd281e50382cc94df03cc168425784ae1d5a535c59726fd254621a832713091ece3d980bc901f19744a846df901e1b7c73384751cd9298699d8e5b08e640c252fc0f71f45296e27d85650ac626fc2bb8da894b3445c03485f915ad295e9f78440949f19a45274a55850e0aaa527c31b2491292e0889476912f225c9e64a4987524182523c0c7062d28fe98b814c9473014402a81e2946f165c9518413235d225e2fc85f3222e225c6374a2b84c250aa44bc65b0be2165c1448897169e2ce49928a2a945f098c1288036945718642f88da320e2098c01b4117822e4d9225fc5990b3626121f6c4bf021e02921f1c3e307d9289e6d582c0944b261422c4a23827e50b2509c2050b092826532820b041e27ca503cfa305a127e621e884493ef10cc2d547bb8b6610cc3dd49efa1924c5a4efd0c92649276611f82cc93ab13f42b28d0b0226158a1b0c36106f5270606192ce937f197435284fd0cad26f61e480da934301141694361864a0d840b98111068d26160a48984933f161c0ff8562933b3d2c0bf8e5a933714ec408499980b20a9a4cbc20501b5265626c8820930b050401b46fb8d0e0bc417986fa8403068410049839bb618a609f80368c4f04fc1df44dd8c4e18a426e497d85f22bda4bcc11106f523ae557876c8c37189c30d88ea92ef14144254975813a110a39ec17b0e7904c6493813092e70ea44b8c0a30ade077a1aac20706a925be18782a292b70e3413b4957a7e60efa4aad4210d89254627d884a929f048c4a2c365006d250e184831101b525060fa81768437031c06b821a927f15ec06d4923891a059247acfd321ba090c467c125119d234e9f784428ceb0ebc10890e50ce9233e4198fdf0b211c961d48724915b07ec9f548ab91f24faa44fd4670ab522560fe924c890b035c309434b8aa60d2a00cc01909090efe00c83be83b7) (ReplayFast.packedGroup 6 0x1ac1c6839f0db609641878035088e0c4219ccaf7167e01ac1c68af707c2153a188cb7d0a9d0346299849480d70e340c6806a815f1aa435280bd282e2f2a035c0d1167e0e34068806b15ee0e7c79682591b4e1ca405740d181a20be41884329810a022c92e431181a20e7c5158af6861b180c53040d18a9e0344035817509f60e341cf865f24c621dc29c91ad02820c44186888f067a363a186c38d24be12fc1938603180a0c3441c431188b60ca2068c06b071a0e7c931887701a20c44130824f0c06301418a908517ad0c461cf838d24c621dc0ba84fb24be12fc32983270f7a31ac3018425180a248c24a40d19d5a0ce40688af880d70e340ba839f00d64f7419286890622150c8db87d325f10c46035834b064a05d4344865f1b1e0d7c00593dd049e0c4484b81410a9d0d1e02e8346869701ac1cf8a2b0622180c035800b073e28ac17c84e711622b52188d3dd02ea1a1c068893480d701ac299817480d70c441c6806b02ea150c2738b3f04b210fc3fe8ad486230e3403581750a860e7c1a68d4b00360d2c33d8b7d061a0c54188857b09850c461cf860d01b637a42bb857080d7153c18892630b4a0e7c1c6806b049e097c5b7841304c20a742738be680d713e42d28311061a498c1c6839f24be20e4329806b0b62180a2d2c5a50a9d22c661b84948b4b0e34188830d09f2169441c826109ce2fa241cd25f05520c9c14645a5a4c6169430144f9a4c60e340ba839f09f2116c2a7832996ee33241948327156d13e627384f910723ab421f8bd69073139c1c685fd0e8b10fc5f944f9a4c60c441c68175073e2ddc6648329064e2adc01084f9051e0a7441c44f9873e0e34273834d0a4213e45f94347895640f2188c54f09ce0e340ba839f17d60d34458824f18d60d1c1888c4c868f428c20483ff0d92256a188c39f069a097c93183470fb2116c19486530c92093c1888293050e0d4c24a884914b61d142f1861486230e7c1a387d90652194c324834d062231b44248a5b1846178c1ff8bbf0c2931b622d85ed092e4d825f5c38d18da0c9c19e82a318f21c645f5828c98f331b41c6833d02920ab493187d902ea139c2fe845b18d614843fe4c6d82820524931838d02ea0e7c1a290ad101e093c626c603180918364ad90a30c1901ae588806a9873079c0f4826f22661d8261bc521274930c67e684711f8d30be2528f2105a1033e067818102fe3b4a608cc2f182211b423b9042985f41047308471207d25de6fb8977006d30ae019844498471d14188438f89561e0a0bac1750a9a1b2c1c7839f0a8e15b40a383470c9e430a60fc4e7118a132425a809909dd30760c984e7006612449ff848d217e39ca60dc56d0ade10fa60bd3bb1c39304673184691cc9301615588b50e322faa5fec4e313912f665ec8e4097f305f47a44bf38ffa31aa5f7c26115ed05d60ba854c97d72efc1ff4be994c231aa5b7c7d916dd2f9e1a08c6a97cb15ac25a4be1a92a488406f8ec48b732f842dc85bb20692f867f785b71fed2df636592e716f92f6e46287fc97b33fbc2388ff297af12546354bd5873e0e3c3658408947f015c51f4bd180ae11125e7c0df01ce3aaa5e6cb3f15ed2f2e25b8496979300cc010814c8ab7174c2ad4bbf818a2efa5e3c95b0326446c2774bbf81aa08725cec4c902c92e2e06293ae970300f401d80008dbf0aac38c8400892b1b7c24a4b7d8e361002595d1f908011f3626a8dca8f631f343d684690f610d061a08b2b08f611d472b4b2b9cba11dc8164a6194c22df23fec7fd1656387c72d48778a4210c443b45a5873e22c413085a5224d2dfe21b84e696fb397481c847120652dee28f8de896ef194c2ce859f16df26141a34b6d8bea27ea5a1c5fb24d12cae94d84691cad256e06c91c08fa70d141a3805504491a4e17986128b4b16a44a8925e88b3015c3aa803302990d868518e1882eb05d48db867d064a4f74365838f073e0b941e0829306c10d0681c8e5b08f240aa0bac38f0d9616942a18175073e2cfc5dc869313fa0d0465a40d388b2034a133c0d304ce1f4c1a645a58d960e3c95a8b3f15ee0e7c187895b04b216946a544ab895631ca566c679072245aa54fce071c71299e352856920c1294642287c719d1288e4988437144501468e18931086e15ac9b18f3d00a20efca2f80a5018e03dc24d90c08f6713f43d984150ac5293e2c8872505da4eba512cd0f1a3206aa17dc2fb131f0bf43624367a38610dca2f8269077d094e129836691eb10dc2f648ab945e368a43bc7bd068d1ece27e931a8e1f09542d845f7879e3702249c20d1599119e2cb8cc887c3163c493843502850f760a2813f10890e7647487f3264504f62f9868d279a04f45c3898f0d2a1fdc3c884931482082c1f08ac3060601141ee85f7072a2e1c1058ac300d22efc332825d008a119c1ce8ba08bef01a412e8b26892704f4561813d131e2ee45c385f30d2a1fdc3c8825d176608441f083031655119e43b8259008a49c45128467087a10d43ec870f28660d9a1eecbb9027b293c09e83dd15363c8c56543dd827a293c9e6804507ba0964249866915363c8c5288be9073a268a249d3cd07ba0964022813d149e19a454d8493097e119c43b8435087a29ec5a18366892704f43d943dda79a011409e8a4f0be619a434787f70f221fb43b5868d072a0a2c7e982431536)))) (q (q (ReplayFast.packedGroup 6 0x1844065800b0731032e75682f915f102de0298294804704c459f897d0262008c0a08876804704c405b80cb000a0c940a4810f0cf60e44011828500160dea0a4c1310a86043a05bc0cb000a0c9417c81310722043c59f88770cbe43fc85d86ab0d66093c12f89df246602da065c131021e150c0a4855301960be443b8b3f0a86197c192860d0621032e098810f0a86052459f86a30cf6197c065825f16a1032e098810f0722150c0a486c717922cfc22c8c6b257a1a8c06583a502ae2c9c28d8bed03a21ff2065c131021e0e442a181490aa61b1c00580ca829304c41c882771799043e0988b3f12fa21dc087813102831ce4002410f8262043c17c8bcc821f151c00281310cee23dc12581310722146459f8459029221dc36386a30ad6055c33b800b0cbe06f41a1833b0282195c2f7823b021e0a8c06280d902d20fb2125c8770ad604c41c88b3f16161f141a441318c22099c1d383b104ae04c443b82670ade197c351868104c209641258e450b22293c00f803504a60b4c15085030ff22f4403a43b1800a0be45158af886b315bc1d884911b9a4c640e2935924b5095e2a481318c2221dc1338257124e051c0988365074e13fc22387ce84cf099c00282f904c10d261a4824f0c150c9e2288f4884cf0d64130887722b60c9c12c82f910a20e9425f8266816f1acc1de80371f2a106405b451b8aa61a0400586ad102a15f436283cd05e20a8a1c1d033166e40b21acc51b0aea152c00583830c220d622a5c26110ee09642a5451b80160e0c1ccc6110732098443b82590a35183661285030b423d82130c6110c1a098457c460d8c1a184457c4693803e0292306c54b10ed0dee8b985372241008e01183250c1a0dec1a187d281971a0440a80cb054615ec34991b50d8921de6458611167e324a428c6030689212e2838b5e90734b1c4844815851a1c644c7480d800237b40be8e9486b331044a983588f7b34dc67e85a08e9f0ac442886c486b3331c5528c0306b22eea3a1c3cd12a90e661cc8c408e471c8c4db43998732334a391c9a5075e2642308c00b0c220be409e472197fa26ea372c11124551b6e79e804f0166029425780c71d35184657b868d15ba09842a5c4bf0a9d146e25f854a82bb00fc0ae41418cbe05240a0851a8c1b0c941bd922f064a0ddc00590e70545182ea1385230832168228dc6b30d5617bc2d080370cae146c9c5459d842216722f7c4311f862f940598dce8b3b082c50c45858b0a2dd4599439993fe2eec6018675196d0cf6a028e04826b4d2c8ed918880d7406440684770c210016005860d04c2008c1c8813d000a01ac52c82a10b22324a002c00b00460e4409e8ce70662183400583cf04c2008c1c8813d181a1b6c02e81351fba1674002874322f21b9419e8d71100620243bd87910bde17d482482a10532405ca2e8ffb060a0abc77b83991811167609e859d0c161b9609e8c4a867b04f419e888b0dc917be4e38b8f0bde29d2372ca03178217bc55446db9d5a1832305cafd0c16287a306c00b00460e4409e8cde8c172b141db8127041625b22d2d1bb1095167609e8b048b1f036414644598a4211622aac943054d111e12c8af8819f033c60b8e0486a7436c4e5402380462cfc1a940238016008c1d2806a821f043c151439f843638621a9c023074a2bda184cf5b0969043e86a831701fa12da011c0230016043c36d91ed0ade1552087c03500461694125810f06d62bda123d28b18d1043e01185a5006a092c0878bcd048d092e12c8308821f0e7c08783530b4a008c2a6859d0ade173c2238413183e12ba087c0230bfe043c209845b0b1e1512087c00b0046169409e85ff181a3ab463586cd079e092c20a80bd021d092e2ff859d0b1e092c9b08544849715bc60e8c10848f2d2c3014005848e001412545a58b4a002c09e8c928b9f17fc6ff45559c8a21e21cfc39f09ae017430a85cf05e62952223c08b08361b6a1cfc0230016111c02e8acd0aaa008c306839f088e01742ff86790c162c4494c8b3f0066289c1ce8af68c1701742b7938b095e1b6c266859d24ad0e7e30680230016022c36d813d0922017430585ff0cf20e7a305c00b079e3034366860b021d183622385a5967e322a2c2cbff18760ebc5da455591ae1b6a223c0230aaa0964223854e8aab2c5c02e44f9804200d404583b3092d130ea3182cc891b2e8c98e83b5076e2dc21cfc59d215e2a721a2c2ad165a0aa219ec13d026a33946238eaf1781034e6438c5681970354061833c80d704f458040238016087c03580cb01a6008c06680c90b09034e9118085010e436c01286e5102901ae1a2806b05a6099c645406b868a09dc8ad8327130a034c290851f091a150c635806b0ffa106c4ea857e80d7456c12c86550ca601ac1cf8b26891b456c327800b0d9a055a1a2c345179a153a1a6c6790e450d165f7834d068a2bdc32989510b610f8639089a8873f0ab41a2864f0016197c2ff874e871b0364523406b89ce2e74035816486bf03540618316869728244d9433d862e513a188c96715922b845768af30aaa286a172c1cb0969073e4ad8a1282eb39747db817f1e9901ae246842480170c44035838d230e4f74005854f236e0a74353839f1655002e18881750d1201ac1c691870cbe002c9ee854f0d9646dc172829d17aa073c1f3433981d21222188d2630672) (q (ReplayFast.packedGroup 6 0x153433485470cfa1a8435786ad0cb221444a284590a32260439487d710b91ca614487290fc60c224c0c54d0cfa1a843568659096e1f8e02787e2928b0a242a38851050215fc49ac54d0cfa196427e892f8fae2512334c99305020a2414b82930b2219a422c814f0ad6153433e8659096e013c3ab87e38fae052a334c54705260a042b587e300b719a402d47e385120a5c149859110a2153433e865905021f8a371cfb10dc63ed243bd0db13851f8e21c85170fae00da1aec4e71d760d3c41f90db0e42396c8088fd91e96040c0f4835c8c2f25542d09440899b133430b47d7865a433a3e2cacf21c22bca0cccf0f03311d8e34183c304cd027604e86b3886e16ca358d1c30139016e02d83be8783066c395854c872f15a494043798c8e1f121b9c6ad2431095e20c8c8c84970d3c81290091e1a47fc7c6419b870e0f04341882107862654635826707da11940cd829717da29820cdc38707821a0c5b583c304ce04ec14283ed132a119412586b30d6218a4635893507b20ffc84481f90efa1ff4530940106e6066c1bc87630fae015c1cb895d06ca095c508437386e621da1e0c3c10a9918c64c08607099d0f06365854727a618c41e083870cfa18a497386cb00ba2bdc1d087e31322458a318cb1d15ed0e5e7818efd1db20e5c497450f8c62143a4e3c28f05a126fe2fd86a0936f48f49b049a98d9a36521acc3a901464c441ac81df189e3f0a4d2c3a9014615bc841448389063dbc2418ea51dc126465df9253057e26121f7c3a107de26124c7d369006e09a43dd470f8b361c3a4c2ca6f140d25f635285671e59218e431858c8ccb09740228665052a02844229287006d25b60f9874c92a323a4394830890c7438c43148798d1221e249bc659126d253e12e87e7237625ba49bc6a30d8e41b2345c32d0d1524d61d1824a8bfb17f42cb836b26f90f561ea92ff0b550c8e4fc8322924f168c1914665803a00cc0b68665108d248e5b689c2921319f42fd86a11c12170c35385970cb20a249518aaf082628ba47ac20b151523ae33e85430c521f3c13693e5208922c6219843b0f8d226e1d0824a86130c24273489584fa24ea445c18f16b11f8e36583a1061e2c7413b8f2d22c6447404d87e290f30cb49c348778a7a43240b9485184fa13fa3fcc9950b0114262b681450a1250b23e9c1fb25011f3e33e86590f8b194432a88ea8ebb07ec101875c896b231449b84b48f674cbc6b6475d8aca1d7211cc6ad04711db611f84c28ebb13f4940473b864a361c85d473985123fa2370c05504d91a4618b9081288d1a2e2838a348d0f1d748dd936a8cd302841df4665909a45ca32fd34f23760dda31fc08913c118a6018832b05021db2157c2af0599189e2b7809f1b39177e05183a90ade20cc2ef81de8c232f6c776424d849a096c313885c8c1b45ec5ae43d7a4020f5a305cf37217d17be8af840285834cbc16045e3828a4ba22efc11326c9154e3218df08a9728e4136410da44a04340ee4549943a0984572453580aa34ac0a5451b9a6e4f9225fc7ed0fee1dac3bd87911449126602283aa89170a242d04447888e2d6a226caa7177a19a418d92051401111e4f88a971dae2ec220cc25919150fb61c38289104a4c54a3b43dd8aca1eca016c01f005909062cf8240876342ac0c643a789fe253a1d2c0050bbd0e660028d1c8723481ca03438187b22822016c02d07010e160f6844c86f719b446d404783ce011a1abc1e302264d521a1c9fd2002329217fc2ff08090ceea338fc2866f0e8c39d425994fe0276346809d04b20cec1a184e715ba03fc1d48a310d4618a421e84350f8e1a0c2b681ad069e17cc32d85210a2e195c2cd85a3108a0a540809349012e1534111816d08fe033c18191f512861c8425c8fe31cea3d8c7e68f17201a012436a80e7066e1b821a4c435087a21543e389f7108a26fa1a1c33b04b21a3436680ff15ba0ea491a83430a4218a21a1c56d075236545338499017a480444a83d28677323c3328005051629ec4e7939317c50c8e32883dd28590c4621e843514a10c2e98b831e84b32a5412c42f9817a3652120c32b04810b4e8dd85ad26d24d3c05842afa3760a8a133d31528ee0dd212cc09d15ba0e8416691bb2321092e1e186830bc502765cb82590be6196c56e813d013a15b485286690495027604e813d15ba19a42f987e704ce18fc1254267857e4a3493c424b8d221fac8318069191e238464a409d95ba09644fb813d0752299c44d82670b6215a404e87b3030e17cc33486910fda1dec3f382af06462f8a04ecadd04b227dc09e83a914ce226c13385b10cb615a48528005251a0c2c197809d04961a3403485350d1509de1878d8884cf166c422809d06150986099927719f61a3a12cc5f3000a1a543f6876b04b1097e7a093c684b30a2c53d8b971dae273a12bc96102522ab2129d4591acd093e67e8140849721141d9423b805a00bc2d041d18d0603541e5895482af0f2c4de4149818648320a0d0951b2d005e20880170fe102a624580a8826303d40ec410f8d4608fc17b40cb8ca60d5a028c8f500a1008e4318ae4800b008c00580cb021e0e4456686a70d5e1b1c2a18005064a0a247f483850fa6235c34340758ade01d2087c611004609840348cde8197008c0658391159a19e435786c7000a0c941448fe921fe04443b640cb8046) (ReplayFast.packedGroup 6 0x3ce22aec55d029119a607d8ff31b26364406386690ab714cc2ad91888d5703ec7f986698c5a3fd2306c7c10b7f18344424111840e1f0407d8ff3018602fc6c88d93233647445b3872703021aac77c81110dae14943448531178a16fc7f6840b00ae1484447866882bb39040ae8fd092973be438e8ff08f8303ec7f987c1106e3fb4467c4771c811f0607d8bd88eb31d648e240fb81ee3ae472080fb1ace03dc75c80dd0dd61bdc3e08e408e3b06b40d88f7502261c72454c6eb0dee246a07dce4101f63e84061872703023be429b86d68f771c9c0c0853714963be23acc1e703d23dd43768f388e0314dc79c46ab9f42390439381810eb23be22fdc9d7041e252a2d8c6c70cee356c362422f8bf608ba29fc65b20d5142e973805c8803447420044ad80ba40f213bd2e7163a017413b449f863a1a544548e15119e1fda247c005168910ee12e825887670dac51787ba845f19f432c86a51c12165c21d88b10cae0ecc11789ac88fb086c29f847d0e02048a1c0c25d091e0e0402286b30a8d0e0632d802704ba123c2d993690d6a12b414a434b87020d2a247c027093e01140de848e893f18042a6401780ca020c00b448f8c02153a013c6a30c961a94355806904ba355402e85b1062602f401383b185aa0a840c643138c9e190c35182771b1203c41e783b1054247a20cfcc390f0902be05783a912e2021c983825d0b220bb424f819f0626123c4a1431386264c8a24fd307075202bc4b88833022642fc06180d71c9a265a219c4e31e0102be764856f24664a2c4c780af126e10cc24d849f0a9d10ce051856f006a00cc0108433073a49fc18440af9d924a2c051865b0a161b34836935f162a02ba285cec92516263c300836b0a15263e99180fb132d142e2b79233131e3b24945849b223e142a4c7c601131d142e764928b014615bc1d4865b0342142c0f08c69162a07e408a867b11d21d3432b85a70b21265e2779322919f090c3c888ce93230e1c8b1461b8b5210fa163c61b058d236646c8cec9307001414549818996265a4bcc6510ca6048a4b6c52126c9251628b8444926b00145b2492f803e503a3aec75d125e11cc2378e36925f3f1423d8e329223397c2db85c11cba0a5c72048eb8aa215fa44fc0690fce0c3c12e8b22912b0e8c32d86a30d9241aa43bc679137d20fe10f8ee88fc70c6c1db92e08faf382441b89b88f4304bc2e286f18ed60c043d04529842214a42a18c5e8a5314a437847cf825208349cb47a1866a18dc80a4783857649ba134c7910ee21e04512425584d2095401b4767970201ca3aecc311c711cee322865326ea4dca394c0f31f451b8e16d8ef68cd31cec9b2438194ca0e041068c348c2f286c579820f159d02de02c80b68b9b1f84a1642e385c611ac23c8e32893f028c3b384fd06ce517c4c14459879e02f2212c89f08bd101e06280c307990d7602080732896039c7d24359893e1ad21a9c94d13c90c862a0886885c73eec2398e308503078c4b681e0803b00746154279818a358a139c2f110d1099e7788e3702fa3cba0dbc603057a3eda0ccc89508c5055602f80651cb1016e0cc805b0a9a04c636384e480b70664635805b026205542a686830c52016c3e7918904ce151c2ea83cb028a04fc36b8037277210942688c6b0ffa139c0b289370dc20a8a0aac6830a9a09cc8c4805500ae0a8c3fe8bed108104c60cc805b0a9a1f3c2a38155285a15b413383c90796462436386590d0618a463583c104f24fcc0b98131036e071c35a41b789ce2f642b681b71b2a23aa0dbc4e7069e0a8c3a681b721b60ea42e68721062e396c7ec900701ba3b92098c56d23d60ea447582a3062e0c8409842798f9e1964341862906ca1f5c05d42678d06099a0aac54700b615341e0821f231231ac0aa84e712a620fa0aac6830f9e1964314815484e709f40a587c712f106661e0805b0a8e15fc3ae90fd06e90556428892e80b70a2414283c10a9a2bdc0aa86c718d6462495e82970526016c27387fd27e61754915835d2516087c1d482d503a21e3a02dc2890a9a05542a386c70cfa19641428281126e214402d85190c2d016e144854d0a8e4af414986c70cfa1964142828100b6145c30b405b8ad6016a0aac28902aa151c0cc84e7050a0a041e0827304f217541a0857f0eba462402e82bf095645cc72f900b206a3d3c81d9027205e0104075808105c612f40f8c1f1244109e6144854d0cfa1a84273918914c21ab435788ad048e436c4dd42738a8e139c1e0827308b20d044e1857f0eba087c0ba89530dc509ce10f857f0eba0d4a0aac54707820a141448199052e0a4c0aa8273075206b4273857f0eba46248b982d50396071402e83dd0ffa12ac72f9013204e3ee43c1902f00823692139c5470752139c2b688ad0afe17b416a918900ba0f740e090db06ba1c84255903a82ab0a4c14b85f109ce0a242a6867d0cb20a141ac814f04fa118c84787fd138615fc334814b00722704203827d211e053c2b2875d09fa139c3fe821f1a1605548b9827304f21e843c182eb12a63ecc7168eab122212f403e8be08cd313f43eb43598a8e462410f857f0eba0d7443b41998512153433e828505020f0433486a10e52151c356854d0cfa19640cc8145027e175401b839d032645541ac41998146151c35786ad0022078427f893503e6313c0cc47298512))) (q (ReplayFast.packedGroup 6 0x3ac23884bd0292015c0098007029a1e8c0e586f316ce3ae2003c14902863fbc02b8013008e000c1f984531fe2102c00391390fe62f440398eb90b361bac08886f71eea024440b81ad044a3ce20a4c151002600742a78d911b2619ec0a441518026151a0a4d3170b46169c154414380ae004c6c88d931a0a050c0a4811502a2165c6fb93170cf215120a8c4132695052600281528287004c02b8413088215bc919801300ae341420980471b22364c0a18e410292269c2d38ff5262e42842648ff308f627120a4c01300ae34140a485a30551052602b8d05082636446c993170b5a174c29c84628287004c02b8d050826050c0a84111822606fc683800b063d004e0098ff30a423fb4467850d008e3904020944b0dd61e5c21740138026139a07dc08f16cd004e07d8fa10a1a000c2908e411fda004c83c926a8027039c020804700e61ba4375912d0f2e19cc2158fef0816004c264845f0a4a14ec3ef8f3881f715ac2908e19098e0b9485140f3800a0f040bb4047808e030e7f980bf80064212023c04701e63e840018712808f011c7f784bd017e136c0798fa10006072c0e081d31df23dd47208bd902fa00f479c81f50446030c0798fa1000607d411181ef1fd648ac29b863d078604743e9857e8187390403f8d911b260f9c1fa8feb1fce0b74a4a4047817e03cc7d08003008e3be40e58712808f39040618fed01e63e840be8f3903ea14ec0238917006636440bb8d9306f211dc231919918d5030e05f80f31f42000c6c88d930826030c77c817d1e7207d429d804702ee0de48b892ff1fee17243108ff48187104c0e59141043a035c6e5852101862f44297814f100218ca05fc0f31f4207e407d80f31f421d3407d80f31f420ff40a48f391b22000c0888fed017e39040be8ef920b6364c8bb821c817f3ce46c88d93277200140b08683155e25b405f8e4082c30dd40798b571f410526720816109b62f640798fa11d7207d4001814882c304446cf8fec81f704447f682ab054616a472080fb000a3ae40798fa10006175477c817d1e7207d40a4c03b28e21bac37b80e5012206b410e40fb89b603cc7d08d911b260aac7208bd90546104c4d385170a423be40be8f39008e14ec07d4111919e39042df8eb881f7172423140f9800a053a079c20701f1030e32986490a4228fa05fc17d1df1011e08d853b122d000e02387c101f63fcc079855f1f4205740018fed1c82171c1ae80410dd21bac37e86f701863dd405f8cdb042605e475c40bf81e605240888eb90abe3e840618f75035e3be40278047022a000c7f685c702c21f0407d8e4106ba1ba43c981831fe602fc2a882091fe2106c3ec814a8187000c7f687c101f6157c2e38e4106ba1ba43c98183008e3fcc061811f034a24742ae411180063fb43e080fb0abe171c720835d0dd21e4c0c18fa1008e3fcc06181b102223dd47f8811f034a1544104418383063dd40d680031fda011c079855f1f4205743e080fb1fe639042e3835d0082301c37482131d721bf40bcc0f51fce0f6c0a48feb0aa205e40cb810b1e71060e0d680031fda011c079855f1f42057432486550f8203ec7f980dd018a364472085c700be0d7460391d11d7203d40b0809701323f9c1c8907d1fca3fc425d81828007000c720415d83d607a47f581791e7104460da815c8007157c7d085d71e7207a42e3805f008e03ec7f980dd106e3fbc25e811101ea3f9c0f891d103063f9411e83ad010601fc7f88f75023e000a1d6c0470abe3e8441b8fef022203d47f3805f0bae3ce40f480fb1fe612f406e85c703e247440c18fe5075a128c7f543ad8abe3e8441b8fef022203d47f380fb1fe612f42e3805f0fb61ba41d645d7808e03cc08d94768b8f157c07980470ca619240618d911b2614f4393455f81860314063878f1d721834720455d8aa208247f843558a663fba079c52501e63fb407d8ff31c8214cc7f7804106a903ce07d8ff301e612f441b8fee875b39040f8c7c1249d03ce292804701f63fcc06180f30a6614dc7f78f3903e239041d68cf31f42427440b8f751a22468c10c857526bd07c602380c3018a390407c817d1df2045402b8521029a054410c8325079903ce7f580bf018e03142ae8fa10f523f9c16e80f31d72390401d807d0f82037429b81f11e71157672080fb075a3fca079c0fb1fe603cc720855b9f420eb6299855b1fdd057638e8ef8808f0eb475c80fb1fe6011c7f787c1018e031405f8e4102223e843d48fe70d5605742af855d1fd9157e3e0840d16ba00ec95c415d9fce3f440ae917b19d515762d48c6a82233ae4720803b01f63fcc088855b0df21ebc0a4855101ba030c48d80910fe2252a1d6c7c101e639047d080f9249e0eb4374455b8a4a14dc36c8f38875b1e6402380f301f205847f68fa101ea3f9c72080fb1fe63fbc25e80650f8236446c986250c5a3fdc7fa83ad1fd634b42da85c71a5e145c89c8ff0875b0eb41ed87db07fe23520b0c0f51fce390407d8ff31fde12f406e80c7018a23f42da86250c263fda07ccfa10f763902023c0c71b22364c2ad80471d7203d415540479b263644063855b1fea20dc29980fb1fe619a47f380f91f4218847fb804725aa1b0483f40479fda03ec0468ff5018636446c985d70bba157425889c102924af436185510abe17cc1bb8f7518f64fec5cc804702c2) (q (ReplayFast.packedGroup 6 0x31944e28529182505766398c71030629cc0ae8bdc830701cc56b417b912e1a520bcd20f0356058e12181251b461ac20aec5f31d52394412181250266368c3588c5a82b309741c0825882a30e2444d414d861e1f9c12e82a482934af425641438716242209bc387051225ba095c6af0d5a1a4208cc17d1cb9044634f8f0a821315ac1b341078bea2a8207dc1c1166903be7e38fbf08da38e2072d0b304b1037e9f7908e818738cc0bd8e16817f4d5c2d640ad8b7206e2047c65b0ea102365df88b480ef04ac0948b0c80e702bc21d406580b2110a025c3431305011e01a802104d9004e9db8e5e801f0edc35d4007819207fc4bc80368007030c0078ff100063fb42078e41008e03ac23b92ba800720dc001908500263fbc0078ff1000e3be40238ff31c822f6401e80eb011d004e032852500263e8402581f5000e000c6c989170056047408d80f308f9019629280131f42012c0fa891702f204740bb80131f42000c1118763072e15fa025cf391fde003c7f880071df2011c720803d0096023403283f28097012c72080131f421494039891517b101ce0038ef9007a003c7f88fef0822130402380771fe603ac03986e90f26121a03bcfef00263e840078ff1008e422c273855109521fc475c87af23a22d9a025c0071df2390401e8f39001e3fc47f784c100263e840238fed24d6012c29280ad1fe6422c2a887f10f5e474403b40ad801e3fc4023944b0dd21e4ca47404b80963524032c79f0f46427437980ad26a1004e0098065011b02fc5ec4065800e3be4023800301be390401e80e700e61bac37b8065099613a4254814280cb011c0038ef91c8200f407380730dd21bf4896800f1fe2004c7f784c100ca020c0728eb9011a3ce408181e902c61d9407781ff040a3dd47f583b90ea5023606f80e51d72014c042808d18be004c7f7800f1fe213042088047000e3be4720803d01ce01cc374879908aa19c40328083000636446c9820301de079c0ae81eb1eea3fac08c918f0eb60dc47fb8cfd0b7a00dc11386cf020e042431c84f681df02140078ff1098210443cc845500ca020c001876505ae036c26c815881cb001c77c81b501c9037e0078ff100263fbc20884c11fda03ec22a80ef01be039c0768fe717da244206fc047000e3be47f6804b001e3fc40098fef0822037c37580731c8103be0078ff100263fbc26084111fda037c07d845500ca020c7f980ef0eb216d416b860928423fda07dc00f1fe2004c7f784110f36037e3cb80071df2012c216408d80263fbc0078ff1000e3be4292853707e6037c79c40138a66135422f841d2316003c0468013104e02e64cf857e811b14cc2a640138d5a0442007c00f1d7202347d080071df206d407284c70299003e05c84a11fe603ec7f68047002605440468fa1017212847f980071df203ec7f6800f1eea01fc0f3813702921344045800305ae036c1028feb05ce0b747f382c30d260ae20a4c0071df202347d0800f1eea079c03f84d1017212847f980fb1fda022c00188e9026e0b5c06d82051fd60bac17382b11fed04de23484bd081a0194077804b0eca1e54216400f89a202e42508ff301f63fb423484bd011a3e84077808b008e000c0ff80db05ae08dc29285371e7207a400740b982923fcc0468fa101f63fb40038ef90172149429985371fde3ce425e84691a92037e84f93aa8173054472081491fe612f407d8fed081a019405c808d1f4203bc0038ef900961204023944b11fa1ba43cc86fd178a19c411b8f7500fe04140f381af026e065c3a986cf20ae13d418e85950fc902e607d8fed08d20542046c003011a3ae405c84c7094213a205ccff30172054402380fb1fda3904a2586e90f324744075805f0172000c1b680df1e7205e40fa81771eea01fc0c181ef1fd6134413283c918d1060e25e808b0006467416b80db09a605663048ff681bf12f405c804701f63fb4720944b23a203ac02f8003046e09947ba82d700fe07b48ce40b981f63fb4023801381721ba400940b98a4a03ec7f68799178a0d52046c159011a390406f85331c82149407d8fed000e3be40238fef24d61d9c3748799225a352405c93510e01056600180071df216247ba81b3210a03920a8c8c51fdd03ee0038ef901f63ae40a8815901ca06d40d98fa10b123dd20bcc119122d023e047807282c3037c6f540e59fe603940038ef90086011c6f58e4081f7129402393ff01f50546a1f81511fe6056624e814882a339047f785250e02011c679909d0116001c77c80030db251347d08feb04ca1d6c1788ff70c4a3f9a0a6c00309dd0526263800309d5050e48d8eb8822319e48b54013a8963902003c013008e000c0038fed1c8204447d085470a4a02fc7f9944b0dd21e648968bc51fde14ec79c88171eea06fc0c841118222011c0a1814900160f844a341498286004c0a741439c82050c0038fed008e06b405f8ff30292301c75c4149919e06b40ea81c503ae3dd403f81e701de011c6c88d931c82017c020944b04261ba437783d90e820854270876505ae0c147f382c90e120aa20a1c0130a9d04460038fed0006233c93590791fe5001e0098547000e011c27380fb8e423fca003c5250292050c7f78013008e364c72080071fe612a424e8eb91fe203ec2398ff50a9e015c34d815926c9001e2ad804702863fbc2928cf3213a) (ReplayFast.packedGroup 6 0x11427d883301f2021401386890cba33a40de85a1047e268416684a914c20fe454d40f9804e021434484fb0cba1e143ae8ce9166201ac2d0401f808a021402680270d1213ec32e810b285a148c3548c6b19d2007c07c802104f24ebc261410b804e150c042810b02970af43af410b8d1219743de8ce881f3013401380850d12011427d865d19d21ef4a1684951b1e007a030cd8f2222176c2d0404d804e021434484fb0cba0134674806101f2444424540f98a6e1a24042837f009a33a49dc80450a86197428f86b507c60b9a030c085009a33a429b80450d12197428f86b500c24ee41bf83e30d1202141bf854305cd018632e804d010a14dc28f8ce9006a150c002806104f90306073848880c3011414286b5246a0a548dd809704d624fc17b86cc809b14dc0228521069e14943c387ad0ec2013403080c1006a102c14a9203107609bc942810b0e2a1b4c114822b0f3a46ec15b40c1831a1a9484892110179028667487e101f101ae11f89a0809f15ac30f4027810a01140138ce90b32028412e9235029605b452883110b6601ac02782a1089d01ae042802719d209740229235029605b4188859914a20304191816f0b3613ec047854311da1ac429185ed0a761ab414a8305012a08744c88d2109ce01aa0a5c08509f6009c047825d02961ac447685431925052e0428027008a097405085430d1213ec32e851f1afe41842d98299070e0a841bf86cd04d60f249d740a1810a009c674859b008a13ec12e80a1087a052c291804f0529052e2a186ad0ad6056464940a1810a13ec013808f19d21664022825d246a29440b688790a86028414b85b3013a1acc29080d309ce092450240a184ba0aba00fc5a10282007c3b640858ca602146af80a081f706c455540b7857a0e0a050c0b7064a0cac1968085191615ac9c580a1234e00dc0a5841b262102de645808501f60cb419583250ca615ac9c580a1234e00dc0a5936112e612441184085816e0cac19681e3010a00dc218864f0622322a0f1c0b70a4214740f184ff24661f1a0f1c32b065a03ec02285210a3a078c2a193f9052a0974273822101a6120c53d4221864a0c6418f40b78656011405b40fb865603ec11080a1808a13ec050836500aa0a52110c0fb0ca6362c64541f7857a180c1a340fb83ee193c07d8d95043d07de327804501f606f41c38d95177e19041f78de081f7011407d87c724720ff411040fb8d5a0c9432780450cba03ec1fa81f710a22efc320898483ef193c356865d01f60f9c1fa854307b20d2402281ad03ee13fc9b1853706ea46ec13582d1060e209414982bd049507de1a4865d0d5a193c07d83f507ce01140e582d1237614dc1ba40fb8692011410f80fb05a6072c11180d502de07dc32089c706e90b4e356821f008a13fc98981f9060e088e111874d018a0b4a07dc6ad0656087c3278689008a13ec32e80fa86931ab4196832b0c9e1a2402284fb0cba0fec11080370692087c07dc295149e115c07d9312844328c4110434987f61ab43278689008a13ec32e821f06920d4427f9313053607e418382d11716088a1a8c5210d5a3684914865321624d821a4c32b065a1fcc20d891504ba0a7c5eb434387fe1b3218fc89708321a54121921d16c508c61968230817713ec291804501464c3441980bb269245543a68c2f09650c1663189c516762f7c63387cf14e90bde1f8873a85d703e434581ff0ae64582173c6bf0d9903e629080f885cb196c45885a707790b8e57d874915e90b76807902307b63eca16bc57526a90b4e32082d081131864044808706a221ca164cae5200225aa158c3c3070e39c2152ccdf192602bc5804273842e0052132c14f0c322074786423d85ee0b4211bc0c5245908be2718a7c844f111402982d480ef515c03b8a3b025e2882112c5031199086e2318465006a163a10ac7a70bc1084e0d58bfa8413214436d420385e609ca0f9c1f3127a257c107896483e716742498a0e83e317ec4d541ed80b20e620d7d20f17f5063e0f681af198a063c9cf87890ef2187484c41ed835e07b41638cdf1b9230fc4be8af6835f07b40d783b507760b1c0f884e3032e23642c587d10ed61de49cf81f30016080c0d6828b273a06ac9078125048601449f68ca684071dac145939d03562c046548125021107ce62588e5188a30b41178b8683e306bc1da83bb058e19b435b81f110061ae46098b8d18e21f7425541f183da06bc1da82c70ed61de49cf81f1273a06ac90781250486470c6078c5918ba25f456941f1835e0ed40f841af8cda484c40188070ed61dec3ea90f506f6459c27181af03e307bc0028b2483df002c14541afa3a606bc0d541ed9b9207bc0d68c1925ce07b20f7c2c7192507b60f681ef18a6238440387d5221a27120f7c197191d07b653c819714d9075e0028b4683a70fec10f40fb81f6070410d41b9800a0e520dac38b000a06ce2a1805a834b0e240c6414d829a31aa0cbc4e3120103be17180ee81f707cc07d4191882e251209ac65d026904264988108805b00c401641358d4a04d20c1c129220105766358b8d02ba060c7058ad68307060c30082b320e21cac357838b0322368c25581490c322b5c14a805326ee19942a3419184ba2b5a0c1c38b0c02150c63982b320e21abc395867d0306097470582d3052a0b34359857f087a0d24a304183958e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa05dc0bb0182029c05081bf000e23e401380e901a1030605380a1037e071409f856d004e001c022819309ce0304889926f037a37541a140e9810e02ec06980a70681034e594860281a301741c789c4818303f418440bb8a420282053c007037202840e2830f008a0b4400381b9014207146a9830f028e04fc04380451b4e007c42e8291053e2d3c003832f057e31ac06280d501b213bc85f81351afe1252050c4fb285a028421a84ff004200cc042800b000e197405d80a7014213fc27d942d082610d40428543000e23e40d68603057a31ac06081c1061e0b3c4618f508183139c19e83d90eba033c3908fe31cea3d8c02486d4814f13eca1680a1082610d427f8021006602140058543000e23e4013830f014e197405dc34d03fe444c46940a789ce180c15e8c6b067a029c5308291167239d480f8f63200a03a40be87c30ffe2802053c4e701a639d47b1817d13a1028604284fb285a150c00380a1061e029c221825d09ce23e422782590382034c4e880b79072099a053c0a109f633d4a1640a1810a0c3c042883309f6376c0518087008a007c01b81a1008a028c00f926f04320afc79080d9132d025614082d4810b001c09e85430372009c1e78c0d1b82013e2a189a9004f150c00386a3008a009c09e86c9037a106412e8007004e04f435180451501009e15284fb0d02013c36480270cba043c35180450d9206f40428095061e281a042c4fb061e0b3ca14904e804f013c0038027061e1a8c02286c9037a1a0400284fb0cba043c2ba87e7060a234c26182d114be0a7c06840278d46011402786c9037a1a0427d865d021e15d4311808501a6139c20494611f16009c07d8ec4810b01142be92531309013e02785750c45013e690821f000e06e42ba80850142013c01340a1810a348410f8007037213ec1b28026810b1a0400286a30cba0214329940b000a001c0dc80850aea348410f8f691dd2028405b80bb02521c8c05340bb91162c82053c0071f5e101c05388ed19bd02de0dc8959148629a452990db075e046c0b88fae81430c6477a8a33148629a452983af06663ebc12184a3134102162ba8d21043e001c0dc8005010a028442881b70ad610dc79e809b212215ec27790c08143348410f81b9004d0216351846719bd009e27380d31f69007e91382d4800f001c0138543010a1a2402284fb0cba007c05d80a119d205041278d8f04760e1c3988603016d02ee00f8007004e150c042868909f6197405d829f01f202ec0038543004e007c14f814b009a15b43448085004e001c05d829f018201140028d81049a19747e18d8f262203c4026865d0ada1a24042800701760a7c0608045000a36041268fc32622139a060c01f000e009c2a180850d1213ec32e80c101f3052c12740c1817601342b68007004e0214344804509f61974a168a311bc64a2c0e5824d053603e47298d8f018103e67e184230f0613e2060d31101f102ee026801f000e009c042868909f619740c68ce9212a05041278f95083e4c4406080bb251603e667880f1892a3142060c027003e150c30140bb809a001c01384fb0cba1a24042818d212a007c1278ce91f2a4c440a0841f0a8614940608897191902de05b81f6809b007c00380270a86021434484fb0cba013405d8ce9212a05041278f95083e03c42928603043e0af4060cfb71cba40cc81b80c1205903c6026865d09f61a240428027000e007c2a180bb049e33a40a0841f212a3e5410f852505360a7c15e8a9b1f9638e47df8fc706723eb205dc21f031a0a7c3c2875f112e3482026c01f00160134050c387031901360038027010a1a2427d865d19d2093c3078007008a13ec29191a70d5a013200fc00704b60a24042801f01e203e401580bb01421974344808502da0dfc2b5887907c613ec0158045037a467c2a186cd0ad615d41e48f3d013624fa05dc085003e33a432e8689000e13ec84a80f1008a06f407c828902da0dfc2b5887907c602ec015854301961fa42ba86cc817705b42b58085027e080405d40f9803e03c42b580852466203a078c027191501364c88387061e1ca4200401f800e007c3258689031a0a4414f85ea803f1a94351845b08ba284c9a64007803e04dc02680070a86469c20c8c92800f147402280f108fe011491a80270cba03e440580070e061ad2003c01f05860904013805301ea03c4042804d0a861a2427d865d0d4e33a48cf844b088605b4051810b05d6001c29991310bd1042e34485d9259a1b3207cc4fb01e2007c01386890cba268417693af13420bb432586a5161246ec34393031a6e42bc5f684b281e30134013804509f603e4354852307620d3c08586a3101602f407884490625042e1ec830f059a0b548dd880b0f3a1e1c0c686ff017a1b8c16d83eb237a34ca07cc01f008a01340138543246a03e4166810b04ad074e4ba942c8217021467485cb0d1213ec32e91a706ca112c150887881f3011491a801f010a33a42e584fb0cba25fc0138543009a03e4407836504ad03e6344816d269e0dfa00fc0270a86180c0138c6b003e13ec32e86890216013427f8027010a33a42d0823f0e4a150c07c84610a76428c15e81b1819e27f207cc01f009a469c27d865d0d12042c27f8027010a33a42d0823f134212a43928045037a03e40e98a608217009c2a1814a81f3007c02691a709fe) (ReplayFast.packedGroup 6 0x11c82d802104320f141d1800501121ed4415878f2852020497d4089810215ec9e4408180420e8c5434075804201d4010811b00960c3c1e283a3285245b416a404b87460d5ca04404782f61fd43ea802107860e8c3648b6b070e1cc4201916f1101008601080470d461b241d081bd0095011e02388210281011e0238bbf0226184c06b80c7043a011e089802107421b24023942080fb400c113404785e60bfa010c0051566008455f896714d6286a010c3c3011204fc0108081283100861e18995022604dc63586c9000a011c0a38021028a106c2c1807d0961051e09b8113132a11840a2cc6b070e2982023c8970832011c28d838708c229c209fc82105e60f0c34181130d922552044c3c3026e0e1c044411395ee0014364813f0d460e8407f81bd022504fe09b811b0786209485382b0826f04dc33f813f078620842e88f350a6e0fb209fc0050be21a5414587ed0ed6050434680851eb225ec2b5813e82830014089413fa14a2bda09bc68d0c0504d600286a30676126a089c4190486044a08dc68d0aea1532089cb631f0e2ee2087c00501f5042e2a4828a81f70a2c7c38ac2819b0324066858681f306bc14540f18d460e2c02d409d813a249c07240e9993a0a2c5fd812f02b5036e2fe80db02f61fb43b582590486483c5f140db800a1fea069c65b0615003600686ce81a3003489740c182d6210205dd2a913d102ce5498fbd1931029612c928314460392050c12f0de1025e8db92690d960e8418788b50dbe09fc155408384223272040cbbf0ef901fe089896c80fb3ffc05980a51b9e03d4202400d80fa003434a85f3001901f6002828b0fda1dec42188ca801b01f45fd800d00fa025c45c8ddf0e6617144d1400d80fa003442b407d801a01f403f800510a6210c3bd88670b8a204a03fc07f000a0a2c05d8005051604a441e407f80fa18d46ef407d801a025c03f88dd10b6001444688430efe1cdc0c18828801b24cc04b800c80f704bc64e400d801a028403f800500fa21c4437807b28b501f6050887480f721fc43a82111031003600680a111110036041807d09a2028436386770cb201fc04080c1001a21a47be80d10d46001419d807f01022d2403d80d30af24a946cd80991eca036c1798f7907b6238a069d2d728ce4242068c38b1ef5003604180a100fa03045a484d10cee0014351865900f60814006857524ca383c8488099137a519a006c07f0102020c050807d01822d240068f830d863e1410284d10cee0014351807b0b0215a406893e10132036c17886251ef10346210865900fe020432b80d106b63dea068c08100fe3e14a3385411ee6297449693e90b823dfa060c6c70cee1d3a041c07d09a215840ff860a80fb0284363867700fe020c040807d0e9e3e0203ec0a100fa1b1c3518659038e072435a407d8d8e19dc041807d01021d3c75e40a191fe02bc49240978142025c499800512260304068808300fe155c3e487cb0f561e0442192e7125a034c4608543117d034e27a85271175034604188990a862274219889081830a2c041807f1bae1f2c3c087c90f724a7442188228177426c42140a1812e248448780a1121613d403f8083000a156414587cb0f02210c5fd40a18016150c1458c9d107a04bc8464097812e24cc00280a110e225f445e40a18d9619640508337051601fc03e88430efe1cdc75880ba8143028448f80c1120a210c3c088090a8624e445b8cf91219030636586591132150c06040a18d4a01ec05089048183229c44e8337031e214a050c5430781025e03f807d000a025c05088a511a2210c3bf8737018221b475889070cba15948528886818324a41d186c914cd028600280a110de25f444940a18cb21b2419b80a10177213c4be885e81431a9403f80a10aca3cb440c88711bca060a050c07f00fa02ec0dd80a10e6902ee099887b12fa23ea050c7b9219601ec86e83350c6e1444457815110f5025e002807b00fe01f4490828b0e96219c43f8151116620c441e40858cba153a035c01b148901862b58f2c809f084c1454027800e150c0278007004e227c035856d008a01840f080758146322a013c02700d615b4022806103c2025c0ee84fb285a1e341fd806910160be2013c06b0ada011403081e1012e028c27d942d03ba0f748918085004e1e341fd82f8804f0214003889f0ada018427d806b008a078405181d31276150c01384e7061a07da027c1b9031a013a030c027000e01d403083ce80eb0284030c07500d6011427d8509028e04fc03080c1061e02ea060d2170851018603a856d0a4201ac28980a709ce011427d8509028e04fc2a180070cba485c06980c10ca619144228c6b092a1d1c030888f1ea1030690b8521018231ac03a856d0a4201ac28980a709ce011427d8509028e04fc2a180070cba034c24a85390e8e00dc44791111ea1030603a8147027e150c27d804500d61424003865d0e1e16ac01b832f25da034a05dc007008a13ec32e868519920cbc11989d8814f028c18488e8814314840a381250a86009c00381b9027a30348108e55014211b429990228143271460a8c7518ce2e3c3f18b3a80eb150c0358027000e148403a81b9027a30342fb40758d4a192c29981cf017a49944b98075042e26da035c5430142051c0e2813f028a021c00384fb0cba029c05d868508520634664832f0466)) (q (ReplayFast.packedGroup 6 0x342023c6a507d6499405e401f831a1a9412e804b017a42bc007801f04ea202c3d8401f861e0e8c05e86a5003e0b4415d8f2101b22124023849680971aa435283a307d6012c1f48291021a067c16286ff23e2478c8de81a70d460f645d784b901a108260188956840315d4044419193320a9c0c881c083ef0ea49b34107820e003a042c677000a1a8c8c484e503a10086042802083db02140f641e3810a27ba0f0c0850e8d037e04280de83b702141ac41d3810a26920e8c0850849073e04283368397021442541c9810a25da0e2c08513bd070604283988377021429e41b9810a4eba0dbc085074906ce042936e835f02149f74197810a501a0c7c08520d906160428d9a8307021498b417d810a44420b8c085059505ae0428cfc82c702148524113810a1ad207dc0850cad039636b81730a02148a028c1f503b1009e0288005004e090c12e80fa816712d426491d880a3009c12c80b300a203943598931124d01460138259016602bc00280508167009c0b1800504b217cc14580b302262de20b1c00502c60a2c5d08a8514d627720b1c5f3000a0a2c1308a410fde21f20aec5670111009e013813c82b702148278398804f2bdc013801502b6002c007844d21f205743f6876b088d05763318776804f1a342a780270a99056e0058b6282b319f43504151801e139c69c8a6082371ff4007410f8d960e8c29f86432551042e1089166821313941c586a711ae06ca053c5f5001d02266628aef011202bc64040478ade23a40538193008d036e1d786e6816717cca1e91c28113022461680db000a02cc514820f163604246668c6109e2138c5ac86c716a6042c1d782b3161d042e0028a29041e1b9a084c0b3000a28a458d80db16a6083c1da812716aa01a455840b381b62a4c1078109199a318427184f10166164c3e8876b0d8e042c15989ed1dae2eb2085cbf1021606aa059ccc717ee2bc464180b309c6083c95881aa8213083c084810f058e2fda087c3b5097e2164087811b0f6e2bc40598c82823717cc665410f8112331c0bd813c8213083c5fa831d076a046c19f8333048627a49f689ea81b732f4002828b01122fec6148a8d01b633344f38089185200141458a8d17f604245d48129009e1dc457587f702f631f466086c70701036e1da80da82130ebc06dc33f13cd022665f8089199600541638ccc817702843e8408981121b2c1598cc48167049409981091935022605d8ccb011200140598a2901b62d02059c0b30113022408785f302a20424092898310fa2eb20a8c4190486001459e91b9172502260a8800f0bf2022455e8a1704be2b7a0a8c10f000a17cc55e81131561043e5d585f3000a2d4c547887d021704a44f440bb821e19ec0ad810f0a8619ec00280bb02164aa45a9410b82a2003c117810b0fa202845cd40bb821e19ec05d4151a5522a3a087c151021e05620add2a919790566666863d0cee02ec666867702b24aa45d54159999a19dc007815f25ce0e4c9548cc323120c9a0a8c00f000a2d345d28cad1512042c4f1410f800a0a2c087815102b204a451e88e71499056600792e7032e27aa0a8c151131243743b4906319f2268a0a8c66d001e056451e815f21ba1da43df852b08a205420acc3f7221a1f443b581ab16e5043e002828b151a2ea44f3831b1dae1da43b9810f17f505469738a90829b0614050871e829732746b0828a828f11c4007414588e6003a0a0c479001d04fe236800e810b1964042410f8cda0eec86c400f821e003a09bc005078104d635381b4801f003c637410f821e31ac2cb8b0715ad003e56b800f029a043a007c983026a003c56b81370ed6043c62a8c6b171a29cc70593c7086e316a09bc803026a04dc5c68ed1182504d609a813e801f04d4007813f869e00140ae828a801f04dc3358ad7026a16d45c680050516043c255800f029a304a007c36f001e090c181859118a904de639813595ae043c63586c70702315208dd30b04d22022089d1b902c621f2087cad718d631c4002810f171a31540578a7301b6316c003854c821f001414585f3237221f462a8243024a02bc8e18a7301b6316a085ced7257e08ba06dcfbd0515031e002897a8133189c1364089800a2ac203ac6772552322a011c8650dc20002010c0050d46295a00ac0150d9205640118021132a0f0c41088610a6e3cd2028c2c905150086028801515ba046c010865b00ea031c09a808880eb2b7400a80510236196c01088830046206c03a8089a18203fa03ac4d302690146010801515ba2254346807500a2153a03ac0150b2e136c1714023802a2b7444a811b004601d4121810e80eb001403a80888047005406d802280a3196c00286a301ca014412893170a324c7a044c5f3000a042a011c11b0d92008a03ac82f01ca15ac35884370411008e0e887f88043001408d86830be6198434787ed0602191400a80fb15de0084121812501ca008a010c5f30d06005400280fb15ba090c44a91c3021500563648021002a0f1c90d8272802b005457b404787460864863809924f609c200ac02102361b2403a85f3002a081c10c81132592011c0ed88df123232142f0926e808f046c01080470be61b2435180888227008402380750be6046c36486a30102022631d86810d2a41b43f587bf163e2e5200ac07500421b24187801481031364362407580ea) (q (ReplayFast.packedGroup 6 0x10dc046419992ce088400580bd15e62acc55f8a1b07ee2ba2072c00704421cac072896703de04a450d40e5800e02f403092e725fe1484785804380863c1a023d0a3008d02364b08ab9155a2b6c56c83f7142101ae77a8a1a80c3001c046869f044202f4035860103320d8427381930ad60df4072864d21b6001c4e5806112cd0666003808d0c0217fc34f8221001602f408d81990ad6322a09bc09d054501ae00380bd011a17fc005822104fa118c34f806b06c2046a035c0070016088403580bd03ca069409b41e5800e002c11086cb011a1a7c8b186010a6a02f42ff827d08c6147c49781e5062a4354184811a83cb1c6c1ff408d800e088400591b707264b9c93986470c8a02340f2823906e6097a11cc00707264af405e823904c323ac0c54239800e08e41f292730c862dea11cc00703ca023493986450c8e4b9c1c991b70442002c11c825f8a4616ac49785350689079600383930442001c95e80bd03c9023600392e7072646dc11086cb061e02348b14241a3c2139a116c141047e39b2007c00f0496090412b8e66801f08b4735800f1cdd096e829813f1ce908b6126814720990886003856d074637a4110869f03190886003856d07461b2c2a99272843b035410bce59036703540d99032829b04bc0a64209800e005c70441b99ebe051c7b141b3849640c2041cc21010607c2040c0811a2e1cfa045c5ff000d021e043808a8353040c386419d8b16143c46d41918466414a0b1c3a3042e044a0aec15d02c5020639f808111d505f60a38bf91e0d05de46284af016702cc27341098b6e16ec72f800305fa133206ac0d5028a095c72d40d584b63972065c0cb1cae051c81440cb801e093472c405180a23c12061c6530c92179c26b88108183380c78b81451e2502f62a18006815340ac72d813f2061022e045808880f30874110871080a337f409f8f068087051c6fe4035806a3f147e681451c6d00d601a814704ae38e201ace3304963f1a013c24b04ae030a00cc6c725ba255406a873e802f18640a180190a2e165c33c8437086a10f403480ab0a86005c07d80690cf217c451b8619050600dc08f8597002e060c97387cd043e013450c8a0d1416285450786751279006603486190286145c21b802725ce00d42cb8679003203ea01acf8f034100662b685970cf210dc21a86190be2193c01a86af0b8622ac00c811f015100d621a8543103d009e2b68679086e10d421e86190be23834951929914ee00dc2908543004e047c95686af103d009e0d980178d4e207a00acb7f0be2009c0608017002a46dc38b8108802b00d42658014806b010c0134015804e005c0c881a90ada030430c80350ca6167c21487e10a860824254805102ee0e9c39f801480a310a40ce8051019500d60138017032206a42f880c10cf218642f285eb006a4b9c0be8193017a01e407d417d8862139a03cc56d006e047c0c18b15041212a40ec4035806a05f488f807923f506a606080270cf218642f884fb0eae091494c4017804e150c28e8517099617c40608679032646cc39f80170111010e2a18244802f49cc0c9822f035217c401380c10cf2064c279824509ce0e7c8d98b3109b642140b49359018a4af436385210dda06f44a981a3020200140dc83ab059e090c1488005002e0a2ca1b92b31345005e406825f1bf238d47198e291c4e010c116801684bf051447841918872139a026c82d028a36f2013c027018201a402640bd8d4646cc1eb80bc826b194427d92f4818303045bf82bc820f32ec66e8b6113f630f418d815f2891030606086190be2029c2738437176e04d47ed40c18c3217c41a780a70326139c21b8ccf000a2d8428b8543197627ec0bb815f07ee1d84083825f19ba19dc06086c7126e02740c8425f8d6e4d6212dc147207109660fc873e801f11a4007425788de003a127c4df001d093623b800e80df01bc007406d80da003a125c47b001d090623a800e847f11ac007423b89c6003a119c451001d08c62a88570845f15448b042298aa242fa044c5630111089e2488088844715e404442218ae6022210ec5770111085e2b480888427159404441cf8d4a02220d3c6a304ed06863518458833f1844007419b8d3e3eca077c0ef001d03fe00286a301fd05ee2d080fa82f30784230413d819e38e41298eb481ff06bc222409d8d4605f440a407383c24a3a00ac1a10111001e0038015181101360038b00802b001c5028007000a0a2c18e801519ae2aac0948b68804f001c66f4015854a001e003813d009a05ec3f6876b004e0052026c00f004e334403980070c2e13c2013c0ff00e6009c02693cc80e7001c04e8073004e225c0028c3f05162bdc24f8c0081a30ea40518950814b13f4044409d80e603fc0138897000a027421b824304a2098c068812522160a2a039cc8b00e62b7200ac0ff000a05e2003c02702f61fb43b5800701fe001456580a515ed001e013819f01fe001c44b8015000a069c121819b118e2284754892a83370e1c07f8007000a06340cd41a7870e0e8418780050c7e066c321864f059a18a432f419f870e253a0bccacb014b05e4145409d814a096441788550139062e2f68088821b173407d40d18ad64e2c1df404b839e0222023c07518d1007e00f83a3061e0b348dd85910d4e0f6437f818d0f3a018c16d8047033e10148de91e30316) (ReplayFast.packedGroup 6 0x3ed472d80e7012202246e280050d36034c7ec800d031e1c1a006c0070d36180402980891e1600f402f80911b8a01b460d844508160384089900700e2071c11586e91f16041400640d38c3616a44198edb10c902a604885470a4a3ed40448f0b1cb602a429d8f4b275642743778188812302448c5811b000e0004048918b206202f428680891e1601b428e80d30d361a5c72d803d01c6081c10f81ad021e08cc4f989b301ca3e2c08281390e160ad489686fd0dde03d47a58bd301b6065207ac001043e4c346f1928b1b8a01b400280f4821f000410f930d035a378c9458f0b007a02f4286800500da37140728f8b020a04e438582b5225a1bbc40b8f4b01eb07d4a4888ad037640441d4823528723f62072cdc50386044a071c0010122462c81880bd00da3ed407181ad06a608cc1a540e39cb63ed407380891e1600f4286806d01c63e2c082870c81c701b405e8fb50112143472d80e71e1600f40fd81a91e95034e048918b01a50246048808b012a034e06a90308123001c05e80890316209c4754089812240e4044852101c9022604890390112371400280d30a8e14bc07180e5a056050472d40e392da175408a808e81a7462c0444091800e02242ff918a811300146e2903101aa046c037c96d01221752036c0051b8a396c036824900de022446280a912da17540d98091800e1a5c2d1818281130004037800501c63ed403682491626151c10f928b0a3206fc12c808880df001c00280e31f6a01b41248b131b8a02f406981cd00de1a6c089406f9cb614cc0d9406d800e00040718fb503ea03946f1928b0f1e3b143a69011017a034c0d6867b1cb601b40378dc50a6214ec05481b30d3603d421f818f012207b40cb86f51fb209ec80340f5800e039429d8e5b0c0206ca072c001000e038c7da81f51cb637140b98941005600cc08e832d0cfa03ec2a3821f2516117c0d989270369038e72d8181133a1b9478540d38002001472d821f029e3ed40c08f0a812f001c07785f10d3e066c54f813f1f61025605e87cc80f700041d48094803f327400f828a80f3001c8c4823303363f1a03bc007000201e4610800500ee2e7c247838b193a083c000814f145a20fa03bc001000e01e4041821f00f601dc1c58ba080ef00040038601043e020c002814f1f6e099477480a7025201dc0a181d680f7001c3008987106a0e2c0a18fb7014e276a03cc07913b900a63b5802880f3000464e8c210416001411d86e720ea0ebc3e8876b1dae2c62014c5c51939005e1c580068003001c1c98017000e1b2c00092b50c0208ec6684017800e005c3658001256a1804002897b029e00a4785406b849a0532014c029002e0d82030c6051dc500a60148061178e05a41ff4061800e139c03084a7246612a40c980170cfa46dc0d28f2d00d6168c45880fb1b5a01e2035c017000200740d1806a80f3005c002800100d6168c0698ef5143901ae00b8005000200740a9806a80c3001c365916300c22bda03acfd71faa04fc71e4029800e07bc03c8029000219dc36592a90476025c03d9163040e01d42c9815d0fa20c040718ca4812f001c01492bd047601e400b81ef000a0004094820d029e3ba41b0811080f7001c33b92a912cd01e602580171545012e89480068053001c95e860119a1005e00383a3002e01d449b86cb0d4614fc57b401f80523ff200bc079040e000407280170096025c03d801f15c901ee00380010e5631da025c0e50096001c03d89fd16861c8448089cc80f7007c4b5404b8096302c003801700f2081c395800703de0c7400086cb194a0534923807a81cb2fec03c820701ca272400f8af481cb001c0f78001193a1b2c0a680e500f5025e00381ef0d9604bc0a6886300f700240b14017800e142c03d80170097274c00f8b02802f001c03d80170c02001c00081ef0d962ef465292d1009501ee003801700f601e41038001012e03cc97380f5193a328c303823b207503d60f780a10fa2163466840f38c02001a04bc007002e18044fe4017800e005c1d180971bd215bc56e40e583de001400080290e0a327203dc07904324212016c515005901e600380790d961e9497383a30806102417880050002360495a8601087e01ea03cc0070ade0e8c36584090806001400080790d46073c0d2920b0e06256c0ee808d9df61cb203cc007021e1b2c3d292e70002151c33d8005074615bc97d840308120bc407281fd011a08a449f807881cb15bc1d18005000207740f192d2811b001c365840303fa071408f81cb0bdd01ee8c589810235007e00386cb003e063a030c007255218047c9404784762402014c07b0515005e003864324e5000600383930001002e00b80068003018411080bd0002011c01489c1000e018428b80010442011c01480531ffe03d41ff83d10a3a02ac21b8b31011a1a5c0ad800b0d960f0c09b4047800e018428e83a101ca37a2000c007017a08843658001074203940de804722c503960d38006801745a40034001800e018400580bd048a063400a851d0a42088428683d906c2139c0c991b3246603cc86d8001153e094c7554001a1b600046fe8def0da2384a000cb81179e01c437486eb0f261bdc0728f0700023c246a387f1045e3b62072cbc312363a7c7608ec3045e1fc2046c00700c202f493480d525fe085a005c0bd00c2088400580e50332)))) (q (q (ReplayFast.packedGroup 6 0x17e02380f3038a001405e81a5005a047406286a706d6017c03980790e320a3c05a80d904ca08dc0bc80d505b901e60e282ab045e036c23080ac80e7011c07980bd005a0d1202fc04701e609741a24057808e03cc30380a70291011e023814d00fa017c02389fb00ae26341db81271396259c05181fc808f01cc5d8807300ae01f40238bb680e701cc02b866f076e042c668407382c2015c03e80470111017e2a380570d6e01f400280bd00be2634083804713e1017e02b805f017a1adc054405f800a01f486d85d500be02f402b86b71325015e02b80bb00f201cc04f800c80e702f411d8cae80af02ec0d6819b00fa034405d8103001a02cc0cd86a300fa0014087825900e6032c02b8104821f06b40cd86a3000a036410182fb02f20a8c065805901fd0416006819b0d46001412c80730196010c00e80ff00a6121411481d912f5040e04f80ba816702ec10085468133139c3a240798a4a02ec0e285f1035a066c059807d013201e4068c26503f2091a04cc5250a8e03442868099016608cc03e91891e92041478381031cb200f40c486eb22963d5c09c41058a4a02ec03e9189038a1a8c002806f013e046a068c0bb00fa14948c480b3046607142f880990a8e3d240af80d100f208445d840d1922a3964006811b0a4205f205dc0b3013201f466c8a01042202ec292823319b208ec006941d122a3eca05dca01013224d466c8cb9047602f405d8ca4814702f402280a2818b3364273823b0019028e03e80050ade034405181f704ca12dc92d8edb003a1754424828d04c60a8a059c07d016627ea03bcc9d15c608ec00684e7031e01da059c09900fa02cc05e8cbb00fa333c5db821102be08ec7948915001902ce04c807d194a001466787a116c1026604c8185029a043c00280bd02e6058409b823b025e00342738273049a086204cc0990299027e11b8193035a066c03e8246813304cc292807d02be02640cd81ad23123d241198121001a064c11b82468133057c2928105046646247a4407d99160d34045811d0d5e1ab4106807d017a026405184b504b6027c47485210b4a098c937409f811601f41068099038a08dc8818176813302f41a6808b023a1abc3568005013208dc059891501fa096c2f1826d0559026605e808b013e02640cf80db02ba06fc1778dcb0bd1027e1a6808b023a031480d8521025501f6106834d01160474002827509b601f42a3809f018a406c2ea812b8256026204fc4db069a022c08e8005013e3b6c9f282a90baa0264143812a813f136c1a6808b023a1a9c1b1809f0132003c0ae82ef0a5e070415440998116001415582ad0506026203ec34d0116047435786ad014623a4991841500fa1d541314275841a0d34045811d0d5a001400681f7001a08dc106834d0116047435786ad000a03f448a82ab055a0a0c2a540fd81fa0572106ccd10476022c106800512f609d2106c00d0326071405e935882ef0d34045811d0d5a48cc0028915106603443f085d5017a05dc10641f7922a034605185df03ee034213ac00504e7054c0a781fd1dd109c611d8ada84df139c390800c8333066466c426ba05a40a40a28e568333181c66a41218476066207dc121023e03ea074c00501d101de03b8a82805b03cc128802c84b70d340459298845b03cc1d9408382ca0a8a040c081045a096a040ce6920a20514825405780ae03fa000c001010500660008080800f006400341078002041a042c085000d080e101800682b3056400340f181e2001a133c001069509960008de284c7000414041a1800206820a4c149000d07ce00081f282570004095425f8fae001a12cc0010b62001a129c001080d093649b8006849300043e2424780021d0a122c00106a508e60008321000d04c60988006846b21dc003422f80021eca115c00115a1050e0a180068443000424c421f80024c3210cc001159d085e000835e841f00042c2420d8b9e001a105c001153507f6000895283f7000484041f58566001a0f8c00121cd04b6000812c83df00043174025800200920f6c0010919079647b800683c700044a641dd80023c3a0ebd2dd000d073600091ea8397382c00341c5a57a001a0e1c001251506fe0008d6c836b21a400341b380020eaa0d6c6c7000d06a634c8006834f19f400341a58cf6001a0cdc677000d06660008c34832f000461f419580022e1a0c2c001184d05ce0008c2082d300041e9416380020f3a0b0c00118650576000831682b700041e641538002087a0a6c0011361050600089ae826f0004597413380022e12094c69f000d04763508006822300045c1410f8002310a082c001189103d60008c3a81cb1a6c00340e38d3a001a070d0051f9a3d8c1cd9046817702ec83a40c1800e0034701869f1e2e03040a088371e21036e000838c81a7034c03b8a3a81a72e440578aba815300041234091800e003434f8e748113000461e406d800226d2006c001001a087c00680891e16396c01e80071cb606b46e2806d01221a6c0c281611d8902460038e5b257a2e240d9405fa316046a006cfb5001a017c000800500da0a2c0448f0b012207c4099903912a6029c26780691279017e00380010c02254a006cfb501123c2c0368e5b001a3b14073803d115201c2006cfb51cb6039c0448f0b007a02a404885470a4a01b400681b30a7623bc7a5400d800e) (q (ReplayFast.packedGroup 6 0xfc020c0bd015100fe4c1930f007e03d40888ea102be050201fc0bd11d602941098bfb261e0cc40b1850d19b219b445186bd100620243b5879104d203e402783df00920494076873d0a463a8401c863d106e262c7aa80271ea500f618d8803100a20243b587750f220cd49de90f0800706a4001403b8522000a01cc129000500ae0718002802f022c00b401f8182006e00d82570496380200dce05028e3c5200bc1530036005c0088c8a802f000c0718017031d006e0088af6802f000c0e18265002e0d34351864b034245749a6841b24ad004612f8002801f06e470e400d802e000a004c0030252003c0404003801207140798003002200ac00e922a800700fc01c801100563b6c00d8009003e001402083cb02ae037402385d50d86010c041800d049e007c0018009035a069c15182151286473486d803d0075010e0208009002206b400f81a7008600fc00d815700563b6c21f81c5000a4f9414e8045013608f2023c02b0a8e0024008802b003e069c351804106d205ac0988edb0a5a05ea021c02b0a8d0106004801f007e06d44308374807f00ac004857b0a8d00f6031801f069e00fc01e81e703d23c7201fc01f069e3cfc7bd900b05d20e1201ec2e123ad00ee00f834f1e523e9c6898f6880730044015801d087e00240d686a303fe068c0c78af6805f07fc114402b8036002400f8005017a03c200dc011003600bc01581e5088900ae02580088023004405e802b03ca0042015c009035a1a8c00f800503ea016a008c009038a06b400f85470046011c08d857b02ca13bc07b8011052607d422782488023151c00f8879002248ac1ba40118012151c00f88790046046c27383290af613bc07b8165008e081c0088125000a00ac16b81d912ba07f412a844e805700242a3801f10f2008c08d857b09de03dc0c984e7008e081c0088125035a1a8c002802b03b6089c110822903b100ae2a3801f10f2008c9b0922b2771008e29985468023151c008853300a100460048547038a14cc0798005029e00240d686a30132011c0c782488013002400f8289011623cc37d80110e72024c06186148023007c0048289011623cc0c6801103e2008a008c01f000a03240b780108047007c0d3837506ee02c44cd81ba8027061412281e311e900460a1805a8013002402b80bd000a008c6fe803b00ae14cc0088057017a004c08d821d005616a400e40138012007c0118dfd00ae0d3c48a84e71c5a004c72b84a90a6e37bc36e8e128027002402b89151c5a08dc01184e7106603f472780ed099a397c16f8e59098a00e40088525047e39741498003002607747a28e5503d6374a01cc0230022015c05e801f0d1600ac48a81d901ee4212015c0050236087430d85a900b23b6c1ce826c8047015c00f8011017a001477d91bf00aa00ac0b68847109a08140b440118012007c00280231cb200e40ac8e5d043a1ab4357823f122a139c0848e571c5a099c254801100fe077a01cc009004639640aa818d00ae02f400280e50072053c96d806f0236011c27382370326063c15c80fd099a05a47258e4f1cbe395407684c503d62a6201dc14b0c6208ec72f82c1001900e60048dfd01ca06340118057017a001407980390132063c01d8ab500ee04bc4b4403b8046002401d82a3045e004a01dc0091c7a012414b8e4f0276392c16c8cf68073015c05e80c6804714cc02b400980ae14cc0048057000a017c01e8023001a087408d806f0085008e00f803b008200fc01e8039001202f400284e7004612a42538b811d6e48cc96d82e50ba9008e00480bd000a09ac028807500ba039407992db10d605c4011405f80ae02f400f800500be04fc0a38145001a2454030806702fe06040388f4704d601440b780e5029e139c02b80bd03a603a4108822a80e3245429b8009000a436c037817480cf24540048005012e3edc037853721b5018602b800900be04fc0a28147001a2454273806700e21bac37b86e9225a018429b80051e523d347a3806f09523b3448d8e9680cf2f3c07384a9012d018605e8525003e0d3c002945119de059c04b8ee902024d9202fc0570a4a007c1a785371e92017c48a8fb301ce33bc0bf8d0080bf007c7a480090a4a0d3c002800d043a046c075806f1e0e05f4a2a405d9d7e04fc760405780ae08ec4c9800c80af015c02e819901e605241ea9035028a397a02bc01f000a23ac06681cf00b501360268060808f046c48a8096803f18f400f8525008e03cc02b85970b56017c5bf854680bf011c07980570b2e16ac00f85250f9a011c079821c80af011c02b825d01e6019c10e823700bd019e023805704ba007c29280f30436119406d82aa80af011c0798da320e20d1200fc047003e061402b8da300e5017e07e88b480af011c12e822b003f011c07980570b2e16ac00f8a63041214841378f4d02323c3200fc05f00ae151c02380f3046a165c2d584271b46094412180bf0d5e1ab43538069069a07140028151246608b40e4818301f60c6400f823b001a064c2548915039a3bd40968067033a258a00fc28b003e4b8c4c5405f80ae011c07981c500d22c0a02bc04700ae32ec039824304ba017c560800525c60a2a02fc04701e6071457f4057808e03cc0e2805700be2e9c03c8cb280fb1f44948862b20e901e602380f3038a029c11d800d20e208dc5e3828d2885) (ReplayFast.packedGroup 5 0x42e4114400f8ade0124259400b800607fc00686a3035a066c11b8201005e007407d8597048d001e0018547000e139c2bd8201001615bc007802f00660bd4120400f8006151c00384e7001615bc100857b09de03dc48a800503b20234120400b8006151c00389150a66082c07740078006001c2a340098006008a003c5330011000e00c80f300061a8c0158025000a00ec00381b3037a139c0a9800d017a18f4009819b004e074401a8009001600540078043131500ee001802502a6003405e863d0026066c00286a3004e00640e892a3286e00ec00a929480270094001819b000a1a8c00680bd004e00640e8803f02a6004c531806909ce07cc01a40138006009401f8153001a066c00286a3017a009c0e8802b000e06cc0de84e7006a000c351802b004a001401f8007036606f4273819b001a02f401381d10026002c133823b0321001e001800d0032009c0cd802b1aaa09749b481cb000e194440a851d010e088c2aa400b80060094006819b000a1a8c05e80270032074405382670b2e4a8c005803b0b5d009600c80030d4600ac6ca80f30cce0104138802480872b9c0af896480830064001800d0d4600ac6ca80f30cce02f45cb896102be2b62012c0190006001400686a301e6009405e819b27ee009c0e88f5d1ec6051470d403f81e6006200ac0390a420052013c00d01b2035c0ad81d6802b006c00a80ce8033003400c8027002e02f49fb808b0a4200fc00a81b0807f02f400693f7004e010404580190a42005c00d89fc8033009c001800d0d46066c01580bd011601045eb8193003200fc052818b047206dc2ec8182807f000c0138005001a022c0208bd709ce0ca400b80ef0d46066c05e803f026a04341054041800600ac05e84d5010900fe3299467235d009e01c803f004e000c02084e70ada003405e863d23120014351819b0056037c0d7851700ca110c04e899900a6080c03d81fb02ba006c12989230e420384048404180060034351819b0056009c0c785170872070404e82a70406085c123403f801a00e405e863d2312054c0138521007e005459881fd027900fe0a9820b0069009e05e9189004e0022003c003033600ac00680bd0032081400340278006003426582370c260962012c66709cd000e0068041000602f44c94003817a000c01f88eb039e011c31e803902c600242908027004a08ec0214049838e044a023c00503c234fa013c0a50426148c04a801b804e006c05b4043a086411c0a28e64804f00d441c8027019d00fe10780bd196200fc5fd80bd000a33641458043008e0494130404783561da48319212808702f428e851709964d6427680b8807f))) (q (ReplayFast.packedGroup 4 0x2c0698b9e8017028403e4009800600240b9831b1ffa109c11581cb032d0026001800900524372004d0dd0ede1f543b4906306363ff4000800912063362004c21100d641d2003c4dd1de5000600185470402000c00580050a8e001c000800f087e08c400880ab001a42e46b784e702a6053c004801b009a2522008c6a3035a01148304001800606b4006800b03fe151c1128201280600c40cd811f0d46001c00e808f102a03ec2d385330af6061c0a98427054e059401a92af0001003e0018547000a002c003800d035a18f41108011001e0e0429980030016054c002814f0031003e00185470a66003a008c6a3035a129c089400f8006002c002814f12f6007a005c003000e151c00686a3035a066c0058201001e4e3407f802d002615ec2be8537002a005c29f923306d6004401083b302460754123872d046e496a010c003000e002c2a3800f271a005400b81ad001a066c07f80050d46292429b8533005a0cbc08a81d90952006600d896a802f000c006819b0041005600185470a6e14cc006819b000e002c007938d01fe00142b784e70e5e4ddc12e801b12c1004e00285050a0e045c10f8036801f07e41328017001a06b40cd82468017000c2a382010006151c003800b001a001435181ad0336004c00781af05e9004e00181ff000e) (q (ReplayFast.packedGroup 2 0x273c057814f02a623240f7800680170004036400993fa0006002800d00060024145812f000232ac001800b051600240978173002200f4875400b80060a2c004812f000207b2004c98300160024006819480170024005800e8023000c5d0400f801a2eca005c00900060034005878b01422e82005c003001a) (ReplayFast.packedGroup 0 0x7200044b5800900160004002800313ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37004 : (runProg 6 (evenMask 217) (s37004,get4 s37004 0) p37004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h93 h100 h108 h111 h112 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s37004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7613,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R Z4893 u50 50) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1654,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z1654,Z1654⟩,⟨(R u84 Z2707 84),(R Z6741 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4228 u22 22) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z5015 u50 50),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3056 121),Z6889,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z387,(R Z4562 u112 112),Z387,Z387⟩,⟨Z1177,(R (R (R Z5308 u22 22) u53 53) u117 117),Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R Z6000 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7123,Z3384,Z3384⟩⟩,⟨⟨Z557,(R Z4798 u76 76),Z557,Z557⟩,⟨Z1421,Z5435,Z1421,Z1421⟩,⟨(R (R u111 Z2449 111) u112 112),Z6360,(R (R u111 Z2449 111) u112 112),(R (R u111 Z2449 111) u112 112)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3994 u76 76) u93 93),(R Z7733 u28 28),(R u65 Z23 65)⟩,⟨(R Z808 u112 112),Z4937,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1703 65),(R (R Z5613 u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2884 56),(R Z6772 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z292,(R Z4292 u50 50),Z292,Z292⟩,⟨(R u84 Z1014 84),(R Z5042 u50 50),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1954,(R Z5773 u112 112),Z1954,Z1954⟩,⟨Z3119,Z6923,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z431 65),(R Z4667 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R Z5338 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2177 108),Z6068,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3434,Z7181,Z3434,Z3434⟩⟩,⟨⟨Z632,(R (R (R Z4820 u50 50) u76 76) u93 93),Z632,Z632⟩,⟨(R u126 Z1541 126),(R (R Z5469 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,(R Z7413 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4030 u76 76),Z7771,(R u1 Z39 1)⟩,⟨Z859,(R (R Z4962 u53 53) u117 117),Z859,Z859⟩,⟨(R Z1760 u100 100),(R Z5641 u50 50),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2953 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4387 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z5217 u22 22),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5821 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u111 Z3254 111),(R Z6994 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z476,(R Z4736 u76 76),Z476,Z476⟩,⟨Z1328,Z5374,Z1328,Z1328⟩,⟨(R u111 Z2233 111),(R Z6196 u28 28),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3472,Z7241,Z3472,Z3472⟩⟩,⟨⟨Z680,(R (R (R Z4842 u76 76) u100 100) u112 112),Z680,Z680⟩,⟨Z1585,Z5501,Z1585,Z1585⟩,⟨Z2632,(R Z6536 u28 28),Z2632,Z2632⟩,⟨Z3719,Z7467,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z4984 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u100 100),(R (R (R Z5683 u53 53) u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3018,(R Z6848 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5271 u22 22) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3333,Z7063,Z3333,Z3333⟩⟩,⟨⟨Z509,(R (R (R Z4773 u22 22) u38 38) u76 76),Z509,Z509⟩,⟨Z1373,(R Z5403 u50 50),Z1373,Z1373⟩,⟨(R u111 Z2336 111),Z6276,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3546,Z7278,Z3546,Z3546⟩⟩,⟨⟨Z703,(R Z4867 u76 76),Z703,Z703⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5531 u93 93) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,⟨Z3831,Z7547,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R Z7650 u28 28),(R u1 Z10 1)⟩,⟨Z768,(R Z4921 u22 22),Z768,Z768⟩,⟨Z1658,(R (R (R Z5582 u53 53) u93 93) u117 117),Z1658,Z1658⟩,⟨(R u56 Z2832 56),(R Z6749 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4251 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),Z5021,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5737 u38 38) u112 112),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z3060 121),Z6893,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4594 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),Z5314,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),(R Z6012 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,(R Z7131 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z603,(R Z4805 u76 76),Z603,Z603⟩,⟨Z1427,Z5441,Z1427,Z1427⟩,⟨(R u111 Z2453 111),Z6384,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3614,(R Z7355 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3999 u76 76),(R Z7741 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4944,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R Z5625 u112 112),Z1714,Z1714⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6781 u68 68),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5049,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1963,(R (R Z5784 u53 53) u117 117),Z1963,Z1963⟩,⟨(R u126 Z3198 126),Z6934,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z452,(R Z4687 u50 50),Z452,Z452⟩,⟨(R u121 Z1271 121),Z5342,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6100,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3443,(R Z7192 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4826 u76 76) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),(R Z5481 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2602,Z6468,Z2602,Z2602⟩,⟨Z3658,Z7437,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4043 u76 76),Z7796,(R u1 Z43 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4967 u93 93) u100 100),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1765,Z5646,Z1765,Z1765⟩,⟨(R u121 Z2957 121),(R Z6817 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4406 u53 53) u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R (R (R Z5229 u22 22) u50 50) u93 93),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R Z5828 u53 53) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3294 126),Z7017,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z486,(R (R Z4740 u38 38) u76 76),Z486,Z486⟩,⟨Z1338,(R (R Z5378 u53 53) u117 117),Z1338,Z1338⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6212,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3493,(R Z7250 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z687,(R (R (R Z4852 u38 38) u76 76) u112 112),Z687,Z687⟩,⟨Z1597,(R Z5511 u93 93),Z1597,Z1597⟩,⟨Z2642,(R Z6568 u28 28),Z2642,Z2642⟩,⟨Z3737,Z7473,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4989,Z909,Z909⟩,⟨Z1819,(R (R Z5693 u50 50) u100 100),Z1819,Z1819⟩,⟨(R u57 Z3022 57),(R Z6858 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4478 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5279 u22 22) u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5956 u68 68),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z518,(R (R Z4779 u22 22) u76 76),Z518,Z518⟩,⟨Z1378,(R (R Z5413 u53 53) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2384 126),Z6300,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3563,(R Z7297 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4877 u50 50) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R (R (R Z5547 u53 53) u93 93) u117 117),Z1637,Z1637⟩,⟨Z2662,(R Z6714 u68 68),Z2662,Z2662⟩,⟨Z3854,Z7581,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3947 u112 112),(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨Z777,(R (R Z4926 u22 22) u38 38),Z777,Z777⟩,⟨(R u1 Z1672 1),(R Z5590 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6753 u68 68),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4267 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z998 84),Z5031,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R Z5746 u38 38),Z1902,Z1902⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6899,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4634 u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),(R Z5320 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6032,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3417,Z7147,Z3417,Z3417⟩⟩,⟨⟨Z615,(R Z4811 u76 76),Z615,Z615⟩,⟨(R u84 Z1435 84),(R Z5454 u38 38),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z6410 u28 28),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3619,Z7372,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4006 u38 38) u76 76),(R Z7749 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4948 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5631,Z1743,Z1743⟩,⟨(R u57 Z2940 57),(R Z6785 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4342 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1044 u22 22),(R Z5200 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1973 u118 118),(R (R (R Z5798 u53 53) u112 112) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3206 126),Z6940,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z457,Z4704,Z457,Z457⟩,⟨Z1288,(R (R Z5348 u53 53) u117 117),Z1288,Z1288⟩,⟨(R u108 Z2219 108),Z6138,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3451,Z7200,Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R Z4832 u50 50) u76 76),Z654,Z654⟩,⟨Z1555,(R (R Z5488 u50 50) u112 112),Z1555,Z1555⟩,⟨(R Z2611 u118 118),Z6492,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3670,(R Z7445 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4056 u22 22),Z7810,(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,(R (R (R Z5657 u38 38) u50 50) u100 100),Z1773,Z1773⟩,⟨(R u121 Z2961 121),(R Z6832 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4415 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5243 u22 22) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R (R (R Z5839 u50 50) u53 53) u112 112) u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3318,Z7048,Z3318,Z3318⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4744 u76 76) u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1353,(R Z5390 u112 112),Z1353,Z1353⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩,⟨⟨Z692,(R (R Z4857 u38 38) u76 76),Z692,Z692⟩,⟨(R Z1602 u93 93),(R Z5516 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2646,Z6584,Z2646,Z2646⟩,⟨Z3759,(R Z7491 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4199 u22 22) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z930,(R (R Z4996 u50 50) u100 100),Z930,Z930⟩,⟨Z1825,(R (R (R Z5703 u53 53) u100 100) u117 117),Z1825,Z1825⟩,⟨(R u57 Z3032 57),(R Z6868 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4494 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5290 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5972 u68 68),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4785 u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1386,(R Z5421 u93 93),Z1386,Z1386⟩,⟨(R Z2396 u112 112),Z6316,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3570,Z7305,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4883 u50 50) u76 76) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R (R Z5560 u50 50) u93 93),Z1641,Z1641⟩,⟨Z2666,(R Z6724 u68 68),Z2666,Z2666⟩,⟨Z3861,(R Z7591 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3983 u22 22) u76 76),Z7707,(R u65 Z19 65)⟩,⟨Z798,(R (R Z4930 u22 22) u112 112),Z798,Z798⟩,⟨(R u65 Z1695 65),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2877 u117 117),(R Z6758 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z288,Z4275,Z288,Z288⟩,⟨(R u84 Z1005 84),(R Z5037 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1922 u117 117),(R (R Z5764 u53 53) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u108 Z3107 108),Z6910,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4652 u50 50) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5330 u93 93),Z1235,Z1235⟩,⟨(R u108 Z2166 108),Z6052,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3427,Z7166,Z3427,Z3427⟩⟩,⟨⟨Z623,(R (R (R Z4815 u38 38) u76 76) u93 93),Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5462 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6424,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4021 u76 76) u112 112),(R Z7761 u28 28),Z35⟩,⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5636 u112 112),Z1756,Z1756⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6791 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4371 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),(R (R Z5211 u22 22) u38 38),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R Z5806 u50 50),Z1977,Z1977⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6961 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4719 u53 53) u117 117),Z462,Z462⟩,⟨Z1317,(R (R (R Z5359 u53 53) u100 100) u117 117),Z1317,Z1317⟩,⟨(R u108 Z2223 108),Z6180,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4837 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1564,Z1564⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,⟨Z3710,(R Z7452 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R Z4980 u38 38),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z5664 u100 100),Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4430,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5259 u22 22) u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R (R Z5849 u53 53) u112 112) u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3322,(R Z7058 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z496,(R Z4749 u76 76),Z496,Z496⟩,⟨(R Z1364 u28 28),Z5395,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6256 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩,⟨⟨Z699,(R (R Z4862 u50 50) u76 76),Z699,Z699⟩,⟨Z1606,(R (R Z5522 u93 93) u100 100),Z1606,Z1606⟩,⟨Z2652,Z6632,Z2652,Z2652⟩,⟨Z3764,(R Z7526 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4212 u22 22) u38 38),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z941 u20 20),(R Z5007 u38 38),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,(R (R Z5719 u38 38) u50 50),Z1834,Z1834⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4510 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5301 u22 22) u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5988 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,(R Z7097 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z545,(R (R Z4792 u76 76) u112 112),Z545,Z545⟩,⟨Z1390,(R (R (R Z5427 u53 53) u93 93) u117 117),Z1390,Z1390⟩,⟨(R u111 Z2443 111),Z6332,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3589,Z7332,Z3589,Z3589⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4888 u76 76) u112 112),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1650,(R Z5565 u93 93),Z1650,Z1650⟩,⟨(R u56 Z2683 56),(R Z6733 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3866,Z7598,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z7616,(R u1 Z5 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z4896 u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1655,(R (R Z5575 u50 50) u93 93),Z1655,Z1655⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6743 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),Z5016,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1882,(R Z5730 u38 38),Z1882,Z1882⟩,⟨(R u121 Z3057 121),Z6890,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4570,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R (R Z5309 u22 22) u53 53) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z6002 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,(R Z7128 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4799 u76 76) u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5436 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u111 Z2450 111) u112 112),Z6368,(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩,⟨Z3609,Z7338,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3995 u76 76) u93 93),(R Z7734 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4938 u93 93),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2885 56),(R Z6774 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z293,Z4294,Z293,Z293⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1955,(R Z5774 u50 50),Z1955,Z1955⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6925,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4678 u50 50) u53 53) u117 117),Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5339 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6076,Z2187,Z2187⟩,⟨Z3437,Z7183,Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1542 126),Z5472,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2589,(R Z6456 u28 28),Z2589,Z2589⟩,⟨Z3651,Z7416,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4034 u53 53) u76 76) u117 117),Z7777,(R u1 Z40 1)⟩,⟨Z864,Z4964,Z864,Z864⟩,⟨(R Z1761 u100 100),(R Z5642 u50 50),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2954 121),(R Z6810 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4390 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R (R Z5218 u22 22) u53 53) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5823 u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u111 Z3257 111),(R Z6995 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z483,(R (R Z4737 u76 76) u93 93),Z483,Z483⟩,⟨Z1331,(R Z5375 u112 112),Z1331,Z1331⟩,⟨(R u108 Z2271 108),Z6200,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3488,Z7243,Z3488,Z3488⟩⟩,⟨⟨Z681,(R (R (R Z4843 u50 50) u76 76) u100 100),Z681,Z681⟩,⟨Z1586,(R (R Z5505 u53 53) u117 117),Z1586,Z1586⟩,⟨Z2633,(R Z6544 u28 28),Z2633,Z2633⟩,⟨Z3722,Z7468,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R Z4985 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1815 u100 100),(R Z5685 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3019 57),(R Z6849 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4455 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5272 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),(R (R Z5864 u53 53) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3337,Z7066,Z3337,Z3337⟩⟩,⟨⟨Z514,(R (R Z4774 u22 22) u76 76),Z514,Z514⟩,⟨Z1374,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1374,Z1374⟩,⟨Z2346,Z6288,Z2346,Z2346⟩,⟨Z3547,Z7285,Z3547,Z3547⟩⟩,⟨⟨Z704,(R Z4868 u76 76),Z704,Z704⟩,⟨Z1633,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z1633,Z1633⟩,⟨Z2659,Z6684,Z2659,Z2659⟩,⟨Z3833,Z7559,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3895 u76 76),(R Z7651 u28 28),(R u1 Z12 1)⟩,⟨Z770,(R Z4922 u22 22),Z770,Z770⟩,⟨Z1659,(R (R (R Z5583 u53 53) u93 93) u117 117),Z1659,Z1659⟩,⟨(R u56 Z2833 56),(R Z6750 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z5022 u112 112),Z958,Z958⟩,⟨(R Z1897 u53 53),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3069,Z6894,Z3069,Z3069⟩⟩,⟨⟨(R u1 Z398 1),(R Z4595 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5316 u38 38),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z6024 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,(R Z7132 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z605,(R (R Z4806 u76 76) u112 112),Z605,Z605⟩,⟨(R u84 Z1429 84),(R Z5446 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6400,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3615,(R Z7357 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4000 u76 76),(R Z7743 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4945 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u38 38),(R Z5626 u50 50),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6782 u68 68),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z298,(R Z4322 u100 100),Z298,Z298⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z5052 u53 53) u117 117),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1965,(R (R Z5785 u53 53) u117 117),Z1965,Z1965⟩,⟨(R u126 Z3199 126),(R Z6936 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z453,(R Z4692 u50 50),Z453,Z453⟩,⟨(R u121 Z1276 121),Z5344,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6120,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3445,Z7193,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R Z4828 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1547 u93 93),(R Z5482 u50 50),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2607 u118 118),Z6472,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3661,Z7439,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4044 u76 76),Z7798,(R u1 Z44 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z4969 u93 93),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1768,(R (R Z5648 u53 53) u117 117),Z1768,Z1768⟩,⟨(R u121 Z2958 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4407 u53 53) u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),Z1119,Z1119⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5833 u53 53) u117 117),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 Z3303 126),Z7041,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4741 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1339,Z5381,Z1339,Z1339⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6216,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3498,(R Z7252 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z689,(R (R (R Z4853 u38 38) u50 50) u76 76),Z689,Z689⟩,⟨Z1598,(R Z5513 u93 93),Z1598,Z1598⟩,⟨Z2643,Z6572,Z2643,Z2643⟩,⟨Z3741,Z7477,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z4990,Z910,Z910⟩,⟨Z1821,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),Z1821,Z1821⟩,⟨(R u57 Z3029 57),(R Z6861 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4482 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5285 u22 22) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5962 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩,⟨⟨Z519,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),Z519,Z519⟩,⟨Z1379,(R (R Z5414 u53 53) u117 117),Z1379,Z1379⟩,⟨(R u126 Z2391 126),Z6304,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7298,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R Z4878 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5549 u93 93),Z1638,Z1638⟩,⟨Z2663,(R Z6715 u68 68),Z2663,Z2663⟩,⟨Z3858,(R Z7588 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3975 u76 76),(R Z7696 u28 28),(R u1 Z16 1)⟩,⟨Z779,(R Z4927 u22 22),Z779,Z779⟩,⟨(R u65 Z1689 65),(R (R (R Z5594 u53 53) u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6754 u28 28) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4271 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1000 84),(R (R Z5032 u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1919,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1919,Z1919⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6900,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4635 u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5326,Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z6036,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,Z7153,Z3422,Z3422⟩⟩,⟨⟨Z618,(R Z4812 u76 76),Z618,Z618⟩,⟨(R u84 Z1438 84),(R Z5456 u38 38),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6412 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3620,Z7377,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4010 u76 76),(R Z7752 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4950,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5632 u50 50) u112 112),Z1744,Z1744⟩,⟨(R u57 Z2941 57),(R Z6786 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4343 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5202 u22 22) u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1974 u118 118),(R Z5801 u112 112),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3209 126),Z6941,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,(R (R Z4715 u53 53) u117 117),Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5350,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6168,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3452,Z7201,Z3452,Z3452⟩⟩,⟨⟨Z657,(R Z4833 u76 76),Z657,Z657⟩,⟨Z1556,(R (R (R Z5490 u53 53) u112 112) u117 117),Z1556,Z1556⟩,⟨(R Z2612 u118 118),(R Z6496 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3689,(R Z7446 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,Z7825,(R u65 Z68 65)⟩,⟨Z895,(R Z4977 u93 93),Z895,Z895⟩,⟨Z1787,(R (R Z5658 u38 38) u100 100),Z1787,Z1787⟩,⟨(R u121 Z2962 121),(R Z6834 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R (R Z5248 u22 22) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5841 u50 50) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7051,Z3319,Z3319⟩⟩,⟨⟨Z491,(R (R Z4745 u50 50) u76 76),Z491,Z491⟩,⟨Z1358,(R Z5391 u50 50),Z1358,Z1358⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6244,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3505,Z7260,Z3505,Z3505⟩⟩,⟨⟨Z693,(R (R Z4858 u38 38) u76 76),Z693,Z693⟩,⟨(R Z1603 u93 93),(R (R (R Z5517 u53 53) u93 93) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2647,Z6596,Z2647,Z2647⟩,⟨Z3760,Z7494,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4200 u22 22) u93 93),Z163,Z163⟩,⟨Z935,(R (R (R Z4998 u53 53) u100 100) u117 117),Z935,Z935⟩,⟨Z1828,(R (R (R Z5704 u53 53) u100 100) u117 117),Z1828,Z1828⟩,⟨(R u57 Z3033 57),(R Z6869 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4496 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5292 u22 22) u50 50) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5976 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z7080,Z3359,Z3359⟩⟩,⟨⟨(R Z541 u76 76),(R Z4786 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1387,(R Z5423 u93 93),Z1387,Z1387⟩,⟨(R u111 Z2438 111),Z6320,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3572,Z7320,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4884 u76 76) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,(R Z5561 u93 93),Z1642,Z1642⟩,⟨(R u56 Z2671 56),(R Z6726 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3862,(R Z7592 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u76 76),Z7713,(R u65 Z20 65)⟩,⟨(R Z805 u76 76),(R (R Z4931 u22 22) u50 50),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5606 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6759 u68 68),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z289,Z4276,Z289,Z289⟩,⟨(R u84 Z1007 84),(R (R (R Z5038 u53 53) u112 112) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u117 117),Z5766,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u108 Z3114 108),Z6912,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4654 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5332 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z6056,Z2171,Z2171⟩,⟨Z3428,Z7173,Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R Z4816 u76 76) u93 93),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z5465,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7401 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4022 u76 76) u112 112),(R Z7762 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R Z5637 u112 112),Z1757,Z1757⟩,⟨(R u121 Z2949 121),(R Z6792 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4375 u93 93) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5212 u22 22),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5807 u53 53) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6964,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z465,(R (R Z4720 u53 53) u117 117),Z465,Z465⟩,⟨Z1320,(R Z5361 u100 100),Z1320,Z1320⟩,⟨(R u108 Z2224 108),Z6184,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4838 u38 38) u76 76) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R Z5497 u50 50),Z1566,Z1566⟩,⟨Z2623,Z6516,Z2623,Z2623⟩,⟨Z3713,Z7461,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4071,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z902 84),Z4981,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1805,Z1805⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6843 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4434,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5261 u22 22) u38 38) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5855 u50 50),Z2030,Z2030⟩,⟨Z3325,Z7059,Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z4750 u76 76),Z499,Z499⟩,⟨Z1368,(R (R Z5397 u50 50) u112 112),Z1368,Z1368⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨Z3521,Z7272,Z3521,Z3521⟩⟩,⟨⟨Z700,(R Z4863 u76 76),Z700,Z700⟩,⟨Z1614,(R (R Z5524 u93 93) u100 100),Z1614,Z1614⟩,⟨Z2655,Z6636,Z2655,Z2655⟩,⟨Z3789,Z7532,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,(R Z4215 u22 22),Z194,Z194⟩,⟨(R Z942 u20 20),(R (R (R Z5008 u38 38) u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,(R Z5723 u38 38),Z1837,Z1837⟩,⟨(R u121 Z3047 121),Z6886,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4515 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,Z7102,Z3376,Z3376⟩⟩,⟨⟨Z547,(R (R Z4793 u50 50) u76 76),Z547,Z547⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R u111 Z2444 111),Z6348,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3591,(R Z7333 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4889 u50 50) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,(R (R (R (R Z5568 u53 53) u93 93) u112 112) u117 117),Z1651,Z1651⟩,⟨Z2694,(R Z6735 u68 68),Z2694,Z2694⟩,⟨Z3868,Z7604,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,Z7625,(R u1 Z6 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1656,(R (R Z5576 u50 50) u93 93),Z1656,Z1656⟩,⟨Z2825,(R Z6746 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4246 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5017 u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u38 38),(R (R (R Z5732 u38 38) u50 50) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3058 121),(R Z6891 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4575 u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1191 56),(R Z5312 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2123 121),(R Z6004 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z7129 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4800 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1424,(R Z5437 u50 50),Z1424,Z1424⟩,⟨(R (R u111 Z2451 111) u112 112),Z6376,(R (R u111 Z2451 111) u112 112),(R (R u111 Z2451 111) u112 112)⟩,⟨Z3611,Z7342,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u76 76) u93 93),(R Z7739 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4939,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1706,Z5616,Z1706,Z1706⟩,⟨(R u56 Z2888 56),(R Z6779 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z294,Z4307,Z294,Z294⟩,⟨(R u84 Z1018 84),(R Z5045 u50 50),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1957,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6927,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4679 u50 50) u53 53) u117 117),Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5340 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3439,Z7189,Z3439,Z3439⟩⟩,⟨⟨Z647,(R (R Z4824 u76 76) u93 93),Z647,Z647⟩,⟨(R u126 Z1544 126),Z5473,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2590,Z6460,Z2590,Z2590⟩,⟨Z3653,Z7418,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4041 u76 76),Z7780,(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4965,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1762 u100 100),(R (R Z5643 u53 53) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2955 121),(R Z6811 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4392 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5220 u22 22),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3259,(R Z6996 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z484,(R Z4738 u76 76),Z484,Z484⟩,⟨Z1336,(R Z5376 u50 50),Z1336,Z1336⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6202,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3489,(R Z7248 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z683,(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),Z683,Z683⟩,⟨Z1588,Z5508,Z1588,Z1588⟩,⟨Z2635,(R Z6552 u28 28),Z2635,Z2635⟩,⟨Z3733,Z7469,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4094 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4986,Z907,Z907⟩,⟨(R Z1816 u100 100),(R (R (R (R Z5689 u53 53) u100 100) u112 112) u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z3020 57),(R Z6851 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4456 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u38 38),Z5868,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩,⟨⟨Z515,(R (R (R Z4777 u22 22) u76 76) u112 112),Z515,Z515⟩,⟨Z1375,(R Z5407 u50 50),Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6292,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,Z7295,Z3548,Z3548⟩⟩,⟨⟨Z705,(R (R Z4869 u76 76) u112 112),Z705,Z705⟩,⟨Z1634,(R Z5543 u93 93),Z1634,Z1634⟩,⟨Z2660,Z6688,Z2660,Z2660⟩,⟨Z3837,(R Z7568 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3899,Z7680,(R u1 Z13 1)⟩,⟨Z771,(R (R Z4923 u22 22) u93 93),Z771,Z771⟩,⟨(R u1 Z1663 1),(R Z5586 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2842,(R Z6751 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨Z969,(R Z5029 u112 112),Z969,Z969⟩,⟨Z1898,(R (R Z5741 u38 38) u50 50),Z1898,Z1898⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4607 u53 53) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1213 84),Z5317,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R Z6028 u68 68),Z2136,Z2136⟩,⟨Z3413,(R Z7135 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z606,(R (R Z4807 u50 50) u76 76),Z606,Z606⟩,⟨(R u84 Z1431 84),(R (R (R Z5450 u53 53) u100 100) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6404,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3616,(R Z7360 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4002 u76 76) u100 100),(R Z7746 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4946 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5628 u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2897 56),(R (R Z6783 u28 28) u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R (R Z5197 u22 22) u38 38),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1968,(R Z5789 u112 112),Z1968,Z1968⟩,⟨(R u126 Z3202 126),Z6937,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z455,(R (R Z4695 u53 53) u117 117),Z455,Z455⟩,⟨(R u121 Z1277 121),(R Z5345 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6124,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3446,Z7195,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4829 u76 76),Z652,Z652⟩,⟨Z1553,(R (R Z5484 u53 53) u117 117),Z1553,Z1553⟩,⟨(R Z2608 u118 118),Z6476,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3663,Z7442,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u76 76),Z7801,(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R Z4971 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1770,(R (R Z5649 u53 53) u117 117),Z1770,Z1770⟩,⟨(R u121 Z2959 121),(R Z6822 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4408 u53 53) u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R (R Z5240 u22 22) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2013 71),(R (R Z5834 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z7043 u28 28),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4742 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1340,Z5382,Z1340,Z1340⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6232,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3500,(R Z7255 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z690,(R (R Z4854 u38 38) u76 76),Z690,Z690⟩,⟨(R Z1600 u93 93),(R (R Z5514 u93 93) u112 112),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2644,Z6576,Z2644,Z2644⟩,⟨Z3756,Z7481,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z156,Z4115,Z156,Z156⟩,⟨Z915,(R (R Z4991 u38 38) u100 100),Z915,Z915⟩,⟨Z1822,(R (R Z5696 u50 50) u100 100),Z1822,Z1822⟩,⟨(R u57 Z3030 57),(R Z6864 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4486 u100 100) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5286 u22 22) u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5964 u68 68),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩,⟨⟨Z535,(R (R Z4782 u22 22) u76 76),Z535,Z535⟩,⟨Z1384,(R Z5418 u93 93),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6308,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7300,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,(R Z5550 u93 93),Z1639,Z1639⟩,⟨Z2664,(R Z6716 u68 68),Z2664,Z2664⟩,⟨Z3859,(R Z7589 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3976 u76 76),Z7698,(R u1 Z17 1)⟩,⟨Z780,(R Z4928 u22 22),Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z5596 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6756 u68 68),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z285,(R Z4272 u38 38),Z285,Z285⟩,⟨(R u84 Z1001 84),Z5034,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),(R (R (R Z5749 u38 38) u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6902,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4636 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z5327 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6044,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3424,Z7156,Z3424,Z3424⟩⟩,⟨⟨Z620,(R (R Z4813 u76 76) u93 93),Z620,Z620⟩,⟨(R Z1443 u76 76),(R (R Z5458 u38 38) u50 50),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z2522 57),Z6416,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,Z7378,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4012 u76 76),(R Z7753 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4951,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5633 u112 112),Z1746,Z1746⟩,⟨(R u57 Z2945 57),(R Z6787 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4350,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5203 u22 22),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1975 u118 118),(R (R (R Z5803 u50 50) u53 53) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6944,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z460,(R (R Z4716 u53 53) u117 117),Z460,Z460⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5351,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6172,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3454,Z7208,Z3454,Z3454⟩⟩,⟨⟨Z663,(R (R (R Z4834 u53 53) u76 76) u117 117),Z663,Z663⟩,⟨Z1557,(R Z5493 u112 112),Z1557,Z1557⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,⟨Z3707,(R Z7448 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,Z7826,(R u65 Z69 65)⟩,⟨Z897,(R Z4978 u93 93),Z897,Z897⟩,⟨Z1788,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z1788,Z1788⟩,⟨(R u121 Z2963 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4423 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5252 u22 22) u50 50) u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R (R Z5843 u53 53) u112 112) u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3320,Z7053,Z3320,Z3320⟩⟩,⟨⟨(R Z492 u76 76),(R Z4746 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1360,Z5392,Z1360,Z1360⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6248,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3506,Z7263,Z3506,Z3506⟩⟩,⟨⟨Z695,(R Z4860 u76 76),Z695,Z695⟩,⟨Z1604,(R Z5519 u93 93),Z1604,Z1604⟩,⟨Z2649,Z6600,Z2649,Z2649⟩,⟨Z3762,(R Z7523 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4203 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z5000 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,(R Z5707 u100 100),Z1830,Z1830⟩,⟨(R u57 Z3034 57),(R Z6876 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4498 u53 53) u100 100) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5294 u22 22) u53 53) u112 112) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5980 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7085 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z543 u76 76),(R Z4789 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1388,(R (R Z5424 u93 93) u112 112),Z1388,Z1388⟩,⟨(R u111 Z2439 111),Z6324,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4885 u53 53) u76 76) u112 112) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,(R (R (R Z5562 u53 53) u93 93) u117 117),Z1646,Z1646⟩,⟨(R u56 Z2672 56),(R Z6731 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3863,(R Z7595 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u76 76),Z7716,(R u65 Z21 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4933 u22 22) u53 53) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1700 65),Z5609,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6762 u68 68),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z290,Z4279,Z290,Z290⟩,⟨(R u84 Z1009 84),(R Z5040 u112 112),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,(R (R (R Z5770 u53 53) u112 112) u117 117),Z1951,Z1951⟩,⟨(R u108 Z3116 108),Z6920,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4658 u53 53) u112 112) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5333 u93 93) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2173 108),Z6060,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3430,(R Z7178 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z626,(R (R Z4818 u76 76) u93 93),Z626,Z626⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5466 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6432,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7404,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4023 u76 76) u112 112),(R Z7768 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4958,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z5638 u50 50),Z1758,Z1758⟩,⟨(R u121 Z2950 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4379 u38 38) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5214 u22 22),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5817 u50 50) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6976,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4734 u22 22) u76 76),Z472,Z472⟩,⟨Z1322,(R Z5365 u38 38),Z1322,Z1322⟩,⟨(R u111 Z2226 111),Z6188,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3470,Z7222,Z3470,Z3470⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4839 u76 76) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,(R Z5498 u50 50),Z1574,Z1574⟩,⟨Z2625,Z6528,Z2625,Z2625⟩,⟨Z3715,Z7463,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,⟨(R u84 Z903 84),Z4982,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1808,(R Z5670 u100 100),Z1808,Z1808⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6846 u28 28) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4443 u112 112),Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R Z5856 u50 50),Z2035,Z2035⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩,⟨⟨Z500,(R (R Z4768 u22 22) u76 76),Z500,Z500⟩,⟨Z1369,(R (R (R Z5399 u53 53) u112 112) u117 117),Z1369,Z1369⟩,⟨(R u111 Z2332 111),Z6268,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3524,Z7273,Z3524,Z3524⟩⟩,⟨⟨Z701,(R (R (R Z4864 u53 53) u76 76) u117 117),Z701,Z701⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6652,Z2656,Z2656⟩,⟨Z3823,Z7538,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4226 u22 22) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z5013,Z943,Z943⟩,⟨(R Z1839 u44 44),(R (R Z5725 u38 38) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z3048 121),Z6887,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4530 u38 38) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5305 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,(R Z7108 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z548,(R Z4794 u76 76),Z548,Z548⟩,⟨Z1392,(R Z5430 u93 93),Z1392,Z1392⟩,⟨(R u111 Z2446 111),Z6352,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3593,Z7334,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R (R Z5570 u93 93) u112 112),Z1652,Z1652⟩,⟨(R u84 Z2696 84),(R (R Z6738 u28 28) u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3875,Z7607,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R Z7647 u28 28),(R u1 Z7 1)⟩,⟨Z758,(R Z4903 u76 76),Z758,Z758⟩,⟨Z1657,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1657,Z1657⟩,⟨(R u56 Z2830 56),(R Z6748 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4247 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z5020,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5736 u38 38) u112 112),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4583,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5313 u93 93),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2125 121),(R Z6008 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4803 u76 76),Z599,Z599⟩,⟨(R u84 Z1425 84),(R (R Z5439 u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u111 Z2452 111) u112 112),Z6380,(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,⟨Z3613,Z7346,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3998 u76 76),(R Z7740 u28 28),(R u65 Z26 65)⟩,⟨Z811,(R Z4940 u100 100),Z811,Z811⟩,⟨Z1712,(R (R Z5621 u53 53) u117 117),Z1712,Z1712⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6780 u68 68),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z295,Z4311,Z295,Z295⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z5046 u50 50),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1961,(R (R Z5779 u53 53) u117 117),Z1961,Z1961⟩,⟨(R u126 Z3195 126),Z6930,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,(R (R (R Z4680 u50 50) u53 53) u117 117),Z446,Z446⟩,⟨(R u121 Z1270 121),(R Z5341 u38 38),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6084,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3441,Z7191,Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4825 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1545 126),Z5480,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,Z6464,Z2596,Z2596⟩,⟨Z3656,(R Z7424 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u76 76),Z7789,(R u1 Z42 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z4966 u93 93),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R Z1764 u100 100),Z5645,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2956 121),(R Z6813 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4400 u50 50) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,(R (R (R Z5223 u22 22) u93 93) u100 100),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R Z5826 u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3291 126),Z7011,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z485,(R (R Z4739 u76 76) u100 100),Z485,Z485⟩,⟨Z1337,Z5377,Z1337,Z1337⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6208,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3491,(R Z7249 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z686,(R (R Z4847 u76 76) u100 100),Z686,Z686⟩,⟨Z1589,(R (R Z5509 u93 93) u100 100),Z1589,Z1589⟩,⟨Z2640,(R Z6564 u28 28),Z2640,Z2640⟩,⟨Z3735,Z7472,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4095 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R (R Z4987 u53 53) u117 117),Z908,Z908⟩,⟨Z1817,(R (R Z5691 u100 100) u112 112),Z1817,Z1817⟩,⟨(R u57 Z3021 57),(R Z6856 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4474 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5278 u22 22) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5871 u53 53) u117 117),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3341,Z7070,Z3341,Z3341⟩⟩,⟨⟨Z517,(R (R (R Z4778 u22 22) u50 50) u76 76),Z517,Z517⟩,⟨Z1376,(R (R Z5408 u53 53) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2382 126),Z6296,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4876 u76 76) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R (R Z5544 u93 93) u112 112),Z1635,Z1635⟩,⟨Z2661,(R Z6713 u68 68),Z2661,Z2661⟩,⟨Z3840,(R Z7578 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3931 u38 38),(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨Z774,(R Z4924 u22 22),Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5588 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6752 u68 68),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4266 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z997 84),(R Z5030 u50 50),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1899,Z1899⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6896,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4623 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),Z5319,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6030,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3415,Z7140,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R (R Z4809 u53 53) u76 76) u117 117),Z609,Z609⟩,⟨Z1433,(R Z5452 u100 100),Z1433,Z1433⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6408,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3618,Z7370,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4004 u76 76) u100 100),(R Z7747 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4947,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1738 u38 38) u50 50),Z5630,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6784 u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4331,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R Z5198 u22 22),Z1023,Z1023⟩,⟨(R Z1971 u118 118),(R (R Z5796 u50 50) u112 112),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3203 126),Z6939,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z456,(R (R Z4696 u53 53) u117 117),Z456,Z456⟩,⟨(R Z1282 u93 93),(R Z5346 u50 50),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2217 108),Z6136,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3447,Z7197,Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4831 u76 76) u112 112),Z653,Z653⟩,⟨Z1554,Z5487,Z1554,Z1554⟩,⟨Z2610,Z6488,Z2610,Z2610⟩,⟨Z3665,(R Z7444 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4055 u22 22),Z7803,(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R (R Z4972 u93 93) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1771,Z5652,Z1771,Z1771⟩,⟨(R u121 Z2960 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4413 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R (R Z5241 u22 22) u50 50),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),(R (R Z5838 u50 50) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩,⟨⟨(R Z489 u76 76),(R Z4743 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,(R (R Z5386 u53 53) u117 117),Z1341,Z1341⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z6236,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3501,(R Z7256 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z691,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z691,Z691⟩,⟨(R Z1601 u93 93),(R (R Z5515 u50 50) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3758,Z7482,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,(R Z4191 u22 22),Z159,Z159⟩,⟨Z917,(R (R Z4995 u100 100) u112 112),Z917,Z917⟩,⟨Z1824,(R (R (R Z5698 u53 53) u100 100) u117 117),Z1824,Z1824⟩,⟨(R u57 Z3031 57),(R Z6867 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4490 u50 50) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5968 u68 68),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3355,Z7076,Z3355,Z3355⟩⟩,⟨⟨Z538,(R Z4784 u76 76),Z538,Z538⟩,⟨Z1385,(R (R Z5419 u93 93) u100 100),Z1385,Z1385⟩,⟨(R u126 Z2394 126),(R Z6312 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,Z7302,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R Z4881 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R (R Z5559 u93 93) u112 112),Z1640,Z1640⟩,⟨Z2665,(R (R Z6721 u28 28) u68 68),Z2665,Z2665⟩,⟨Z3860,(R Z7590 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3982 u22 22) u76 76),Z7704,(R u1 Z18 1)⟩,⟨Z787,(R Z4929 u22 22),Z787,Z787⟩,⟨(R u65 Z1694 65),(R (R Z5601 u38 38) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2876 u120 120),(R Z6757 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z287,Z4274,Z287,Z287⟩,⟨(R u84 Z1003 84),(R (R Z5036 u50 50) u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1921 u117 117),(R Z5761 u112 112),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u108 Z3105 108),(R Z6907 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4650 u50 50) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R (R Z5328 u93 93) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2164 108),Z6048,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3425,Z7165,Z3425,Z3425⟩⟩,⟨⟨Z621,(R (R (R Z4814 u76 76) u93 93) u100 100),Z621,Z621⟩,⟨Z1461,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z6420,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7381,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4014 u76 76),(R Z7757 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4952 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R (R Z5634 u53 53) u112 112) u117 117),Z1755,Z1755⟩,⟨(R u57 Z2947 57),(R Z6788 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4355 u53 53) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5204 u22 22) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1976 u118 118),(R Z5805 u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3211,(R Z6949 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z461,(R (R Z4718 u53 53) u117 117),Z461,Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5355 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6176,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3456,Z7210,Z3456,Z3456⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4836 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1560,(R Z5494 u50 50),Z1560,Z1560⟩,⟨Z2619,Z6508,Z2619,Z2619⟩,⟨Z3708,(R Z7451 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R Z4979 u100 100),Z899,Z899⟩,⟨Z1790,(R (R Z5661 u38 38) u100 100),Z1790,Z1790⟩,⟨(R u121 Z2964 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4424 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R (R Z5848 u53 53) u112 112) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7056,Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z4747 u53 53) u76 76) u117 117),Z493,Z493⟩,⟨(R Z1363 u28 28),(R (R Z5393 u53 53) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6252,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩,⟨⟨Z696,(R (R Z4861 u76 76) u112 112),Z696,Z696⟩,⟨(R Z1605 u93 93),(R Z5520 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2651,Z6628,Z2651,Z2651⟩,⟨Z3763,(R Z7524 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4210 u22 22) u38 38),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5005 u38 38) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,(R (R Z5711 u38 38) u50 50),Z1831,Z1831⟩,⟨(R u121 Z3045 121),Z6884,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4508 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z5984 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩,⟨⟨(R Z544 u76 76),(R Z4791 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1389,(R (R Z5425 u50 50) u93 93),Z1389,Z1389⟩,⟨(R u111 Z2440 111),Z6328,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3579,Z7325,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4887 u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z5564 u93 93),Z1649,Z1649⟩,⟨Z2674,(R Z6732 u68 68),Z2674,Z2674⟩,⟨Z3864,(R Z7596 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u76 76),Z7725,(R u65 Z22 65)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z4935 u22 22),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u65 Z1701 65),(R Z5610 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6764 u68 68),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z291,(R Z4286 u112 112),Z291,Z291⟩,⟨(R u84 Z1011 84),(R Z5041 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1952,(R Z5772 u112 112),Z1952,Z1952⟩,⟨(R u108 Z3117 108),(R Z6922 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4659 u53 53) u112 112) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2175 108),(R Z6064 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3433,Z7179,Z3433,Z3433⟩⟩,⟨⟨Z629,(R (R (R Z4819 u76 76) u93 93) u112 112),Z629,Z629⟩,⟨(R u126 Z1539 126),(R Z5467 u50 50),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7412,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4026 u50 50) u76 76),Z7769,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4959 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2951 121),(R Z6801 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4383 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5216 u22 22) u50 50),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R (R Z5819 u53 53) u112 112) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u111 Z3247 111),(R Z6993 u28 28),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z473,(R Z4735 u76 76),Z473,Z473⟩,⟨Z1326,(R (R (R Z5369 u38 38) u53 53) u117 117),Z1326,Z1326⟩,⟨(R u111 Z2232 111),Z6192,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3471,(R Z7228 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z679,(R (R Z4841 u76 76) u100 100),Z679,Z679⟩,⟨Z1578,(R (R Z5499 u53 53) u117 117),Z1578,Z1578⟩,⟨Z2629,Z6532,Z2629,Z2629⟩,⟨Z3716,Z7466,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4079 u38 38),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4983,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1813 u100 100),(R (R (R Z5676 u53 53) u100 100) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6847 u28 28) u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4446 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5269 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3327,Z7062,Z3327,Z3327⟩⟩,⟨⟨Z503,(R (R Z4771 u22 22) u76 76),Z503,Z503⟩,⟨Z1372,(R Z5402 u112 112),Z1372,Z1372⟩,⟨(R u111 Z2334 111),Z6272,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3545,Z7276,Z3545,Z3545⟩⟩,⟨⟨Z702,(R Z4866 u76 76),Z702,Z702⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5530 u93 93) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6656,Z2657,Z2657⟩,⟨Z3830,Z7541,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4227 u22 22) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),(R Z5014 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1844 u44 44),(R (R Z5726 u38 38) u50 50),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z3055 121),Z6888,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1175 71),(R Z5306 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5996 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z7118 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z551,(R (R (R Z4795 u53 53) u76 76) u117 117),Z551,Z551⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨(R (R u111 Z2448 111) u112 112),Z6356,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4892 u50 50) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1653,(R (R Z5571 u93 93) u112 112),Z1653,Z1653⟩,⟨(R u84 Z2701 84),(R Z6739 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3880,Z7612,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37004 ok37004)
