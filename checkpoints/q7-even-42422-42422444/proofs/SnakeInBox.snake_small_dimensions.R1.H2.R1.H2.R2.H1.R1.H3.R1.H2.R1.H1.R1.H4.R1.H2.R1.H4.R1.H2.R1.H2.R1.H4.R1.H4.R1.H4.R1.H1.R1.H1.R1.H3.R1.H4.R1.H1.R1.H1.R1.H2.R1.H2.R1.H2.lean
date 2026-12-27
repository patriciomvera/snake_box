import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s41194 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 1116998269764829248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935485086) (lf 7896107282434980642868) (lf 105565935485086) (lf 105565935485086)) (node (lf 1576312102153994270) (lf 6051225685288554807304) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 13490069641) (lf 3539285) (lf 13490069641) (lf 13490069641)) (node (lf 15369281669) (lf 7084324427007554584600) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 8634040096878999814198) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 107762072190996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 819738704125280280) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 8634040080386325397528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513037) (lf 1117021358502264890) (lf 15906513037) (lf 15906513037)) (node (lf 1076488969238724782) (lf 91270471270436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48930482233353) (lf 1116991672695062580) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 729109) (lf 9150639012831959007304) (lf 729109) (lf 729109)) (node (lf 7449862207) (lf 1654858) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 12953329817) (lf 1117002667811340360) (lf 12953329817) (lf 12953329817)) (node (lf 141300197630113) (lf 1053962171652587572) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490641) (lf 7674593206973476683784) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1206988890464952330) (lf 3506533) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12282355879) (lf 1008905282778464280) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 9150611981338590085174) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 7969741119849947774998) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 1035911486507892760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8855464059666025971736) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 9150548936441364922432) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731607728) (lf 107763280150566) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 972865490711134356) (lf 1026920777309929483) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 30239992635415) (lf 1026940573351444524) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 8634112172065223917654) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 111063828348996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 2483200005) (lf 2483200005)) (node (lf 3422904355) (lf 136354072715384) (lf 3422904355) (lf 3422904355)) (node (lf 14161584323) (lf 9150639001836842729524) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 118756383326216) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302667) (lf 3457393) (lf 1302667) (lf 1302667)) (node (lf 32438747504683) (lf 9150404799263056248856) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 963880277192015930) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 7969885235038023893014) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 900814492534374444) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8633886968994110799916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226540187664) (lf 8634112159970596012096) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 991351) (lf 108863060230186) (lf 991351) (lf 991351))) (node (node (lf 12684845205) (lf 109960223064122) (lf 12684845205) (lf 12684845205)) (node (lf 9076653868811560468630) (lf 8855491092258906521644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 1080992568060018794) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 118760812511306) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 55528357404677) (lf 1117018059967332363) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369576645) (lf 8412580088802280210486) (lf 15369576645) (lf 15369576645)) (node (lf 195719848542244) (lf 108861046964236) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8486367048604578218008) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 128657491050554) (lf 14698504387) (lf 14698504387)) (node (lf 7449960527) (lf 7674593220167616217120) (lf 7449960527) (lf 7449960527))) (node (node (lf 118209782145171) (lf 900818890580885556) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607889) (lf 963864884029112364) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906933904) (lf 1053962172994764872) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1117028512710705334) (lf 118760007204926) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2080595991) (lf 900825483422728199) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 119858847498292) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117015867454570696) (lf 8855491123045232099428) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 10625612834976808763408) (lf 963880280480464968) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356162593) (lf 8486403092794760036404) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 7010456377123196321800) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 106507) (lf 3473751) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 1008900884731887640) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 1026940574022533174) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846502) (lf 1212436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5570207763) (lf 864774700399067160) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 1026940572009267224) (lf 4228259887) (lf 4228259887)) (node (lf 129756332376204) (lf 1008916280579260480) (lf 129756332376204) (lf 129756332376204)) (node (lf 202317723713584) (lf 96768029491236) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 88520954929301) (lf 100064886734902) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347856932) (lf 8486403088396713525292) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761367) (lf 1053962173934288982) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 1769560) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 123159664746582) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 1035951071677956148) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709622460577) (lf 108860778528776) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11610988677) (lf 3457383) (lf 11610988677) (lf 11610988677)) (node (lf 8486322024707295297670) (lf 8855247886883911794712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 8855491097756464660534) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 107762206408726) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3556941843) (lf 1080947480969019403) (lf 3556941843) (lf 3556941843)) (node (lf 16040452263) (lf 9150620972045170425880) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1053962172457893952) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 118758396592166) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1053942375476805643) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 1117012565899018284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 125359359737956) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 118760409858116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 125359359090788) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 963870381587251254) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 82472767504396) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 119856968450072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 1035937872303685690) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 8191291199919214952470) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 1035922479140667403) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460911) (lf 7084369473998944649260) (lf 12953460911) (lf 12953460911)) (node (lf 16174948559) (lf 9150639008433912496192) (lf 16174948559) (lf 16174948559)) (node (lf 974951) (lf 108863462883376) (lf 974951) (lf 974951))) (node (node (lf 12684894349) (lf 15033524282) (lf 12684894349) (lf 12684894349)) (node (lf 1414164371814563866) (lf 7084369478396991160372) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901657) (lf 1053967672163516516) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 130855843250256) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 10773348927598900822020) (lf 1117019160485757030) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026930679425286276) (lf 9150449851752004452406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 129757741859012) (lf 1146892) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510458404) (lf 7896107267041817853976) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509461699) (lf 126458870415418) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 114359947362336) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7896026202252887867526) (lf 119858847449099) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 1035922479140782124) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 1035951073020133448) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 108864805060676) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596055) (lf 963875882702389312) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 1053941275965210676) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117015867454455960) (lf 9150639029324633423974) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297071879269580816) (lf 1026930675263766600) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1441187619047604256) (lf 1008923976355463220) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708973774) (lf 6272613635771236352008) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 8855211858086892765208) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 1026943872557416502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 7010456384819777716246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 900803493189845003) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 1117012564556840984) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 8855337980866691924032) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 130852890460196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119307817394327) (lf 900819990092513334) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517816152213) (lf 981902378054369324) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1035951073959657558) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952545) (lf 107764890763326) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 1117010364392734806) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 8486529193584326639668) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 122054918258696) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 253969) (lf 3457387) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 7379517368183718068248) (lf 11879620745) (lf 11879620745)) (node (lf 12101460473106039078920) (lf 963875879145439290) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1062978719843958954) (lf 118757322850326) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10268876947) (lf 810742494416699403) (lf 10268876947) (lf 10268876947)) (node (lf 35737416622125) (lf 6715425585324827770924) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 1035951072483262528) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 96768432144426) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 1116992772206690358) (lf 14698143899) (lf 14698143899)) (node (lf 105015642841239) (lf 1080987067414872108) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 136354476015736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 7969903275824812474438) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 131956428824688) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 91268860657676) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 1053925882802421784) (lf 129204227498147) (lf 129204227498147)) (node (lf 972891882211803272) (lf 123159664312378) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856929839) (lf 93468823470106) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 1008906383632285740) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 8412679177889687191624) (lf 16174948553) (lf 16174948553)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364831690892) (lf 128649974464523) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953559213) (lf 1008906384169156660) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509721) (lf 1080990369439416422) (lf 123709622509721) (lf 123709622509721)) (lf 3244303))) (node (node (node (lf 9739988966106397196292) (lf 3178833) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 1117021358502264843) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 8412616117599299239990) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757741613220) (lf 130851279847436) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 14026940557) (lf 83571943604235) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292645) (lf 8486403077401597247512) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415749) (lf 1035953265466703930) (lf 14027415749) (lf 14027415749)) (node (lf 132507192058031) (lf 130852622024736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768341) (lf 1035926877187244043) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 7379562415175108132908) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 8486529204579442917448) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477912) (lf 122058944790596) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12819112095) (lf 1035933474257108999) (lf 12819112095) (lf 12819112095)) (node (lf 4228309039) (lf 7896071253637961613364) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 7969660047360073564168) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 1053952273296474184) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 8855401024664405458996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1004422578034032798) (lf 6125057697579801018376) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 7084360455804573614104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 1117015865104990262) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 8191075027137100775446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 1026904286984699928) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1080987066072694808) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8412679173491640680512) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837136) (lf 118758396592166) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 119307280490633) (lf 123157517230134) (lf 119307280490633) (lf 119307280490633)) (node (lf 99517749035156) (lf 8634040091381441675308) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110882003) (lf 8486529212276024311894) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 118760007204926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 131956025982983) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 8634112153373526245428) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 104462731952136) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 11141415048) (lf 8412535036313332006936) (lf 11141415048) (lf 11141415048)) (node (lf 119311039013063) (lf 1035933474257109050) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941739) (lf 8191210135125922136086) (lf 1941739) (lf 1941739))) (node (node (lf 12147957909) (lf 94561892663303) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446957) (lf 7896017206044386557996) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 8486529200181396406336) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1392682) (lf 1859763) (lf 1859763))) (node (node (lf 10805797013) (lf 105562176487482) (lf 10805797013) (lf 10805797013)) (node (lf 1107989974220161190) (lf 9150611975841031946284) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 1117018066544164964) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 122059079008326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 1080989262411497483) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778560517) (lf 7379562420672666271798) (lf 6778560517) (lf 6778560517)) (node (lf 15772442787) (lf 93467883945996) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731789) (lf 3506553) (lf 2214731789) (lf 2214731789)) (node (lf 1053937981860438154) (lf 7896071238244798824472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1486246156383641610) (lf 1080981565829988410) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584210991) (lf 1261594) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985504407) (lf 98965375107124) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 8855256905078282829868) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 9150548940839411433544) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 107764890763326) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 136347495383047) (lf 2214846491) (lf 2214846491)) (node (lf 1548461) (lf 9150404814656219037748) (lf 1548461) (lf 1548461)) (node (lf 136904298930377) (lf 1117024664016584816) (lf 136904298930377) (lf 136904298930377)) (lf 3162391))) (node (node (node (lf 9740205143287027277830) (lf 3375445) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 1117024658312331376) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 87970862596116) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879587985) (lf 774702701744422923) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 981902376712192024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624713357) (lf 1053968763756265530) (lf 13624713357) (lf 13624713357)) (node (lf 1080995317913796782) (lf 8191246169420499304480) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48930482233367) (lf 1053941278180196404) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282405043) (lf 8412580083304722071596) (lf 12282405043) (lf 12282405043)) (node (lf 729171) (lf 8634112164368642523208) (lf 729171) (lf 729171)) (node (lf 2105533) (lf 122059079008326) (lf 2105533) (lf 2105533))) (node (node (lf 14966579355) (lf 1053947873035026443) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 8486367063997741006900) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 7969669054559328321544) (lf 120410617757850) (lf 120410617757850)) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 1116998268757737483) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 981894682009731124) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195735) (lf 6125012661583527231496) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13490135177) (lf 3359063) (lf 13490135177) (lf 13490135177)) (node (lf 99517413499013) (lf 7379472332187444281368) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486189767) (lf 8855401025763917086774) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 108861583835156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 83566776221703) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 8855401009271242670104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906414733) (lf 1117024657037197370) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 7969759141945038684196) (lf 1974385) (lf 1974385))) (node (node (lf 10330573015638421454868) (lf 1116991671687872523) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 819754100241744018) (lf 7896107278036934131756) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973254165) (lf 9150666034429723279432) (lf 5973254165) (lf 5973254165)) (node (lf 210014640652382) (lf 118761215164496) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597575) (lf 3260721) (lf 1597575) (lf 1597575)) (node (lf 15100813465) (lf 1117002666804314123) (lf 15100813465) (lf 15100813465)) (node (lf 869299194305052832) (lf 1080983769416859700) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025113761) (lf 93467615510536) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11611021453) (lf 3539301) (lf 11611021453) (lf 11611021453)) (node (lf 15503581351) (lf 8412526029114077249560) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 8634112154473037873206) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407546245347) (lf 91269531746326) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1220629) (lf 1053925882802143243) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150611964845915668504) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 123159933616192) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011597390000) (lf 7969885243834116915238) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 972861642219094152) (lf 1035927978913873974) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307581975) (lf 1035947772606201900) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 8855473100950141190230) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 7969930296323065118788) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 125359358771207) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 9150666023434607001652) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 122054918258696) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3482023) (lf 1433739) (lf 1433739)) (node (lf 58827831877675) (lf 864774695634288664) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 119860189790266) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941733) (lf 8191246163922941165590) (lf 1941733) (lf 1941733))) (node (node (lf 30238247673875) (lf 963864884028997639) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 8855247897879028072492) (lf 11879702701) (lf 11879702701)) (node (lf 1513271052884049936) (lf 8855473088855513284672) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8121147495) (lf 118758665027626) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845197) (lf 117656804573242) (lf 12684845197) (lf 12684845197)) (node (lf 34638576050203) (lf 9150638997438796218412) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882073) (lf 1117021365079048298) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 130855440597066) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 1117018061242564708) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495621) (lf 8486367065097252634678) (lf 13490495621) (lf 13490495621)) (node (lf 1603336999258325028) (lf 111060070252556) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 8633941001194523066392) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246211) (lf 131956025983034) (lf 15772246211) (lf 15772246211)) (node (lf 7449960495) (lf 104464342564896) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782210711) (lf 900818886352863243) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 119858310627372) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728595) (lf 1080983770759037000) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 122058542137406) (lf 2039929) (lf 2039929))) (node (node (lf 4228112411) (lf 900825487650652224) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 123157382381620) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008925627905540248) (lf 9150639028225121796196) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3490073)))) (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (node (lf 1297054836638023696) (lf 963880277192015883) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926223028272) (lf 8633977045384704884788) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162911) (lf 7674539163777948139528) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 221195) (lf 3490135) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 8412490000317058220056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 1035947773277290550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071983720075411622) (lf 108861583835156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812127763) (lf 864774695634010123) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 1035947771264024600) (lf 7449485359) (lf 7449485359)) (node (lf 129755929673868) (lf 8412616123096857378880) (lf 129755929673868) (lf 129755929673868)) (node (lf 202317723467824) (lf 104464611000356) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84122774184073) (lf 864791188308672519) (lf 84122774184073) (lf 84122774184073)) (node (lf 169328347856916) (lf 8633977040986658373676) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775720983) (lf 1080983771698561110) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018097) (lf 130856380121176) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 1035945568885194759) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231053472) (lf 1053965470187470900) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345441441) (lf 111059801817096) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 11879637157) (lf 9150395792063801491480) (lf 11879637157) (lf 11879637157)) (node (lf 12101460473106039095364) (lf 9150639002936354357302) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690250) (lf 108861718052886) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1677893637) (lf 1080947482781679640) (lf 1677893637) (lf 1677893637)) (node (lf 16040583343) (lf 8855491081263790243864) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1080983770222166080) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 122056931524646) (lf 811059) (lf 811059))) (node (node (lf 10404224882845061103626) (lf 1053942377691824182) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512780695877238806) (lf 1026943871886327852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 126458871365734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 8781623064364780814404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 126458870685798) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 119858981716022) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 7453178237092054122508) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695879) (lf 3539315) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 123155503333400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 1053952271081603130) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856929895) (lf 118757322850326) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47832447000599) (lf 1053936877918584843) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686383) (lf 7379517379178834346028) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 9150666030031676768320) (lf 123709085573321) (lf 123709085573321)) (node (lf 974935) (lf 118759067680816) (lf 974935) (lf 974935))) (node (node (lf 12684796045) (lf 125351036928011) (lf 12684796045) (lf 12684796045)) (node (lf 1414162721943142426) (lf 7379517383576880857140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426767385) (lf 1080989269927788644) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 122060286967896) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 1117019159478976523) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 129757741858980) (lf 7453340366678639755276) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 9731940489) (lf 3473791) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510458380) (lf 981894680130682904) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314800843) (lf 128657893703738) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 118757993938976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7896026205551489900678) (lf 123157383012404) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 1053936877918699564) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 1053965471529648200) (lf 5839151123) (lf 5839151123)) (node (lf 25233924184) (lf 111063828348996) (lf 25233924184) (lf 25233924184))) (node (node (lf 6375858207) (lf 123158188318784) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 1080962874132086836) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 9150666050922397696102) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 10805829785) (lf 1026930675532202056) (lf 10805829785) (lf 10805829785)) (node (lf 175926222913568) (lf 8412679166894570913844) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973726) (lf 87970057289736) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 10846928735012479320070) (lf 9150359763266782461976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466157489704943750) (lf 1035951071812173878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8191048005539336503318) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 963853892201398296) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1026943870544150552) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 9150485886046581620800) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 107763280150566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280507017) (lf 900819990360948790) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915996881045) (lf 1008923975818592300) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1053965472469172310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952513) (lf 108864402407486) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 15034171527) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5570601027) (lf 8634103146174271488052) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564909216) (lf 1114120) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 647199) (lf 3539307) (lf 647199) (lf 647199)) (node (lf 96768164659336) (lf 7896026202248525037592) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614661) (lf 119859652853818) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071985919098699946) (lf 122055857782806) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516071190675) (lf 810742500255236140) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688749) (lf 810742494819418156) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 1053965470992777280) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 104465013653546) (lf 2023635) (lf 2023635))) (node (node (lf 14698111123) (lf 1116992771199516683) (lf 14698111123) (lf 14698111123)) (node (lf 105015642742935) (lf 1117015864433901612) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1035953273251348580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 111063962566726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 131956428857456) (lf 15235113123) (lf 15235113123)) (node (lf 6778560579) (lf 1053942375476838454) (lf 6778560579) (lf 6778560579)) (node (lf 15504007363) (lf 93467883945996) (lf 15504007363) (lf 15504007363))) (node (node (lf 7600842271574581133446) (lf 3424633) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361715875) (lf 1080947480969297944) (lf 129204361715875) (lf 129204361715875)) (node (lf 1663051) (lf 1026938369496236090) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 104463939911706) (lf 7584211047) (lf 7584211047))) (node (node (lf 87421443301523) (lf 819754097288069172) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686381) (lf 8412535047308448284716) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 8486466154184659615816) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 108863462883376) (lf 7986667575) (lf 7986667575))) (node (node (lf 103364428988556) (lf 131948912001031) (lf 103364428988556) (lf 103364428988556)) (node (lf 1581245) (lf 8412535051706494795828) (lf 1581245) (lf 1581245)) (node (lf 136903762043081) (lf 1117019166458445926) (lf 136903762043081) (lf 136903762043081)) (lf 3260687))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 1117021359777448042) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 8486403093894271664182) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 82473304375316) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 100064618266635) (lf 10805715081) (lf 10805715081)) (node (lf 103915460059301) (lf 8633977029991542095896) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513099) (lf 1053967664244621370) (lf 15906513099) (lf 15906513099)) (node (lf 131407411994831) (lf 7305793446681575456800) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 13745439023113) (lf 1053941275965161479) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405331) (lf 7896071249239915102252) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 8634103157169387765832) (lf 14698569923) (lf 14698569923)) (node (lf 16712122584) (lf 1605700) (lf 16712122584) (lf 16712122584))) (node (node (lf 14966595743) (lf 1035933476472012864) (lf 14966595743) (lf 14966595743)) (node (lf 4228309023) (lf 981890283963154484) (lf 4228309023) (lf 4228309023)) (node (lf 122060489244874) (lf 6051207670890045292552) (lf 122060489244874) (lf 122060489244874)) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 1080973870792310856) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 123159933517876) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 90169080578056) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887652990688889487364) (lf 3391845) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 88859811120685952352403462) (lf 7379508360984463310872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 90170020102166) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 1026904284635267083) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 1117015863091724312) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8486466149786613104704) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837104) (lf 122056931524646) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 119307817394313) (lf 123157517262902) (lf 119307817394313) (lf 119307817394313)) (node (lf 846776247694688404) (lf 8855401020266358947884) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441748119) (lf 8634103164865969160278) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 130854635290686) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 3422855203) (lf 131956025982987) (lf 3422855203) (lf 3422855203)) (node (lf 5570650179) (lf 8855473082258443518004) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 107761266884616) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (node (lf 11812520072) (lf 8486322012608304431128) (lf 11812520072) (lf 11812520072)) (node (lf 114912455614601) (lf 1053947873035026490) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 7305793441184017317910) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 94561892663307) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672337) (lf 981883686356418604) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434569) (lf 8634103152771341254720) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 130853293113386) (lf 1728691) (lf 1728691))) (node (node (lf 10805797005) (lf 105557411708939) (lf 10805797005) (lf 10805797005)) (node (lf 1107989974220161174) (lf 8634112148975479734316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 1053968771272491110) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 8781650087062056714310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357404707) (lf 1080989264223535204) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495683) (lf 7896071254737473241142) (lf 13490495683) (lf 13490495683)) (node (lf 8634112179769926238370) (lf 7969786150348663422988) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288473613) (lf 3539321) (lf 3288473613) (lf 3288473613)) (node (lf 1053936882281627786) (lf 981890282084106264) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893198019) (lf 15034171450) (lf 13893198019) (lf 13893198019)) (node (lf 7449960551) (lf 130852219371546) (lf 7449960551) (lf 7449960551))) (node (node (lf 118208171548823) (lf 864790093561856052) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460881) (lf 9150404810258172526636) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 123159933681736) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781975) (lf 108864402407486) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846487) (lf 136348502523962) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 864790088797077556) (lf 1564735) (lf 1564735)) (node (lf 123709622395033) (lf 8634112179761805312100) (lf 123709622395033) (lf 123709622395033)) (lf 3211543))) (node (node (node (lf 10268778629) (lf 3391829) (lf 10268778629) (lf 10268778629)) (node (lf 15369347237) (lf 6641602569237720039448) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 1008923976489680950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 7969714097152671875092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14027071633) (lf 810731499300257799) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 1008923974476415000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906463885) (lf 1080990361923141690) (lf 15906463885) (lf 15906463885)) (node (lf 8855513644349823500462) (lf 8191291205416773091360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48929945346057) (lf 1080962874132037639) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170915) (lf 8486367059599694495788) (lf 12148170915) (lf 12148170915)) (node (lf 680005) (lf 8855473093253559795784) (lf 680005) (lf 680005)) (node (lf 1941693) (lf 1622086) (lf 1941693) (lf 1941693))) (node (node (lf 12819095703) (lf 1080969472745799744) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 8633941016587685855284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 1116998270033264704) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015575691422) (lf 1008916279773954100) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195727) (lf 6272586614173472079880) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 7895981166252251250712) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 9150548930943806783542) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 114359142055956) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 83571943882776) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 9150548914451132366872) (lf 3288719403) (lf 3288719403)) (node (lf 129756332376260) (lf 7896107289032050409536) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856716849) (lf 93469494558756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573011789929414664) (lf 1116991672963498036) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482805) (lf 1008916279237083180) (lf 1482805) (lf 1482805)) (node (lf 565269) (lf 1026940576170016854) (lf 565269) (lf 565269)) (node (lf 210014640652350) (lf 1704016) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 119861129830486) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231151792) (lf 1117012566435889204) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490593) (lf 104462731952136) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1187981) (lf 3359079) (lf 1187981) (lf 1187981)) (node (lf 15503646887) (lf 8486313005409049673752) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8855473083357955145782) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 93468555034646) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29138736029715) (lf 1053925885017407512) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 8634112137980363456536) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1026940574693621824) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 108862791794726) (lf 974947) (lf 974947))) (node (node (lf 972865490711134344) (lf 1053942375476805639) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11437260579116744491030) (lf 1053962171115716652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804250415255) (lf 9150621006130030886998) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 8191291225207982391364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 125359359058020) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 130851011411976) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695883) (lf 3359091) (lf 1695883) (lf 1695883)) (node (lf 58827831894059) (lf 900803493190123544) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013001) (lf 123158724673594) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676909) (lf 108861718052886) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830433718291) (lf 119858310512647) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 9150395803058917769260) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448521) (lf 9150620994035402981440) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 130853293113386) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747853) (lf 14630207499) (lf 10805747853) (lf 10805747853)) (node (lf 1414164371814629418) (lf 9150666019036560490540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901705) (lf 1117024663613931632) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 118761215164496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3490121) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 1053968763756265483) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 8633941017687197483062) (lf 125907571875973) (lf 125907571875973)) (node (lf 195719848296484) (lf 118756651761676) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 8855301930079440338968) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772377291) (lf 136354072559674) (lf 15772377291) (lf 15772377291)) (node (lf 7449927759) (lf 107762877497376) (lf 7449927759) (lf 7449927759))) (node (node (lf 6715326495144419672198) (lf 963869285364187188) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 123156845510700) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 1117012567778066504) (lf 712787) (lf 712787)) (node (lf 206716307161176) (lf 1556542) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596059) (lf 900825487919087680) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 1026919677798334516) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454570648) (lf 9150666049822886068324) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 1297071879269629976) (lf 119860190306376) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 175926223028256) (lf 8855337974269622157364) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245099727) (lf 6051252706886319079432) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 352267) (lf 3211615) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 8486276976612030644248) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1080983769551077430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 118757188632596) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5570224147) (lf 900803493189844999) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 1053962169773539352) (lf 3154468903) (lf 3154468903)) (node (lf 129756332327052) (lf 8486403099391829803072) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507192107185) (lf 118758262374436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307280507029) (lf 864791193073483830) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387137825643986964) (lf 8855337969871575646252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 1117012568717590614) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 1818718) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 1035945571099918422) (lf 123705863905425) (lf 123705863905425)) (node (lf 1153027620096835744) (lf 1080987067951743028) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 141302345375905) (lf 114358336749576) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11610988677) (lf 3391851) (lf 11610988677) (lf 11610988677)) (node (lf 11208532105) (lf 819738698957897752) (lf 11208532105) (lf 11208532105)) (node (lf 12101460469257547055112) (lf 9150666024534118629430) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1071986469458690218) (lf 111060741341206) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3556974613) (lf 1116976278524854279) (lf 3556974613) (lf 3556974613)) (node (lf 8781505959783715651750) (lf 9150638986443679940632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 1117012567241195584) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 130853024677926) (lf 679987) (lf 679987))) (node (node (lf 1270031589404983306) (lf 1080963973643681799) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11437512784544503480342) (lf 1035951071141085228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 128657894621290) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 122058944790596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 126458870415371) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 123157516599350) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 1026904284635545624) (lf 96218878664867) (lf 96218878664867)) (node (lf 972888033719779464) (lf 1080973869248479290) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211051) (lf 130851950936086) (lf 7584211051) (lf 7584211051))) (node (node (lf 47832447049751) (lf 1116987273641295879) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607919) (lf 7896026213243641315372) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 981902379933417544) (lf 132505178595529) (lf 132505178595529)) (node (lf 974903) (lf 1441840) (lf 974903) (lf 974903))) (node (node (lf 87971266199692) (lf 125353654517818) (lf 87971266199692) (lf 87971266199692)) (node (lf 11584834533905444192282) (lf 7896026217641687826484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509769) (lf 1117018066946818148) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162383) (lf 130856380121176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3260747) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 1117019160754192486) (lf 12148056227) (lf 12148056227)) (node (lf 47833655337027) (lf 981894682143948854) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909249589412) (lf 108861046964236) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 1351104630041640972) (lf 1008916277894905880) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314768067) (lf 131956428636218) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 122056528871456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 123157382332427) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 1080958476085575724) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 1080987069293920328) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477912) (lf 114362363281476) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10805829787) (lf 123158188351552) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 1116991671687921716) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 9150666053121420951658) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 1035937872303685639) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421873) (lf 8486466143189543338036) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 7010483398720960593928) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1400971) (lf 3342687) (lf 1400971) (lf 1400971)) (node (lf 10847144907794593103878) (lf 6715425574329711493144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1053965470321688630) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 87970996813846) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14161191059) (lf 123155503964184) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 1035951069798907928) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 981902379396546624) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 108862791794726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954912905) (lf 963870384875814966) (lf 88520954912905) (lf 88520954912905)) (node (lf 103366241173668) (lf 8412679162496524402732) (lf 103366241173668) (lf 103366241173668)) (node (lf 103367511432038939215151126) (lf 1080987070233444438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 111063425695806) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 15034171531) (lf 1335331) (lf 1335331)) (node (lf 6644342851) (lf 8855464075059188760628) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564843680) (lf 130851011411976) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11812520100) (lf 981884784525885464) (lf 11812520100) (lf 11812520100)) (node (lf 119310502125765) (lf 123158187737146) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177963) (lf 1228822) (lf 16175177963) (lf 16175177963))) (node (node (lf 12147925139) (lf 819749699241558060) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446959) (lf 7084360466799689891884) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 1080987068757049408) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 108863060230186) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 1116992772475125814) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 8634103141776224976940) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1053967671760863332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 136354475335800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778593349) (lf 1080963973643714614) (lf 6778593349) (lf 6778593349)) (node (lf 15504007331) (lf 7010528436916257636364) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 783720904639398026) (lf 1116976278525132824) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1486230763019452426) (lf 1035945568885194810) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856897071) (lf 111061009776666) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615582834835) (lf 98959939239943) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766673) (lf 8486322023603420708908) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079633) (lf 8634040106774604464200) (lf 16175079633) (lf 16175079633)) (node (lf 16712130791) (lf 118759067680816) (lf 16712130791) (lf 16712130791))) (node (node (lf 103364831641740) (lf 131948912001035) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685058221) (lf 8633895980591412068404) (lf 12685058221) (lf 12685058221)) (node (lf 119311441666201) (lf 1080992568462671978) (lf 119311441666201) (lf 119311441666201)) (lf 3293455))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436579) (lf 1117024658043895920) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 8633977046484216512566) (lf 56630687948871) (lf 56630687948871)) (node (lf 56631493189671) (lf 7969669061156398088212) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879456905) (lf 136348502523915) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059277) (lf 8855337958876459368472) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415693) (lf 1080989262411497530) (lf 14027415693) (lf 14027415693)) (node (lf 131407411994799) (lf 7674728328156437577760) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48929945346069) (lf 1053941277911760948) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959840803) (lf 981890283426283564) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 8855464086054305038408) (lf 14698569875) (lf 14698569875)) (node (lf 17181909208) (lf 114362497499206) (lf 17181909208) (lf 17181909208))) (node (node (lf 10671579287) (lf 1035933474257109003) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 1008911881727377460) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244826) (lf 82472499068936) (lf 122060489244826) (lf 122060489244826)) (lf 3244321)))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 1138823) (lf 1138823)) (node (lf 123708011454623) (lf 1080973871060746312) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1026940573888315444) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490649) (lf 7010501413119470108680) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1206973497100812292) (lf 3424613) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282290339) (lf 7896017195049270280216) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852103) (lf 8634103147273783115830) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098538) (lf 91269531746326) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013756563) (lf 1026904287253135384) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 8486529178191163850776) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8634040102376557953088) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 1359910) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 720660063086346376) (lf 1026920777309929479) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103366241058964) (lf 9150548925446248644652) (lf 103366241058964) (lf 103366241058964)) (node (lf 122610110881991) (lf 8855464093750886432854) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 8191246189211708604484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 136354072682616) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9150620987438333214772) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 108860778528776) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (node (lf 11812503688) (lf 8633895965198249279512) (lf 11812503688) (lf 11812503688)) (node (lf 119310502125705) (lf 1080969471201902650) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177957) (lf 7674728322658879438870) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925125) (lf 94567328596012) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446929) (lf 1008905284120641580) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 8855464081656258527296) (lf 62127843385361) (lf 62127843385361)) (node (lf 135255098540210) (lf 104465013653546) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12684894363) (lf 105562444922938) (lf 12684894363) (lf 12684894363)) (node (lf 1107986125593821334) (lf 8855473077860397006892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401625) (lf 1080990369036763238) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 130855172161606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 1117018059967332359) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 981890284097372214) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 96766418878476) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 1053937981793255562) (lf 1008911879848329240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698537163) (lf 125358956118074) (lf 14698537163) (lf 14698537163)) (node (lf 61030076833871) (lf 8191210137324945391642) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118209782161559) (lf 864790088797028363) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174817457) (lf 864785690750566444) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 1026940575230492744) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 111063425695806) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128799) (lf 136347495383051) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 900818886352912436) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930329) (lf 8855473108646722584676) (lf 136904298930329) (lf 136904298930329)) (lf 3227927))) (node (node (node (lf 13490004101) (lf 3473749) (lf 13490004101) (lf 13490004101)) (node (lf 12148056197) (lf 6715389545532692463640) (lf 12148056197) (lf 12148056197)) (node (lf 113812943986883) (lf 8412679167994082541622) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400238163494748198) (lf 91269397528596) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14027202705) (lf 810731504870522904) (lf 14027202705) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 8412679151501408124952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906513093) (lf 1117019159478976570) (lf 15906513093) (lf 15906513093)) (node (lf 1080995317913600174) (lf 118757993938976) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 18143619751945) (lf 1080962874132037643) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 8633941012189639344172) (lf 12148170899) (lf 12148170899)) (node (lf 679957) (lf 9150620998433449492552) (lf 679957) (lf 679957)) (node (lf 17181802684) (lf 130855172161606) (lf 17181802684) (lf 17181802684))) (node (node (lf 14966579351) (lf 1080969471201902603) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550638) (lf 8855301945472603127860) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376054863) (lf 82472499068936) (lf 6376054863) (lf 6376054863)) (lf 3227941))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 548871) (lf 548871)) (node (lf 35736342700049) (lf 963880277192015879) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 8412616116499787612212) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 84671522357256) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 125905692565637) (lf 981879286967664664) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 123159933534262) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 118757188632596) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3422724115) (lf 83566776221707) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 123159933288472) (lf 3288719399) (lf 3288719399)) (node (lf 114362766885004) (lf 981894682815037504) (lf 114362766885004) (lf 114362766885004)) (node (lf 202317723713616) (lf 7969786163542802956324) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10330573015638421454856) (lf 100064618299446) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 29140480991253) (lf 8412616112101741101100) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257321074708) (lf 1035947775424774230) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 210014640521278) (lf 122060286967896) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1335435) (lf 3375413) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 123159664713814) (lf 15100813457) (lf 15100813457)) (node (lf 1153027620231151776) (lf 1026943872423198772) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345441489) (lf 107761266884616) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11611021453) (lf 3424615) (lf 11611021453) (lf 11611021453)) (node (lf 127005875364007) (lf 8633886957998994522136) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 9150620988537844842550) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 104463671476246) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1677893651) (lf 1080947482513244184) (lf 1677893651) (lf 1677893651)) (node (lf 12819226791) (lf 8855473066865280729112) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 1035947773948379200) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 114360350015526) (lf 974899) (lf 974899))) (node (node (lf 972865490711117960) (lf 1053942377423388726) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11437512784544503578662) (lf 1080983768879988780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 8855491115348650704982) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3309887) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 125359358771211) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 900819985864540214) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 82472767504396) (lf 7181459491) (lf 7181459491))) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 963853888912834584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882211819716) (lf 1026930672914726970) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941677) (lf 7969903249436533407766) (lf 1941677) (lf 1941677))) (node (node (lf 30238650343447) (lf 1026915279751708683) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 819749694074175532) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206735) (lf 8855491103254022799424) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 104465416306736) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894357) (lf 15033491514) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371814629402) (lf 819754092120686644) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973286937) (lf 1035953273654001764) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 122059750096976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (node (lf 10773348923200854310916) (lf 1080990361923141643) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 8855301946572114755638) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 122055186694156) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 9150449835259330035736) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416439491) (lf 125359358771258) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 108862389141536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 963869282075574283) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 1026915279751823404) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 1026943873765376072) (lf 680003) (lf 680003)) (node (lf 25233924214) (lf 130854635290686) (lf 25233924214) (lf 25233924214))) (node (node (lf 4228112407) (lf 963875882433953856) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 1035926877187293236) (lf 4362592287) (lf 4362592287)) (node (lf 1117012018962432152) (lf 8855491124144743727206) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 10625612834976808763408) (lf 123158725189704) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1441187619047604256) (lf 9150485879449511854132) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 6125039683181291503624) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 614411) (lf 3244383) (lf 614411) (lf 614411)) (node (lf 56628540137507) (lf 8633850929201975492632) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466154191170060422) (lf 1117012566570106934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 122055723565076) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 900803497418096664) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 1080983767537811480) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8633977051981774651456) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363537) (lf 1343524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88520954929289) (lf 864791188308672523) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347742228) (lf 9150485875051465343020) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641470487) (lf 1026943874704900182) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018049) (lf 1949806) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 1035945571368353878) (lf 123708011454617) (lf 123708011454617)) (node (lf 4765294659) (lf 1117015864970772532) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909264) (lf 118756383326216) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1417357) (lf 3441003) (lf 1417357) (lf 1417357)) (node (lf 11879637129) (lf 7084369463003828371480) (lf 11879637129) (lf 11879637129)) (node (lf 12101460473106039095304) (lf 900825483422728250) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1071986469458493610) (lf 114359276273686) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3556941829) (lf 1116976279532273688) (lf 3556941829) (lf 3556941829)) (node (lf 1450033) (lf 9150666008041444212760) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1026943873228505152) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 7969786166841337839658) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10671579283) (lf 1080963975187660854) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841255) (lf 1053965469650599980) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 131956429504624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 130855037943876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 126458870718566) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1026920777309962294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 90169349013516) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 1035911484024504344) (lf 129204361732267) (lf 129204361732267)) (node (lf 972891882211819656) (lf 1117002666804314170) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856929871) (lf 7674593216869081333786) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460909) (lf 981884785868062764) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 1008923977697640520) (lf 15101206729) (lf 15101206729)) (node (lf 7986798679) (lf 130853695766576) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690900) (lf 126450682773515) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953559221) (lf 981884786404933684) (lf 12953559221) (lf 12953559221)) (node (lf 136904298930391) (lf 1053968771675144294) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 130856782774366) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 1080992560946429963) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 1008916279908171830) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062975421309026468) (lf 111060070252556) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510409228) (lf 8412616101106624823320) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058124478159274122) (lf 136354475212858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058063) (lf 1310752) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 1026919677798285323) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 1116987273641410604) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1117015866312949832) (lf 14430134467) (lf 14430134467)) (node (lf 17181909238) (lf 118760409858116) (lf 17181909238) (lf 17181909238))) (node (node (lf 10805829783) (lf 1026926274868150279) (lf 10805829783) (lf 10805829783)) (node (lf 4228341791) (lf 7379562419573154644020) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 81372987424776) (lf 122610245001371) (lf 122610245001371)) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 1035937874518523976) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421857) (lf 8634040095779488186420) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926440472734) (lf 7969714090555602108424) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1663115) (lf 3514795) (lf 1663115) (lf 1663115)) (node (lf 10847144912192639614982) (lf 810731499703140376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 1080987068085960758) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801067) (lf 7969714098252183502870) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10403111059) (lf 1026904284635267079) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 1053965468308422680) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1008923977160769600) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 114360350015526) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307817394325) (lf 119858982379574) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366241173652) (lf 8486466138791496826924) (lf 103366241173652) (lf 103366241173652)) (node (lf 103367511405016791359471638) (lf 1117015867252473942) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1157561459784024256) (lf 114361960628286) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 128657491320938) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 9150611980239078457396) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214162190496) (lf 7674701293364533772296) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1187979) (lf 3309935) (lf 1187979) (lf 1187979)) (node (lf 96768164659336) (lf 1008906382290108440) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514274869385) (lf 1026926274868150330) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 130851950936086) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268876933) (lf 819749693805658123) (lf 10268876933) (lf 10268876933)) (node (lf 35737416605713) (lf 7379508371979579588652) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 1117015865776078912) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 118758665027626) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 105557411708935) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855784546461073558) (lf 8855464070661142249516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 1080989269525135460) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 118760544075846) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 1035953265466703883) (lf 1351717) (lf 1351717)) (node (lf 55530236715013) (lf 1116992771199549494) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772442819) (lf 7969759128750899150860) (lf 15772442819) (lf 15772442819))) (node (node (lf 1140957193) (lf 3473785) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 7379562404179991855128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328513094792527882) (lf 1053959967663112250) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 118757591285786) (lf 7584211023) (lf 7584211023))) (node (node (lf 118207768879251) (lf 98959939239947) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607917) (lf 8633895976193365557292) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206673) (lf 8855401035659521736776) (lf 15101206673) (lf 15101206673)) (node (lf 16712130775) (lf 130853695766576) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 131950724382778) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 8855256909476329340980) (lf 1548469) (lf 1548469)) (node (lf 136903762043033) (lf 1117021365481701482) (lf 136903762043033) (lf 136903762043033)) (lf 3326223))) (node (node (node (lf 9740205143286557491204) (lf 3342673) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 1117024657037197323) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 8855337975369133785142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 82473304375316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940553) (lf 774702707851493400) (lf 14026940553) (lf 14026940553)) (node (lf 103915728511117) (lf 9150485864056349065240) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906463941) (lf 1117018059967332410) (lf 15906463941) (lf 15906463941)) (node (lf 1080995317913796814) (lf 8191237162221244547104) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 18143619768329) (lf 1053941275965161483) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 1008911881190506540) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 9150611991234194735176) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105581) (lf 118760544075846) (lf 2105581) (lf 2105581))) (node (node (lf 12819095707) (lf 1053947873035026439) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 8412580087702768582708) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489179290) (lf 7674521149379438624776) (lf 122060489179290) (lf 122060489179290)) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 1117002666804314119) (lf 10805780625) (lf 10805780625)) (node (lf 106115557105825) (lf 1035947773143072820) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025179297) (lf 91268592222216) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503515811) (lf 981883685014241304) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 8855464076158700388406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 7305658333195195957270) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161240211) (lf 1035911486239457304) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 8634103130781108699160) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 8855401031261475225664) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107209818288) (lf 130853024677926) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969714099905612644488) (lf 1026920779659116598) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 123159933452332) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 9150611998930776129622) (lf 135804653084887) (lf 135804653084887)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 3422871587) (lf 136354072559627) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 8855491096656953032756) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 114358336749576) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1116998268757737530) (lf 119311039013061) (lf 119311039013061)) (node (lf 1974509) (lf 8191237156723686408214) (lf 1974509) (lf 1974509))) (node (node (lf 810731505810817156) (lf 900814488306286599) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11215908654132681342992) (lf 8486313016404165951532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252492816) (lf 9150611986836148224064) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023543) (lf 8781505956480817807402) (lf 2023543) (lf 2023543))) (node (node (lf 10403094669) (lf 109955995090951) (lf 10403094669) (lf 10403094669)) (node (lf 1107989974220062870) (lf 9150620983040286703660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882121) (lf 1117019166055792742) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 114362765934666) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73735) (lf 3293511) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 1117018060974129252) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 1008911881861595190) (lf 15369543875) (lf 15369543875)) (node (lf 195719848542276) (lf 104463000387596) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8412580072309605793816) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 126458467762234) (lf 15772278987) (lf 15772278987)) (node (lf 61030076833839) (lf 91270202834976) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 118208171532435) (lf 864790093830291508) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686353) (lf 900814488306401324) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 1035947774485250120) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577650871) (lf 114361960628286) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612447) (lf 136348770959418) (lf 6375612447) (lf 6375612447)) (node (lf 4362592315) (lf 963869282075623476) (lf 4362592315) (lf 4362592315)) (node (lf 136903761928345) (lf 9150621013826612281444) (lf 136903761928345) (lf 136903761928345)) (lf 3277079))) (node (node (node (lf 10268844169) (lf 3490133) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 774702702684110872) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497987) (lf 8486466144289054965814) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012120989734) (lf 104463537258516) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7674638256168252833928) (lf 810731499300257803) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 8486466127796380549144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027366541) (lf 1080992560946430010) (lf 14027366541) (lf 14027366541)) (node (lf 1080995317645164718) (lf 130852622024736) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 48929945329673) (lf 1080962875944468532) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 729157) (lf 8855491107652069310536) (lf 729157) (lf 729157)) (node (lf 7986864223) (lf 118760812511306) (lf 7986864223) (lf 7986864223))) (node (node (lf 14966841503) (lf 1116998268757737479) (lf 14966841503) (lf 14966841503)) (node (lf 105565935550622) (lf 9150449850652492824628) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376054815) (lf 5903651732698609958920) (lf 6376054815) (lf 6376054815)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p41194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53a89bc09303f244b289ac1ef01a544ce21e8468898301342605131864a1c023e9c5310d210a560318294816b1f4c05a511380c6444a897c5db0c6d44b607e912b8a4e034a88ec34901a544661a580d2a1f3187c2d847cd816a44643e6485790ae1ee23d4c05f011e1ea488e420fa1f2083a852d0a5016944a6186908690d3237c4345127812a0c6406950a7816a429c0a8512581221422891c3b3080913be04b84eea24321c429f511f8aaa1c8a88ec50f00be10dc24f8478a123424405a47d78fae02d288dc0b50f9a23743dc8074a23323744388540a22f1f3405a5089a1120a52463c8e1118e1cba88ac3e51891420e02f9082a15f037c03cc05f00f1420e01b80708fc305dc06f83070f811f6602f90828f83017c3e0889310120a4c00580030fb11f0602f87c10fc242ba852d0a50531211645a8844a227042c0f0808d07860e8c0d5910322231f743f4479f802202d43cf879c9027224c409510f863e1c02886c06903fa16840b347cf8f9e02d23d2c3c3016a1e940d5510b863e1c62884d0f30825441e8678208a20b1ef43e451038216053a880c31d08010b1e04682c6a1ff2fa45fd90fd87be102a87dc8e7107b238441e50f98fba1fd287bc8b5102143d611081cea1e7234c42750f191261e9a3d9c7b310fd43be3a0876691a7235446947d58faa02d2876c88b112e23b243dc8e110f543ae0b8838aa1d30da41c55059881620ee82c883aa1cf41a41c450e5845210a2871c5550e3d43861b48388a1bf07dc20250dd86de436e1f583c691c723944719070a1b30da41e3883b11ca233c3b350d7880a07c421650d58a52034a869c5350c29432e1b490ca8537018c3e98807016a1b9414d50d1859202d43cf880c900b233440250cf8fea1ef646687bca19b05dc10450cb871241441e350c991ca20ea863c0fb0c5208ca04fc08905ce027a862c0cf0809430e1c490c1a0d21d9a85fc80d21560d02810c049204141ae83587668f8f237c3e3481f903e0d0285ecfe1113142ee33090938e5e424c44c50b1811a018c11e90b1059242e640190b791be2032852d0a51009428e114842c977b018c8584861816a02743e688dd0f89217e0c581ce9003011c02481d28f5b1b345de47a990c202d43d687d68f372004404879b0f521ee442f90a28fa31f4405a50a3a14601d242dc8cd10b542d630a85aaa1672024449885ea16308f414a50af80e200040a750ad8f8e42ae46f8820a153148c06947dd919a1f72853c7dd214b23343e848258f522092851c00508f142860309096a10701c405a90830f71427e45a87eaa04f409c19f509d91ba20023f3c8df0fcd21b617f8303012a0c8c12282dc90af237442b47a58fce1e7e46f87ce800f06b43f387eb0f3e1e943e7886d016a001c26a509b8fd622d44365091a1221f5284cc405063a10b284bc0b50f9a1e6c3f8820aa12b043c0b247df8fbe22d440347d9829e01c43ec88dd0f71424e47288c4a033025c80c509185261ea4404508f845218d2846c8e7115b2384456508b81ce0822844c809016a1ea43ea41b7812606da843c23d052506de08b81b6a10b0cfc40fc0b5103e420e46e87cca10302ec83fc0bd0809230647587090f631ec4460507d8e821edc3c2507b8a72141283cc27f20553f8e04981b690731d047f143ff8a9e1c621fec3ff019a0ff23dac7b510714146828883a849f0934127873ca07b0f4c81e47b38f66236283bd0570f6f1edc471507582ba0ef2839c7430ec941c63a08786a093412441d506f86d241b63b4906b871641a6468882991c220a23d7c8d30f5e213c20547b78f6e233c3b4506787ae1df2832c74f08e2164a831c379072d41863c5876ea0bf1e2c3b6505d8e821da282dc247006141663db884aa0af1d343c35055881a0ea4425883391ca20ca415c82b081a1ebc427505391c641464728826a09f0d9c1c5504d8106133a825c14b07512326464872e8fc71ecc3f1504991ca233a823c2290c6d41163d788370751220e4728882a0872354415434d86c20d340695041805600b432d503f84a60c9416b503d844a02940e8503b86460b5281cc33d040e104a81bc32105ad40d635c84e50a0940ce3c187072063238c47288baa05f1d341f283a685e7091417982d4a05b025c295844509dd40ae1e78394a0531e343ba50279002237440f502587a21df2811c06d091a1d6c245502180ce03cc0ca8084a03f22d43ef501d83e61852124c0c5019600c2123c24704921cf22d6c75b0b5a01b4295848ca03701b4295848aa03314b427750178eae184280ac7190e460c7c809c53501a5404608a8576a01f1cc439b85ae9ff73fec2a0500d8f1e1dd2805c7550ee5402607980670336130c0425007832e17a2802c5d90ee9400e31190018a4e15827ffc0f906c53ff629f8ffb90ae23744384ff9863e1bfa2d9c5b30e6616b27fbc62d0ef93fd6310877c9fe709fc3384ff18b5e16b43ad86138a4a01b4259843d0919184630980cf0c21130603380f70982021213ac28904ea00c27f7c3d90ef93fb61e9877c9fd7092c16a4fe98ece19847f3c8d11137238444d4fe58e761ccc15283bc8a97152c2ae80d29fc71d9c3c288cf1fc323944714fdf8e8a170c3b44d958b7636527eec7470ed13f6e39383889fb30ce43854fd786de0f741e24fd584960c841544fd386720ba27e8c4710955) (q (ReplayFast.packedGroup 6 0x2932924c4450919491e32f9245912e22ba921c78b0ef949061c6923f8e56198a91ec6bd0e4548ee4188388a4731ce43375237840618ca91ac4e5236947fe8ff923391a243ba918c72b0cbd47fe41e91ff149948be2289034a45b0f7c1e4522b811202348ef521b8e82192c27285f324361aaa914c15d244f1d7c2da52258f260d7438d5223879e09fc1ce52218f221df290fc083034d48763c8855b0c6d486e36485fb0f0548661b3921787ca0ea290ac3cf0ef9484e1bc8398a4230f3c1cb520f8a9e40d28ffd1ff139d483627285f8a41717ec8385209844618c2903c83f208643a2902c5fb0be9480e366869ea403192c35551ff811602341e583c906d20f6c1ef897113ea0f5c3ca91fd8452109a8fdc4e50be547e63278030a3ef1dec3bc8718a3eb020c26851f38f260d7421651f1864610028f7c7930ef947b6327864d006147ae047808d0d3d47a68f08634a3cf1d148f2c76923c743cc20651e1844e085c06951df86720baa8eec81d05d9476e1ed840ca3b3192c33551d786d20f2a8eac6b90d86299452b91d3811e02348e651d191a622ba8e7c34f0849473631e86a0a2eb0dbc1f583cca1bf0c8c86f4edda07a0f4c069809103a13ae63bd85049d2710f425a848a841308248ba809a9d233a440f08eb89d233a4c74881e91db93a4e0f381e303d63a4a75cc1e503c63ae28e5c47910af215c03a512b83e603ec89551c98ca21aaa8e3c7d508560fd28e2c60d238715b42f951c18d8e142a8dfc0bf017a454c8dec6510df946ee2ed8630a373026c8ba820aa36f079c1d1814ea36b15b430185f2a2df1adc8b7509185c208e485f47fd8116018c18981e3212109a63fe82690f4146ce0ff8616a36302bc0e8516d8dfe45b437e51498cb245228d7c6b9230146b602a82b8a357196c39e51a98892111c39e51a789fa46823d2c08d061e1e928d2c3d70729440e1d191030fbe0a4a8d1c3a3020644a43ef814ea343108420f877ca33f1494246519d897212428cdc7310edd46661bc8394a32f14c424951958c4608ca8c9c1fd02c9464618f8363231f1afc388877ca31b1ae4358518b8c9619a289ac06922690efe01983be8e2b1c5c38a877ca31318ec3315187863a07fc89651858d7e1df28c1c1ff2025237611c82c911ba099a8c0c6ff0dfa45fe32886b0a2fb10bc23b517b8dd6034a8bcc10f02d945de105809d22eb1f1c3f9517391ca11a28b8c53522a5404e1959012a2df192c358426988a609a28b6c6510d1945ae35a86b0a2d3433c10543bf877e01c28b3c3690789459623486c30a11458e292848aa2c30e24414884d0815457e05e80bb0801457609a826d006144460a891110359456e358864b0cb20a2a8acc1f10801455e123828aa2ab1ef403a515386561bfa219c4330cbd450e2a79142a2a31aec17d513983f60bf6087816485f30bf43bd82f8a22f154439150bf860a42fc16450d986561002858c6b90ef942960158119072e0a2a850c6c31fd9422635d82fea04f214c20648e58886110439e48e19066209a46fc78b0ee923763fe880e91ab015409f43bf8f761f1c04e43b7876e1cd41df48cda16611e2465c063204d23260f290a0800f023c00348c580c64222461c063214922e63a390d885370c5414d47a98a2e1ea23cdc0650f3516b62d685ae83570c3c0d548b783b644e23f0c1db0fc122d618690b080eb017c03a407180be01c203bc05f00ed01ce02f80728527018c14942c9811a0b220d6c08b035911e603284788137022404d44d7811e135a23bc06508ed11ee032847a852f018c14b429980c60a620a8c06102a1053e030814e89ab023c26a44d9811e136204ec0890139028604480a08597023416548a791aa232244ec8d5114d221e46a8886906f235441b489791aa227240bc8e1102d1e8646687a08ffb23343fe486791ba445a3ccc8dd0f31215646e886690a72154429484390aa210a418c8551061207642a881c9117225c445487f912e21fa432c89710c922c646188b09153230c45448639186218a44fc8c3113d1eae47287aa9157239445548a591ca2292424c84911712256424889490ef212443b4893912622da3ffc8930ffd224645a88908fef22d43fb479d91be1e723fdc8df0ff51cbe465872e8f57231439740118f5600423d3c7a700211e8e3d180108f431e84008479d8f3a00423ccc7990021452e06f805f229544a60319128a07f025481f5037812a40da81dc09520750bce04a82f2a00703ec80142a980d60aa216ec09505b90b5604a82d485af025416b42d9812a0b627f5c0951fd50b6e04a82da891b01b4246416580d205920b5c06902d505b6034816c810b019c042416980d205a20b3c06902cd123e036848e892301b4248448b80da122a8a7c75520bd406e222901aa01301348044fd580d63f528a6c6c30ef9452e8838070a12b07bc03481892129452632b8030a28f0bb48a2c82d1037230c40d51438f221c8a8a0c3d105f544fe36390258f2a409287bc5d321571d5c3b641ab811a078c1e190f703552036855880ca27b078c1079102a2771b1c282510383c6018c1d19102892701b424950f78fd60b2a843c6150c2e211e2b685f88fd743dc3f5442b9126211a211c42b0ef2108a3e0c1e70f8121be424886e8fcb23743f25027a10e0b0c81350f18a521422404c01121e2202289cc10302e2) (ReplayFast.packedGroup 6 0xf944f1536187ca27ca8dec0cb019201b403587550ede1a34347878b23794d7e06380cb0bae185c9ae92ed0eaa289c9af847114954d7e2ef8a0ea6bb01b47bc535b8192031c0358069076e1d649768400a6b30f9482b935788164d5642988eea6a7004c01086c30d8e0a2a929c3d924a54d46414838aa69f095c19782b69cef05dc0be8e76a69b01b403480671d5638a49a5c1771dcd48e691c8394a69301ac034837907794d1e03480671d5e38b40bb8ee8a68b01b403593438c921a329a0c30711891e6e3cd8294a0ab07840f19054a67f047408981cea67b0c5414a51558a7e455443a4047808e03ac042533b8492123299cc53309194cde32886b2a66b1bcc3288686a2470c9c8915333817e02f438045ed8bda3f8a998c56f0e43113439e41898312059a38ec71d0eee1c82997c4dd238944460f0810b02e24442424c677011e1a6411e88c5052a22d4405833b10921b9a996c5cd0c5e0eb42a5532b8ada1c9c39285f50be606a426983c7255a1a6a994c1a909a617da993c0a50a114c964558826a647134c34d53218f224c7e2aa8636a63b234444d865ea6371d7c39e52418eb21dc243ec45510fa161c394872d0cc64b341c5487d90fa220444f883124814c66395838ca62f115498ac63d0cbd43963bd877721c949d60f8927485e7192c8b782f30d554c4e272850aa6231924334530f8ebe16aa986d043112e48c6918838aa6171ddc26f8508a48f1b3431e92470d354c2636586430d3511961ec86c7015e0bfa22ec45d08ca00c2983c3e508194c1604b809522fd4c0e212832f0e114c0644b88bea5ff1d5497652fd8c7a198491dd23b11454bee04880950d8a0a1418052f984ee0e7297bcf391cd20b8c7a6487990f2220c2ca5165812e0244014801522ca141a97ac0c50186025c04a87310eaa4b7a979c097012617da978c7550edd4bbe0a58eb2a5db1e3c3b750ab8b9e42aa975c22f08594ba604181a4a5cf3f843c252cf812e02548b780910052005435c92cea5cb4aec9648a34a5c71af43be52e186ba1c8a90bc0910126485a96fc6b10d661ad437f52dd8d921e1296dc0830baa121426652d98dd21c6a96bc27f0cd54b5646892d3905243a2968c5c9025a41b295fc6bf257d4b3e28585090a9e11a2966c89f10594ad61e88091012a0d5c95a52cb8122024c0e952bb87a6024404992baa5930314963c0c1012e024c4ac86170bed4b1682190e0a5870fac41c52c191a220a487052bf812e02442aa8508a57b18f433052bb8452074295cc2c30d394ade3a9904aa56b1b0417f52b185860f2c34e92ad916221024f2c74713c9411682288e893cb0ea43b487b511b52726158842c937b15842844959812e024c423493392b2009406081650282024404992ad1392279495889330ef226f2958c02501820594061809101260fec90bc3d304420742499c93313db0f4c110842693cb0244049877b137b26f40e84933a0ce3fbc499499b8122024c11181d092674ac44cd89330b8a27b495a89e492671d1c1b78091012a024c1ee92171e66397c1d48203106a20dc0e68829109e048c205838b05c624ca4cdc5c51336264c95ac2232567153c31b52b1812a024c957ced71e6e0f0c7b052178e8e0dbc1ee9054939300940608165255a25640b680c313921dec3bc83d907a60f5c1fd80970122005404a90ab136a28144a883dd1e66397c16182e514e6456c78549c98122024c4c489bda12a074a4c4c091012607424acc025018205940b6809101264ab44e4909512b2277c855877903a125664e490950122024c0e88025018205944e4813912b226243a38367024605041e9838b137a209c41992169393009406081650122024c0e6822313914ab60488093031a06440e64a6787a2299a955c7570bae1e3c3b852a984a2094c39e52a7811a0c143ea52a580c608dc3cc447b8a3610dc33b847aa5470c4c0f587d0a54304ec1ce529f8e921e1294ec1f101a54a6e27b877ca53303e494bc1f301a54a56299849085e30c641789293848a0b52948ce6900763a22947c04b01094a363c886bf0e35238e47188cea5171994944cfe70ecd0eb603483aca50f18f4331528580b245ca941d1d10d394a06384927f8f62235a93ed1e31fb949e63ab9278802321bc00843ad80da16ca1d2c3a50e4e0eb293dc683055149e62e7926aa20b441404d52778d8619a293ac0950646034a939c6b90d5949c63ce87baa14f0184853526f85c608f4163526d80b200c2935c78d0ed949a6079819b0109499e32992658eba1cf2931c0bf017a1bf2406c305067e20341635261860a08e417082c8a15b42b41a0525f83ea045c0b6525d8b3a496e2988490a49314ac924525986f20f5c1cb5257a086213a92ac2c30d9a3cfa83bc3eb20ed494e05781d4a4a30c74202524ba49610b2927c5351ff1492e8c38636a3ff18ec33051d98cf647564528898a17718ec85d4a6b8bba18ca533c34f0859299609c839694af09dc1ca4a4d8f1e1df24fac56d0be925c63668784929347fc53589711292492c3be49498d8e25248ea877714ae299c4b88089011a22cc40e82eb24560cbc4fa90a31499295e4b891ff14d6273e3c5918492e3022c0478089011a1dec1ec83d7129225c44e783690796210440d88b105da095c12f8a5723b219ac53286390d410bce19282f2a49b1ad43be524b8f1a))) (q (ReplayFast.packedGroup 6 0x19c6fa84a11d61215600081230f764d8c0b78067273a125403488551bea127c9af80cb018e02e45168629237a158242ac7bb000205cc6fd47bb80ce38cc9ce806d093e1eec06b8f75270a3e123ddc001006a01c49ce849f000200d4064806d00d601a402e80210f721eec42a87c71eea3c7475a8f85020613c427f8f811cd2145c21b84d7013645a434982df05ae3ce29c5c33908254e260e4877ca6d3076c8a5536183b6037c7a45169811a08f43ce50ab8d7e19aa853c75f078100060008dfa9f8f01b4035875b0d193eb624b8e3a9f4b49fc3834f4982ee45a40384a2d8c5228b277dc6bd26213aee46b876a800300040368f74944b08dc149488185863f5a38bc6d30cf1188e3d9876a838301b403487370e6216d2004c6d307ca4a7a000c4951df6188c06580b900da01ac0338f4909e213fc0008e831cc200242b0871703824da238bc5fb0bee28ca1dfc88110620e3a004c06700da38a406b8629269a0efa000cdfb0c4614747a4849509fe13c477d85fb019602e4035806900ba3a247c08eb51e3a39a404781e90b22035c512856100123d34000816f1d761e2c2f4400980d63c740348eb509e23e0402e87130e2e3e3c75d831508f605bc0044a2589e213f4313877d1d7607042e885f714493d267a48f849f3b1d143b44f798192031c3ca8402800303841838867214e1ee400080709df701b49c48dfa9de73bcc9cc4ef99f3e129c7db4ef7893612847d44ef38942127c7e24e67847a2312311ce672716188a776c25f071e2ef696686648d1f0c345de46239cce01b403386231c7a019c72080670d1d390e47190ee90bb38a4717868f893a38b2311c68f1cce390c036806900ce18843118e291bea38bc70981a526c2217485585c5125d3b0e7618e3c9d931b043be4ec3893238ea75fc7471d7b43048274e4380ce390a733ce671bf53aee75d938e9ccf1a3c733849b094a11440368ebd0c363de275ec06d1ed9399e3478e891cce186c7c2806d093e3dea75dc02300261b0c2344e67892a01b401180131cce4d7424f8ebd1d7e3b0c75d84689d87065c7764ebf9f4a18a477b4ebd8c56189c75e4ebb8d864e3a733c06d1ef23aec24f8fc71f5a037c27f83bf1ccd3aee24a806d00d2008c00f801302de3aec234813f0d86419c31586270c3a3af40bb8ec3093e3b2275ecefb093e3be275dc06d00d23af424f8f9d1d76187c7794ebd9d7e3e9475e861f02ee3bd275fc61b0c523afc0bb8ef68d1f3a2424a887914aa4e749cf85b70d1e292c3a1876511a220a443d93a1093617a42db85870e5a0e2c09c896aa74321e452a868f14964e7c2db87430eca233c7f0939d00d6019c70f86770f051a3e9cf8dfb10f21254036802300263dd434785e0a73f21e452a80670b8a4e2c720539d80da3dea9cdc8d11052413a9cccfb509523eda9cbc765203f1eac467485d82f21634489400990ba216c80f87d1001205429cac6490cd54e4e035806705714e4639b87310b614e3e00f801320ce04fa9c6c869100546f68de91ef04654d16414838e8d1f4d14234468b8d1e1cc4345538b80da4e267c484a11ef54e1e75481771dc93dd67b9849b1ef53db67ba849b1ed94e1627f8e68a6d31c5415d4f4980da4da47bd4f359e6a0b8c7a453838bde13e40e64ef382ee3bca9a2c75b26894e063a08782a6ff1394355537d8d8e02bc286536d846e4d029b4c49f1bf54d2e1ef9070a5ab10dc26a51cb90520e227dcc63b0cbd3b1696a876a9d33097c33249a3818e02e40b7823326c521e69b6936913464df443c85d3141e031c05c816f04663b146fdc0671c6521e69bf8dfb1f72031c9b680b926fa05bc11993690b6e268c29c806d00ce4d2c74c8a0f02fa132c2288a270ea6159443c85869d33032c06380691d31000e007800323953a6630b8e989bf7031c065806900ce4dfc30b8dfaa6ff4df49a5814b144d4d2e063936d01724df40b78233003e004c4cc9371027e4d8a7dcc0c71346032c30b8fb89d8b01b4034849f26963b129bec9a326fa3ee49b480cb018e185c2eb8914a6fb4db49b480cb0192031c9ad840326fe4df44f1890f07ca175c30b8f62a6ff031c9b680c908064da406585d30bbe242430b890107ca3d8a9bec9010bbe26429bdc6bd0cd141962b29064a6f30f441ab842ca6c701a40339362a6ef127c2528f68a6db1e3c3b7936d1f194dd63ac92ec9f7301b40338fb9093e390a9b9c6c50ef94dc63ac9348a2c30d9c8b0536fa47647fa9b6c0cb018e1d5c30b536b8d721bea4d1c9a326d34da47c650338e921b4c81953698196031c03680690c2e18543ab856d0b614d869b0806900ce4d9e71781791be94d8e73b93631bde01a4033936582e237d29b1c0691cee4d860338e129cf3007c00983d7027d39de73b8e7902e63a529afc1731d5d4bbe0bb8eeca37b031c05c8fcf87a608ca516c0cb01721afc2b049a393464d7c0b785e30eae05bc06580c701721dbc976878b046615849a349a3945a4d7c06380cb0ba6185c9b1806d00d6019c9ad91bd13463f1c7e787130575268e06380cb0c2e01a44d14a2da6be031c06585d30c2e01a49b0935b237a268e4d192ef14594d8e0358f1aa6c3032c064806d00d619cc37f8f2b1f9f3ee433b8fcea6bf24549ad8999237a4d6c06380cb0bae185c2ef80c926ba4d7c2018f6326c24d8c2388a26a6c7) (q (ReplayFast.packedGroup 6 0x4b863c992e08f5f1ebc3b354f1a44e179aa77c6c9065e1c7aa76c25f29d70f948b054e9a5124c52a5dc32f29754f769ee949ca9cf527484694e09b1b15946c654e5825a502aa71c05908d1538636d87490f05537e1b393969fb7410c7ed487d8b8e21f2a6ec35d0e39536e23885bf29b61da2452c8a5119d536e46b88a90cf1536612f94d78c761d0c7f454d586ce1d443d554d38c861b6c9fb51f98ce219ac23391f8a9a31e4c88b54cf86ba1092966d2cd071d442e8858722a99b4d5ca28510fa21e1c8aa65c75d077952463ae9490a993226c414838f0712161491f54c784be5206a408fdca1cf0d9c8738768a98b0d7c06954c38d921c62a60c78b296552fe3af815d0b5d4e3e1ae938ea97b155431a54bb8406104aa5cc5550c5d52de2aa8718a2330d7c88c54b58aa21c62a59c7590edd52c615283b8a0bf176482f54af8e861d9aa56c32f0e3952ae34582af099552a612f94a786ce0e22390c44b0e4152963c58718a947095c9ca54a18b76363aa4fc25f071d527632186db0d35526e1019400a9330d5c39154978a42207aa4ac35305f5524e19782faa9230a94346548f8db62fe2a46c44d0cb5148e291852f0e3d522e3ad8686a9131b6c94f54878a5e1c02813d02711dd521613d82faa9070004507548186ce439aa3fc5230ac151f6874838b06ce313aa3dc75b0d214fce1e893f2a8f31dac468882921d20e2c1b38c52a817502c3b4547789de148c286547587a22932a39c8af112e4c52a38c3dd24f928860008a20a8df00044f1546d87ca49f2a35c02b005a0b7406884eea8d307dc20054678352475aa32c02d003604fa6d9c6db1b65518e230937ca8c3154c069545f8f1a1df2a2ec7370d0d516e2b78030a8b30cbc2095109a2121da2a2bc7910c5d51561a98302a8a722ac45d54518e9a0f943c2544f8426034aa26c1230352074aa25c44d09dd5126228937ca54f190c3a192a6a88f14e431a5445a0a2459aa21c3df21de41248b3544190fe2282834d0e920d243baa1fc44d087e19a2a1ec253048a19aa9d5c74327564c22a1dd41928734f9c47454378ba216aaa1ac5c51ad550ce2e28d6ca8631cdc39885aaa85f414c3c2542d88c24c42a15c6d320f950a61f28bd4a84f03ec2b05425a1ce1daaa11c52f0df950862a7862ea1cb1d0487288aea83f1924a0b541d915a506e45e8706a8331d243698782a82f1d5434354159a8e1b4c6a05413a0860e3aa08cbef07ca2f2a6bdc6cd0db635eaa07c219084d503636686db1ba1502e9a288d0a81315c439e54078b6a16ac0ab85e8a80b495c209540381d21f32a00c7910c694ffe0968ad0a7fb008406482dca7f70d5418153f9a3ae414487048e391c61da29fbc4710cf14fd61ef8cf6a7e70d3c1814ef39de635fa9f8cfe127c54fbe366907ca7db118c286539ba7363f729f5c8b111d61e129f4c467050e19ba9f3c8d321dd4f9611785e6a7c71b4c94f53e183da034a9efc3df219525860008960a7bb474483953db84f619c29ecc45525154f5e3a08fe8a7ab09ec33553d38342130c0ce53d1a3a2480a9e7c083033d092e125832105b94f3625c868a896f12dc15b53cb86a20c0a9e4c6db19d14f1e1f590dd278b43ec3c253c38db630ea951c6d32585486e19286fca2ab038c8aa4849860a212283bc74d20ed46e606c91b8a3471ae490d515d84fa45723d2c1e30f49429608790a49bf703646fd47178e921c5a8b4c063254544160f391a2a2070c4c88147a981c61ea2075c7452209027e04880ea807b00f404f4ef980c645a277bcef71df10bce3bd82f294d7088c53551178d7e445a9c2c50f27094dae0fc936a94cb0f5c53253798f264de20c4c1ef0311448e0fd9122a4f70ca493d53c187ca415a45bc061116d40163c69004a4031adc90045ed83f217b297dc3d525f54efe09c9258a07f1a9481f4feb86423faa9dec05105154eee9dc89ca800719dc00153b9811602348eb53b58a6a0c940694e938a62167474953b1865e10a28eec25f05d94396469876692db474c12f91dd1165258e4b689630d861ae44b7897723a622bc44b931692db25b43bb93b10d7e25f43638931067225749da8983065e153c11490e50c6a0f6c9dbc5fb1c854ed6802896ca767474c4bb53b1811202349d8897d0d821ad435e893112ee25bc8e988b3103a0baa9d8c08f011a1ae44bb920311662074044808d05d61b1c49853af8baa16ca9d6c017005a11a29d5d1d10ed14ea63ae83bd274f1ce434653a58c961adc33553a38e1649fc3b5479b8e760ef2001c0030f354e867c08f8f0d323ce2882c5bb0aca165a779c6d30d9a35e242ecef310b9404e01991048bdb047c2f640eb80ce03ac809539f846e0c4c149539d8caa00c23dbc7410f6d4e6621e9162a71f1e4c38f53858862135281bc24b206d441606b910500e14dae29685ef0c294d7e35c865709c61aaa764c3d90f223b2237cc24305511bde37b80d10df14cf6369878511d220dc44e83a70e5619ea8ecc63b23fe1b4c8ec4269808609a298ec7430c764c743b352a7a03e1d9a8dec6772679426e06580c90d7e4daa7bac4d5213606b27a4c5f509dd1ede3db87829bf700ec8bb4a2d90060a5242ac7af0ed5189e313877c8f770b1c40992a68413036410444a183b6037c01a8f488003000403387bb10aa12840b981751c5d128642a939d00d2) (ReplayFast.packedGroup 6 0x41f2b48cc5d258632cab47c3df07895a361f2968b87be315ab44c1b10bf15a1e1ef83c521f61e22b42c83711d15a0eb3283df189559fe3ac967e8227044c08a873cad035a040e856138e82584ab40c0bf019e08cab3fc381077159f60f98616a89f087ca27567b83e6073ab3cc1f903a159de87083df288959d61b48367189959ce11981cca7ab192c35d93d4ace34b04877566f87be4f8ab36c069018e59ae20083b6acd3028c0e856678aea17d2a1cd439270159961f2907cacc71aec81256618b76172456c4af98b76172457c52e984460574974565984465962b2fc539040618da582c5bb0b922c022e3cb050b8e16f46ac565d9a4216f4573565b8e825952b2cc54f2375595e473889b262959562bf94e8aca717142e48a82aca317142e48af2ac470094b11564f8b761724542564d8b8a16ec6a644f389e61df2b25c563118d59263ad8688960b2bdc2dc8b04ac8f2e742de8a92977b2ef41c451938b62464c2d5564598ca2b8c0a58d1cac87497c0e7494180022502b20c2bf2c7558fe3c69240ac7b1d246d2563b89a61a82b1ccbbf04be30f2b1bc29d077958d621e848eac6718f434d563185764a3c15a53b187b64ec2b17c14b1d6158b6af68394ac570f9420556298aca3452940c6cd25024172b13c5db24394ace2e692b2ac4b140431a5623802a04fc9655621867253b29fbc6cb27ed587e5e2825f1885506e44d941aac3b1d34b0bc3e52c2d586e2ec921ca0bf1d6482f56198a9e134604185db09a143b63a590ed0f05585e366961586724d5ab09c74b0e9a3212b08d3550f09583e1f2902728a158363aa878d0bb21db2b05c78d0bb24acab04c0bf0c31581e3c685dd0ee1526e2fd949aac0b153c89756038a9e133ab00c5570a8e034a1a6c793069a10b2affc4f903a557f63ad873d273b194c9ce557f8caa55faafdc083057157e6a838030abef1d2c0a593c121db43b42ca55f5a87254ca471c74111c557ce0a083b69d773aec33055f1861203a484255ef8aca537a970c6bf0aa24b82a67c793299d48ee91d9286a28f0d9c8a355ed84da09f401855eb8eba0a9432984810d1957a612b902aabcf0cac193868aabcb0d9caf1c74d114d578635f850cabbf15bc93355dd81d2203275dc89f1d7551cea3995c68f770c143dd54df8e8e537a7f3c7651fce4af257dc5c90b762bea973d2e71175576e1f286cd2999576697f8dce912302d4448860090fb04b443e4ec1815607522e0c14b0b8211c476055d786ce5756096838aab6b097cada55d38352073aae8c7a10a3621ac26a55cfa17a4af2846d5c7211a1e22ae6c2570729572e2e98772ab934f0482994a6a28f097c8a353eba7d6571a2bbc02f005615daae3c63d0d39571636d87aca827097ca0982ecab8704dc05581d2ab830d9cadfc25f25f956f619c8fd92b77214420555b9a4ae0e2aadbc52f0e4213baa30c54528c156d61b3936eab5f00acad755b38e4656c615884caab5f00bc2bb92a8ab5b16bc2d885310c2956ae0e781d12b53013c09f55a7817e185a428c7b110a141ee269907aab4b09fc33655a38ade1cf2ad0c6cd2a59567e26984510a09567609e82890735566e3b787750eae178aaccc4c30571565e02981d2ab2b117433455938d9a5142ac8c7491aa5563e19c8708ab1b04b41c7558b8d9a1d343c155898ada54a2ac3c6cd067254b2ac2c2bf0d39560ea95927f20e5546e0d4951aab031214267557f853e1a32abec2390f42203c163557b8d1a0ab426655798c9219b2abbc485291555d61b383a8aadf1d74ab755738d7a4e52ab8c6bd0ce155be242868caadb1af4a5150a782ba429aab5c6cd0e0d55a602682b6a4cb19249325567850219c2424cf7f1f16146c424556588be19baaadd55b1635558e2e285c915d94a0e9418766a28f451c1c4501f8e86190c80f9072aac31184334555f8e9a1e12aaec6430db61a72aadc5c71add4cf63a6933caab31b3441c46238c46161aaabc3670e8e0e9aaaacc2f0b8a3012aa9c5c518dd55462968616937b024404b80b7018a26f2aa6c001121d552eaa6954aaa9f08840e7925f034155362dd85c51a9d1f067588f191c5e3d2c7438f6106260e8c0b980e10f81552e6b785b91b2d21267c38f8b1d623ddc78c8f4b1e6e3dfc0f48848aa93193c33455478c861b2c34e55458e8e1d145e655438d1a1a1c15186fcaa83031c30a81c0aa7f07c40e7553d8d9a1eda4c4c0b7018208cc4c4553baa76170c2e58d4eaa772bb42df8afaaa731d1c3a28c5a81db073c0e980ed046551dea3b850aaa6f0ce420555358e8241b2a99c6cd27013e967d2905caa631d7415286490d1154be35e9242a9631d74a585357a6ae1e1299dc64f0c924ceaa96d28121dd54ae3698706aa531a3434495278a66122aa16c6c328595496a2883e526ad548e156868aa827504c40c55218d9a1a6c3928784aa3f080c207551d8bae402aa8dc203039d54662ef900aaa2f097ca88c7412a2154563b386d31f49544e19c825f22c154468778fe911a21cac8e5550f84be4a2c74c87272475543640b88d0aa1705942da55098d921c6aa83c75d0caa1cf2a82c0850579540e7f38764aa034394a4e54ff8c9e09bc33554fd838a1432a6dc64329b553ee3ad873ca9f30a7c32a8254a9ef14bc38e54f59fc2415aa1fc6bd287d53ce36d949d211a4a7aa52c6bd2949)))) (q (q (ReplayFast.packedGroup 6 0x4c408b81a303420ab415881bb0659464609884f91cb6074c158811703453b6ebc386bd29fe117c018866b2f0a5e04b8c8edb1fe35b0cb6a4edb8062055c2b8813104ae3b6c27f85492d62074c0ea8615035204741018ff10e7a16dc39f94070ed2234446d885323225c8aa03cd2d2eee33ba8c8d6f32de2103276dc5092d1a02940ab857102620b6c0b782030376084c09087352b5a16dc8048edb23220aec194927b289e14d4a034edb87fa095c38e832f05561a2476d948f2d675bf469b548f8e821da446d885308265acca40948ead1b055c0988257039e5b1c0d081a9056216dc38e86c92dbe34b4b468cef219630ba196c50903aa1524387832d289d5c6622f97852f0213e472d84ef20325ac41a5852f08025c62bc3c6bd08ce559abc2c6bd29fe192c334866b08ce5bbc27c84f109be5e0ca419761812e39ecb5880d3289e0d7cbb0578386961bb438e57818d7a5dfe1e991eeaefb1d741529528ad730d7c1a596b8aef70f4c11491f2aef30f7c5ee5777a7be3092b90c1cd24be0672b6fd07d2dbe31741f59720aeeb193c137829d06fe0952bb9c3b7055619acbb8c7390e620eeabb7c29d04a95ae638a87112d715db604282b8ac7b1d04b1e576b87a608a40ea57698bf618cabb3c3df15595d960ff8400adef5554b4a95532b9223842fd81412ded47162f985f9238a07e406957638eba1a32ac6c8292b195d8603f80feaaa7554c64c575fa3e207c40fb81d0aebb193c139866aaeb707b47f1575983aa074408888d4aeaf015c09f575587be5bc2ba9c56f089d5d460498fe3018e00c2ad1c75f2b450a261808303068e0b7213ac28904e95d3e689974d8b723482ba5c6db2573190c95c573387ae07540e881352e655d261bc9266a85f0f7ca1790e0ae8f0b0c916574585860ba2ba1c6032e7e06f431957418b761714682573f8c0627d29b2c5fb0f0d39de73b8e1326ca37ba992d3250d395cf6170840aae7717443018632ae731ba4356573785c2459ab9ac6c90bf61e22a04c75b28115cce0498030ae63192c35e93950dd25bbc356972f9fd65c6aaa0c77903a953de09b805aa87f0f7c6775229a0ba236c4298b772de62d9273dc0971cf53cbe2b28d4c9e0f1cdc398864f245216d449995409e071de438d4e5ba87e13bc72bc54929ed39367268f2f1cb60b947834e4d9c9a0b841738e569c9b39341718f02ae5b0f941ef8b46ae570f7c1e35729ad864c6ab93c8470bee5c962938616ae4720f4414972121ba43845e4572197b65204622571f827208cab8ec0970d7a19c48fc84f1036647dc0e855898e665622b8dc68b2c92406ab8ccf8d1f1e1e047b256678366599ab8bc31905b14c6e2b6931aa45348a4987571586320c7c356571386320b52b88c2c307895c3e1ed88389e973c3473282e71e955c360fa8166ae173d1c72f82e71e155c2602c8668ae0f091416d570583ea045c0b25703884e3a5e0fb8fe29be337c44874e7b887e00c273ac5c5198937e6b7c832b218937c66fc8e7b1be205dc73a4e17820605426fcce171bf205f474b4e1782e205cc70b570186460b72b6bd6d716895bfe1de83b903f6059ab7ecc2517523394b718dc2905720ac1c456938f0e415cb49560981765822b1ec74b2c7909d61eb8274adf70f5c39c8731272229941cb85ab03fa04d40b25551aaa217e2b7cc32b0e013bf6298848c8fc33bf47208f551d961f8479452198e9a4862b7bc5b70b66552aaa0c7310e6e501caa056f59fc6073ab79c3df08195bc61f28c4aaddf192c35e92010d620914b6856ed86f24c6ab75c4e10a0942d606680d1091a42d2aa0c2492a8200c2b74d19f26721c72470d4a711c24862b73c1b10be908060ac8200adc70b0cb3b427584ea5b34b7156e58eba5b0c39e56bbad1a5aeab71c135072d5b861ef8c46adbf1d043b488cf1fc25a8ab6ec8ab0d395a4621e96ccad075a0cb4856db877a5b6608d873cadaf2fb41618c408b3316642cf8246adab1d7ca0456d38cd61ce41ca543d8d7a192c358943d2da31ac437682d4ad9f19ac39c864d0c9e0e6c3e6c13500610c3e38e93390d7a1c8c3c887030cd647e439b8731207e5afca03954b0bc23d847bf8f371c5e3d2c7c18f8710ba07ac187808f0a32017c07087ccad7f5afc29a81f903661852b66c37b06fa00c2b61c37f2d8559b603580c92cd95b2eb63819d02b63f8ab64c5a50b361cf2b63c15703395b163059400acd7594caad5661acc21c04067824902aa59aab30c0c9065659840184fcb9f9a3e643c08fcaad870e0401856c18e021c7278fc1bf210d3b6e76d8f3b1e3e3d9c8898eb6ad7f14d484380cd0e015af63c187890e9233f41ef8d44acf759ec07656bb997e0fac63447a99f063dfc78c8f611eee38bc7c58ed7062a19dc0f187a8ad7300c4b5d96b90a6d5aee01880d3042606bc0e756b98c225ade0d985f8ad6b0f7c3c390fb07915ace63286db18c5523ea478bfaacc305541db565dacc25972b58c1af0262084c0e656af8ebe15c41c0873cad5b1e14b55c3eb19695a8eb518784ad5307540e982131fc55a9e2fd9438ad4b0574a5f85b30ade1232b51d45107be3132b50c75f20e95a7e0578508ad3b05741db569b82720e72b4cc73b077148a62f492290bc15a5e1ef93c5079144561ef9114ad2b34dc2e28d08ad271d24653568ba8a25a2c3c25683ad06) (q (ReplayFast.packedGroup 6 0x5d8c39c83c0a8971d749a4543f865e1092a1ec06d00d61a2aa07c0e90f75501e036806b0d161b243db47118d821de43888302a80b07fc20253fba5520b72404c23710124e7a9f4c78f281d47663a491d8a45305c491453db8d6a5ce28e0c0af23814cee1eb969aa6270f3c8f952d787ae5672847c795211d4b1e36393e8a37b1b149ed409f83fe027a01ec0db007942ce35c931294d71e3453550558d8a5d720c4c10f0311232e3ac96069193076482a42c5858a232a23dc08b11910a6633b847b21660a62466c677119a46f2914c1db1c2d467e025905aa3235014874512d890a1754267435586aa0d14069510fa1d2314a882c0490109295e1ea8a56a16b19a4a7f845c9f0f03ec86a4f83a3c61d9a207c339081d3dfe18f92989eeb56e4b794f07a21e1c626f8c64925ad199e7438e2f02e63ac2051c0a327f50cb602980570399057e06680cf0df9054e35e815307ae09fcb6941538d7a054c1ec80af04f651520a9c6bd02be1e442aa97810e461c6419786c9065a054ca378a21000227043a085ab87be4d5a196c6bd0f22155488587191df619a4282864b290d054e35e815f0aaa4afc3c8872306be16acbc394ff08be00c40a9832d0bcd054e35e87910e460d7c2d5910b0e32088c09885d12802405429a81af2d62054c27c9407287a1c049ca8649055654a22d5c7910c5e18dc10b9014865b1e442aa872306be442c38c92bf065a182429786350a120724910432da3c25b14069430f8122025c285415f861e5e04bc385e902be007c03380690172031c09f823314420004ab18df082bf0c3c2f497812f0e1af4a7f832d1df619c433482570c9a199c0af85ab1dad3bf604980970bf116ae39887370bd225642d59391006217ec0b091051f11057e35e832d1df619a4326864b061e17a4bc39477014a057c76b4edb8bd23b5eaa58f8890933bdc720415fa9fe19a4326864b28ee024401886670e621cdc33885e9216a3c1c76b939120321be4b18815f225a1412333d249233e1412196c30f0bd25e04bc386bd29fe117c1968edb0e6e192c324866723222124b3381b31dfa17e427c84dd1dae185c06681f30e025c7276bc161272121268c887310e6e0cb42f49229091e3e0c42486112a9604042f48f771f0e3dfc76b851d086e07947ba484989f2512c42496809f071cc439c81171f060f048af9469010a0d2c15b5191a32202f41a59504a45342d48c881610b623bf42d7519185525db41af82b4a20b5554b4a95c92aa5408e3ae82a51f1705841de4edb8d7a19ac12b830f2f023b6c35e866b04ae53fcbc39781061e117c19680252e625bbc9248a352a96556c3a08ff12ded3b6e76d95552d2a556cb3596512dc639d276dc30f146b17a47c4432d80625d5c0498091016e0304b39430fa9065e1c35e94ff061e19a439b87390c9a0cb4811803104924b1a196c6bd061e19a432687390e6e53fcbc297812f0e51dc0488031026228d4196812102aa055c2f0861107fa36c43a0905d119e3f847e586c92d465ab462e432d82621af4334864d28ee5e1c0d7811703763b6c32687310e6e3bec35e8f8b0a0a15248cf86151e0d0c3ebc386bd29fe117c19687370e720c3c8118e7b0062024c2fc50238262599c0d981210bf2055c0a984dd0c2d0c3e196864908be5e14bc09787061e009406080c3018a4cec20087010c2a3c1c2f0954b1f950c3e196866708be1af48fc8a35061d3e2e81690190b6928d609887310e721cdc2db954b02ae56b40d78120861f1af4196866708be47e409886490e621ce4a7f978505b65e04bc3830f09fe15242ac86132d62034c30a834b1e0e17847268a350542396e0aa83bc946b3e2c5d992290d92080caa0871a861f1af4196866708be47e409886490e721cdcbc29781146a04840aa83fd1cb60c3c8fb86c91f175a0c6d8430f8d7a47e40ab848f02625e1ca7f81cf0efa063cb5c830e9cb713e442481d2946b1af4196866708be47e432487310e721cdcbc297810352045c51a85090376396c1de8f8387760a84a344e5b8262396c76dc5e10341396e72d832f0e3a5ba4b5f85b49cb7396c69b8bb3287e3b6c2054e5b8e821da446888db107a214c72d97550815396e62e90dd196928d608b81af08be5e14bc08e5b205a4064adb834b0b6a10042f08fca865b1af419680930122025c06085092e4e28d279bc34b0de21c7276dc84d107a339491682c31bad0cb6bc386bd29fe117c018866b2f0a0b6cbc0832d0ef23b6c2ba81b30bf213e427884dd22165d8276dc10110923b6c2f0954b0c223e0c79b8f871efe3b5c28c81e5035a1fbc43784d509b210dc34c8f772a4e3e2a7c1c131022e06f40d04edb90921de409882571db63e0c27f81c90e460ac4b634f838262055ca0385710a125ac40e685490ab256b4069900906960aec194871a9db715c43bc81c3035e047428496d50e7a15242ac873f01a6408c1a596f70e361b24b6f96b2909313c4277852f23ed0cb6bc386bd29fe117c0188131065a15d40d995ff0bf10cb6bc386bd29fe117c01881310cd65e1416d97811db61784aa5861123220cb40aa977d0346123c15682b12cc22122196c611026204041fe877d065a074c0e784ff220a063c7178f611e6e3e1c7bf8ed71f06017c07185190f4944161fe816f03463d8479b8eb11d0e0ab48828f18a80f1ccc39a8120865b) (ReplayFast.packedGroup 6 0x1824996580d9556097c591580b8b922c5258cc5c91631602611081a6b00f0d2c15082bab00b3dfc38c58038b922bf2c00cb29025a30f2bffc3692ffb0b0c1e555cfab9e25c2bfdc6510d595fe678e8eb507463d92941c6430d964a0aa49c3dd1fae102c15f9492afef0cbca8257f58b3a406abf9c44b0bd613babf8c11300615fbe19782b4afdb09ec362866a9fe33fc40184f7f8a6a3dfabf5c6bd0e315fa629a852d23915f9e5bd8d41058632e2bf2c77b03a15f8e98b85c52a055f861f5836f07895f7e366869cafbb194455257dbaf4e571abecc53526cd4f6e32893daafaf1b0c33857d5822204542fa57d38aaa1412be8c6e923915f3e04a83251f0d5f366d285bd16515f2e270844ead331cccb4c57c98eb655fcb988030af8f32e41f58c628007147c00157c5864a0b72be1c525092141667eb83dd20b15f0641b888707521cb42cb57bfa6aa4c1a33ac6750e154d9e19586fc90471fdc4114181a6ce06040bb8eb0af7b1f9c0d657bb821606b2bdcc3d303a13a3e95482d49d173a3c2c88e8a867f0b8c182833eaf6f4aa481d44b389664e6223cc4370a2e11e2bdac7470e8a31aabd9c11b02d95ec626985f2af5f0dbc1e357ad968643a45b657ab83fa05aabd4c3b308455e9e11c82e1101928b61868a2c841f00bc016838311c9053e0ed820f029d4216046830505c24212bd2c7590ee55e8e3c68636ae1b03b40f781ce822f045cb8657a1809204fabcfc0f304655e760b581690176005c042579b8a56111424957998d7a4892867c6b7219d5e5e0308063075528b677c8a2caf2b011c15951418d824502bc9c77b0e45385e3ee87a10ad2385abc8c10f02d15e3e0fd816aaf1b04b49a8578b82ba06923d9c5870f663e72bc4c2212f0b0f4c8f95777ae625b0cb50576d80b20a2abb0c113027d572e3ab95caaebb09fcbae83950ef61de48cd866aaebb1cd439c876f0eee19aabaad6cd006204cc1cb57398d1612ec15d441190a61042896c08322595cc632984870d195c8e2e48a88ac8f593cb23488d8c0206b43f3888cae3b1ae452657198d9a506c95e570f8e0e4c0432f56fd99ce0fac648543f907250fca9656f7a87e25c2981c6d323fe42f444d83db117a4c0aa1fc3db287d5bc633484f12da139b67c98f531cda40ec1718f40add30a943ae96df8ca21a22af8c51303d657c2b6ac3f908455b4e1ed828d07715b1e45488eaad8b0f3c8cc56bf879e5ae613f9198ad6713b42f956b1854a0ad2b56c1eb07e256b2b51c35d0f260f44212569b90624382b46c35d0f2655cc391871b0cd614a4325870106520ad285ed3e3217a47fab41d2ff26ea5a067ea82b4ace7088421155d58bb64822ad6c0e90a264212a82c63d113e22c4a828660aac31b34b878429065e54b2a0ed41d0d35520e02c8e7a91c31d3447053af8cee3dea822c74d208a415a854c1ed012603ec854511b80be446a9d4c517086e11da977c10503b206b2129c2d905aa094c3554417883a105c3be50e78d4e486a867c64b0d59283e507884ca0f33c641d18f609c631d148374a558d9250f2528c1a913d5292e148867a93730fac4dc4a4593ce0f944ca4a339d664bbc71848cd8a3e08dc4664a278f264932507c83d13d70da41e349c78aca164a4ccc6770f6d25ae867807290f320f41e2458d8f2646120e0c06d00d221e452a858d144e070452589c714a227ac4b58a330ebe26641b386d321de0004a1c88d1141e17ec41493af2baa24524f5c9eb0e6a27ac39d887914aa271c52881c114961d0c3b388cf1fc21634513806d00d2439a4f5d3a913d621e452a81c114961d0c3b388d1113641e48158a45280f095c8ff53a990f229544e38a510382292c3a18767119e3f842c68a27218600244cc4a3390f229544e38a510382292c3a18767119e3f842c68a2700da01a451990e78b6a17eca0c4a338b1a28cc51350c38ebe4d224e3c58d144e430c4cc875f2692430c4cc89c721cd4d762fd88e2938f25ac2db887914aa070452587430b1a289ca4185d50ed22454468812d1052271a873c58d144e1d7c03680690b6228ce2b68a32a18721e452a81c114961d0c03580670572095c86185b70ed2439c468896b113609fc8ff8a44a1870004507806d00ce154426741c18b1a289c43c8a5500da01a47e381c1272217ec2db94069e371c2433ad27f0ecd163633a8a4b0b1a4ea44cc458dab5a162406580c70c2e16341d18f1a8b1b01ac33a8a4b00da1a2c36495ad0b1221e452a80cb018e185c83e858b0b1a4d7278dd5ad1e2b01b40358f150b223c6a7ddc64b0d6e558233ac87914aa1d147dd89990cea25ac1b3806b00ce430c12b82b88ceb56b443c8a5500da01ac03382b904ae09fc78e8f7b148a163433a8eba938f43a44e34fbb90f229543a2806b00d2019c15d83b7065e0f6c7dd87af13d559ae03580692cc31ce439883bc9f7701ac03483b707b6019c15d95ad0b1221e452a80cb018e0d7430b8a510ce6032c064806d0e061b4ca1586ff0b1616347dd55ff86d21eaa9d4c06d00d601a49d455b981c2037c20855b781c6039c0c352718a2245527bbd27100e921e643c935b133121e6ad688790bf601b40008a0f2b6e289c2c8858b029624542ef8f76ab6f174c1d655ad80d23ad2acec36f07ba0e9aa82d5c704ae0afc17d548f8d821e4c1ab871aa90f01b403580690eba))) (q (ReplayFast.packedGroup 6 0x1a1ac64c0550096068aaddc3792d410f0e7b28f3907863b6294bd5bb0e113c161ea8277233108b611691ba9cbb0b0c79c48518672103c42887089b2f17246cb4e59812e14b494b4e4f9e0a397472782e11cb137be3bb877b0849365e2de8d969637153c28641739d5e3a140b98e2c95f72bec58d466783f23f8a0bfc3d303a905d633381751ce605fc6fa417582f605d46f7570f8e661cec1dd51fd8f2a0f4c8fe42e381120c14171881e9ccf18ecb874e13861a399a0c0c1811c25631e0d483c30bf2134ca795145a28a0e22c62c6cb0e0d630e362866eb1831b2486758bfb01e2342c5ecf2907463b2ac5dc0e5103d62e61d4858b20ad62debf090dd05921fae3f581acb16b114426991c0b1671cd453258b187d60dbc0a585c313c962be86e83eb0352481447158ad85865f82a56d05d07ca236c83e88530d9252b420558ab8262494ac52c6b90eb61ccc90691fb03626292b21d643033962a63b488d11052528c1c458a78c7a537ac52d7e90c2d628e1b3978d11a23f7ac50c4e523196266363969eadbb1ce439883b8ab231b2c32196dca53b1b1413d93949e63144c0f588669e130cac94e47ef81ca62623e5d59107ca0fac561442987a610a206ec51301ba06b43f7909f10de1f2c26a800501393c167828f3105ca3c22782c2e705c63c12389c31f0e260d8ac4fc3cf20c5627637b86ff0a5e1ac2c4dc4df3129620e1829882b1330c2c3e858978c9619ba86ac0fd21a91a0634086850e7917ae30c85eb0bde4832c4ac6b92391225644a880ab127145418b87d0a1ab0c7c86a589180360212c47c49722f962363898560b117033416e57f3a4e65fca341c683311314cc24956d983f605b2a01c2af08451f7e382940282a31944939400f82325b62006c00d001e05443ef8294b10f019c07a80d2a4db2394936588580160a4a03ac0e300e9620e17083409ccf0234733588186561012c3fc70530fd558e90389eaa1f343e42da555baac6556ac11c6c106a6608a9fad3f51a7d61f6c3e8c6107d632dac3ec3e507be313abe3d7c707ca61f2b96d72d16920fac5ae587f81d242fac3cc6f90579384e7758e1302f63a52c3ad0172d56317ac39c7410f09433606f90ccb0df5c8c5d9586d8ada47eac2cc1630ebe16ba9c3d3871c4d42460729090af4761641805103846e440abb3c6290bd15b8621f8468adbf1ba4b6f421b843618caac8d767155d43b65e88b5104be324220fc78b083e1dba80bc3df07ca313280ac6152592034a797c0f7220935362b295f68b530f94b70441f883e15543ab87330a4e353220fc41f0d6a1e2c38c86eb22161c8c2d4876d25ea4a643ab87332f46353680b861703f248322d4c5a90d6a1e2c38c86e90d9216dc797918b202a49e42ee94c51a9a52cc2fd878311ce43b45788aef1562159431d88c706de2b126a6d0351a9943b62fd856521da052c81a8c6ca98b1d2cac850158b52356c81a8f2f8d6a1e2c38c86eb22161c8c20f98751e5e07e4a624f2fa02a107c35a878b0e321bac885872330ea4a6422885a90d9217ecc39986d24f261bc30c81fd15d61e2c2db876f1cee1cfc091878311ce21ec7978586b0db16a46ad878b30d961ce3c59872a02b61d435a878b0e46107c80a45a98f161ad4391841f0eea61e4c3a85a9202b03d40269015010a07e4c39d86d30e561f61ef8c508b531ad43c587190dd216a4c3dcf7b1f0a127c7194fad893e3eb2c3cc78b0d6a1c6437485a930ef3dec7c284971ee516a692e925b0b521db2c3ac0150052609423458738bba175c30858718d4e1422c37c6b50f161c8c20f860706be4052c36c4e50bf21ccc3b749e3803200bc234441f80021ad40e0945f0d6a1e2cc378723065e61b40e0806900ce1dd42ee890f1cf24d6c73b8991083e4d644f1586f8aaa0702c36c78b0ede17ec39991fb00022832c35c35d0579589e1119626b0d3097cb71586790a643f2c28c0c3016e0ae4c2882bab0cb0a9415d586382724b2ac30c097012a45aa514c5bb145137c63618df0b0bf3f748248fd6b0af1544c2b401d8122024c00e81ccb0bb1724490585b8b922472c2cc015004e6162bdfc0e92f4d0096bdf93c0803b00740488029004a00540139733027d61661a9828ab0af025c04884610a0d615635f94b4b0a71de44c4585184ee0d8ac27c3530e35613635d9304b0971b1c7f75337812e025499b58498e6a1ce434356ddae8a0b0cb6e8814b08f460435758459dc605dc753568d82e639fa7bac3691ee926f636189bd08c20c3a79ac6bd2d19398679a8e60b0871b0c33558418d864e529d3c735274d60fe3c99214b07b030c0608400b0774b8481052df818a030c04b809525bd60e63ae8404b06f1d74c1b51cf87a2473ac1bc2a50d1a1ce41dc5835a57e4602c19c0c501861bf48a78700a3f31b0c8fc5831805e00b41c1582f854a0d4c15a582d84ee4cea9fec30106064ff4893582baa064c52923c50d0a1211442699246b053137430285f2b04f1b1c1a283552c0213742845825812a025c8b7582387aa09dc17d561187be5844b794a0f941e5bcac10c5d5243d607e56e860315b56076269963281e703cc947581b9136472e91f91ca847f08dc11f8388a1831d1c86094a6b03308a43195093a126197ac0bc5110a7d60562899154b0270aa4159581184464c7a7c1c7471f05603e41e90dca65b) (q (ReplayFast.packedGroup 6 0x235c3d8870b065e455410183d9015e5d64181545da1fe30fc2db8c410e821da446b87b10d8e49067ec8b40a46f103c91b8bfb10a243fc61f945d0d8e4902a2ed0ff187e3fbc920d5bd168148de85385cf182e490487f8c3f0e9622ec7f092370f0a50861ed91fca48343fc61f840f0e0e48de36992ff1871429e853981917f5476ea988bd4a14f429c620923722ab1d04ca28766a14f650c2078c3922aa429c6205155a1fe30fc3a49514a14f43fc61f86d30e924b9c9209428854f1b4c3a492e6843743fc61f897512f250846059155182e174431786330436151c101822f2c022fec1538c392d4a1b4cb078bd4854f2fecca18c410b8a51b482e8bd511b652fc15388530e76476c8535155a8ba64d45fd94290e96103c87f8c3f25ce1b4c61c915518821774ca1c7550ee1455687f8c3f28ba64d45fd9429081e1d2c97386d318721b6436b9421181605bc4b9897722aa390c46b85ff10c61ec47ec870b16820cf43e8929d0f7a30cc2df93d908aa420c25854218bb65082c9fc5dd205164d63a5840f045e18cc2db85dd18821d9446b87b121fe30fc1e9842d065e1c2aa2ec97512f251745fd822f0c6a47f41fc83f72c0151764658c4122aa235c3d890ff187e103c7ec984b168145563a591550c5e153c60585bf0ec945562db876490a30f7c5f4440f8a72103c0a4c2230c6905160a481450f3d103e29c862f154e14e42db86350406103c60b85cf18821d043b288db10a608a4ca18bfa881f15943a585390c6a080c2db90ff187e25cc4bb822917f6455462085d9181614ec29e984b168251743618c3308aa2fa41ef840f10a2213442586d9113621ec7f086650cbe161c3c3826104b618fc09385ff0f3d517687f8c3f0a7218d41148bfb0e9616241018be907be103c4258c211fc259bc3c2945f271230e436481bd0a121d542fa901b28b94556ca28fde825704ac8aa57c18a523c22b17c5c32c5d43feca390ff327e310287fc55521fe1e44c9a8c0b297216dca5e82031872173c60b85dd154e5f048478bfaaf8311c43a794c117aa50a40a597c1109e1032ca3c791327e4bc4620593fa1fe52f41018791297216dcc9f8bfb20ba651646d885332875bcc5f4594183525cfac9fd0ff327b08a4a5e59358d7e156c87f879112ea25e48a18719221664d4610863501f2034c29785f7037a1df2c70c26f31c164eeaa18529291564de87996f2b26b43fc10b94bd8f2252f287fc5550f221afc38c90ff188217ec36499350b6e1edac9ac6bf0f2225d44bc9934a1ff49e460b86bf0e961e44c9b861b0e460cbc38c86c90bf61e0c477945f07a6214c87f59398c7619e2c9bc6bf0f2225d44bc8555326b601431b54858d8a0f441a7948491830ce436988c1283164ce23480530a1164c612f936eb08b61146f586db1bd9611636686d31bd13bc6c228e249d6f3bc475b81771c6964be36184e108be142ac46c529311964b632186db0cf564ae0ef81dd11c564a68e284eb01a6183e30796e6b24f194432a82dcb24b17942ad85e6b247192cc90c153323f11849bd541b8d9a506c98a591d8d621aac19286fea42b1e5490a52e7a5ce1c1a733c6d31ccd2ba62e285c90b762ba2c02d8050e45434604690d0b237015c23454fb8c9253eac8cc0f90465645e2d8810f23255fbe14697eeb22b0a34817591386d20e32966d2cd23fd644676f8e9d02ee387ac87c327055128b611e8a2cb21b052c75353f1a7e22262c6ac6d32a59608609c9820845708ac8b858978d6e625ac1cc3db31a958ee1b788c6a5bb097ca6452c18c721c9496e86aca49b628439b920ca37f4b0482e51ada58a22ba8c7c72b2c753c060fe86169d3745248b5470d9e023c2c1d18e9a869b0cac0ff84050e1a643cc8883d30a6a0d348d9879522e30d6c216434d865607fcc86991107a607540888e970e1a643c04985350ebe0d348b891bf26360ebcb989729009246b2386c32b03fe6434c88806d00d607fc1958535231e434c30b84050ebe45b43c9806d00d600841e981ff065614d42f78405085a59acbb191712df20d5c38696d0a31f1e54036806b07a607fc1958535249a10b48c7983922d964461959764a49b14d48b8924d2df1643e0ff832b2306024cc86d7b908014da60bb9368b2171684bd5584f8f16613a5dec369177964263c783cf084d641e23097d6ad2301b4b48590587ae517ac81d1a909156406015802f23f211a2c7fc13d026a4e72c7ec05322e563ee36695c6b1f3074402781ce90af215c9d456a1853a5a82a2dc2c32a8d045608a945aa807500c1db58f785420fdcb4e52ad8d3a4ab41e255f986f25d24afc58f5a3da0a14c6158f3a352123a926c79124996326b66873ca0eb1d6c15290752d3a057439d87390b5e16c48af853103fe121c06996e5063a01ecc6482b2b1e3445462d58ef8d6213e418058ed8d6a1aec1b158eb8c0e5b9a9bfc6b926fd63a6a818664b1cf00bc16a82db064a4d7ac72c6593141638e0cc8f2eb1c347b43365319913620a498c8660aacf1afc9104db39b6636d2a2ac6c104f2515285ad0b529fe47b422e9566b1bf177cbd25053a94e414ca2854998f261b04a4c517b8dda45eac6ec3d52d9a0e6ac6dc3cf073963661e796c500aa418ac6bc37902760e62c6ac2bf0789634e1ec81ceb1a31214c67c2a50d1563363b581830fc62362c65c653090e) (ReplayFast.packedGroup 6 0x333211ec23d061a0b22c3fc23d30fd5a3635d865905a21ab297cd68d1c490f561ea92f8b187140c0ea588fa81a37529dac5750241403e807964881af02549da400381ae000a8e8c0bb019e1582839d07323a2551ac46c5c517095fc603380492fe162161d9990e8b5f15b42d753af9f1e4ebc78e587997722f1485e8bbe958361e456085bb156561e62de85c919091f7e28a87deb0cf116cb7540fd81fa1582813d02727c5616639a87390d116066228827b31855dbe16886592edd5f4e03f82b2afa31394c4a57c1b2061a42507c1a9141d5e4e364937e84ab196412a578b857e0f22ba1c0830baa5e2a9a8c72726a15cc62948560adb7475c8248764adb30f7c87956d183b648a43ee87f5041500961018024ad9f182cc2c56bd8ef25e4a879c40d21e643bab52c16102415a7e37a91c8ad2701b4267946eac7f09ac13c8030ac1f030c20055d3849e1a041528382ab7b080cbb4559586d204b4a9a558997b643745e4558387ba5eba7a3cf5f1e8e1c147b352fd86d24bf2a8ac73907025652a83d93720b952fe1018f74a973180c4bb54b59cfe3b8c0b88ea6a8bb095c9ef5429860a237225fc4bf0c264e429ccc3df11c54d561ef89eaa5ab1cd439d93fa82330464b6c526f8e721cd439d92a904965f14344526b87d6415a07dc0fb2f8149963a4992ca4970c1c937433f81b60cfa866c1db219946560f99194a48307940d640a387a6028a728c7371ca148de28b92d4a3b703f4c4651c58f2a6062116c55d045946de288988ea33f1d6cc65471381fa1c4a8c5c6bf2fa545061ab9140a2f31d6cb9850e78a5e439a61cc6bf1871455626298e2a1ff1adc8c550ad8d6a5f420dbc1f5036d429e033919ea14b0f5cb675083a7025af282dc56d238940ce8389692a0330e04b6d4f2b8d6a5b42144c6c105110a6618a82989ca315ccac44d4d8ef25d0a620c0172149171e57485c6987f0dfca834c398f1652d2619d01b27321422615d8790575308602a905a982f1f744029885236d302e1ec971297f710545f4c41b0ef92f562f790188137036c856809a8f371ccc3cd4b418e621ce4c794aa78d86153c4bcc4610a0925de3c894b88dab0cd436a870892eb1b24a984973865e23b629c870a918b070c284488b87ba1f42428c14b31991fee1e9835b044a10b2132c3eb285505b60d485f8814330ac1328c41014249e460b40a182da21441328c410f1a02842fd87fb29664bfc3b68bd517f616dc2ee8d4d154d1fee2c48c0b014243fc3fd8c3e90a3162460582651882028487f8c3f0eaa1fee37b8c3924b61b4c2388fbc82db05b41328c410f1a02842fd90ff187e58342ec8c390c6e14e4819416d84ca310487f8c3f04462a9c3fd87590eae1d545ea86f7182e05b461c814b0da63b323fdc0a10c3e09949358c408fa30dbc95b46418e960f7c87e93550f0d05b61328c41014207f40b68119023619020b6c167119605b2320cc170e96099462080a103fa305c3c687d10c8215940a08265188202842fd90ff187e16dc2ee990b0b2a49944458c3911da50623e8cc1704ca31040508565028217ec61987d10b6e1774c8585d90b2a1d6460588850e7a115444d86390cbd1f461328c41014207f43c686418c82497c8bc816b044618dc0e684f50bf23082320c2652c7e3102257c79507a6492c8fe44578a9e1412207c5350df90e9609195d284cb02842fd8e4317d20f6c1ef91fd17f5086e36988388143086c3c68c410e821e545fd90ff187e25cc4bb8851081e302c8538c33074a172c87795832746234446b88cf11b60ce419a833d11361ec441988530e0e1b5c25787cf0ff60284132902f118a4db43208fe884cb1cac1b88fe90cbe115c13240a18f1a310487788db10a612bc61c8bd5054a2d044b989770f9e230c3e380a1015e3942257c79517f608141f3840c874b214420790a718660e9460b8aa721fe086c3c68c410f2a2fec61f897312ee25d44bc90ef11ae233c46d87b11fc2214ca95870b0e0e30e419a833d0dae3cac5ea93c11122077c98343a5a1fe086c3c68c4118161d043ca8bfb187e25dc2df87652b06235c4678c3910c61ec47f088330e161c1c19a833d0dae0e94257839f0fa2230c1f385ff11c51f463bc87771e2e189c78c44af84361e3462087410b7e1d9446d8853119e3f843ca8bfb12e625dc5ea9429278217fc43387f1041610321d2c5bf0e8225cc4bb828d054a2f54a1493c1074e0e942ff872b0b221f447f484af0f7a420a207c54f081d3cae3ca85d120e9214629c840f214e30cc87f8c3f181614f429d821b0f1a31043ca8bfb21de235c46d88a910a6455442886d90e0a102c61c897707ce50a41f2878111860a9479548518f1a31043ca8bfb10a220e28aac7410da64c7424b9938a14f43fc10d878d18821de43bb8c3f214e4a7413d8c390da654b419780af0605429e87f821b0f1a31043ca8bfb187e2d0419c90ef2a5a236c36486d310a630e4b1591da881f086c3ca8bfb0f1a310487f8c3f081e2d0419c90ef17d2619c46d440fa6fa086c3bb897512f2118c22d8c212baa5a7cb3384dd00625d5c92991e1059a0d0c232421b84362fec20790ff187e429c2db92371882417446b87b10e160cbc851c3d32145086e87f8c3f246e310420790a70b6e1d043b488d70f624904207821b214e48dca2e90ff187e16dc62087410ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x17340958981146204b47458e72825701a4033801302de007c09f81750b9a04ac0b9812d1d1105ce0338069002605bc00f813f1cee080c0358410825701a4033801302de007c09f817302ea17342db849500da1d1c7ee88d1119e20a444195d712ca15940a585951d5637d4739851d025510464a98965076e3f7c1ed91e287f741e475840b98172019c03483fb082206042db890911c601ac03483db076e4e641f2898687f701a403380b9030224243d4816f13ce17942fd87b3280259b431a8f791de24d1c0118495148a0f9447983fb135d1ece0b7806900ce02e40c089e70f5217942a780228f5302e403480670302008c312c5cd038110460e080b926c6279c47a816f1cf201a403381810b6e008c24a89090b9a28c42b2854f2ace4d1c53a83fb2bee59b44d843fba69a1444034806b00ce644402e85910bfe37d474a80df0a7e21cc438886910ce48dc36c830d1d5a3adc8738ea4817305bc4f380c7017208cc1fd81b908221894518973f147918964f38411018e02e40b783fb038a08cc1eb8203121201ac0348625029626c41db944b07b629a4813956714e918962de80c702de008c24a806d00d2019c7558df51d62391c863803324e23aba208c3fb0246080c48484110c4a17243a3876911b21f8c0c1814b28e2270a312c0c7017205bc119802300da019c2e683ad232a133a208c0c7017205bc1fd81b904660f5c01180cb019201b40358067082217341d691950c4a13243be95670d724a6c37e84010b921ea2208c0c7017205bc1fd81c5024608cc1eb82030046279c484806b00d210441db934907b61cfc2e491e488233eb44ca8ac10ed2159446888db10f6214c2c38451325a559c49a938b135d0fee06380b902de08cc101802313ce2424064806900ce05d492c85b70b9a0fec20887b32a0e261a3d9c909018e03241fd80670f660f9497c47b380d20f94753441180d228c44ed89b107be6432011c9e71212008c20881c114420004036806900ce1eccaa681810b92179c82e88d1107a2834b9f86030ada06a44e092272b0626423d9c13921ed104601190f70246279c510800100d2019c00f801312c204fc0d285b7038217445048e311381008e01189e71442242406380b9272e553411982030002172420889911fba3c4c46d896110a60f5c3d989412716559c50d47b387ae11443638ff726f910460358069076e59ac1ed800100da01ac206884f11a65d8c3b48743142d008e5088a5513ce10443d9806900d61e6c51080c7017201b401180132a9a08cc23485c91e323dba52ac0c713ce10443d980b9142208ccaa6806900d61e6c036806714aa05d478cc61f29e129564f384110f66284400f8013038e5ae409f4a1193ce10449cb87b3944201a403390f7142206942db8123000207042e88a090aca1eca508d0f72cd601a4035879b00ce007caa6818114225d5cb7685e6942301a4033938688230004034806714aa28449a78411034a0604aa6441193ce288400089911212080c9cb806900ce55340ba874700d6007c009813f0b924d6c3b48eb11e32236c1d18410a72f088c0e0535b80d6019c197827f05654d3e9a7820313ce288400089910e8e24242db876911b6214cb7989c0a69f43dc09189e7144200044c88747121216dc3b488d110f60324063806900ce161c2b281c114121744aa6840307ca3bc287bc06900ce067473b954c9e271d1c3b488d1105201ac033836707124d3c8844a558cba00044c880c9018e01ac0348023002611a47898ea90746100c7ac4a018bb207024f3d35b13cd27ee31d85650e9e115484949f38c7611c432f91d50e2d279e4f390050381279e06480c7080600044c689908ceb14e433a49b98aca4e5a4c6c06b00d25fe24add37f0e6e47ea484c1c1121251bc4c689e70b9a256a4c6c9fb12125a4c50087410ed2233c7f090f713f62424b498a010e821da44678fe132b227cc4c68a550f0926361ed948713722632cacc7030196032403486730da61bfccac85911d9965660368fbca1ef506487b8782ad271c0ca3780cb019258342ec89f30dfe1b4c7e650f78d9250f44f949fb8b6e51bc033854f2d25256ea37806d00d20eb49c885fb12b628043c690f692b73f1ca1d89f2921351bc4fd81c132b628043a0995d13ce256c2db85c3243a088c484495bb2ba279ccad8a0128de156c3b488d110f66564a37855b00da019c2ed89090aca657c4ad812d099665862288586b2bf0f5cab3595da8de019c2ad85cd2d25656ea37855b00ce1764b49595980ce5a4ab34c2252cd1565e02b95969f5b1d143a389949edb3eb47b68e3e8347019c03481a2a6ef1aac35883251d1d3eb69bb8fad1c79655e2a485592029655680d9200b2a707ac4484f9b8d92414a2ebc5d70eae1dca7cac6cf0a761c1a327cf9b1f2a1a6479e42438c9e090c3354b938b762e4aca8c1d5329f1dec286594d9b920b0c67353e181264f82ca5c5e11dad652640e9744b28f50cc6ec5945b08211a27dbcfa91f6e125c7e2574dae825d32725c089011e392ac9cc4091e993fc636091429b2f568c7f84afb9b2e2beac9bc481309164d639e97498aea15cc018444b88965d22c96c6c7163563ce325969fad3e6472c71c76711a222b478d82e10d3963363a186cb295e4a0ca6b8f1b11ae5e9c3d880e90e0d4a0e3a19282b19734446c18c0d2886) (q (ReplayFast.packedGroup 6 0x1896111925289fb1b1c057830089ef1ec4bfb8708887311442698eb8882302bc0e943ffb292228a1acc6c1309d0d1e2fd908e81df5c540778362851364cc81a41e7917a563a0e0c0012e925acc01840ff865e03fa0c1c00122910386000962c8197000413695ed0cae64d2064c2bf3181031e35c8fec81671aec3be406d80026382035d75b03a901a6000813d0f99008e00080af00ba0d1c1ac925303a64f842a4989909be1374144802b2eb500863c883fe8027043c0b3400f801e059a000c023002600040e0887126e2031c92891fc8003004c011900d000207040098a0108220082033c7350edd0086312890e803f190c9fb401380da01a403380e1030619dc00985b70302133c2a789148027008c00991fd0381004e0118021120222dc5fd84fd0026423c2fd83db00d650f49c9825711c62422009c06700da060c45b80210026008c070843917f613f4267801f027e031c2f290c324a101ae33b8021116e008c063801f03ce01ac5fd850309ee5f9484d8fe3016617ca035c88f0cee22dc01180e106ba032c064806d00d601a403383b70f6606047fc916d0eb617920f3c88f116e008c1ae80cb0192031c036806b03ce185420798a522d9223e009802301c2007c21c813f030622dc1ae91fd0a9e223cbec908e8cef22dc0c19393120224142db802323421ae4035806908320edc12b835d0196032437e943d0ced10e647a84390042114401188b7069e03849b1892f11ee23f4480950f123124060108461030523d621c802100460f4c45b989f26c607543d9850317f510e60c1802307a622dc036806b00d2106421083b70872488c1ce921104ae4e9c83389050d7216dc33bc677131a1d044cf8fe7134d19de4d889db07d6242221cc0210306118447a402180d23ad40338e330042060c033806d099614e426685b702ee240421c806b00d25fe445b86770045240645b802300d601a41db867788323bba21cc8b700460d7419789b1274626ba010c1830046008445b835d01c20cbc0368067125e249c21c87470996133429c85b70e1649fc3b2443981c224bc480966b218619da0f3c023116e0d740658ff88043079c2db801301c2007c09f88b700460d3c035806700420ae412b828b08724d8c21090a08873038449788fd290210e20f3c1e70305247e3ca90468f6703844c689008307070407081832a9910e6480966b0f65060e5108023045203840348067003e004c9b18181024604fc2db85e721861624000934d13223f7446888d9141a21ec3f18603030610e2489c6c91e3519de33b87b3804601ac03483b707b622dc1ae80e100da5d8c3d94909916e008c1ae8a7514be42f45344003862a000a428c42f1199170e2e1885081c3008c03580670572038413f81c10f2a4d4c7f640e1916e008c1a7806b00ce0ae4009802101c20a2a482c02300da019c26791a7099923d645b802300d6019c0098021069e23ce14582b891e30f3c3ca822f084d22de03580670575223e01186b9242921ce3c9923c90e3008c42dc79521451f76096906e8f8317ec8e247b3925e249ca15891e8423051c0f589e4841b1afcc1f40b1842202c41064183828e3acc0ef81828873008c0348067087208a451944398a3a10e2070c02300d2019c11080e08f530b0ca3944118bba104233bc5c90b76244a312c16f0046007c009813f038208a487b459384ae4e922b3c6cb2b1d11de19a80b888731804447885b22fa11dc2b3858687c317ec3db43ad87ba5cf47eb41e780da019c26641a38bf64f020b9c3d905f502e63a180b882570d4c02e40b98d963c6a059c7370e6601b4035868c80e70cbc02ec3d9015e1b1c18140238172008c4f3807300ba260449781c10bb604e40d1405d8172008c484806b00d205cc31281c103ce244c2dd8f9d11b6214c4678fe1025623c4035806900ba4d74838907d07c217fc2fe95b9212e0c5405941e78b9a4edc1d641738382008c2ed802300da019cb01412b8b76479a070c139033901ce05c802313ce242409581c1025204bc091849500d601a40b985b70bb6173449789130e8a3e742b288db10a6079c2fd83e101c201cc059cf151d3901ce03987bf0fee23c40368069087202cc28e820b1d5619dc20640e181be0384884443980e61efc3de87f722d210340ef820a87c301b403480671bea164471441e78b6e3e7446d8853119e220c3a288f100d6019c2c9859503ce103420581db01ca082c3fa87f10f7a1f7403988b71c3e5204a6f84392549079e478806b00d2019c02e83db03ce19dc1db8e1f1e2a240430f861b07c23b7c78b80df0a22425a0b9c49500d601a40d1892f02e6244c1d685fb1c8618961ed83e50c4919de035806907b60e8c312c3b7120105ce03480670e8a16ec7ce8eb11c5e236c429817303b6037c4b5820a82e701ac03480672212103419783db0f8104ae1c280b90046279c00f8013025605cc31281c10822244c09f85bb1d0d10460348067082118964f38023017204ac03480670c4905ce4f38023017204ac034806702e618964979397034905ce1d685fb00da01a49c8838500ce07040b98411844606920b9c06d00d6007c009813f1d0639f47e3891f0cee50e2095c6250b6e04ac0e085db122638c4482412b925e176c0e040b98046279c48480c700da01a4033801f002605bc05c813f02ea39dc4d190c70c3e) (ReplayFast.packedGroup 6 0x35920d3c79525d5054666581a71172249c0a8836f1ac216ec3a085810afe15e4849863d20d655546008d63a46a02826b0c3eb0e82417447188d1119e17ec41e883321ba5f840d482bf0bea158cb1d863b0c7a3584a6388b52aad358692680a082a3069c665892706de1d040a8858120d6300a493c8b9034e332c63b8bcb18da249c2c09068924f31bc49383db0b521e5411484292a2e0d3c5a54927a7de50ac83e86c91ac522e60d38ccb18e2301c1f590691172249c091812d03520f4c87a8aee9997069c6638c4717ba1d341b3951720d62d7c091812d198a494c1118ac4834f35840d38d771b0631e4667874d07d624d666588431269332e477878527c625c43648d7d2fa2360249ac3eb0e9a4374bf081a9057e35bcb9f924d1ab236042b289710c7a58ec473492f8ca262823e0c5811cfd09961f5836f0e8259947ee947111a2233c46d907703be20f441988530a425f841d390fd01ca384a0d3cccb07ae358413285b70f824a949a683eb2592556caa58221027229942b681cf31b6069c39a837d0352429c15690dd09c2210c8bc85f311de17ec81947c19ac209942dd8935199616a43e08e7521ba06a46b5892f21dd35ae1eb8d6b0272088c0e74e75a7ce20fa6b5c5c7246a596cb2849358b6e0f5caa98cc324ea31aa3e0c5b707ae3e0c6b385c90b76390c1018aef1aa217ec3188139269246d2132cccb1ac239d413287c118ee1d0482e83eb11a2238c41e85fb21ba5f840d482bf126a17d23e0d05d119e3f84468883d07ae47e41f590dd2fc2415c9f781a9057e17ec4fa85f50e7629942f387c1249a35aa8fccc6f04521e54ab090b118e909966ba8c7107d609949f7907d1ae235cc36497d09ceb332c6b085a91cea31dc688905d20fa238c1b7927d11a2233c46d85210bf6279441e883310a64374bf0962b03520afc188832f01ca4934232847b13ea47e273ad05d27de41f4a1588d1119e236c364883d1066214c3a0929b1ac65f84b15959d067222d26b1cc752fa231ca665c3d71ac2333473a8cc51ac6332c2d444f78d9a13da9a6c5b7095d4d2627a81d4a5373434be88d0e9ceb16dc2e485bb1cea2b146609275844604e430191b503aa13d43184ccb84521e54ab090b11995358e9f7907d2856332c36497d1199135866b2929b24ea0542661c5c9156105466368cc307d60dbc3a3876511a220f41e282bf119e3f8496186c91ac64a8c4b88d5f02a2358293ac3cf0b6e12bcaad8221027249d29a3c1b7039d12be11492bb095d4a962db9553132608a4257c4af23891f063e08e42a01f1b24807529b8b524a661fe8f64a4ff088c93ac1cf036e0682938c3392c55489e37986f501a516a62d4922718b149b601b9360a44f16a41f58cae8a571bcc99a852b239126364c691c8a4474aa416d52158586571a8fcc88b1fae2e0c1618d54a3db226445595c6a3d3004426a51e7858647328f2c34306a2034a8f1c1ef02d501ae03581d2a3c3333c87390caa34f3f8cbdc5195a0f213f24b9c97326f9461ea539183a09e095c0919148a2fb095c0918853229145ee12f8bbca2bb0b0c365954728a6563a497c8db10a6234441e8cc51ada34244978c6ea293494ca5d805ca1cf439c60744fd87b213f2493ccc71aee35d46858c71124e301a89bc1fb0b6944ae15c82b5224f03d4042511dae0a5c327c1cd771a163e0c6385119a9ae3022884c2b5310e0ae287bc7370e765f02873c25f171d4356804804703a9431e06080cd019e07dc0f88f7f0a025f92861c1f72a7d42d630f98c29cf70d6c73d50a984ae04aa06bc56309a605b2000c00101ad42960009956a1470004c9a509b80025d226cbc0011b2d30860008c20a0f30004b1f50758002545282dc001325103ee00080fa895f000425750478002601280ac00122313a6e0008e9a9f8f0004c6e4fad800263d272cc0011cb13e1e0009900822b000408a4f7f800247a27bcc00127393c6600095fc9e2f0004c7f4f15800241d2789c0012eed3c2600098c89de30004afc4edd800245ea75bc00124d93ace00094829d5b000486a4ea580023c2274ec001304d3a5600096e49d1700048f64e7d8002405273dc001223939e600097c89ce70004be7435580020d52723c0011f0d38c600097549c3f00047bf4a75800242d2534c001289d297e000905a94ab00048524a45800239ea51ec0012e5128ce000973284eb000413a4a3180025b32510c0012c01286e00096c2942f0004a304a11800257b2506c00123f11176000845c9413000493a4a018002449a4f3c0012531276e00091e09387000476e49c1800244aa4d8c00122b926be0009182934f00048c349a3800244da069c00101a5152e000854a80630004018499f89c6646a4cad69b1145264682894a8931b406c34849878a723f624c0d2ff1ae125ae12b92bc92cb0b0c9564961800202bc929937d238242a40e949538816250615f832f08c924d692685631afe18f4b1d492f87ba3f5c20582bf065e0ce42328b84924f0f743a3836920d622e43d78f83024606a419c820331a62e1a48cc13924a5245612b93f2921f0f4c4e74909a9822d2a482d4c1188d240641a92b691fb5e24aad48f789a6462a47ac3d32e3922de3639474911f0f748b043ff87fe4af2438c34f00b91f3612b933a8f67206c44f8fd30cc20afc31c86ac8cef0da4a74858520d5))) (q (ReplayFast.packedGroup 6 0x55c472b871d09de1b241f09928b2b347d404185d52c01655e2e48ae0b2931724589547181061be61ae82bd05761be4194832728e164d612f9676b267640413e826d31fd4fb605593ecb253183c2b696672a1564461eb933b32060e6c09e990d822a645ac81c73b06fa464ac80c3d7234a0e7409e8a30b1ff0f5c0348a31072d63f60ff81fb0b655ce61ae8793299e10b40f884050de20a8cb9c8f36b1eb15440418a6526760dec1be827d0062116c24084cab1c32d2412f8c60b1bb513c38e58d7afae119c52a58c984fe2954855873925ad630ec11827706a65a02c60c7450e8e31fac53c27b00b962263b18152b10f02845a18bfd2dc22faa5dbcde1193e2edc67a96e11a79613e13f933ab07f02845a198ad17d5609e02382bcb02307e430b580596f234ecc568cb690f321e447358039a5e0994673547d824651f2bfbc5fb0a724822be7cdd51a6a325c5d896e119d95f26bbb9480af8346fc62a57b183520264bdc577784ae6102bb4c5d1095d5d6e4138833205d5d5619797498d923c0ab9ec565314d5cee36493a2ae535ca447e56e18586617a8bed6e117a541b61b387471fba5204836917d11b55cde7ee88db10a65994290946d2c56077cc5d52d18e8e0d9c9685733880a429e05e82a32c6126766308ab91342267464e8c4f2732541c853907cae631b844485049a09262b2b94c3fd2626086420286f118dd5b961328cf2adc32ae4096947cad9b1d8c0a156c38c9a117c93b56b380a201540ea56a394d20752994c649268610f4a94531f97d64c7c5fe469f85865ffc994869ea64749dc553863926455a6e2309618ad27286c018815502624d32b36c12d0b92502ab35c77b14e958fe1ef8cccac5b1e547f65603a13617cab00c4cb2f361412812c6c5204957f6c838af4abf30a041378030abef4e54a7f8281006157b62fd97b0ab63498cb985571ab6255c2adcc3d72441569e8d08634aadf181c31a556980d24962aa6c64b2d5d54fe5f183df17e95456c44871882b30fe40ac83b6a9e314cc26554ef8b76345a2ced02d0b3a599aa63c6bd0a1952ee0fb90d89d0f38bc743817d1dd55266a47949901f65a8aa5cc5590a92034a439c35d10e552de77d864908be5df28dfd05d11b6214c468883d07be46fcb9b90fca92b16ecc014e1f9c3e18baa20c5c90b762bfa331d4410cc54d3e9a78c26a90f1afc391460f8ada183aa41c215084d51c63c98def0e3551be12986ae89131bbc2448686a8c302ecad354538d6a1ba438c544f8a9a157c0694f038ef63c0a076c06901d9512e1bc8167021e0e5aa1ec0a501a54fde28298fd0a114f9e2dd8d50a7c301a40ea53b58b92171454d53a38f221afca5b539d8f222e129cbc7370b4e5d8a9c9c0592ad14e462dd85c915393fc61a98ff0a43b276c90e53718a4a640a9b1d6672b554ba62e692e8a6bb46a4266535b86b6108a9a9c75d054a396c8b88ef0845b58241164e5b8702396a92bd0e124ae43f29a7cce70fba2c4a9a6c1b327694d2650b84caa63f0f7c83e52eb9ef2428a952c9711a754a6e1bc989f223e043c1de52758246644a905d0192dfd47e6152956ea3c30a7413682b8a2e309f4c6b511f94225b12873d45129de58aa83bc55500ba62649be80592dc123b63a084af10b647f42db832f07b61d9447188d70bf61ec4476908ea01f15bc78c4f83846245c2684c32f1a1135bebdf87069a130f6c2144ccba09e0282511c27700b9287e12b905293cb095c03947df828635bc4f28151828635bc0a18ccb181e344c66783fd18f20dbc1f58d77143e288c0a885551ebe3b245c790e723c24584829882b03b20cc43ef4ccbb2be0542637c6bf24492e1635f911e91fb0f3ca6745af8c0616ba0a1cb8502a2050c47e815102862e146378ccb2f1234226b4c56d315d342683b85fb1a1216b46ad4d0995da62c46a74ccb970a3312637cb8518dd16b64fa856d0b5a470a661c2bf22812e160a189e5aef60542108c5fb24ea51b20a1ccc30b520ff40a88f830422359c0a18d088f8304e40d04143828616dcaad954b0f8230145c288e7241627925c2c829107a52a487097e1170a095c15f86c107b252523e0c14302721f024f2c36f0e8e20d446888e72b3a0ea4a578785051a05048078d6882870dbc7ee90772cca541c4f28ccb11a214840ef98b1028620f4446972a84233e0c0a885a919861d1c3c8821125362fbc3ee8ad7044647e42db931ea5371e4494d816f0446332c2db93b70c65332e1b78fdd20ee5994a8389e511a2236c290883d10a65f84b9590fd060a332a838c829295108463c8836f20e24a6c56b85c931623f7483b907d13ca08444688521028620f444697aea0e30f5c838529ba53616dc2e485c729722baa94dd0771cea541a93ac203297947e66b59076a0e3088c09c81cf0352437441f884311a623bc82e90710b6e5da2853c1df0a421b8c10388909f0705442d48cc31f0633122d6c5e92e0a16cc2d6848724913e0e65787911f0616dc2e4981115893e0ea3688e31ceb080c6b54e1387b246c23eec5c90fb9330e0a88c470e823164637995f1796330c111874119861e446368e132e7631aa709c5bb273235ae2fd94bc9987330c3ee8ab09ac30b0c9f54ccb81ca11ea49ac1a931a5249e16198fa91730d3cbca93f288531e54114842882a305446c18ccf18f20fac3a68d77126a) (q (ReplayFast.packedGroup 6 0x2496b62825706f21d7415283b9077a07ec1e7944b0e820f6c2db8ae91432172c49295cf12392ba6b62826d31b2627c08a8ae894332864ae78a1295d363641bc875d054a0ee494d8f79090e4c3cbec947a801f0de43ae82a507720ef40fd83db0e52003c08b81670e6e18e4087921315d2095c82e93ef11c623442fd889b0bea19846da472986f21d7415283b9077a07ec880915f08021ca4061896a960325642b68f1892d70de43ae82a5077a0584aef8a108e53484c88282b281f303b433987630fbe03e4394934d079e1d042e2876511ae1ec44b5899d879e1d8c2f081392a9d25ae3ca81a7045e23c419792510e1607fca2348ed92d64cea394c0f901da19cc4ce87630fbe23b43a08b010eca236c42996a9254a2c04b5487410eca236c42988d110f620f444d8f1708aa4f6432f8257223a1ca42c3812307ae0e6c39d98af197649c45b54b018b7e172c5638ab3150a2bf4580836f07d60b0c366863d2559267607c80ed0ec61f7c339953b0e821d94468889b133a101c58b8c95262e324258bce4d1b2633acc588b169c9b35bcb7e93ee933b1d043b288db10a65aa464a8d3304ca49c45b240f981da1d8c3ef867301f22674726934d8b8a1d04a8696a9269a3272b54d05d11a222b43a093ef0d9a4a04c3e972d2b8e0cec7f3833905865e9aa86c7411e2e4d363e693d89c9b17441e792e531b6069c4788e3124a2121cc7e499d81f21d6c07687630fbe19cc2e288ed0b12417446888db1136214c726899d262e4a96629998f16ad2676c3e899c9c9b417446d885311ae218c468883d1e2e393422a911d2e7e65bc0d4846b21ba12accbe8cbaa23b34a41328ce09e2f41744678fe10e8261f495293ef2dc9393644d931681f303b43b187df01f217141eb8a6502724cec39c837d2596095c50885adaa1a121ccba40f98eb603b43b185e901f24b94c99802f090e643207cc3d701da1d8c2f4955b0eb61f7c4c496a90c1e15b42d692230bf63c5c1bd837d3206121c0348a3114223b04055823301f23934b968e429e2f0f5c4c4873d0ca63c5c1cd911d269a2842ccbca210c6966562b08506b3270f5c4c49932b0bf09f402b839cad53661c64387470eca234444d96a9262e36b2b54cd2f30be339aa86d9872d52321c5cf80990e8e0bb4a868764a3c3121cc8140ed81da1d741bc82a52bd60ef4b0b9991010645c472d91e100626144c4f818d32d228a47c4599186f21d7415283b9077a07ecc68c3d72895585e1bc875d054a0ee41de81fb2bd663449b3832b018a4a6c20040ed81da4b94a5599332a16585ccbfc08302721e62b0bc76332fe6602a85c4810ca600b43ad993b291615bcaa1815f0a6a542a076c3d701da020c09c8a650e6a1ce496599330902116cc2495430a52132a076c76301da585c560998b2e5a4fbc5ab598b8e821d8c560876511b6214ccc58c53331f3194cc6c33921f9662e3a0876315821d9446888ad331231144938c60b3130ce49405617ac2e5cb4b2793ef17322dacc588a8eac2f1d04b0b8b050eca236c429927119762b8cc588d1cac2f1d04b0b8765119e3f84cbb8d6f2549585e3b196172cb918361ef93ee81db03b42e68f89090a1d6ccb7957f05b618342e48b0c9e7b0f947b2460d87fa17243e58ac9150e0b0c79e40ed8eb61214abf82db07fa03b4cc398751e7903b61eb89890eb61214abf860f32521834aa197cb0e723c5c076839b03662842cc3cb9f1b5a0b0c66d598588b61332c9dc75b327644b26b7c7470eca235c3d888d1115a3f9c31e93ef0d9a4a04bef83eb1add660e2bd87aaadef1b3445e88e72dee1c22cc0c5e51f1165d63ad9974abd318e439c95e90cc165fe97285b715f612143ad957f321965f6b1587052cc965ee366958eb29b1d04a7452a5b0fa4a92718ca311c61590e26d9542a0db08a4bb581112f712c4eb428970948f34f48368c3494870a8c3fcc15f081e542a11bc125046d1e8e58f959315bd1e661e982212c8515a63a38c271486291c6e4948127361da4020857d02522344a6f883d0c8e19143d18799213e1fe41338ce7329a5ffc8b381e303590eae61392d1162508de419814b256e0eac11b8313052a200c3ce86450ad21eaabe5c6530902116c2b997cab21b640c815921104fa6432cbcd87d12e152ae3ca8229326647f442d854f0c6a120422d97d9295565de3669664affb0dbcbfe566b8142564c5fc4e319c6200ac070439984fe11741cc8395026659aa25bc29f096e55facbad32f2a8565ce6f08ddd32e31b6cb32596f8c0664a2ad2d5a517f929be0ff925094b329bc8e98a58a78706ccb9f41c3a7860282090c77d2712070c0e586352f560482ad2d8a31a3d117639c837b06fa1174ad2596d822204facb5c27f320d636e13e813b31b565a63ca822f2c09659e2dd85c91605487e2ed921e982316ec608596587a20d3c0d359638b7631f2caec5bb1b39656e3a287471905630639987372a85548e1b38c54a2632ae41f28ade82f73a9c0bd8e249ebf078408597bd10053d7629486fc9caf1544c4c835308ca1c7472b913081bb3d7c7ae8f631da6037472f5455856a3f5417d4c7b8b7631ea5efc4bb2a4507d60fa81bf03392ade1ec80a928a925e60508bf117be2ce44408bcc82af055c9e7459d8e866302277c5c9156d0f86c8f864d0e62154435e897908c21d8c2db85e50b3a) (ReplayFast.packedGroup 6 0x2fc237dc14b203d046e0b4816b24be5eac015802d0236033406782dd1e921bec9d05459b1462fda525c64315ca2b7c2b28a4aa03f2a642b28367203e2b82a23d62f02d65e440f78e86a23756647c44237970a3fc4caf82369cbb05acbd581ef280108dea9c8765119e08dc32194410d7a53fc72e911b2bde2a62a20d43d22362dcc68c951717e150f654c8adf2a2e2a0288dc14b1d6a5e44744812d223539765b98cb105b639727d1cfa30ec950ce31e93caa237028454c8b3517b6052c1618eb505ae3ce25cacb951102334a87bd0f71769292eb1d98cc840f052c2e18185040a081c88d46dd8c861b7423a86788dbf190c36f8a4a885f1d9446c87e3119e220c0a585c30b2e0614103842f00bd4f6663e951716994f2e79b931499b31b4cac74b9b9736220466c53b7972a159c6ce423792922fe457082371a352506941894101714e6e58e8d99111633c29a9c25705f70bec1818fd52f294d368c380a0a61f3684592888b19f108dea40823727350b5e0b4816b0056033416b52a58c864a0c36580b9057e19ec19782f9051a5e52011c3d900454a6e1e896689f0f009c7c352138a5a5fca506d6c31419473e2aa95e09c971e3c8e743b18116392a08cc3b102313dde35e96f0828b01840a24e178e9662e2086c10d1c2d39b616f8e6c9e271d7c789480980c6202202fc05f1eed0b8e06d82e2911b079444652118e6e5bea82dc56d20b53e1e00c8f86a2e35104be6515fb11a2eca7d6d2fb1f59007e3a7801e84eb09d4c80511daf1a2b8a886c3530d824af4a8282570d920af4262871ca1ef0eb467950d58ed6233c41995171d1a2df2823ca7b11022a5a7d5c76b1f472344456889b0c7a4c547a8d2bd1e6f114478cc2571e113c5e64e951716ad393612b93950ef643547269459057908de020883306ce5e5c11b4f0989fa59048e04e8d951e2d5c5cc888b16d5393610181d5039e011cb828e3324da3ad26f8c76301d936569c58bf2988351e40504bdf97a630d4cbb8bf6970b1d8ccc04b17af2205a41be921095d316ec2e48ac6946f1ccc87b49d38d8e029c9e54675865e19d24bbc30312ee0c024cec4fd00ba25de1a182dc91e33e8c7a887051f551e7e57d8f888d031a0426544f7af8a1a2a007c00f04ee295c93784fc891343bc27b88d6801f37c4007418b8b8e03b62f38f88801f003c0c580ed313e0d74989983b30c903b60c5800f01da0de43ae82a507720ef40fd82a5080244043788f37300e429c5ef82b48317003c0c59729001e657c2444799a08e25da244c00f03160ff43b184890e820f5c09c933b30c6095cc7a954b0bc21d947468f9911a261f444d85850cc91226007818b0eb60f5c53281392676618c39c837d142212248bc82a3055a29a4b5181cf03ea50f20c5c00f03160f3c98994cf03e21ca6a67835d2e725cca0c5c00f03161e44394855527464afc79b87990d921bbc3db85fb1efd1e663b185b72cba2b0431783e5276d1ca63c8855527464afc5c28f370dde40543058f7e8317003c3b1818b15f617943a083fd0eca3e64468987d11361e6439481428f33154479b82d91e86661cbe599928b5b118c02dc0ab00b5062e00e876307fa062c2d685e902863e64c3e876b11a2226c394d3171a660f9464a45ad8eb61214abf82db0d7e1544cc99867330e3ce22b7c45b08c63c220c5c75b0ec616dcaad84ef329212143a399032afe644412b827d1fd218e431e90a31b59007605b80c10466007207cd7170569003e0c593bf031603e400783cf11e2069c92881392185003e0c580f90272003c4ce80830f31003e0c580f9001e4cec12b822102720f3c97298db1c62194c0169821286616b207cc18b001e03e4cad856f0e521d94468889b107a2edc1eb81392676088c12b81cf257a06a46548cff2b06351a394d95d32b616ec2bf94e91b4d15be6ca97ce81f3062c00787630ade1d0439487df0b8a03e45db87652e7e5f8c46881a91952603c67f47298a9e44b22b7d7cf02720f5c9659933090e299439c87633276651a0c5c00f0ec6062c3ae8379054a0ee41de81fb0ade0f3cb6283f728963104b0b87290bd2294c57447298f2a12bc95d8229221a665a2b7c18b06f21d7415283b9077a07ecc6896170e51062e00786730ec61d042b799670eca234441e879f25ca062c25794ab0bcd1e7e3a099670eca23444568a5911b6214c4678fe1176e274c65489ad18ce2d646418c55329a3f9c50c934b04b643f4a83845908a60ddc2fe81df066e0cc43cf49d38fde33fc1328d468fdf1d9446d8853119e53a450c845908a60dbc1b88373197a274c3d0966528da58ac370992b0fdd286631e998329d115be3b1875b14324b9451b91fd10b664cc92884870ade182c89b4a37a5ca1d6cc99802f2a16121c2f4990c9433003c3a0876711a220f43ad8763124a28645db80f90ada65bc24287df2fc632a4c578cfe943317242bf8b2b29d22c82492c7410ece234441e818b9762375464b98ad19d903e66e08d2b191a338cb708ba6801f03e49df800e81db0de43ae82a507720ef40fd80ed242644040c582b281db1d741528379077260f41bc875d054a0ee41de81fb1cb645c49a98a111ef2111c86c8690801f03e41bc875d054a0ee41de81fb07b603b400783cf2d8a6364a258c41124a41f49f786c9160228dcc6c82a50eba4a6c7bc84870d21)))) (q (q (ReplayFast.packedGroup 6 0xa3c4678fe100062c941b9c0091655000e02f80ed001e09dc2ce8765051e233c441814b01d6000c03ac27709fa01d476540038ec6179424a86c7015e13f458d8fd500ea1bdc2618ea31c923b340018dfc851f16743b288d10ec6608c7f88fd50bca3ca403a8ecb0742364c2b2814b118e2c9431d8b1e830f23442ce81459a82347469d863b0aca58ec65d40ed80be02840768abd190204b43a2906f18a503b63b180ed00be02843a3876511a220a4a538257320e017c05081451e2e02843a3876511a220a486a95d7163d06160968c40828b37c402f876b11a221ec0508145157a32040968565192a161c2a79448828b017c3b588db10a6234441480a106ce44748c1942482434bec36298d682374bec362827f31ad01d60b4816b0056622a02fc76301da061c08d8121001e01d40c2996b0b3a1d9446b87b1051e017c0a2428f990631fc2b38b4c828b327c5a985671935017e2ce876511ae1ec445488d1115a233c24a8fe70c7a60ac8e9845308b2286411d858500be0514cc48ca4828b1b742b389ad18aa0b0c1bb91e90d41017e3b288db10a6235c4548a7d16b22d545a390390dba11dc1bb805f028906160908187001e16743b288d1115a01d413b837309fa1e9415f8c9f2a8e326a0a2c8db10a623643f19039028a06120c3c0750242003ccb583d70b3a061cab38c90830f1d944678fe71432095c1b291a4824301d43b588d1085e1d14147811b0ed6235c3d8807502422a5455f8187157210e4a168a7d0ace2aea0c3c76b11a222b43d2951714f90486147876302361ef47c485e5030e3ad4a1686c3320e2a9c23096c30a9e0c3c58d979b24ee57e47bd87370e721644090861d1f191ef62b28745051e046c03a87bd12f2327ccc48b5292f325e4598998917ad25e63ee9517168d1ef63b588d1115a21ec05787a517a63244096996132591e967f3863d1e6e60aa21cd29d04f60f648de86c520aa446ca2a831b86360aa2147c76b11a201d4147842f95662f34096935120de3122147c7631f1217947f88791324a1dac46888ad00ea0a3c54a8a7d2a2e2ae4bf584610d924c8a147c11b00ea1d8c7c485e5324a1d142b287910ed6236c42988cf1106234443d828f247a0cbc2098203280217ec4e3859508d605c4cb09570851f1d143b588d1115a20a4ab393a30d9245f4b198439305501d603a828f023610bccbb8b02885f3f74468883d0ec63e242f28ff1150a2204563428f823601d4147800f085e65ac3d2437384fe4bec36283728f4b3f7446b87b10f4a36746cc8941276d1e967ee88d70f622344456883d119e1d1c7f3863d3056095c2288f09173628641b78cd50ace2d82217c28f32d6003c03a811b1fba234441e842f1cae2e52217cfdd11a222b43a387633056114435f85510a0a134cbcd9633098e1b249d185e4851f01d408d8fdd11a220a414795d732ee3062147c76300ea3f74468883d10523e242f28ff12bae25e203ac11b051e003c03a842f0aca65ac7ee88d10e8e1ef43d28b1c8f7b3f7446887470c8658ec56686431fba235c3d888d1115a1d1c7f3982b08a23c64569856714fd1e9631e963b159d10be2a894ac86e7117437d4371a89e1c8a03ac28f092a01d4cb5811b001e25241b88fdd119e20cc9cd407585ae0a3c24a996b00e90dc62b28fdd11a21d1c31e982b08b2231c2c2837306e210ba03ac74702363f7400788d71152234445686df00ea2964cb9874702963f7446788830aca1654075851d11b21f8cc1584590b0a081a16bc14b0ec63e2475a85e5324a3972147c11b092a159414782d70f4a1ef4a168fdd11a21d1c5258aa30c7a58ec54b4a4b9fba233c7f094df0c7a1e8a3decfdd11a220a455494a729be095c31e95fd16411e96cbb85c3964e2aa41b392a685af0a3c08d814b030e3ad2147c76302363f74468883d1f121794c928ff11f0a0a3c16b86390c7a190c2e187a52ae6095c86090468f4b3f74468883d1516220456645c3b23e2c7216bc5651fba23443a3963b29be2a5a147cfdd11b21f8c4678883029603ac75a95b700ca14440b4925f2f1e0b5c0808ed91eca1e9479c418782d6497cbc7979103de033405d8f651dde634c1b1993880eb052c7ee88cf1066222c46c87e311ae1ec445487470c861b7c36e856725061b2c05c98c50cf60cf4031828f0f760b1c102880f0b86061c3de803500e914fe35e8ff282371d8c08d80ec87d3179c11bd4472f3a58ba08dd5390eca234443d876302362abc62d8565046e003c5e48f89025a1794a05858704ae1144abc854f26fa638211bc11b18b6159424a95390eca235c3d888a918c6190c36e92a7046e319c94186cb0172631418282410cf603a4149880b10ee14fa11bc11b07d208da37dd2d714a90fa635f95b918bd08de08d8aaf2a722f243ee8c448237046c0078f490236003c7c48237285a0fa454c973d15bd0fa6ad28d6f28b108de3b185e5001e3b24a16944082371254a9c876511ae1ec445488d1115a08dc08d8d1b1a3e190c36593090172631433c850f275203a47fe411b823608dca9c996b0eca23441f48d390aca18f4b1d8cb887d31d94468864314961bec1f485652c7632da1f4c76511ae22a432186cb0cf6018c3d898c5017203a494186dd119e20cc7f398cd210a0fa43e846fb8eca23442b2963b1979046e11b811b1d6a1bec7a4cad925a2) (q (ReplayFast.packedGroup 6 0xe103995f040e003c102801d0006317c3b588d70f622d4464b85671925000e102820707ae000c13b812b990e02bc363932f13a6183c9fe401d840e04ac35e827f21561ce400e412b840a04ac103800f0ed6234464888ad16a2324c626826585861b6cae3412b8256081e102820704ca0a3c17d8bd70c1a2f1a17dc76b11ae1ec417d83e12b2a46fc53e43e1b2f62d1a17dcabf2b2a3152147cbc9155e04b47628c4484cb1d8c0018265051e054c00182050ed6234444d8265051e20a4b66931722f90996103820504ca1d8c7c485e90d7a53fcbc396c330ae0f8401842658ed6234444d8c9121da4af2103c20507b21dac46888ad040e099413d86c5253a10e417d832f2502329427e86430db65612132c2050ed623444148fab22f9081e1a98187040e3fc483b4207830e0f641038c90846f1b3494093ef2a6657c438342078c7a1dac75d88d111ae095c44d823700bd08161f48205040e1d1c3b288db10a6233c7f0800307e20994007851d07e649c41ee93e3177514763a38765119e20cc7f088d1107a16246f38cff06de0f74ac193c12cca0ea4372847782162232132c3f104c90fce0048cf887e30fc413b83e90e8e1d9446d885300ba0cbcb1543f187d208143a3876511b6214c468882926990fa610382051a8e27e44fb8ae30e8e1d944678fe111ae1ec4001858907d2003c6a0941527c65064a95952d07e20fcc074851311210fa696880a085af236c42988cf1fc20842103c003040a081ccaf87470eca234441e8dad1ad233aa103c20704cb1d1c102876511b6214c468883d105202841b3838904ca0b5c1d695d715a10b5eaeb8a8e84cb0284aeb8ae2840f0d4c511820707b20d4c3a382050eca234441480a1294e095c02f8f89057a1314a564207840a3b24699420585ae65dc10382d7040a003ccb8826519f5081616b8207040a0fa423b99771f121d1c3b288db10a623444148003124a1734c4394a7209e095c0918e4d2af111de3a38765119e3f84468882932ee070c82795d70afa170a1f4c2d70e8e081c3b288db10a6233c7f088d711522344414820504f64a7421c91870e8e0fa40e1c1c328a10fa6952966a85af1d1c103876511a220f410280030b120b5c007811b074210bc46b87b11152234445687470c861b2c9d586df318a19e433d870923d603a428780651332654c9f743a196fe62b465e42d7840e000c1d087470eca234441482d70eb60fa42b6860f278665bc0b283fd2ba65fe216bc7470eca2344456882907d246d426982d7261210bebe393ee87431d1c3b288d110520e821f4cbf32bae2b6a1d0c3a117e90b5e5728bfd0fba32f2103c20705ad007600e86fa85af1d8c00182d704090e86aeb8adc85af054c1fe828f2d563d92103c3fd1e79061e13d929d07b2061a102c207040a0e841f4842f001e0b5a217c7470eca23444148bdf2bae65dc59043e98e8e1d94468883d30090e8610283a11fba234445691d332ee1d1c3f743abb2ee621a1d0c63d040a1d1c3b2982b11a215ecb1d8d6f19790dce1b78bda84d30b0c8394205840e1d1c102876511a2233c46d883d1fc2214cc02812704231e4435f855521cd08161038205001e1d1c3b288d111364c5cb66995f0e8e1d9446888ad11364c54228821111b6214c35f85510a0a134cb1986c90e3a0cbc20583dd2791084635f85510a0a134cb1991cd0db65f9a102c2070e8e000c3b288d1119e20a47f08269040a4d3c10893c0851f17347c442698e8e1d94468882911364c5cb6683fd1eca3e24b9685cd295254fa103c20700ea09a4007828f05af65dccb9428f84d204ae13b812a84d301d47ee88cf1fc223444148269051e1d8c7c48ec90bd109a603a8fdd119e3f84468882904d20a3e5238bdf2bae1e8a134cff1075505167ee88cf0e8e051211bd10d1f11081e03a8207001e34e43a38765119e3f8436d987d253d081e3a3876511a220a4102cadf2bae2fda0c3c3530d8251520a2c3671431049ecb8980281db1cd4c81847f146101d63a38fa280bf0d4c36098270605000e3b1805f01da003c0018c65157a32046518fdf11ae1ec403a811b16ae65ac66c8153195101d6076800300be0f5c0078ca30b3a01d45ab8c952ace662c654407584ee0174197835319521b4c78d400381da003c2ce805f0ec61d944678fe1000601d46d08d1d028a054c1d0407581da000c007859d00be1d9446788831fc21d8c03a8127164a05140a98372828b03b4cb58002824f1d8ccb583e880eb003cb228d4101d611c4cb58d0e800703b4007859d00be1d9446d885311a2000c03a8145024e0a3c3b185e70b3a1d9446888db10a608dc0a2c83d1b422e646cd863b1d760eb466b412780be03b4007859d0eca23442b28127164a2c7c31d963b15a1049e02f80ed001e1674001849500ea0e1416b859d0eca233c419888b19e616743b288cf1106052c07585650b2a147403288d11066222c46d885311b21f8c46b87b111363a349878cff13a23ee4a6b86d527160ce47ec958f2072116412d8207040a102cc49812704d101d63b2814511a1000e076800f00be000c03a8da11aaa061c6cd407580be03b4007800300ea0a3e5798b25163e061e22a931c80eb03b400187630bce052c03a400380be03b4007859d0eca061c4678fe1051e000c6d083a18012369a001c05f01da003c2ce8765030e) (ReplayFast.packedGroup 6 0x4cc16b807500060f8c2e887470ece233c7f081a32412153cb6697e30b8a2eda099c2fb07b2000c09982850e8e1d9c46d885311a220a48c380af000601d417d86c707b20b5c1cd860f265e15b44ac992f0ad2174411193c30c06494c0e192090eb6155c61093fc8ad30f649b987630f2d0e6e3a3876711b6214c4688829230e233c7f0959318450bee16b8285000660b43a3876711b6214c4688829230e0fa44678fe12b2630d216bc00305ae18741eb8003027201d40c3828505f61d1c3b388d1107a15a43a38767119e234444d92bd04ae0e6c1b28a188c3b000c03a828505f6061c1f1c7470ece234441e83e30ad3339c4408baa87c71d1cb2a83e285f7000c03a82fb05090f860ef973085f71d1c3b388db10a623444148187230e0fa4c168c26850b0a142e182fa850b0bec03a800302720f5c14283ab8ba2088c1d0c1d50ace49fa142c00305f61d1c3b388d1113623b46974133a5f60a1409d81331f5a117c7184285850a1b1c1cd83a10e7255921d0c28525f60e6c7e38739258d0bee03a82fb0006174431283e10e8e1d9c468883d07560e8217dc62507c20bec2b486c30e8e1d9c4688829115a2fd45bb8d35196a1874a2d8d308ad31d1c2b4876687c3000c1f080af07b2088c0e881a903aa048c3a3876711a220f417d906b2b110f863b1862507c20f643cb937287c301d4312800307c2174405787470ece1b441d58d3c8da35f8ca7496cd08a264b21f0c7470ece234445683e11a5d1b3e31e8f5129d1189600182d700ea1d1c00181870ece0bec2b4c8cf143234ba0c3c5d1030d159e2e891b50c0613d490443f18d82025404897a305fd0eae4678fe111ae1ec4366958b02875fdc38341279fc2564a03ac00300ea049c0a185b7044604e41eb81cf24be1f021ccc2231231050e3b181432a9628a41cc41438e8e5954a50412780ea000cc27812700ea000c111813932be494c0a185670c49049e03a8003309e050c09380030ace01d2108d1d32c664734188957c80eb1d1c0a18767119e3f840018075042230442db82230b764c84ac98c1884231d1c3b388d11052413c2c08074830f088c9904075842201d40a180030ec6061c13383ab028601d410881870ec6000c133929d03871d1c3b388cf1fc2070c4a0966a84cf589c0a94187800601d4361865d0e8e050c3b388d1105205bc1b390c1209e095c1f881290afa537c95386450c8e4e543a3876711a220a482790c10082233c41983672f2e25243d387ff04ce5b840c38cfa87e31d8c00182110e8e1d9c4688829209e048c36a815300e9061e3a38767119e20cc1b3979711b6214c46b87b111a2205c915938b2b1e0ce47ec80e70da21b3c0c387ae84230fc403a81430ad208446168941253a30a22b4c0750d861d1c0a1876711b6214c46888292182461c12b8569272a2eb4b708ce88ad31d1c3b388d11052413c46786430afa53521f8c07500060b5e3b1826902a508465f196e116790516c83815280eb000c03a8145042216ec60942118e8e59520a2c7470ece234441483f1209e528409186d50b8a4f9a03ac14500ea15a43a381430ece236c42988cf1fc208445ef4075828a15a4001814305ae589c03a83aa85af1d1cbf196cc828b1d1c0a1876711a220a40a288db10a60b5c8c38625b2ee2eda16bc5690e8e050c16b87668ad315a41f1c1450e8e1d9c4678be306de28620a6c3e3029a0ea22cad0150e3d10e61b295cc885f18f484942698aa250b423086bd32b1050e0018143309e000c2ca81430e8e5a6cba0876511a220a441e84393112189436182fb07421b7c953842f04d21becc568bda8df71d1cc5446df8afa15948278bf088731d1c3b288d110f620a409181370262413c5f8895f0aca3a2c2c3845124ed050e0018595044610e43b186d50e8e5d043b288d11136494c41e8143262e601221cc12302721d1c3b388d110521b7c827843917ee159431e82fb118d1b7e3a38829115a413c5fb8bf10b761e9236ec223243d1b5611185db279e497c0e787792c0919e61f593ee8b2b53bc3a380030eca234441485951a2e15943618cb52c76190c698861d309e2fd230ed4a3294d170ec2780028b2b1d1ca77876511a2345c69785650c7a58ec65a45678e8e1d94468889b11d9147605081231d7910e65f88b732b8234621f8c7470ece234441483f1209d0fce2e296cc87e3160ca7443e98ece234445683e18c7a53a479b8fe88007000c1fe83738f963d9217dc36706e5000e2e48002846f13842fc420796d649c467f4205b2da07420c3c3e3212d0486243811b8bd2464a00ed37d148a6262001c205000600746548c650ed6235c3d88121001e328c103811b030d081e654876b11ae1ec4468889b193a47fc7dc825708a206140c3ccd916ad06164b9805c824308140018abd030a028202fc451024648c200ec01d0d7a081400189ab31920814001801d030e314c6328b57237e028200ec2050006007478b80a107ae559c64a401d86a6288c1ec820500062af40508c95003a1d0412b966c803b3fc402f4003840a081c0078003003a41744678fe1024208dc147d98904d35cb49f74237846e3152090cb4918ce318c1348c44803b000c103800f040a09dc090801c846f32941ef9488803b0b7c82e88d70f62233c7f0801d11a222b43a087a5193e326cb378c4e803b262c4c7823718cd))) (q (ReplayFast.packedGroup 6 0x62f43f049f9b1021aca4fbd2930d621ddc86b8dee939307c420247e38fc64de24d6c4e701a526ae16192829353406c28349a59f9a26666bd8ef2931f0abc9d3498b8d724dda4bcc09709c638c24b9c469087e14224afd03b0d621acc3bb8ea50859252e399844e92831ae49af8657101e1ac2492c6bb27e51e963d2842292335b3457b48ed8b8e3e2246cc2a309d2034c1f48dee916b29148c644e9a44e0a8c8e484e901a52296c4e86ac911b13a4355480f864a0b523ffc6ad0d5e025c0c147ef879e1e3c2164219a0420e720cac793079e0ac40ca842d084a418c10c92e50fde620438e47ef81f631ba08cc3cf0232109a3f1d2b529310c36186831506263cfa3e6c78f25da566c39a8625251e0e523e0c3cf201a4bb40cc8735072d1ef621e885c8f4f1a647e647a587d2474483f85608f471b0c22f92388df7136c06946df8a4a03f208cc3970232067236bcef71d851b567de8fb30d323d02368cf851c6612947b946258f2a3e0a30ec6cd25cd170e7e68f550e0a3f122d7c739089d15a63a594d28acf1bdc7c7451d81fa509c21643e981a243121f1c067072d0f860ff91b301a210120cac19513910eae22a856521250e863af85d102ba16ba1cdc8a50ecd0e662dd8d188633226c45693152b3e58ca17dc7410d9a638a164d2671ef23a52086c6c102190a1602e84fd06324fea133d49d2bda5382103c4e1036600c2099c74529b504ae02e846526fa62641228eb32cce51aa086c353054a5e5418140758b922b72001c0030266613c03a810d0ec6000c095813304ce32a43a089a5135231940b790ef11ae236c3d88853050a2d5cac783391fb24e2c36c86d7040d0a160868003025604cc03a822305f6494c63a81230b8a3102099c10d00ea04ac0018c6502660a14640995f18a616ec65483df2856003c6514133821a01d40958003044602848778f1711a2494c4148123221d04ae03a8c95021b04ac0018133021a01d416485d121de235c46787b11fc23e241cc81438d9a050ca99410d821a04acb4d80028733171463b42fb8a9e518a147c25705d904ce09985c3021904ce086812b00ea000c09982c90e821d9c46b87b1051e316c5a6997b19050a3e3b388cf1fc22344456883d00ea16ec17d828f17ae5f045ac42fb9316263c5e48c6716923174a9989710d9a4a042fd85ff0bfa0ccc19d869f238d0b26001812b021a1d8c13341338446494c1ec8123026204dc4cd8e8b0e821d9c468882902662f348748c48826716ec2b298190c450436001812b021a04cc142c5d1044604e41eb83a0826701d4095810d07ae04cc63e99630e8a1d94ab388cf193e3f84cbc4133826604360958075021a2f4c14290ef11a220f4644973f189e61f45284285821a01d45e98c610256000c63e87450ece2344414996304460a145a991bf189d0a16a3e9252840f039c10387ae821b000c03a812b021a09a41428bcf2a2e2d3a142c5d10c0648242a796cd08aa6532086c12b00ea000c134810d11a2226c98a845108aa5864b6642698e820fa20e1c55b23e904ce00181330c7a1f347f4412b8256000cc27812b00ea000c3b181c32aa6317ca1682691926325c4a080b906722d420e1c0750ed6234441481c300ea04ac3b588d110521b0c12b8bd1189a59d4874857d272a4a9c649420783ba425a0e1cbd121c231320d1d0e1189504ae03a812b2cb63242095c00300ea04ac648863d0f9a3aea095c075025632445e890ed2a2104ae03a81a319222f4463d83d92a22095c09541a38ed62344456889b192218f49e58eba828b095ca884133801e1672086c7670e8a4f64aa2407580060434c27810d026601d405081c30cba068c3a3876711a220a4a53825711b6214c10387630289070e03a80a10e8e04343b388d11052529c12b86c30386000c3b1969b272a054c6a08cbb2546351a0e1c1c30b8604320e1c0750142043432e8d3319d6068e3a3876711a220a4a5388db10a620f41d681a2821b0a14086874703861d9c468883d00ea000c111813907ae073c0d4958319e6070c3a3876711a220f4086800302720a1411183d7039e06a4ac1889b00ea003c99d940719f10a1603a81c3021a0f5c00181390e8e1d9c46d885311a220f467583dd2b06546c206410d800605bc03a81330386028486087470ece236c42988d1107a43dc3a3876711a220f4467883306ce41ac86080412f2e545c12e894b16d60f74ac18fd72b3a1ebc1d488c9060a0b2445a880f0c760434aff41c380ea34ec0e1828485af0fac9f141c380ea000c3a381c3044604e41eb8cbb03aa073c0d48d290ace34742dd98bf0ec90a1603a8d32838701d40998b7d2a2e02820d1c7470ece236c42988d1107a43041b3906b00820f747eb9429081504ce03a874700060f64099876711a220a441e81a3015e074c0d4958324a6088c67541a3824604e4665413380ea1d1c0018d3304460e6428e925280eb000c0d1984f00ea070c00185d1044604cc16b8747050a1d9c4678fe111a220f4414858905f635342b3973f03aa06a40919583209e564c5f542fb8e8e1d9c4678fe12b261d1c3b388db10a6233c7f08ba7147628e41f2962b21e651449e086e3066e0f820d1c0750006068c09c83d70756070e14287470ece233c7f082d70266564c3a3876711a220f467688811761068e3a382850ece233c7f09593050a) (q (ReplayFast.packedGroup 6 0x27dc06689f88d0b1ccc240861389c6113a274c4231bde0854112922709d21a2a2d2c48111ca55ea273c1151cf21d6c5288a43233d136e15d868509991086ca494d73015086623f8218841b083421084a7a01a1e7a11bc573036208da210c20d25ca04644d8835b0692179497687330842129c55e80d30372139c2fc44a7842a5b9c0ff990888fb034c23e821888430464028820d162e4b944d8835b06920ac421080d308fa08640284421842a05dc583420da5ca04644d8835b06920ac4028847f05320834cc242998c1e26b452f420d82324b944d8827d04da0454028847f06920ac41c8820d019e086213ac4212f71086622d9348841b16dc08c80512b960aac8bc847f05e20d6c1a482b1065e4b9413f825701a63fe410a821902ee08342da87310e7e09d46d8905d11a2226c6d48fe723fe2c92106c5b708fe167c39e88e50c72132c29c820d20ba36c213ac4e30d6508662db847f0b1212542d296c911ca4cc431c8657099614e4106905d308a3bfc7d78e451f863ef406f803910ad083646888d711361ec4330870b1b9505de7198eef02ee3ad208cc3cf2d8a40ac1bd811926260d7447e81f1056a1ca4c8741198232086402e411984320f3c1ce902b0e6a1ce41bd96c525ca0834bf880510e76046415a82752f960aa4c8780cd01a2108c30b81b90be909d610c82b51fd60144815873525da0464b62820d00fa0dec1be82750552643c14c83291bde1ffa13ac2b5079e0e7481587350e720decb6292e52fe20144040873b05461204c2484a7284609d2253c8d9266a085421184e312bd0466028902b0e6a5b149728219079e0e7439c837b041a5fc403e808106fa11fc076915509860ad47f58119321e2b7208cc7390e6a1cec151811930910866815873525da086422ec5e50f3d0a6657d85e5330e3d0a10cc4a700a240ac10683cf073a1cd439c837b2d8a4b94bf88299069e0d24157832f00fa4bb422e837d0e7611fc07685b722aa130c22784d309b6442410a860f0daa184c10c46d58eee13ecb8197e48c27417446888ad0b6336a4cc391cd1b59129e028902b041a0f3c1ce87350e720dec97297f105320d241a782d50a390a66240898e841b61ac15e805120565b14972837b06fa0f3c1ce8349069e0b54c80820d157509d622d844e843361146dc8dd90e1222f418c8dc2841b0d6c1a4873525da1ce439d8481309204642f2998482331fe49138215041a16d44d78118841b44e408cc4270eee138c35840d58e6a4bb42f2405181aa014408c83cf0c4a5da4024d28f010a01241ce419585f20c0c35d93fa81ab014408c8589079e101c0ca820d073e5b14c4f98d906f21d7c12b82b1055a408421195bb077a0f6c02380851e5e0584b5c8f0504da02dc05f80d501c23adc81d8d9712d6454c8d493310cae086413a86d51e823c947de8f531cda61fa13ac275236e125c42c8999094e42dc7a28f2d1eae39c4162924a84eb3c847d082991f5d08667e48f271f7e0a647da420d832a014408c83cf25ca64cc016820d14ca08843e081392676613c1b2825705620ab421684230f4a45e43bb83db039e06a474b84e12dd6470c22885fb2066239c44d883d0cca1b7a106d2e53266006c02883cf0432021405e80bb06b610142114195a62601441e79021043206541ce415ba35216c2028c11900a208348fe83f707f2056a106c20d00a25afc02881190ebe0de4c6c91730c2609d228ec6b9114909d602898d906f204643af91732d8a4efcc99896b2b4646a432b937504e9129e6b98d79217a35fa141d5e91b5109d637b955b0bd21b5c4d2405180a247f43ca962d14b2014442d91fd063a04640add2bb079e189406981218c122884847411bb20209c414198fe80a34b940288275079e09fc3d140f1805a1d6c0904051841a0f3c0288397027a29940ad8119163a17a43ef80f10f4a509c8018525156503c63de84a680a3056c9728119079e03c41108139267628a40ce842d2a82168402881cf14625b2c27091c281e30dec1be87350e764b9408c83cf163a046c3ef8a551092149428e8561284e121c07893e08c2b1ce439a873b2ea616d4270861495cb3fac4fb83290d65056e1ae815b14ca046458e8ae482b74b940ad8b2696574be475346df9922436c673415b87220df439a8119079e0d241ad92ed0dbe08840ce815b01a64cbcb7a4b2786ba469439a83cf02324b9499d839d026a4bb436f4a239b52661c6d686cd28e51b7e39a873b0fbe556c2f4811b0dbe29545114b21a12a43e258ec75725d92af655e87ee8c27024404b80b7018a665228ed2490a4a184c28e85610eee03c42854ae58bd22b8eaad8f888a6f14dc0694aaf881e2aba56ec4231bde53f255fc3b90556108a55ed25132112aee81582b906f60aa2559d095200e16ca557c75b1ef21a4252ad85f2d211ef63de8468909317a425347a79f821e9c7a146d78dae2122528c65109511f3635a8722895350248078030894f288c25484a7094638fa254ce3b09523e9a08cc3cf023229443e087cc843303cc10c4a518232652c257885b05624cec2f3411994aa4dd45288a550f1e04642f191fd10b60c74202990514b307fc8634a5594a217843ca81190bcd294680684af1dad292e3619066948f406c292850b147302942b04a2982726022511cfa91f8a12947204119844204e408c47e19f32) (ReplayFast.packedGroup 6 0x54400196bb0882299409c933b06ca1cd40fa8dcd1ba633bc5d98dd70c7625920fac0910dde1bc43468a6901a60ab40fa81ce8883011c2f4885c81e30e5406a80f12eba1f0437b92f10eaa1ddc3f7985f088264cc23485df30a511061ca80f10f821bdc3aa92f10eee1fbc80580d507fa00b4220844308b6550c34695b101a214d42f9884926760ab442b87291ab5215e80b8d2290931fe42f147ef8dee0c3c28299330a52194caa147c1aeba0354858862530be1ef4c99846930a64bd42ef47bd805e00b4221845b0dae09dc00e91db00b9189635c830f238213eec99844f8cae08dec73823681e303541fe83950f2e42c483380030dee498c0af96bb089e140c0788a6502721cec39a873906fa01ac2f985352a8503c61ca80d5131208ccc9981d1005a110422d8fe301e21e92227c4fb14ca04e439d87392596113cc9944fb81aa2624c9986532ea617943124395872a273c04b993301aa138c00184e11b610e5606a80973266138c270802d0dee498c0af84fb0f7a1d541ca47bd81aa1e5c83344fb9fc613ecbf2971f00d51e962f987a38bf214d4c084663b0fa5f1c39f85650c76198c2c3479f9eba132a351c0bd017e1bfa210c6f703061a9435180c3084111f632b847c863f0c7c1b14773b0fa5aec22a874131d11cfec7883eb222a32c2251cd670b8a3732178c54f05e112667db84991f4e12747cf4499894612647da47299c723e5c24f8f928bbf177c3b946d58dd2008209dc6d512f24b3c09d8e3104da2502390c6d512f2194409d826d0dad1bee2e296ba8dab09f495043958ca640b4b21431b857a0c6c15c413b873a0e5409d873b0e6a1ce436a46df9fd61a2a36bc6b9231a203c35546d592f2262a359d05915d11a16b2e83e51581174e37b85d282f705ec7b0462595f63d820bccee302f23a9a30ad6bb1ec9184eb5d85d3b08a3d9a2d9d25d0c6916c639a91e08adf02f415445378092011c07a80bd032913a62f185e90eae418210cca3131ce0862246c48d26724924068946e894f4f6c32890ad0dd25cba23ec6b51e561aaa05dc0cd01760d8a1e7c36330250bc622d84c684331ce411b8a3081ab03549df80d500a2020c10c8a2885331b4c6e74283912e1cac330421981aa01442ea997f00a106e632b823682330bc411b40ed85aa229206ac3cf01aa0464c4f80ec82330f3c06a862500a2046413681b923fa216c95d806907f20fdc158847c83730f3c07680d482cb0f6c721411981aa0f3c8cc80ed8f2a47f442d82292c5a49440fb81ff2c4a074206ac05125c206e407683cf072e1cd4976879f037203b41e780d5072d03b61e781b9072e0df408c989f25ca09f451887350e760144076847f04320fa4141829924a20594359861485331cd439d81ff226d086602883cf023209b413b827d0372627c1cb92e514620df4076873508fe1ce439d8219019a03440b2856f0c29086610c82a909d20d6c1588299094e01aa274c47f08461acc10a82250df65d4a253c47f08b65d4c27a84ca864f0b5411b421988fe1a3410c8a4329150a0e8918327280a16d210cc68d041b3fac11b41b980a24b840dc83e10432014408c826d04fa06e409a828307ee129c1fc875f04fe0e44274820d0cb600a423f88e5142e131a106c119050606e4028826d04fa04d41fb84a7072209fc12b820c89d30464141805104da09f40dc813507ee129c13b903b072213a420ed2df1b2d0866028811904da09f40dc813505060fdc253827720760fe43af839104fe095c29b83bd055a0834274865b00520862106c3cf2636365c74b809103a210741064537a07601442d085a32d9213a4a46865b0dee470c0148e97207a285c29b44e98d721082253c48523f20a9434586530ca2092437e428383721d7c09a805126ea04641c8827d04fe09dc13683bb07722afc0f782ab055a3fac15082a5044a37bc2538283005203144ac86ff1cfa1ffc32d96ed0b4e13342288fcb1b62288c58c44a7823206e43af839107720aac6f78277054a0a847f583bb026a09f413f826d2d92108432d88e50b61108632b87ff04921bfa1f0d37508b90a0e1368051223e3adc9ae423789c64632106ca4f14924c0c52941b980a24b84141811925ca09b403484e9041a0e4413e8421046e426c2d281b908461fbc1f087610e4217ca210c2830842129a2d8c7211bde108c0e2850a88430a0c08c84e9041a09fc12b83cf0bca1e3c21283db1b5e36a485e8daa85070a0c08c92e504da01a4028847f041a1084908847f09c2184a210c27d25ca09b408a806907220f3c27088470be606fc0dc859f085a23943bb850a85070a0c8068db100a20a0c08c827f04ee4b94136806908fe484427482570b6610842d8428380a20a0c2e98db0850701442db811904ee4b94136806904fe16cc82e88d111360a0c39886848d67130c15d46858b6e16c623f85b10c27116cba945b1a0ba234445684d30b610a0e08c826d04fa4b9408a839104fe0a0c39e45b3823209f4972826d022a04d40c189b100a213a41068277079e16cc1f4903b22a649ca2d9c47f084637bc84a82150c2616cc80e90d31119184e23f861309863acc57282ba89d3046497289b100a25f2c27445a5aaa217d2274c05125fe046413e826d07224b9409a89b10902139c2f28f79041a09dc1e784e9001e36c2274c4810b4a13a481d86851d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec47f0853f1a7a32dc5bc8d3928b634ea29fc53f1bb633c43068ddc8a7f14fc52d8de12136099a29fd66f0da6563c5b340cb80920de48d2826d24b204f409a93bf01961ccc3988efd046d032e1bc80d501960304c1e895902ce0eea29bc0d504ae14fc29b87651fce234446d889b10a647fc6f38cf9177666346a0453f84da095c3a0876511a2226c330863925be08de11b956889f713ec29bc7251d7513ee3b28fe711a2226c8ff8dba89ef489c93944e7b18a41ec9d544db8c7619ea267c5353239133629c9034891b1c1c29c831889031cdc77e447f87ae035422084fa88fb560c1ea8fd688af0afc926444d840635ac72144438b922b2a21cc6e908431944abb43e389ca4c9c82d43d5857e06a492643cfa65e1394c8e439d8672563c87e962b0da631421cbd7bf0e110e56818958e87231b9440f437d817a1a8ca37437b8bf61b244ad4363849613da193c0af08b664b203ed8eb01a5016e03e805a863f19449398feb0d110bc694a97c30e3109de76e859484334924246820d805e11f20fac4552f8e5aec3e5987d1f721d042e5950283170134042404987ae01220c0cfeb056905ee32c80f082a35c541b1413b846e00c209cccf705862ee208cd47f0a1503c60c18421012a1ffa024c0f12ace0122033c47f0b9a0bc2024c11901e203541fe813b00061bdc02490050c250126078806732664b2c0918027002a02445198933133602dc09d80d500060ff408c804902725d7493c818109b6030c05b8027079e095c8b281510c5205ea09cd6bb07fa174a033c0d50276000c0788067200a5aec1fe81190ba5019e08c80f1031649e43c680670ae61df40fa8139072e1cd427087710be642d42264139823203c40c592792eba03541fe8123027206047b241f583ea496c2f94181830210e41064067831603c403381390bba49fa033c0f103161e341f180f1031649e4bae80d50232048c03391a504ae060494c406781e2062c3c68066841b61f4be3873f13f616a206ece911d4e3b4c08580dc8317046409d86f701aa000c1fe8612827703c409d86b928bd0606c3e85a908aa16ba09dc0f102764b3cc9941519256248485e891c827703c40bc813b234a035413f825707fa05447b286fb0ee504ee0788181305a04ea0c0c1190e724b7cc99801b031603c408c873925be64cc1bd801b02f206020c5c2770431060618d912b0ade0122040c081244d05e622d86b909c6115a08cc0d501e216c408c9933259e0df208cc0d5023203c42d880032d764a6208cc179072a299407885b10302194c0bc8a57234a09b408c82ad0d161bd4193411982f2194c52b91a5041a194c08c82ba82f303541fe80f10b6205e4c168721000618520bcc37b01e216c406a817932664b2c1c8837d063e062a1bec0c50186000c37e853e863f030c05b9337309a49ec1b182b48317031439c8735259e550a0bcc39501e216c40c08179073a0f5439d80f10b620e54c2493a706520ab4221840f284617cc2734179872a03c42d88179030312040c54179b0924e9c194817928461134931837b0722060422d80488303035493182bd09b60c7a0bcd849274e0ca43648391003600a41be839502d20dec39c87350e7603541fe80f10b621bcc4ed85370302020406998eb0bbe3e24342817910722c420c0c0d5072a1cec39a873906f60df400d93a7072203c42d89849065200a437989db0a6e05a41fe82bd065e177c2668181099e10fc3e5855d0a9663b4c759181057e2c4455a8f610d6659722efc66301e116c63c692f08a6f4e940b481510b8e179c2d881810a6e012407b8feb116a12622d8c3fd0f963e62273c0d500065aec1be816907fa2cac5884443803600a410c439581e249e406a844314ae4694532839704da09f409a8b0109ce64cc1249751012202dc06181d106c616c4242963124f60e522d8c75b16424b3cc6044e78052121c2734395a66e000c1ca44438eb603c439d864f0bbe03c43ad837b24f203542d89933088602dc242804930a249ec99b80030a7d16c6078875b0e760df48cf84870b6245e419487f90cc7006c01482190d72138c31398988c9f3bf48da860332661114a1b99288bbf04e42e8927e88870dec39d9933002a024449990f9146503c606a80f1088514fe04b809507fa29ccb5d864e872b02541fe8a7312a2277c53c96bb24a903c61ca853f01e230e429f845b01aa03c41ca853f26be000c35f85510cc514fe1ca80f126be14fc52b982324de630a29fc0d5072a1a1c078935f00065aec01783fd05b614fc21f864f1bad14fe06a800307fa14fc34381512d76177c6e6468791be4184c5984e88cc75bac6d845df88aa3e421cac0f126be0e5414c80f11f1d0a66c47940d0531136e13b899c872b03c432985df08b6120426d94170729177e078919f01aa4d7c00183fd0bbe5aecaa586258bc23e622efc653282e4bc40fa843d0eee291c28245bdad8e4f8a2d7c73f0f9616f433144db8ca6252c343444d8e7616ba1cac43f089a1a2cc9b948b0d0e469453285e5055a0aac26d40f181aa03c40fa8441326610f431283950d7e419c3878504872b03540018447087a1bdc24084872b6214143bb92f10729110ec998441b0c626221cac7a51b6107d604b8445326503c636480d5072a03c435f89cf20ce1c3c28498990a0a024405580a53266110c22d87bd2d86) (q (ReplayFast.packedGroup 6 0xf4c203894b02ca1dac46888cf105220f496e84050bbe16bc1f589408b5f237c5b54405a5ba1d0442b8a19178105964a5865d2ef64aec114879507a61d0405097e32d9a153c84785fb0b5e18143038e7b02ca10a2195c1ff080a0c8c195927292971e540634941a1d20e944f549338142545c5d7440184d6100245ac793116924ae83e837b11c52486197939c8ff311f49bf88430d921fe217bc0ad08d10bd6a28837b278106d646d8853119e3f845e790e717e5014e95f85550f221ae427290b1206a142402980a705ee0bd438f924d1d3606d476e491d969e439c5ba48fd84ae330a472c3691431237e87788d111364af431e88d70f6222b45b68b330d9a5684bef825d2bba1c1a46cd0ef11a220f444d9517014218f495e82fb307e2f5a460c0ad08c642ca45ac3d1216122369bf91fb0d925a9a42ed0ef11a220f496197e10d920afc9394231843a08c242bc3692a4521267f088331c2d1fe647794508423134c10847ef8ca23a523e0c65123f11ef615f968e8f4b0afca2147738d6a4b623b8c2a52bf51cd6364948e8e430d74b584719ac9e5254a8b93908387176c0e146b387b22582013c019004d1a4635b86b287470e8c348470f8e6e484a37ac7952b4d1bbe96596a28dcb003c8ab41c18eee2962036d2f30381009e013806c8dab1254ba646b381a263ca351c37f20e91a461898c168d0f2cc45998b3f16720dbc31d85bb137101f695d982900f91a1636492c288ef148423b45838cca47fc61490ef11a2160c98c46638ec65554a8b915e8c9f0f649b94615948a580a309c01514d20cb22f4c0a929ed08fe11f87ba8b6b0f4c110842c895312a4018873b090e16d22f1c22920da469a0cec2b32f5206720c7c423031e0eda1cec7410ece23442f192d311b6214c46b87b1168e0e7462245e391b6214c46b87b117920e7459845dfaac22d5a2e9c0c92fc1172e5f3800917b516beab08c228b4f41ac75e836918a908c61188edc8b2b4aa4bdb9713084515be39f85a908e25f1a2aed7151ffd14fe3be81d504461e5a274c7950ef911fe35a86d4888315dc16a440185a263ba1ded09b1de10e5674590a287271af48a14379a25242e411e42f38ca22632136d1ed2579058622d900082b7091c8d54011886e004491b40d581aa32143a78ca681ab1d443a98da480931394179400f801e056c3ad80d500920de415283b9307a003c4b5839482b701249df800f3322012209ec7792965003e00780491e0a530420e847f0dee0a647c741158bc65e92078c469061d01d65108508801f03541eb807500920de49df92592d7246643af813d026a09b400786bf32be1104ab48115080217a46cb8eb7266246a41c9815b2862142c2a481631e3d003e1eb80492332095cb5c80750ebe0de400780f11bb2373429b8dd281e3035400780f107ae01248cc82571e0a5ae4136837900ea0ef42ae40f180923c1403a816101e101d61eb800f01aa012478293bf24b25ae48cc813d026a095c136807509d21afccaf8441326636c484d84e10bf217ccb4481bf2e4a1422274d84509d2352c6818bc51bca37b4b1e83df1ac113a62748b811a7e351465f8d4923fe0b0c92298fa89d3611429f84e90ade16546f4963d07be4faa2cad1ff11323f84b37456fb08a14fc27483df30f242f41618de889d32dbc27493012b1d14fe67b8ddf177214fc6f1455d9a5a37146df8ce51752370c29fc3392b2113ee85985090aa6646a0b0c161072913a667e91ff19ed1206a34915903a108de1958236816f02dc042441d8eb21e343b7427f8bea07f42d24139853a0a8407640e18272378a033c2bf20b1003e0078f050091003e007827f072a003c13f80d5274a000a007c06701c2003c024827d8eba0a94b6f40e180ce657c024827d0ebe019c35f837901aa4efc92c83d7026a469409e898901c209b408a840109d2365c8d4815b072650c40b18f2f300e4292200c6bf0aa2116c998850487274cc49fb427d80ce09f4024876301aa10042db841d0f2215549908223072510769df8afa8803019c35f95b909f62e121ded31b291a46d21c9c7630b6e5974b23917115d22c14a4a862f07be1b6c16185fb211909f62008067009209f40b0c16105564e7423f407580ea04ea13ec4fb080201243b1806724b20e4cab3845c82c309f4136837901aa1d7c20e83bd0772195c0b0983d14211006024839586f2469209dc183027508dea3497650be907ee240986081975f4c0694075818260f496f81672ee1019e024837901aa019c3ae82a52996003c1dc81fb0ca21cf49df920b0b4e1a4437a840080cf012406a80cb09f608dc1ca8379234a09b403a853f32921714c2d993300ce357229fc0d500920de4065839509f608dc8d2826d04ae01d429f94d71b7914fe06a804901960e5427d8379234a095c11b826d00ea1d7c29b985d3016655cc9980672ca6594419c83ff19bd14de85e96d323b101d698d948d238646d42fd8b1900ea5c8c460980a89f74efc024439581e2012211bc76315d25974b23996722e259bc3698394819701241bc80d5277e0f5c8d280cb0eba0a94a6583b903f6512cc1e896a819703540248379234a095c06580f109f6337469283df1b6641f2078c379234a09b492c813d026a11fc35c92cf01e208da065c0d5009249641bc91a504da04f429b80cb20ba234446b88cf115a) (ReplayFast.packedGroup 6 0x169a0abc8d11136197c46d8853119e3f842c2883d131a16741ce8ebf0b961a1c1d696292c7501fe2c1898d000619740ab807f09ca4b3c22780ff0a8e155c2458651312a177c30392268917160c32e898d000603fc29c92352d9a1dac46b886309160ff44dc8f98891703fc2a392cf09ca1ae430d91fb12ca1cdcb4f8a2081ff139435c828880ff263400189b10ed6235c3d8800f099201fc29c87070d9203fc3ad831e81ff01fc4c68003001e055c4d884c90ed6235c3d885390e0e1b249af865122c61b7a03fc613001e19740ab96cd131a000c2c189b109921d0432886b9044618dc318877909f6122c305807f26be11a428680ef08aa23c203fc6b9260a1b249138f1b014a01fc07f448b8b06088c30986370ef213ec4d8898d00061ae431897e902ae113c245898d00061974b66844f08d21262309c98d0006160c4d8865d02ae5b3400784c90ed6235c3d888630ca2088c35c85d10c2614e42ab870702a21b24c4a927309ea1a0c037845509611a0e7f5865d001e5c841598137048a0a2a309c5830ba219740ab96cd131a000c4d882230d721a0c3bc8635089e5fa430c80cd03f21f8430984688d07160c2e8898d00061ae432e96cd0fc21a0c2c149b19f12263432e81572d9a1dac46b88630b0617444d8853907fa3d944dcc73f2f8e11547e849b18b06174432e81572d9a1dac468889b131a000c35c87e108a23ee4b1a844f07fa5f1c234807b0e511a0e11184fb0d051f86282901b30ed1a0e4c680030cba170e227846882af160c111898d0006153cb0295d50ef24b3c27d8157045b1ae427286050c0e142405280d32d3e1cdc0c181b32419055e2c182230a9e575404185db131a000c0bc800f0d72055c328912d2fd24134116861902a207fc0fe84c90b861a0c3f045a78b4e308a264cba72a2e308a0abc583044658143b588d111361de44c680030a9e575404185db02f2132430581571fc607444c680030d72160c2a795d5044658143bc84fb259e176c0bc80830ed6234444d84c902ae060c26784f923e9055e098815689931ae48cb84c908a2197c31c84cf09be13e4b3c8618899f133c3554583801e160a4d6c4e30061267632880ef277a0a7c15d4583931a1d8c2c1898f8f2e612a2c1c9510b0612fc4c745ad8332066c92945838b060f644c6876300061e5c8584583933a263400190ef0cc623440418951105213944d285830ca21214c52957f0dad160e4c6874112a243bc4688829134a000c272884703664b2494486630b060f3c12b85ad030526966088c7b29522e4a4cec98d0ec61e5cc258951131f26340019875125516b609b85ac861f02bc71990131cd1046e35c830f2382138c08d498d801e0592036d66700d913be05786b927e60f4c277975892f31ae406884df28de24ce35c84df0a52141246fc60f265e39ea46cd099084d215e24591630a62423a1e7c6b9079d1b7e36f92728cf30444bab42d381ce44f20b2c65d02ca0b4c33c83d304421b1c057834f27e6119412b82bf21de234444d92bd01424d1409181d30352226c41e92bd01424d148eb93fe8cf30f4c110962309df089410a86c7015e0d3c9f98465059e034c26f91c131321514723935f29c50b4e0b280af2f720b4c86f834f08c90b4e1698164888700644bb420982de3e247778f651cd206640ee8209006638ca169c34f0845059649982d302ca101c11089790886258442b88d911be19e45a844438ec6110cc3784ef0656262e1b795be92f302843a09517151e1f745b5493385a605944b0893310ae25e41ed955892f30594169896110ae24cc211832f2b41215e42b8c2c92d707fc0fb936292c31e4c35f8fec89f704dc760417f89ca1ae405284fb02fd21769de975890af545c5d844bf8ec661bca8b832b8b922a82169c165080a4b94169821504420cac4a886510e6e1ae427291fb241a06ecb8290b30a12400c25f97248657089410a8165080a215c35c84e526fe628491380011ce6647406385f703764c2a169d2e502ca101435c82d307d2420419587370e621944bdb915312be1aba195c32b07d2215c2efc6b909ca4dfc4b2922732390b4e9ad80c725ca101435c816507a60b4c42e87370e62196432885df0846165492786af26d6073cc7c81310275177e0b289510e6e139490696890366177c055818290bb0b4c202816507a6197442e84230692215c35c84e526fe628436b8535249e3fac1289293314a57ec07e93f690bb215c272937f31421b5c000802b03f256aa169c0c702ca0b4c211896106924b940b2865d10ae1ae4272937f23f6416cc5089650bee1ccc39d97b314023ab4985850527ee06fc9e942d382ca2584169896510af215c5f1885d190d259627281b10bed258639b91fb12a3215c60d42d3818e177c9728165080a0f4c1698961039e56ac01597d50dae05944a8496192c2110c42e84ee92c306a435c876b11a220f44b084df0a0a46343558451057e489c4b2951723ae4c745b44965a63a30a24b0c6b901a65a7c4afc4e512a3306c2728857aa2e2e7a169c6b909ea463436b86ab05a614a491386fe8bbf5504bdc81112eae42cc7f145af821e56aa202c3d3144d05962028164864708a405797b903f21b1c95d8e9d0bde1194214832300e9101605786c704520f4ccb2975927e5059632e81650b6e247c1f9c54f07e50596bbd82290f2a))) (q (ReplayFast.packedGroup 6 0x822019c0330135055e010803f131a000c1a9846531321a9c38e4021807e00842a88555001e198c4c68003007e00842a884a70cba5b342aa876321de235c43185590a72055c0fd84e502f21bb452f83fd137218920bcc4e503f61ae49bf946f0d5e1cdc1a58fd50bf206cc0c180ab272642ca0abc00f007e00842aa8950809b085c1138196804319743b1898d000600fc026815700421e44a2981812d99008695f8791001e1c0c35c865d092a00840bc847f27da450c37686eb1f0a0d7c90e89db01a63dfc2e68eef0c0e07e40ff81fd232e1d8407383ad1db23d9475a8f7b0a863c3c045810b2f8e5cb439f806110ea11cc12d82610f41055e026803f04464c842db898d001e000c3c887410eca236c42988cf1fc22344b1386b90cba113c07f81b525ba24720a8c18326fd0136026800f097e05444c68763001e013401f80030d725e0c7c485e5038e07240ab41c7931a000c35c898907c625420a8c04d001e12fc3b1804d02a228d20cfc46932363b020a8c98d0ec6003c026803f0e06000c35c865d27da3e247778f850bca039c2c48439033e257c0a8419f892a130c25e8f731ef614447fd91b6810320a441e8940809b2634001804d001e00fc35c90ef2f06234441489a512a207ec1f1404d9f122634001803f0102084c10f804d032f1ae43bc81c90a12025c26f8276809b2634001803f009a065c10f8213001e1ae4965819f002e02acae1850909ca3f8a0cfc98d000600fc76e935f0cba11a40cf404d83360132040cf890ec602042f0858902de071c0cc81931dde3e147448eb501ce5b420e3c98d000600fc04086b90cba071c3bc945304320ff4b6698750e51071e4c680030cba13ec2e1800f033f2634001903512a102060b7803f0e06125404180811c823f1407180790f8621dc2a1404d8baa01320abc95f0a110546007820505720c6c7ea865922d502064c6803f00061754041804d892a05bc3818e331f0a038c03c87c310ee150428a85110a1e3e3c7bd8f810dd25e6a01fc04d007e160c4c680030cba02041f9807fa59e003c9be989909be03bc10b807e81df02bc1ec92530cf20742040c583131a000c967804d07b200fc32e822309f6494c098818307e6055a026c04d001e00fc2c180ef0a9e00fc007804d010203beb299517276902062c18081044e085c4c68003259e0134007803f0cba1c640778651244e55da077c03f040626343a0876711b6214c468889b01de15fc7dc40efb2ae5f1c2064081931a000c2c1803f0b6e18c4967804d001e197438c860b01de1944abb80812b0103be2c1865d007e1c644c68003246a26343a08767119e3f8432e87190b92607c5878ab500122c2a026c03f0cba160c1f9804c81b303648bb404d8b0600fc2db92090bf626343b1865d009a5b3437d8e42809b26340018583007e16dc11186370ef2266c90484fb045a003c35c865d01060134077820509a213e40a840ef807e16dc2c1898d0006088c31b877909f605e44cd9209045a020c02680310306134407781518cce0742077c6b901de13e415b829f099d01360989347033d00fe0a8804d015e0f640078583131a000c35c92cf007e612c0e382171fee4c2c03f41c7815e0f6492981d12eb23bac08897a12e0a3c34717926d1d6100fe0a8804d015e0f6416f8583131a000c35c865d02de088c27d925303a204440c181570a72153c2a385572d9a3fd43b585df11ae3f8c43181d71cca3bac8dc9013007e12c20abc3d90d724df4200801c82a3013405783d9001e160c4c680030d721974967815124a6074408881572eae189c9be4157815e0f6435c85db0c4e071a0a8c2170c52626426f807f93b647941678464809b26343b1807f02a2000c0ab865d2d9a01340c041c78d721424286899f03a9013632886b90cba113c1fe8f610f965cb422a8f6f08d2646ca7180ab009a3d2c2ae8e8682a3263400187630b0601fc0ab865d2d9a060432886b9260a003c2f392350e8213243b488db10a6071c10182170c52089c9138151312a49cc26f8a091e8e5cb4a8b8d94838f2634007865d02ae5b343b180030b0601fc0c085e70e8248d4264875b038e0c7c1978912830319741fe81f51ec9055e4c6800f0b06000c35c865d0a9e055c27290350a12118c10282b50ca262840778180856b19744c680030d72003c0ab84e50b06153c81a8463040a1424228876b11a2226c32f8639314203bcb404205851609148ad41579f12263400181570ca2160c96786b9040a085c113922702a2625426f82b4840b160c2e68157131a000c328800f0a9e1ae410287790c6a58240a881c6840b055c4c6800300fe1974194800f0d72118c261839d040a07521cec651001e03bc4ce82bc8653263400780030b06055c32886b9163603bc0e342b58ca2489c06986df054612f415d41c7931a0ff47778f651e9a5cb4204951717e5055e7c4898d0b06153c24a80030d72055c315861f21624e240e38b1b09863e147198f8d252260520abc5830b9a153c4c680030d721d8c0ab8761056a1de431a84cf09be186406688a508823a3a15ac7630b0617343b08157131a000c03f800f0d72197415a8b1b03aa118cbb042b58ec2003c35c80ab01de0e74939851d06520ad41d6c28b0aee1b921ced5af1faa003c42e82b482af18e42c185cd0b3a003c3b58ebb11a2226c32f81570b0a) (q (ReplayFast.packedGroup 6 0x1ae42f1962d18d11a0e39587bd258117be23081528bc7101cb5d8c57001e2f642f185fb0bde32622f1c5e3001e2f641b496870f120afc47388ef107a214c9aa81a9249a19fc5ad80af07b211940e8832f2a3d19fe6558c990d9a0b7c647800f17b21a0c2f7c5ef0cfe31a2356d16f0d224a4a34fc25f23111a0e5ad868311ce315c456883d06d20b0cb4795c718d2040465046878f2a4532341c5fb0c06584c3c1467f87a61e54114908f018e52f429c854f195632b463c914d19421154a0d45ef98ae178c203867f11ce17bcb458cab246a584a33fc3692cce26d441e88ad26aa5a3c0d482bf0bea17dc92687330e6e1cec2698cab2c661a7c6508b5b258e13f413983948bdf31a462b96bb2d161e24b0985fb2655178e36486cd0da632acbe88ca68b5f0f6c6f7454b95260b0c56a4491890a1d6cc8b4301859e0c0222ec5b915091056248848f017e62421f0c0d3226a07c4b8741ef83de129a1a5c10b2f790a863bc954103a607b4bcf4115822a3b6a0b8c5290dfd03e6b8380f8829f004c9ba845d02031e54850404f869e629a009c5ef092a4dd41f087950542004c1e985af227e0d2c42d84a90ff60fdc2f18e7b0a9656a4027908f005626bc298828b0efa140c7c78f0f1e3a3dcc4288f7a80270f842f79375080e0e7c33f83f707f2152c42d8419082a0d2c00981cf1fc604047448f851dde3ad40738171029d19fe8fe83e085430f843ca85ef26ea0a941509465069647f42549011075e0ed42f195a91296410439e42a185420abc42d42a1854247f41fc854b2246101c1cf885b08323a247198eb51f0a39dc777810301c6053a2d7c3d3076e045c0c485ae8ccf603454946638a6a1f4a2f7c5ef26ea23b2318c02b002e0a2a315ce851d02125c74142ffa3e2440417f46158f461852313c4f12e4d18968289912814f0f44b6a842310da0fdc0534619815e1b1c077975926fa274c08c44d18ebe1342309c2233155182e2b1835f1b1907ee3a285bf0eca233c44188d7115211c4a1586d30b2e07ec33f4381a65a034a104c381041104863ca885b09520d240908e7a8bdf4dd42f345cb90f21e122e1c6b72c5916f6366864328b64ac445788b10352229c4758563283248146d8418fa96e063a2d3c6bd29fe5e1cb6180308b3b1af4a7f93a52a9a5bbc75990fe85030a042ce45838c9622920c7c6bd29fe0d743c99799247a14a42c1870126665be41509807031e58c22cec2a522f2286c81195f88b2b1af4a7f97872d865a4a2c1c64b1eed15c682e88d1115a20f42b845778d92156414c454189c215022b8d53d0d9a17ec34f455d8c925b0cbbe443d889e00c4afc8467312d058e3ae86492a620a94bb18533087a0d2473d86fd02c64ca487f443d854a19243ae953120325d8c29996b12bf210f487f866926ce37ba2acc64b26fd155e6918339173d154e5a096350cd106de3ac876f0eee4c449ca8649054a4d0c80c843d2bf1004e0db8013039d150e22f8467143515062b996eb2e4a17ca27dc6c107b2088c057855509f625cc8e745238d724dfc27287370e621654357451da83662d4a0e40a7814e034a116c22d2b1d07ee1ed81fa898712a41e9842d084a08941fb84c282c70fe40b183b68a1f16f4932426d8d9609b20b3c759054a402c1db967f2dba60dc34485a302be059a286c82d104e206c86482ef2f6227aa103c465015e01748e0824503a609e41034329854a003c19488d52f420ae2268c3811f1513261e983b71bde108c12581bb05fd130e35a80d31dba148ca3744bf8eee1dec21643f386fe0fca1a5c7950695129e08b85a4891b0fb41f795ac8697216c25784a906920d2c73d43f18d72129c24683f088c7118c05590b2897b113c1e986b909ca006405586d72166142439b8961033e400c8fd44a987a60fe4a41425586fe0a7412392a904a9129e35c83cf091b48340d9817a84ff0a94246811704fe1d6439b873b241512361528237a9960edc3cd823730b1122e3a7931723aa534a243c6cd2cae1e12241d3f11f710ca61c0810f06510ad611180af313248242f781d083eb020c007875d054a07d4c32877102b20d741ad83491cf60ad4241957f319e5db43cf447f87a6088427d4473827600c42548487155d11061e882a5044213ec7894439a16625e451c9034881354a4346802f277a406c619850a88031dec35642b58ca20ad21f9c26b2edd0fc68fd937f31424834a3081f900010f8e91b938d22510e761ce82b8875b1b24841439d83260eda1afc6b923f61394267434bb05218142b6908f0a96179a194c2a529950c7e02a828a856b1d7415292270d1109de27286d684b70dfcb50422d8d921eca113c44f01fd087e38a850884330b4403642178aa611a2104c5712d49081604a809105fd07ee14695f283eb1d741528e5b2bd641e43b841c784ae048c01140ad815a118cc964135826a00720dad70104960ee20cbc3db2d31060615285d102ba5a747f296cf2c1e3c52078c6cd091900a600a802901e105e606680cf0e01055e1fb80d281371b1c1358eb3224a41e201fc02b06fe0a74b7f4033844644ba010c021015e0f6416f803f0e06263400187630cba003c1a98ab707e201742328257057e0b3c1fe81570aaa15442a4855921de234404d80851c663d347348f65061200ca04dc83d14d21bbc0e8812303524d14aaa8be3245a) (ReplayFast.packedGroup 6 0x564a0182ab006e386a022c093018a270a01bc22102de101c01b804504b610f4719816f229607747b2443d84b6101c0b78221006e011414e82a5310a38cc9b48eb484b7088477740379dca389c01b936922963aa40ee83b31eb109562f08f88831f2e4ca509517182103b69ea8fbb304a003c076814f2a9a10f4c12800f01da053caa6875f26ea08bc00c802f04aa17ac2cd8ae281db03b435b94fe819739ec06540ed84b660940c781630d6e192c07683f72e2a59ca12dc6b70c9660942ce98f704b6058c07645eb8062286cb1b422f801e08bc95d8121029d08be8fe83f732ca08bc2f580970fb60d743f086b928dd1f860628097012a46ba3edc0c5012e025425f983528dd17ae3ca85b523fa0fe473d85eb045e65941fb87950d721f6ca3745eba3fa0fe4117879507ee288431b86350ba214b42f547db9d5a14d431a47cd86566524a8b986e89cf139c0504583a6a64c0a0f3c2572fdd040e0f38d830f9a344402881030f9a34440288c0d07a6079c6c190ef11a220f44148741143a1b0c666906902461f7457a822124a6073c4a08b8d03520f6c1f591d72ffe31dc15f8d7f2ce6058c1a485828f9b58fc3e6840703ce360c41c86c90fb635fc867800f057e632a3edc1e71b061b2420386931af654c400147cd83ce360c00781028eeb511487446e5a36a180c6a684f30c5d175e93c800c83cf1b9457a81e7119635b20f3c1e70dca2bd43ba85d700191dd63728af50f9a33343ba8d1107fa31dc1f5836f0dca2bd47b08849104e212c82796f30246080c0d08141208a35b42fd8a6a8eeb1b9457a878f0eea1f362ee8d6c8dcb079c66683691ada107493c8c77001a0fac38a41e7801e3032081cd75181a545c5c6810304ae59c46664103815e1b1c3b184fd057e4fccc65400d82061b9468287cd0fc6079c6a887cd0dca34140a9937518d60d9c0068d53170623d46aa86430db6330416187d387d64ab23e6c00d0dca34146a98d570da61f343e98b8311ea35543218cc106d20b0c95683eb26ea31aa3e9c6e51a0a1f343c781e70c9e35423e6cd571ab200346a986d310720f6ca6286e51a0a3c6c19784291a9d1e6e161932521d11b96660800d298a079c6a8836907be1b94a17878504ae239c477883d10a65a3c87e82bf065e0b845c186c502e51b960f38d51001a354c36486d30db6355c6aa864b219e0afcb3b82572155079e0068d531416281ca628cc103ce12346ac87c31aae1e2c3cd825f2dc650bc92b8d550d920cbc372479b801a354ca628cc103ce1f0c6ab879b17051f0e1ef83690c764f8c47387a39136231c2bd865e8f37281c505800d1aa6531466081e7091a3564a6086c106b231ac364905328a2095c47388ef107a214c374c3d9292512361ef96d92886545c41c8e430f5e03940ef83110da6525a0f3ccc106d20034a628d531416281c68281e71ab21d9cb38951711a2235c12b8b83107a1ec41e882f31aae533cc1c914085e750ec369870710721234a9641e799820da40068d5326de097c45b8b82833740348f9819b0df1042696e81e6801b1ba400692ff1a09003637487d30f36355c1798d5102121b243398a0b140e0034081c00f18010036a2888ef10a623a441b88e710520f948298367209e4864205840d04ba098c81790eb03b648a408183350fb600343ce46e98f36355c37482df02121b245058a071ab21d04a96883928721d9c18481eb11ae1ec438395ad07be33023cdc6e906a64e746a746e985e6354408486c91706003c600825f0dd231ac8298d05131a4bfc6ac46e99706003c60082f31aa2545c3e68d5885e7157494e8b8305e6355c3748d5925fe3414635864930860ce40078c0104ae53aa374cc6b02121b24bda800f3082300412b94a7104e3f843c283eb19810bce32497ed18d604243a686e91aaa1b245c18cc1315a0fac9e241098f3635640078c0105e62e0c08495171aa1042608490cf0ca20bccb97920085e7042435d929d0f36356408496cd0eba0a94179479b82121e6c6a887550ca2003c60092ff282e1a24682901b054a47248568c6b0d76355cb108b828213003c60081091ab21e8c3e18d512a62430463547c39aaa18f49eb47a3821235646aa800f1802095cc208d5104be2e0c3a094e91ab261046a884510dda0a943ae868b30b2406c9b8913a821335540078c010ce64bfc68287c31aa218f43d18d570d9a1f8412b826310a231ac1b3874d07ca564c3cf93eb11ce1a3c41488ad118e200c82796330876042477c48518eaa52ccbd282a50f1a045415c8689032659823f0d2ff1a0a003c60090530fa731ac3e6d4b30f1a353a3d1c7c31aa24bfc0078c0106b22e0c12f87a28f874bfc68287551aaa003c6008649253a54c43448b8318d60a341b383e5205e1e7c41a8d571052529c12b825f2ae635423d1cb831a0a3554b718cc08f3f1d3458983a68f376554a0f47719796097c5a540b7802a02da3b4cd1307be333a394d77917dd162e791858b1d3d1c661838a248e2b5e3448046fd83aa074408897a08df71f34b6046ef8a12141405584688ddb263400146ebaa2a132a372c6b50e351b7e122800f0515178e2f189611959178e2f1867f81aa323a2f1c67f16b5035664c84e50bc632b48568ca70d7248d43c880532316321406a906716b611445ec8c570aca648c650869f0c7657fc44c45e39932)))) (q (q (ReplayFast.packedGroup 6 0x6960588cfc8343068409190e9104e20a4864884d12a6459a0d0c0af07b2494c0e98203141d05ceb3385a6816302c403dc07b1a8a05cc19781a12cee0afc6e98465177e0ce49ce8dea834305cc197838500f635146e981a1177e58e419c8ddf1bd60e4c0a941a193ca05ce03d8d4507be102c92b884d107a459c4f581a9057e095c27e8bbf058637a49268dbe82b30f7c0578159109a20a441e90e9289a27aa0acd6f321fa080c19791b100ba06a4a2e407b80f633f2090ca173131027e4b888eb0f624facae783970c3901ee04f807b0d8a0f442748dd280f736fc058838502b2027c1e8807b194e1d341f581731086048486e8123300206a487a417391de1e141bd87868243056403d8ca706de027c4188843071a0484bf041599bbe37a431e815909a605cc6f58de900f6329c1b7809f0e9a0fac4b888e7118e36fc6e98563064617ca0b9c0b11bbe37a40b988af00f6329c1b781a1013e0d5ca6841a19bbe027c6be8455291e1b2491d88fd2b8d05666ef8de9013e05646f58173115e1cd4b1941738162225c821807b194e575c5949471262e35f20accddf1ba61c0c6f4807b1b7e05cc44b8159262e15946be8da50c0617348e241739bd222bcc22963282b318f4653836f2bc5027e0588dd30f2a2efc0ac88272192031c6e98bbf1bd2027c67e41598202377c03d94a9194d01ee0ac8dd300f627b41fb822107a610b42548a6d144200dc847407b816201ec0acc7951ba501ee6e9815919fa43a4417887f10620da41e98dbf00f63694b1e91710aca1cbc2c38451229a377c31e84551bd2483c6be41598246627cc004121857e0f4412b834f22a1030637b8f3a8163003c61e409f86d20b0ca1083c480fb42c4050407ba576048203cd305244d01de00780a0808b1b040b9403786ba0d24110803700f20abc0589217008a14d4927809f22da39ec3ad91fd0e665a24308404580ee01e41ae834904421254022807b1f0a01dc0588f7b093a3e2203dc00f069e01e415792170562064c0d08a0d00f647f41ce97f921da3c3a03dc34900ee0d741108495008a01ec0589217069e00dc060800f055e05640d0841b019e0d6c1a48fe30bda01f452f83e9296617820d0c3d3033208841a48077092a02c41ae804503aa0684281987683430d241a7803700ee125403d82b101620304007835d0442011415781590366064c5fd91fd073a5fe46434159a42e0ac411083d310be05640cc81ce82b3125411081a1093204c47c38249095e40341e98a0d26be074416c850317d20edc38692af07f61e9c62940c180ee088424a921705620abc1e9834f001e39ec0ff81f903fa4fa40ac91fd039e04c40cc8a0d0b3902c603b8495056201ec1ae834906b608840228037018101e61ae8349044201dc24a8045016201dc1ae834904421254c3d80458a4e01148fe80fc80ef00dc110816f07a60d3c1ad834906ba101c03b89a30a4e01148fe842720021ddc13a808308fe270c04881fd034a12e40eb85d50c225a24399909b046a55fc0b8825304b601e47128df51c4638ac7038e3502161a640d5404583fe01144d3407981be441c857407780ee01e41278e290163485c058424f80f2093a04fc09f0699093e04182b100f600dc1ad83491ef6030629880c103fe485c73d40c18a6208841e991fd084e1ddc73e80c103f2073c0988a0d2266141203cc07900ee0d241ae8437049e38cc15782b11e1e3c744668f8e849f493c339847910b221a428b8437081e1a4c26b40b1806e08841e985311cf607fc0fe8427034a1ddc749850480f300dc7c04077844205bc203807700f21efc3fb80b104b501de06f80e31dd100de11080970a5a39ec0fe82d300de06941e981f903fe109c0e7813123fa0d7413a84f5069e13e4c7c877727d205bc20385eb00ee3fac01b84952fea3db201bc40706ba0d3c0b78221012e14b473d81ff23fa0f4c9f484270eee07e4c7c827509f213d416981fd00de06940e781310bd601dc1a4803728461bfc14f813a806f025c2968e7b03f207fc203835d069e05bc11091fd07a64fa4213877731f209d427c84f505a607f403781a5039e04c42f580770e1e1ffc14a8037053a093c2cf8760806f0aac04b834906ba00c41548445006e132c4cc8f10852b003c152829f07061a043ef407780de07f40fc81ff03ae003c15c828b0dbe08d42cc86110bc2580427284950ce6057c03b80e300f21ee43df909d0fee0a548458ede80ef3abc03b82951dc23b3c1a590cc852b0c3414a4077900e42743fb87b9219a01dc01c8ef485a708841e980970a5a39ec0fc81ff084e073c8fe8275069e13e400793e90eee07f421e859b05a6020c15881990ce21672386d5530946457caaa825f0e1916762ce90ed07f6128c8af825f2aa9167638695531e190b4e2038221012e14b473d81d703fe07e40fe83d3084e09d427a859b02de0b4c2ce8df50fb637fc7048e0321160e8c3fa47db8696422c70a91031c1d16767108e371bee440c70542d38442025c2968e7b03fa0694203834f03ae07fc0fc91fd07a6109c9f498f904ea13e427a81cf0262166c3bb816f1c5a0b4c2f5859d1be90b4e70e8e191be638041698e0c8bd73a2c93b459d801e0a2c36f85990bc25804339859d211638547078dff222638422cec7f506962014701868f1c09166e1578e3286970d2c3f9443d8442) (q (ReplayFast.packedGroup 6 0x210c477966e815702a40148427004a2eb45d780ab175626f41a581b30aea599c2fc85fb09a6539a055c0a9175e2d940128b770052035c5a8800f167a02ac5d840d7975a2ec40078b3d16ca0f7cb37902711ce080c09e8080804b003c054842700520094a5982a52f4a0a0411b877900b6394461f80d7022a06440c681931d8223ca06bc2a5265e16842d191fb0d164d9cc1b405bb1be572c13f40258152109c5b2800f167a0da40148bb116ee2d441ee81711756016c01284e5175e02ae36680d680b7109c0548b7700522ec45a8800f167a2d941ee820703525ebc41f8843208623bc82781230156073c02d813e839f02a45a880291762109c5bb843903e504fe049842703663de40548b7716ca2d441ee81a92f5e210c47787552f9600c414f86890d925142055c0a916ee109c5b28b5107ba003c0d497af107a2134205832f0366024c0148bb1040e1d5410780ab328a12dc01840ab81522ddc5b28b5107ba003c59e81a92f5e20f4426840b065e20fc41b8369322a4e4a012c42701522ddc01485f70bf600942fc85750ae6003c59e8b6506d20f740b880ab065a11a40e79519027d073e1968755039a073c048877900621db425a957e815717e42ba85730bee003c59e87550426209c8278123039a073c04880ab014a1de475c80310eda400425c957e842717dc2fd8b6507ba53d2103c00f167a2d9412b94a7104e3f84864847d03e7564c5d741718eaa1b0c4de9395069619249888257036615d4b338113105617e4101938282bf06cc2ba920c8153109c01480a8823b0fac1f28cb481534b24054811d001e0f640fc86c7015e057c0b8986726fa626426e81ed23ca017413590790256196c0d9861703a61d5c08941ed815e0f640d8860f2362074cb3e82132cce5d5a0b8c0af2592003c1ec854502e203340d8860f2362074cb3e821328ca599c83c813f09fa006416e41718a8a285c8f2846500ba0b340b8862708b606cc83c417180ba09e484d81f907b2470410384e1291a41e40d981130eae16920afc0af0d8e4b2408e83d902be05c48e897252cce067c08c854120f2274a0cfc0af0d8e07e41ec84f10be61ccc39d9285088645ca0b8c1f907b24df4c4c93ad087e137483c8469033e13f402e89d32b2e07b4500415f83f24b2408e860f0ada4cbc3ab91e508ca017495493fb04f202f42b0937d275a0072054c755023a003c1ec92c90152092c0af87370caa194cc938363017a03440b880cd0c2e1214a8e82330c3105c6b3390790509057e344868d0a66486a054d2c9023a05c400780a92cce057cc18919482bf05c408e80a92cce4b243aa81f309fa09e497540a982be02a40f9c26b29f102a6964875507b2093432981f3036600c483c80a912ee1ddc3b741f38e6e0f648d885f908ca07cc127424d87b21cf485185ed015209e4acb880131f20be42f481f33231057e9648755001e0f6439c815f070606cc089841082bf1ce43aa801904d60934abf86890cc6057c93191e50c2e0adc242951d010904760b886bb27aa4b2417f87550ca214ac1a898a10d76003c1ec82cf05a204748518279060504761c1811d267e044c534967a86070f6400b80a907060c0c39e89e70bda07421a8c2ff0ca24b241f8821906a2177a17fc2ff076e08641f8c27904d601b210cc6bb07b20c0c8a880a904310ede9648351076e1cdc272895b0bbe14a4c4c43b78be65b9c27591e485ff1aec1ec80af09ca42ccc4c84cf0a4e1cdc1f888c1284e195c0cf417185fe1aec1f992c902e209e4036909b07e21d64152900b0a5608dc2d08f0082e30bfc1ec92c90d7602bc4e984e5060242cc82d9899090212cc1db817126fe256cbb881fd2e490ede328949085ff10dc1ec86c7015e0edc17f80cd09010ede1db824b055611921dbc26b04f24b2484d80af001e0f641db967f20f2007427091c10be65a2422d90032e4a0574bac44378eb20f64057805d09fa0a141a1824b09025a62216c6cd00ba119412b82bf31f64fac7ed88ae884f2e7c6918cdb07be06841ad441b8c7a4fac39392ac80531e2c014918486b7003c60d416d87be0682014c0290d920d6c1ec83d7167a2ddc0b68bab29822d4406bcb9f28a20d5c47388e9175e20f4456863d2c66560c06b95e4881f2e7c92685f9303a2eba1cbc0ab08ce142a0b6c0290d920d6c1ec83d7167a2e7c5bb877b0f165304a7f8b5107ba05b41978723143e0e4ebc397d7215613c439b87390e6217e477e81b3072905b6a6094cd16a100a61ad83d907ae2cf45cf8b770f1600a45d594a51e060cbca598b5107ba45842058257109a5f5c855883d09e21cdc0b6958280530f6401494c116a100a61ec8b7706b60f743a6802926ae0cbc781435b87b22d92014c3e507b20f5c59e8c390ef619740148b9f23ee3c0c2a4832f08164d6492b9059109a213c2fd825d062220a441e901521d243740eb96e7020a158cc5b863d2bc90d5e3a683eb0f0a239c41e97e107aa43721a6c33929d50d2eb6195f914190a0636189bd285a4e54140855c864750b40b142438d861d64988942d0c92119c2a1873d2146090c728430d973e36a46918c1b29da321a16cc7550eb6179a169c4711ef50a562dc906480230194047801084b7137c878920084a73cc4890424f89ba4792124d899134617ca0fcd3d5015e0f64362827b20aa25da0d5c18306bd) (ReplayFast.packedGroup 6 0xf4c36680d307b61094b8b8f3b25fe1bda069c6cd078a4ab4421872511de25c2054c3d3015229344b080d319de01a412f91ad1bae33bc03489271bb1034e4b080a300d20b7c054844f01a60584051815f2592060c9bf81213141058623184bc82431b2405183d3149a139403482df19de0da404a8feb064a40fc407905b04a20484b4489650e6607fc1dc83570bc50486034825f00f2069430587492175034e112817e81a35d149628818815301a412f80a90d7233bc97e8dd6815323d4034825f01524dd4aec863d257a228c4189675071a1614096857d21264bfc58a8c9325561d4c6c840a980d2097c35f877707a602a49818dd4815301a412f91ff113243240548ced06d20b0c1ff83c5065e16ba054c06904be47fc4518831113222aca2d94a926ea3132051c06905be003c60d80a30d721afc3618dad330e36bc6d4825f015236c497f826d1b5502a6a8b80688147003c60d80690146029c6d880a91b566104a8b8da88153003c60d80a71b62028c03480a91b5a53646d48f3501da36bc64392a319b502a60078c1b014e36c403482df0d26661c94195171b5e5e046d440a787a62932051c3d3014629346d840a384ae003c60d967119b501a6007819100d236c401281f3009e36a405786c718362454a884069a592028c034802503e602bc363804f07a61df405387370e721cc41428247036a11941a28275234209240d996b305925232053c02503e61b1c1e9877d2592028c3c980a701a202fc06784dd024262648e09001033d029e01281f300d24b2405180a909c2034c053875f147a09e414240a7a5921b1c1e981612362029c0d8835482c3088410a8417234207bc26485a481a71b1c1e980af0ada17c48d881d3082e0624b8740a9a592028c03481f3004a034c399873b0aea0584b62805d01520d520b0c1f32382009475b8271048a02a41aa846481a74704c4c86c707a61df43c992c90be65a2430b83550ebe4c6c232805d25524b5402c80bd02c204fa051c069004a07cc05786c7009e0f4c272815f2166626496488b5032a14a43be82133142647405182d100b20ef484d8615088213ba034c1f3004a034c03484e531320f4c96481950a5222d405790b302be1b1c3be82133142647416898a50146016475b813f0706116c02840a38d8e22d4272969f313202bc02e80a304ea268c2ef42138e721cc432c86a51d6e13f20cac0af2166057c27286c726fe5a3435787370e721cc4167920d04923adc0ca40d3804a07cc02781911b6226346d4406983e606440128213131a32643a68dd70c7a33bc1f580d300d206a486e884311de1e144b886c9291e3762069c19119320fac1b7874d01a606a486e883f0af2229a069c5b703e602bc0c8802507a646c40e982212ab62bec2b688470922134ca7981a480d3064464c92c903e602bc01283d323624a6c0e98221042a048c84a80d3046603441a2908708ca0b3402e84e1057e095c0348cef185e1894bf042339cb22704c4c4213804a07cc02781911b9a32443a0821332921d94468883d0466339a069c025042a08940f986c7032217dc4fa84dd0bca468420b80d307f60c8423242338d8e0f4cbf090dd057e06a423291a12361084e0c8802503e6013c6e6800f0442494c0918ebf184d081e2ac86c906ad07ce0f9800f167904ee09d824531c907ce012819103e61e4c5d88bb321de234441e8829173e2d941e98207044225041ed8423065e54b4ad086c90a462eba103c19117661d045b287dd151107ce01283d303e646145d841f383222ecc5cf802507a650fc36486d30d9a2eb4be88bae83db1d4431e87a32ded06460c8802511ea2ebc1e9878f230a2ec40f68bad0d96159a0f6d2ff0049064645b80248053074c15f9466804b00940148191004a00a40f680af03e6348c4c7874121de234444d88ad0d9e34cc27290b3215a114498e8d3083e7009401481ed03e6263c103820f801e2f8a103d0a92a2107ce01481cf87b243bcb6c83df11a2236c101883d10a646c40e7840a83db07e46978ce702da003c61341cf865e06a4bc58464832334dc00783d9185e0564677418da1d2209c864836907b213f402e82bf065e0f2c8c881a9040646c20b8c00f185d04fe84d96b7006102a60f691c0805300945d98b6516ee0f7c054802921e50456a168152815300945d98b6516ee0f7c72140298152003c59e8029176204545d78b9f25922d942fd877f2cce2ecc2d38677175502a65cf8b65001e2cf40148bb1022a2ebc09e8bad04060f7c054413d86d20f7c3a486db0c864a7c95688e7107a231c9aa8563318d045635f8b9f16ca0f7cc9184e5175642b45d687490c760454364937f12b61abc39b85fb057e48340d496b4822b1d245b28369253e02ae4738829118e15f48744029973e2d940078b3d07be00a45d680ab175e1394c4a86c910722eca055c00f167a00a45d6820316ca0f7c36680a9815261cc5d940a9801e2cf45cf8b6507be4b2447388e9105220f4456935522ce06a415f80ab0ada02a406bc74b0e822e72055c00f167a2e7c5b285f50bf2103c5d586c30c9219ac334825724ea4e0a054cb9f16ca003c59e83690ac615d4453863d06962eaa014cb9f16ca0da41ef87492cde239c41e935522ce06a415f924d175e190cb2598c6804b00a421380a916ee00945d680d716a202ac5b28bb108fa))) (q (ReplayFast.packedGroup 6 0x3c5e8810f00d2313405196e3192902a602d800f17a202c4054806904ae097cab98c90816302c4087c05b0026317a058c05b001e2f446438c4d027a028c64a40a980b6324a051c05b001e2f4464392c900d231340af85a71922008412f8c992cee0afc09d405b802601a416f80a9001e055c964805b1a6a33b461680b11ba204f46ea86b9089e13940af80a28163003c616806919da004c69a80b11baa5b8c12b825f3082372a058c00f185a01a416f8ced002634d435c844f02be1944afb98a11b960afcc9a405b82ae4b2403482df00b61ae422784e502be02c415286512bee628436b801904a2043c0528509042e42ca087d7d10de619443ae86b900f2177c0fe81ff078102c60ab805b02be139403482df089e1ae4964800f01470354051875906fa02c423198df2b9600fc01840b189ca01a416f844f0d721bbc80085610a52256a051c15f0d721a4c0098797017605ec23180a3016102ee27286b926fe133cc8e85f70a522314858405b80d20b7c0ab800f002602ec65a80cb01060b0c1b480d307b6043c090805b1a6e545c2b88d2f285a5a52090c0131a61043e009806905be055c05d8cb5001e020c1b480cb0d9a0b0c33987490c86516c94186f7024222bc3ac88a71e76158c91140bb82ae4b2403482df001e004c19c815d07b60f7c6758be32b421b34677805b0dee3d3c05d810919ce1b0c1a59773036615d40aa810f0412129a02dc7592592003c15282432966016c80581672dba1ddc1ce951d081105760348339001e102c426884b115a3f849f1816102ba028416189710e4e034a0b0cceb0d9a54844b8878909a61d2c2fd91c319a10576205884d107a01a492b916704ae097c1618dc93082373a0abc00f002601a416f8d231b5e306c0ab8dad330e336c1ef836901a5055e6d781571b62004c03482df0aae003c60d8d2302ba36a412f925719b505763ac89bd0c960d2c7a693a5055640620abc01300d20b7c2ab800f183654b4a8b86c90da636a4a988daa81ab03549d240cb802634ca054c0a92982032a09dc15f09ca628474d873708c6107c8fd40cb801e04ec06580b08277003c96486bf0026054cb6194ff2f0e1654c9181150bde169c2a8991f0d4604fc0d99667298e1cc426e8f070ef259ec08781c5077625acb7c91010e39032e0348013027633bc69b80cb185e0da412f90cb2b7e59dc0d484571bad04ee034874121de545c46788db17c6020c7f0885307be4d2cc3990fd0bf61b24197895b0e3a02842a897e3180902c600980691a5e339c6e68c2720d216048df40a380d204ec67780b1014630ba09dc0690026545c050953f2aaa24aa090c01319de34dc058813d185d032e0098cef07be34da054d4c10026348c0348db1001e306ca8b8da902a6648cc838dad04ae5b8c66d40a384be26548ff408380262fd203dc75107ca1b4c9ab401387a616340908083015201ec05192c900d20b7c3b1800f0196063c00981f504a9032e0548083054a048405192c907a601a416f860f0ada4cbc46f84d102ae1ddc61f813b01963de4b6e84171d81055e1e987fb02ae109209dc083015247e405192c90ada003c090807b00d20b7c3b18c3f02761f3451a413b854a13443ae847f02ba63dc23940cb89a2003c18f82b32f4263dc06541218152028c96480832f020c8a06ac4e50d5902a605192c9010601a416f80a90eee0484227815f2bee028c04181212fa21b2403d898d01a9048603d898d024204ec06ac0d5192104ee03d80a90f26020c05180690ec650b4028813b02c2325c6268bd12aa615c20b0c083285a0144051807b02fe5ddc860413b824201ec67592c31929048603d80a90f2626340418121285a014409d80a1192a50d4be4413b81521e4c034807b0d9a33b464b904921dd04866e586cd1b9102a603d898d0106028c034876307a645346738c9101aa1b24be88dc90d9a62b46e590c930aa233c251905c8107258405192c900d201ec0c480a9001e020c0908be32a2e339a090c07b00d2048461495171b8d048603487430ece234445692b900d23724a6c80a081070624090800f01464b2403482df00f61d8c35c84e502be05840c183cf26fe0d7c09c84cf323a04ec0a7994b1fda5a642fb8529261608840418bfb037e06720c4c07b03121d1c051857700d2003c0bf81910ece430446b87b1036a0b8438492c319d906d69618ced19d64a0c674419181464b240af834a831306240c8819f801e2f420c8c06900f603b40078c2d18522f8c4d580a08313028c2bb818901da159a0c4c0a30aee1b0c03d8c4d192e06440c48069192a0b0c9418c928323313403482df0e6e1cc432592230dee32541618f3a831313943a083cf3142133c2fb8c7b057e06a4b6d417f80d230b45f183eb040e0dbc05081518586034a090c07b131a324497280d50153028c03482df01510356051806919ce0fac03d987306ae239c6e4883d315902a6364829902be05840a8407b80f605c49ba80a9121e23d403d800f014230b45e8836f01aa02a403482c3078a2104458807b2a8e4bfc61440d587d602a6107807b87a602a403d812119dd01ee05180a92f0205fc6ec807b1bae081c07680d480f701a416180a902fe0da4bc080d307d63264140807b0e9216f20bfc3d302431e3c8a640a981523734673836900d20b7c67388f51b920b0c4878dcb0f1e) (q (ReplayFast.packedGroup 6 0x43fc05041678ce219a432695f8822b003c60740ddae1219aa030c0dd297a155408a960b00c104562aa80dd0f22054c2f781152566059cc8340dd8f22037497181c90bde473a06ec5550d7a08243c894a501ba60cc3cc40dd8bba1af410986692012187c2ec87910e46442ca529279041254bc37a81c929664bc48f181791e0e100c178852f30f606f42d480dc84271e448cd420f81860314380420984121e442aa804d21610826325991f297a107cc91420787be1134b6c41fd87be43cc10181271c8617ec364895b297a0284366800683eb2dbc1ef8b8083e740549ce405b8d9a1b1c02d41ef83d60fd20f4c5911509071628081d082cb011c37e413f8e9e11d44e341079846001e0098007027e139408381650ab21b2498f413f82020592083c1650b8a30b45538102800f001c2e28c2d0b9216ec0818aa9183265a41d08002800f1dac46888ad107a2fac050816503f22d0c16180071832041c26986a10e560f2cca08c2c820f46d4009400797d602840b281f916860b0c3b588d1115a20f440b86c30aca30b4b168bfd038a134c09f84510c464c7c3a285650ed6236c42988d1107a233c050851b0d2a1eac08393992db243f4ba386e30bfe039400341c58d421cacb47413f83f22d0c361897f072e142c04c82ed04ae19bcaa4864d027d05964bd897d186a059460c85bb0aca1d147ce88d1119e226c45681c5014206d431e92bd0d9e116422987ab168608ec5f582c3242a0ddcae886a0838b308c0e28bfd02ca30642dd8beb07be24aa0e2c013186a059460c87450f2a07146068455018e06d20e2c54f211e17eca108e4282cb30d4616802102ca172455483a11845059661a8c2d038a040c0b28c3b184646d491a84d327ba02820e2c5c50ed6234444d93171ac6308a0b2cc2d186a17340b28aa90b923e220b2d2db08a21d0487781b5119e1f042108fe117ae0594364945117f906d6a7480a0836708bc050419f82225d420cec6cd1f49063e0c794c1152906662aa831883230b0c20d418fa4f22a743a9939d065e4e8c364811d06ba2a620c4caab03122a64a1c85fb327a2a820c4c1711555060e203817282ff0f7c54b4173814205cc53d90ef11a22a6400188ad119e3f840bf8aa30c7a236c429883d152e0f7c16196d9024e5d1c9a590fd2e221a840ef86e10dc603941bb800682ff05fc55295310d9205c20bfc0a102f71b6c0b8417385be43bc46d8853119e3f843a080a1153223fc47d8a9707be5b64093934b21fa25c40ef86e10dc662ea0b8c127152d059e91e82b10d7a4decad984490dd5058691a801282bb0204468402987b202bc01484fc82af1d0c1cd867a82ab00bc00d828a82770cbc3649356824f0f7c41c40cb8c861b6c06541218e964d5a08ec3e526ad043ea54874d06ce209c3d5883320a653ac47095c9205e0c5419b81e90b1e148444840cb85860dbc3e940b18f164bc2041c199220901a61b3975b209d018635e94a5083e1e2c29a92f11e0d016e31e80af248e14e428e40138146032c030805b0162020c034810f1102032c16190590026210c477811d0d860cbc09040838196020a08ec0cb0146004c08e8061801e30b2009c05b073e004c030800302e10476007878b0d7e02c402d8069021e0b0c82c832f1102210445880cb184e5424ae3410f8196028c02d839f002601840018dd50142375c35f878b20cd032e08780b100c2016c0098069023a032c4c58d2e823b047435f810f0162016c1cf801300c2000c03481271bae3724921825f111e5d548294127823a1afc08780b100b60e7c0098061000601a444082c3107e210c82c904311de0cbca548dcd0243490cba49450823b043c05880a300c2004c0348d351baa61a46e5410f8162028c030801300d21b0c0878daf1a6a3754b71813d04ae4e546e8410f816201a4030805b0026043c69180cb25920474c56884311de415c2fd8172821f004c03482df00c2016c1cf83fd0d8602c400194ff05b6043c6d68dd724864b242d396670bf657249ac8257065e0e4cb5e410f87ba1b0c44082c3107e4164821832f21c2095c17399072fae39540a984ff0f161c8a058c0a319da02c4673805b073e004c030800319de5b0c66d86bf24860f5c5f18ceb196a4b242d394ff2f0e599c09f85fb09a6539cae4956d19d102c602d806900c2028c67686bf073e004c0018cef24860f5c5f195c119d5028e051820f00d2004c0518cb50672016c1b380b10d86043c1c48257272a01ec674410f80b6004c03080a3196a33ac09388268163016c0348013014632d4b108ce6814701a416f806100b6028c19c83dd20b20574cc340a380b60dbc03480610026032c08e81508107003c041406180b6028c05480a32592057c030806905be339c2d380d48147018466d8da906b6016c3a680131a460f7403480a3057e433c364905305c24d5a051c0131a46164cb3b40618026016c1cf806905be19740518d2319b60f743a6836f01625f84ac1808d058223240078c1b061a52a412f882b066e209cae488e120a620cc290806108f6222c44840b180b601a441f904329520d6a051c05b014602a627286b907d60d5c364895b0d5e17ec15f905721f65f82051c05b002601a465a82f5001e239c8388be280b7016c0cf8069021e016c0518c9706720b7c6438c4d07be495c0ae825f01aa3242051c0a900b6) (ReplayFast.packedGroup 6 0xb141b481ec804b04ec31e800f02e201cc56b802504ae0114081830115620c0c3a58749001a2bc493c94b3054a0ae4194804705410c0e56b830307be2b12181c00f02e204ec56b804502061b341249357065e10b2180d59306ce1d344738829118e15f48274045804a095c56b8249027601cca60835306b22ac436483e50e9a4fac15f8044804b2b5c124800f02e201cc012810329820d647cd8ab0804b2b5c007817104920b7c03986cd20a62ac420e8024849304ec00781711506097c1248ad72dc62b12124c00f02e204ec180810304922b12180c07325fe2bc4a60810d9562032c5624073841201cc08181fd0d262bdc09d90ef0c7a1bb49eb951711ae095c54183d90d820d4c08695050db62bc2039caf7060204ec31e93d72a2e568412b807315050c0657b865d21de1b34ad088cf10720cbc7f083db15da10a456b959304e90bfe1f5955e85f34d9431942f58e8e55d212dc6b704b50b9e35d830085bb50b42ae42cd8e8a5f8a164c1e12f75009e01580268583041c62142b78de6626a159c1f920ed05363a9814c85574e641ef82c32e8e17ecb8881a9231e17da14fc5dd095d0a661ef868284eb04f40f1c1e30275094e6898339171d078e13f801304a607f408181f90532078cc20825721de59c446b87b104e9078e0fe810321de234446b88cf107a1ec47f082752772040c14f8839024e4e041f689e11a1a63540f1952a853f040c36486d31332433c3d28d0c8533040c1e987950b864aec0b18999287d09d66578b5f0672563cc6a86c92a623322129c1fd0206333c1b486c303f22e3c6b2962d1a261da419c815121fa3604426864b314220f43de413d827604f40fe8102827b04ec38186c304a631e40fc80130f1a31b497880d51fda311c6398c75027a3162129c6c313260d2c0098c6d02be58b400141e381d2144c129413b998e0a6413a81e31a160f7c09d8d770e8259c4a2187af04ae0afc19782e1008a2e1a09dc1e31a160f7c13a94c118e21d34009878b0d7e273c2aa91f702761c8a0f1c2750fc609d45c3829f1aee1f7c3a087672ce2234412b88ad0e4235c40f1974b1ae5078e13a8a1303c50a7e5c3829f18e20aac47a8d728557032c4c0429fa98209d613a8d0b053e31c415593751aed0aae3a0876711a209d46858051180e331c3ee8aef07a6088404083db23fa359a14fc01304ea342c1e98cc705560a7c2fd839f2d9a35dc0288c07045229ac8e2808115de173c41a87d100190aae1f58cc6853f359c13a8d0b2842359c13a8d0b04520f4c0288c0720ae239c0408cc684eb040c66383df053e0aac6bb88390da609d46b842ab84fe0a7e0098cc70fbe31c41b783df02060a7c3aa8d712cde01ec47388ef0672003c4148853170e461c603429fa4f200343c68c710eda003c2ee8c070e2a2bba14cc00f180d09d61ef82751ae609fc6bb828590720a0636496e884ff107400942758026040c3668127083a35da136c22f0fbd08f61a7948504f65a0a085d45111ce20f4ac181e51fae23a441b83e52b3a0ea411e810b0fd509963a886d304ab0f94b0a424f8ece234446b88170f6203267e980c92b1d09361f58150848f03b405041e38f26091a021c25f0c7a0da416190e127f248ec41688270086206c45890c923ba5d1434e86a122ce036c18b851b03c62182125c2a51e390926493825f2359091e1ae84c2848b06a4ab1405f830a017c8a442439f72226c45e88991fc21b4c9f18e6728320024b56870884770f7c6a54217952604b45a24213877e161a104c00f02e1063e9f9879682ff17640094173a4f2004a0b8c18f155205cc55581711546082410b4173831e2aa41098a9d0026401454d817f154611544f98aa50eaa1e340b9876c82ff084c0098a9d200a2a6c0bf8aa508e2063c55486d30d86154c7de945f0dee4e940248a9e84671e3400942138426004c2e7878d0dca2a7a109c18f15522aac0b88741154608249da876511ae1ec411980a10d9a084a119c013246a2a7a0c7c233002605c40c78aaa846f17648064233954607f6030801282ff16c4550417382e22aac3c685d90b9e2a6c54e8455153e2a5cc258a7b02e22aac3a58173153223d4050817b8d9a1ea20b9c3df2c2a121c36486d301425f749bf41718ec605c40b981710ec61bb40bd8aa5014218f40bf8aa927ae095c390417f82fe29ec1e881710142060e363848882ff1d8c16f818282e31d8c0c18a9f03fa1d8c54c817f02e20dec72141fd87a207f45138aa883fb00845508a9f04662a640fe8a96846708bc3b180a102e61e540c186cd07a250fa0b9c173155505ee0508aab046605ec54c4233955652bc46b87b111a222b4050863d0e863fa412b840711fe23ec0c186db05be1a7415f914115520bcc54b4183955629ec0c18a99131a43bc468889b115a08cc050863d257a095c17d8aa90e422a5c1328aa484672aac0c18a99044b26340c4c22f0025060e53d8aab080e060c1128aa521de235c3d881890d925f4454f4225955643bc46b87b114f62a640c486d3152e2aa41038aa083130624ac78aa882e32aac0b88a98842f4ed43b588d70f62084c36482150ab22a7a10ac6cd0141084e0fc8a7b2b1e2a641e98aa10b861e54114956101410826a168aa50e8608243b288d70f62118436190ff09cd0826a168aa50e861d9c46888ad08c20cac55384d32612))))) (q (q (q (ReplayFast.packedGroup 6 0x596c5828033277e1d043bc81b52a1e0ad45cc410d8026043457c964d2d3616ec6c2410dacb616ec6c440eba85a5e6c26340a3a57a0282039c013000a01cc2ec900d001e2b0c00280730bb205c40518acd01d62b4c2ad905f28ae2ab42fd8ff12b92097c53f40eb800a01ccb068acf0da62b0c3a485d90f1a52cc3e590272cbe4b9a051cac3000a583456785d90f1a01843b68ad30e621d6455697ed04ca29fa039c0050f1a0094007817101462b4403986c31fda2b0c93c8ac701d6193c53f40eb80c22b4c366958f01d622fc12b889d272a15a456740eb80c22b4c002834d021901ce007817101462b445648025000a1e34566863d00e6097c07585cf158e1d2c1d5836729662ab2075c0050f1a1b940758ac715a6122c08740eb822e226c45e86cd2e32563c29c891f1585028e0518acd03f229fc03082df01d5028e007817100e6009422a819c80e7001403980a315a5067632e800f02e2001416f8e99089e226c45e8ac911ea03fc56185390aaa3f6456940b387b202ca08bd2bd001e097c0b8410fa29e2b3a086c41d1559001608681ed15a600143698acf0ca21b249bf8ac8800b043c0028acd15aa1d04945811703cd043e0f68ad3021e235c3d887070a722b24917810c822f2b540f68ad3021e04344678fe11592235c3d88709065e4e042fd8257043104360028acd021e233c7f088d70f622344456889b03da2b4c0868ac715aa240c568863d0d9a54cc95e98fb0e121c1c2fe85ff05f608e4a074005821e233c7f088d70f62234445681ed15a604345638ad51206045c0ce800515a21b34a9992032b421a6c2fe85ff0e0e03a432387ba800b067453f8005021e233c7f081ed15a64e94a168273050e2b3ca0c85fb00da2b220cec1ed05be067456880eb81d61394564419d822e001408788d1115a5274a168ace822f00142698aa7002503ae35693a4800b043c4678fe111ae1ec443181ed15a604345638ad50e82241c48180250b7e03ac568953312e23e540ce92810bfe14f418488670fae1ee44378117246e4e1426a84ad000a01c208bc907021e235c3d881ed15a600940758ad11f2a233c7f08ad50e8225c40868ac70b7e4a0418495330bfe240c0ce853d0faa204c36186cd00262344456869b2406191c163958f2c5a2b0a075c64b0d26009456a810d158e16fc08788cf11063f8446b87b103da2b4c4838ac90ab224ac27298a123461b2434885730f6e179ca9385fb0bfa17fc2fb8117047a136443581f905aa3fac124823501d63a84383870908e214f49a04249821a2b1c2c88feb0746162a11ecfb10b223b1a0f6c1fd00262b3456a8ec903cf29fca8b8208821f43bc56a410d821a2b3456a810f15a2004c0f3942d154e2b3c269950083cf043c568810d159a2b54009806115a616244838903004a17140ce953d27de4a0429e853b03d60c24448410f802648d4564410d801e2b540b8951714fe02bc87788db10a6235c3d888d1115a226c3a095110d9e095c568805d124a0cbc1a98ac308262b4c10180ef0309042e39387668147028c363810b28ea49e43c6810f07b600940868acf03422b82087d2ff29660ff2085c0a31c961e34085410d8e92043456387c315b1043622a89f2821752cc1b940a38216228443280a308d600943c6865d296649e422e8a7d150a11542b283670ea612ac2178a870a72089c547410b804a1e340858a8d25fe52cc5408a7d08aa4c5c32f8a8f150e18e43fc8a7e8217009422a8fb88147028c93c8a84814700940398a9108aa15945438a7f06d21d2c4f983ab085e2a3431c8a8f0eaa55fc13b40738d7e0094764878d24f22a140398a8d05e20b4a039cec924f22a143aa874b273a4e8c19786c925da5304540811d14f900960398103004a07f409d40258216028c56b802515e601cc08186b507a6490a085c10b1506028c56b805102e2545c57b410b81462b5c03987e30205028e007810b01462bdc0398103122224340b8810d150602c4578863b021e079a086c10b05be043456241e7a9822ac2086c171004a2bcc0398103122224341b483df24ae4384b3b93df1056209c15f830503b203947f093db15e20e4494f410b81462bdc203807302060094007817104be0974541835929822b143e586c915620da43a6961102164d5c07290bf2d0d028e03980a3041243bc46d8853004a2b14b6c90fd2122510a051c00f2a2205c2039c20900e62bdc051813b21de236c42988d70f62234441e802515e6545c54186bb12322444486951104ae2b148348123021a2b5c17988b9054a2bc2086d6f326aa080c49a40a3804a2bcc35b807315ee028c575923503f258b456285c7150646fc56b407380e61e3c08694b3156104361cf80730f1e009457992ff15e2043454186bb047a0f441a785830275043603992ff15e201440b88367004a2bccc98813b274a095ca5388271fc20b5c562407395ae01cc1f2809f873e4a62039cad700e62a0c19c800f02e22b145418ad724ae097c13a407387b2009457986bb008b517c0094025804a1974007817104ea011456b8073013e040c058906115e21cc436d8a1f2155027e1b383e50d9a576c3cf81e720a50116039802525fe08f49ba8af1021a2a0a012c00f02e201cc349813b04920094203878f25fe1f8c1e88e4b069e2bc437b899902060f6c7a787490a1e0a9c9f580e9013e) (q (ReplayFast.packedGroup 6 0x1c04580910112021c40b808d23be09bc025864b007a09dc51d403d8096192c01e87633241001e0ad88170096021c01e8089011a024400991dd23be0bac197800f12c625a400385552286089a048c0d5107a06d2045d3a50097012c01e808b21ca474a045c08b0079012e01e804b011743bc0df88d0809700f48728147007a021c203808b21de234441e804a811700f404587250e561d9c468883d03fa021c046968f1395022e047808d0d41021e07c809111a220f4043808b02ea003c41e8155107a22b48e98405033905e6007883d12d24ee44e24175807a1d8c4ea93b901d5022e045800f11a220f49dc803d0ec607f4160408b83fa2752043c091010e234401e898d107a05d44d089cb011602348ba4175809e00f44c688d1107a022c0ba81791342251cbfe89ca82f322b4046954712921b0ca168051294620a440b81ed02f224da0f6c089011a0bb20bac8d102ea06fe007883d033905d6468883d02ea003c49881b5a77224ea0bcd4a7126105d60ba800f02f105d6468883d277227144688817011a02241768257107a4ee401e898d13961c0c325984102e906ceb16801282f300f44c688d1102e0224046896f051e192c381984112d205d600987950175021e01e88d1115a02440ba91d3010e004ca8b800f0365021e468809102ea20f40bc88d1107a22b40ba91d31136021c0ce96630025067605093b913a1021e043808b011e0224c6c96c5313e09c412b91ff0cc2252431c819d1daa06fc731419d8eba044c225803082f319740458089011a24ec9dc893131b25b14c4f86df1ca606fc7684175801e23440ad8175048e23440ad88d1107a4ee407689d082eb22b401e808d250647ac4ba894882b720f40078155a77625ba0a3c03d011e02349e890ee812303e4468883d012103e6877803c8123003c04840d5801e24c205fc83b21f902464ae93b91375012e045808d13aa48b44fe403f9d92004a01ec03d102a4324048803f1406022c046922d13b900f601f804b129e004c0488a03011202348ef8a7700c229848ee803c809700fc1ec80911406021c047808913ba012c42088b1147e0f7c05781f914c2474c53884e5032a39aca5d83b0807f004c3c6984b0122003cc9f92790116023401f895d12ce24c44ab80bf12fa01844b789690e9648b4b5a9697108217ec36488b112b64eca05fc08b011202348ef8815219248b201fc08f0112023407c812d007e271449d89bb017e01844ea91df102a22ac06a920313a103e6044808d121623e448393b91082206c8ee91df1236018449440bf811202340969413007e272a048c0130f2a024480685d90bba014405f984b126223e4096803f127502fe80685d900a202fc4b1962c817f40342ee879501f20f4ca2f86b9229a248c05f891a81f30224046812d282604b401f810113950246048801301f2598c53840f9801e260c07c8a6123a622cc42193b913b903e60fc8091929e0244538801301120234007898301f2205417580fb865e216a07cc08b21925ffc4ee40bf811202344b64091929e004c044808d0b862984007822f1306451c4d9404ba77200f201fd207277100f60078982802b0d7400a8013045e155497286b50f261c7c11884230c6a42044d74015a5ca05bc00a80bf00961f8c01e803f0e41012e43984c11df500fe02582a50eba0554145803f14361954a6593970e7900f600a80bf06ba1e4c0b7803d0e361c746f78091214e12ecaf3403d802a0d7405f879302de1bc4048872301ee00f49709630807b02fc0b787e301f20d74203810f055a1314023803c817f00541ae87930576619415192e50122489439180bf07a6533a05fc0fb2f09024625f89c91bdd00561ae80bf05761be4c038091076605bc00a829d057a1f8c0a3879302b65e6438d871d063e12fcbb3817482b702fc37c835d300e1e4c3808529290d02463f1835d299e108c04896bd1e0605e472340158df2601c3f1835d0f2606d400a94cf012207b40bc8f02802b06743c981b50df2601c3f1835d03e20054912820f06e1005615d83af076a07c414e9807057a1af40aa828b2eda056c00a83e131ba513ca7840bfa5c202fa0cec35d23e6108cb5e8f030a9a5be205fc35d0f2605bc0ce928f017a02fc07b86fa833b05bc02387e301f20d74203803d9e9a39a479c833f10421f1c01e8f0e828f0d740b794c125fe41843f187570df20924bce8273028e052c75a414782de011c07c814725ee2e5a0a3c00d02de5e74023841501f20a1c5b0819d07d6051c7be8df91eb5051e4a1870308de3d347348f391d6a051c1714287808e4bda139c047082a03e4143827325ee2d32143c04725ee2d52139c04701f24bdc1698b4a84934bfca6086f925ca40341ae8793036a131439194dd097e37bc1f48ea481f340dc07c423d8d7e438a062c17121d201ca061c095012e030c0629846846b09d46074119815e04649be4219812e26b2049c5cd00250246048809501260f0c97b893c83db108c2128fcf0702053a0f3d1e32f5618ca0dac0bd017e157c1b086fa833b1b6c5cc4143801e3052087c4af00250436007810681d7003c160403f807e0a2a019c5b7002617142dd800d0a9e00cc23080eb154d00ce01985bb0b8a003400985b7292a366c877962711ae233ccae87b11fc2050a019c5b7002616ec2e2800d0a9e247c001857f021a) (ReplayFast.packedGroup 6 0x2cdc5c4810b16e21d0400340ed81da014a07fc3df1281014e09d8053004a088c3c890ef119e3f840c394bd09f600342fd87450f0e03fc1ed83df13da2dc2076d0ef11a2003c35a813b05be004c96e8c030aaa139422782888097012c1cf865d04ea07f4081804b001e04f40768bee827b2f7408a90ef119e3f84093966f0d9254c4604404b83fa0454007804b027a1d1c081876711a2233c46d883d1fc208d4004c009037d04f632e813c8097003c02588d1119e20a47f080130cba04f408186b70b862fbca538257272a34342d493e28097045432e800f009604f211acbdd0ba60bfa08ac115199e0da41c2829304da344c08183df03422e3c129815121fa495c6c0884b04ae097c11a86b91fc204ec16b827084db004c14e85c304d90a760288c0f199e08a43ca82931b020a745338b8e853b0da4081829ba8420542149cd65022a004c1498b8f03fa04ec12f8ccf2ef6344cb71967727be0f546c04293801e303c66786c107b205648f78d12812f4e740094095812a025c8c6428f96ce33d419c8cb680d70f649d69757015e01aa145c62f27ca18d2143c67f195509f68fe8012806f00dc2da4271a72a069209ec13d1795050e1388d9903f2050a138c287034a43bc4688829001e30540a1827d06a6017412b827084fb368c0078c1504fa346c14381a52a22095c87788db10a6235c3d888d11052226c02f8142850f050c6c8827387b21b1ca2f41bfa8a24f0429083e506ce214c41887b508161034a53902f01ca077c0df414382862e5c1398d992a2e0694143878d1b210a1e1438c7f04e636645cb951729660692143c2871b4609cc6cc8b9704fa588468d428784e63664143800f182a2e5ca608c7f04fa346c14594a8850f09cc6cc8b97034a003ca8b8c1484e72e5c139828715fe09f468d800f182a364420e8c7f2bae0a2e41388291fc2213413b4287972e004cc9f8273834a09cc0a1427d9b2209f4007900d0bba1e3c51783d3045247f46c3896b029e236213ec143034a09f46cc90ef11a2364496e913f172d09f60d2800f182a09cc5cb90251b2109de51593c107ca4c1ca288521081603940ef830b03e109ce1398257320e00342e286c3002658b466a91bf1a3509ce87788d1105209c68708cd48333144c0f58198849357e4c20419983320fd2123c7490da618ec44f88a923fe1c6433d41b58da618ec1cf90ef02ae50ecc6a94d71072235c38c88a90f62201438b952b0a2203a40da420f8b62004a0f7c3db12810666215819881ff2d7c32e82cd16d6155422780ff16c5042e5af800f199e04eca8b8bdc81b3104c20582ef03ba036201dc2570216206445f80c903de0afc17482ed06660cec1238257021623a43a0876711a220a41c4838f0e560dac01d820e848f03b412b810b117e1c1c3649531021622fc3a0876711a220a4870952b1971083e07687410ece235c45480990d6e0e7c29c8705013a1f243e28805052619ecc38953113e261cc107943883df3ce412b810b103222fc06490cf0d921c24199869304ae042c474839f0e821d9c468882921c20e241b582cb10222114c3981ef2871042e82188d302160e22121c3eb17b9001e003848c8463001cb9b4227800e425a107c0071e61083600387d883e3001c44841ed800e20220dfc00726d906d600391688347001c3ce40b5800e02d20cec0070f9d066600387d482f3001c3d04175800e230a092c0070535023e003881e80a7014c092827d045e05d412f808f000e24fc5c48b710e8212345af4175824a09f40078c090aaa4c749178c02824b05d40b7812502f2003c87788d1115a20f40508721305e2fbc59b93b518060aac5ee4179824a014c0ba825f305e1d043ee8b5e824b014c00790ef11a2235c454817904be04940478b8a824b014c131825d04be22b444d863d262a04947648b88824b001c1cf86db293a499441c869d08620c4c9cf88091006049485b9069058d05e687788d10142302436d86bf0331014e0b7865d001e05e49da87411fce02842aa8c0300a6139410680fe82f343bcac688d082eb05d412b800f011e43bc46881792b1a2cda0bcd517223105d612b827d001e48cc44d958d014505c6bfd81a482b7405488b415598462e9ca8b8db6828f529c0d14029805220ec8a44117a28a3f4a07cd93f0025023e1a982b281171d349e340898026001c044808b15ce03e4596800f02e224b44388a93022e2c8c0a3808e822f022c0808ae6811f003c0b8808b15ce03e4044887115262cb4333838f00e6152c416882706d2206c86497451a120f12044c08b15ce023c00783d104520222047c00f02e22a4c04780f9165a2c8c12b8155071e20b444f811682ab003c0478a93164603e45968171125a0552021c007008505560038147808601ca047c257011e20b4413881b219200140fc800f02e20da407c8b2d01162b9c0a38a92811f095c007808f02e1051eba28d092e2103e60458ae701ab1ae40d94091800e090a047d0e100e5022e0458b10811b048c014408b800a003c0b8808b1526023459781fd0cce4f7cb3b96e303520afc9268b2c811b2a4c1ef800f02e20da40a88339165a495c12b93a50ccd022e1ef800f034205c2044c0af2eb1021e3bd85032fca19e40ea404b8e8e1d9a003c00711a203e201ec6b909be24cc3554007800e05e4025808f011213940578e6e800f))) (q (ReplayFast.packedGroup 6 0xa46964059b132138c05783d908a2290412b80591d66199444c90c9023e323c1b783eb22ce0f3461281a9026a074a08fc75d0fde044c08f81d2848f05ec02d8dc3059e0b4445e82353132138c26f80af08a233945208709065e017412b8059177a309451989db1b6105ee228817b04ae33940078bbd184905ee2288ce509fa2ea40bd8dc30d72339447388bd02e20bfcac78c8f1a5a08bc6d84243801e309211ac4510a7213c4ab587071cce370c3649895034906360d98d2c82e31b243698170805300a40c6423387ca209c4148fe1109a4f04ade840c841f1154003420d91b6214c468883d2de643f4848968e83c732240fe8c8c83c32c249d28b0c837f338c0308cdc833744fc009417399ba07f4671414f9b0a07f46c5414d8e8220e483496710f5e1b6402082e111b9037e06f820c827b176c00941199a061b3468040a78ba2004a048c2cf2e2a4222025c6c7015e138422d850a800f003c009804b2c5a001a012c74b07d6412a003c119000d0036096813a800f0244686800707be3322003c0911a1a029c0098007001a31cc4658025025a3324ab1877503520afc0488cc91abe06849268b89058635e2006c0911a1a029c3a6813d0122285400380130f1a33240a68025025a575c09d8f75104e00341018fe10b9e0be20a6c0132c0e001a09ec091142a029c00387570eb20034639813b025a04f4012413b87ca0d9c1c58829109a027c2064119841e001a053c013000e175c053856503c62f2c3a680911812012ca088bef17ba0464012888b106a1ed441e963b11de3f5c34194510d2e028208cc0070eaa581c009410b801e053a014c1230051040e09186b2813f0f9441a884d11ce40bc95b814d08164f04a28831501ca17f411340918122046400782348123024408c800f17b9024608c809f009602440fe810305ae239c477800f107a214c59b810b04f61ba2048c3eb06de046404f8749000e04ec0488173001a003c07c8b37004a0d640a586c907525a1494f40918c760fac04f874902060b5c99e88e700c658ec2bd809082e705cc0034119813e001c0cd811903c207f409d80f9004a06fc31d83eb06ce1d243e8814b106a1ed48228829107a58ec47785ff294e459c2b5929f04ba0c4436d98b683c3066c08c83eb06ce027c3a481030da60b5c04588e711d220a441e88ad106e529c87491672f2e0e9c1d48041020a08e414881e1059262dc3f48643261205e421d963a8233027c5af819b013e08cc08189bf0096090c08c81f9027504661ec836726de024412b845113a60462121c3d90096517c00342339d9233120cdc0070336040c482809f0336040c11980070e9253043f1835918b216a43649611253e080c47383d9010108ce48480068337027c119819b014e2dc20cdc09f04662d7c1ef819b04e908ce0258fef0466001a0cdc63b0da64a7c8139297054e23a447580e5048e2274405871710ee605a04fc2430336040c04f800704ea64c412f836506d2311c3ac853684a70ce42d54243801e027c11acbcb03c709fc003419b813e001c00794c11796066c1b48c468337001ca60800f05be07f409d8771179618ec3a481e30711027e04f819b027618ec0078749000e08d408186d32b6a2fbc1218bdd163a4a7c1b7800d11ce159446342358c76003c3a4800701f2009400a8bef29520d9c0f1c82d104e1eac44f857b0d3d027e1f28407013d066e3a481fd02061b4c12a81fd0206066c3da88ef05ae029c657419b800e042c053813d004a066c0dfc1730019066e1b3839f0b524ada09ec0f9000d029e003804b014d042e003800f0096029c5f7404b800e012c081877b139d012e00781bf021604f40858bcb0096042c5f795db06721b1c59b413d8d720282085c10b00961ddc0cd81e3027a31620f1c04b03361afc08186b91a1e1b3431e86c716e20d9c3a694a9105a209c4588fe10f561a6cac5856309a617ec2f98d068337001c3bd819b139e040a0cdc6c703361ae45c5863d037e0c045a541bf8eee04f20cdc77704be0ce41a69257188e04f6a598006822b1b4c08440edab265a1490c404b8d8e03b400380510ef6012cb8e80a080971dec025800725fe03b4361813b2e3a31d45c595b51af1042e361813a81db012c3bd80ed0206014400392ff002a066c01240ed8e061a4c00392ff1332159a029c0e90589012e9ba8007822a001c0078013009604ec87788d1113620f44568053014602843a0863d1806596c3678b3705f6042c081921505561afc2aa86c9271e2fba029c115000e004c025813b0e825444a8b90ef119e014c5c588e50215014e12b813b21de235c3d888d101da04ec376951721de236c42988d70f622344414889b015e014c36393f30206017c68740ed8d8e03c4764810280970454003801300961974361962d03c6000a025c00f01420184081804b0f2a0f4c11495608097003c0fc8b3701420184081958717dd001e009811500965b34117811501da43bc46d88530206003c0038bef0e522f74a9b81cf166d001e08a804b027603b487788d12a2e20f4414813d02162dc40039443024e03fc32882bf0d92100209ec13b2a22095c87788d1107a20a409e8caf011a43a209ec1032a22095c87788d111b6214c46b87b11052226c02f40ffadb2080c07f40ed809604ec08a8021022a012c0768012800f003c09d8115127e) (q (ReplayFast.packedGroup 6 0x226c98a8451115a00a447b91e680cb00a40fe803b001601941618055009e3494007944318390196014870302e500ee032808f007607e466e403b80ca015487788d1105200a401d808f001e00a40fe8c1c811f0194005826900a901965b1804f16ea0154b6c90ef11b6214c87e80e5128a233c7f0934b03be00a438181270616002c370808e8017015487788db10a6233c7f088d71152234441e839f0e8200a4381804f019204ac5ba894516c65b6487e81272696077c18580e50a4201940ce90d10fce002c12081ad2e5504ae02a90ef005204acc9181250d6a233c7f0804f0026545cadc8be117e65b6473a934a8257032402a90ef11b6214c4678fe111ae22a4468883d10520e7c3a080290e06013c6948ce1174a5b6487e81272696077c19883370a42003c03280a105c24382092c8d1105200a4381804f1a4a003c66e8c1d21c20da410640c9807e00a2032c3df2d1e0f24395837706ea06b43f6909f1126049405a86e700ca19f201dd0e1038e43a2014c03b03f204ac01d8055005243bc46888ad1136003c05080c928663072095c03b00aa00a487788d1115a226c3a0812b1b821b3c6db412b80aa013c01d802921de236c42988d70f622344414889b026a32cc0958db52a22095c02f412b80520154877803b119e3f8446b87b12b4255aca99832f0a7217ec095413580aa00ec87788d1026720f4414808da1c243a412b808c8077015402780290076051c099813516ea2e94366812716c504d602a804f2a2e3494ac38db4826704cc014803b00aa43bc4688829028e438467095a100aa43bc4688829028e43841c2803b16c60ce409a413380aa00ec014804f21de233c7f088d70f62234445682570e820554c209907000e05745ba8945174a57145d18335067a25c4a998f9502660f9c0f8415d86720b84694955d1a4d055602a825731aa5684c208dba828f00ec02a804f0052003c5f980a12b0e2cea064c0a3183900ee01d800f184500ee027805500520e140aa8dc1000643bc4678fe111ae22a446888ad073e00ec12b99073082001c6de85692a02557436d926529c21464894883903d62254300403b80aa43bc4688829028d00a602a800f007603240148154829314840f84029801e0324611804f1a56015487788d119c620a41b4838904ae00a2064c04f00aa05740b1951702922dd487788d1107a0324659808d20d1052602a815d02c6545c349814904ba05c44a28b6321de236c42988cf1fc2234441e935528865b649a590fd024e079418880e50a4243420b8c15d00aa058c87788db10a6235c3d888d11052226c064805e82c705c4007804f17e6058c02a4171809e003c5f9805521de236c4298b3b067243f45f0415d8076003c60e804f1a4a1a4c02a8cdd029b0f7c0a694428293015401d81488193095c35c80c900aa00ec00790ef11a2235c46d88171052214c0ae8171071e54445d0812d025e0ce406c41718f6230741168b3a82bb003c01d80c900aa05740b1c1cf17c1057602a8149ace2544466e40c980aa00ec007804f1a4a54445f9403b801e013c02a81f9019234ac5f98b75274a095c01d90c118b903269d28055019243bc4688829001e308c12b8147a1c2338a064c14704ae01540648741049e01540fc967116c5051e02a81f9308243bc46788db1fc2214c0a38ba32cde2d8a0a3c055067243f4c6a8cde819307e40078b3b21de234446b88170f620324ac7825730821b4c60f4135809e2fcc8708cb282371f1c0ce404f809e046c6d48135069e013c08d8cdd001e307402a83d3045210a41ed815d21dd04d6027811b1742004c027811b19ba003c60e805507a61e5411490b1023e36d208dc055131a4b94009879510b647f42548e7b07b6151c1a38e4280b3095c0a3404f80b2046c02a804f0cba003c1e9801300c208a46118ba71b8206fc08fd0ef11a220f483483a52ffd046e0098055001e046c3a083d30f2a08a4ab08b0d01421f74670411b80aa1d0400981038f2a216c01b8675029101662e18012804b1d341f5926b004a43743c284770751015602a8dc500b207f46dc405980aa371435f977f19ca01546e28d2d07be004c3c880591752003c612836904be20ac92b90e12dc6080c19788271b8652f411e87731fc217ec1d6405999ca0f7c0d0824280ab01546dc81f90d86040c08d84611b862ea467287031482047c9ca8257001e309402c836902c60934647411f834a45740c6411b8206370c02a8db903f22ea4361811b0c9a1924a3b81a501323394a2d82c31166207400991df2c5a34b208dc05524ee36e2081c0551b724e9402a8db90d8607e45d48ce5002658b412b800f00b30164612405599ca015445681031b86249c02d8ba88207015441e88291136040c5d4800f25ba3092081c1030486095c1b4811e820702bc1ec86b9023619843328c250c721144c8980910205047e05784fd124a0afcb478d2c82371994228811a80b334b419c925680ab22f402c811f07b21b1c02d91c1030a4df46e1853909e61c1c36481712d1a0b3c359805504320444709862d0025047e67288bd1752003c6128369023e56fc6e186b902e2563c0c6411f984a2ea415f8ce506d2097cadf96771b860354696405999ca114402c8ba922f6090a02cc17b057e22f411a8ce500b662646e186a905a2091c36981a500b201740078c25069e) (ReplayFast.packedGroup 6 0x22b444d801301762dac49c8b330e824c5495e8a1908a2114c22c836d0422462a05dc0b5009a004c87788cf001e081c05ccb5d166a2df43a088e4816b003c009923325ba013405086bf0aaa5cec18c404d80261ad487788cf1fc21e4491085550e820134a5e85fb29861e0a04bc3df012d02a63648126812f43cca4d8e42811f002c1cf84070152000a043d74300fb088c0094029800e1dec11492bb053e00a48fe885b03820594368831d1441018e111879500c501a68fe81ff03ee58b40e2908e808336e40078c3700fa34fc67b93f503422ee403e8d3f00824cbc307800f186e298c1ef836900d2378c0a88de5202a025a034c1610083367c67b874b00fa34fc0078c3707be0da4020878711ce23bc41e8853078e103410180688083003c61b836900fa34fc1ef874b14ba17ec2ff8087105220f41c583892d1e0f1c0828041047206a40d685f50bee1fa42b18179118e19142728de2810f17fc2fe807d1a7e0f7c3a5800f186e297442688e7081a102c3c280e50616089c05a816f213e021c0969562810f080c2fd96670bfe003c61b836900fa34fc1ef874b035206b4977856b0eea0e2cad582bf104e1dec1ec87ab2582038203ecdcd080e34fc89f8d3f07a601f4ab38de480fb003c5dc879507a630dc8588de319ee0da414d406b817e4d52034ccf7105243a4034812d164501a667b882921d24bbc09181a931a61f943f881cd013207640b780691bca004cb9f820b1b3e0394a5e85fb0c8101a65dc881723be0afc92680e080b332ac1f58d008093004c02c993f15b201643c6806b000e003c5f880491a3221f412f806880d7003c5f880491a320164009878d2c1a52cc0a18c5b2b6a01a6c258b728093003c5f8804900cf01640fe8d1f1a3a1b3436194ff13d207e45b98cb105b60b0c1b481510e7e06dc060404980b207f432586b70026517c3c6800b00924e5405d405980b2001c0078bf11a4201a446888cf10523f840338d1902a61b0c0fc8d1f16e61b540058cb121c215c412b8d1d272a007c32591a3125604e40cb40679a4201a4468883d1052003c5f8951700ce2dca034c059000e348436a905c80b3348402c8d19001e2fc4a8b90ef16e62344414883d00cf023465840599a42016456c969b002501660078bf121de2344414812d21d232c2021c0430f35013e32190ef11ae1ec41cf92830d96631405c823902ae03a4027405197762f040da8bb4809f0b14406404582820bd200fc01f001a004c01dc1010005007e9d2800d8042003400380030b8a61f4471907d0bf61b244ad800a80131d0400f82df0076417446d8853119e20cc7f08ab9122e44c456f93c10012555cb1583070461007e82e88db10a6233c7f0801f1572245c8988a8b15be4f04205907d24fa077c19b83310a42089a00fc74100750036003800d0336007c4c683d3008a2a2c0098795045242c458f811f159901162e28741131a00ee82e88d110521f74aeb8c4e805358b41148086803f007c82e88d1105200344c6921707a61d8c009879510b647f4bb48037063a0a2c510947d2185007e2db810e801b004c028800d131a30d43ca83d30452558403e400d80a226341ae879317a6004c11e868517c9002e0098067001a002c3c6801f25e2349a00fc067001a002c0228007003e00ec62e804f15b6173c68a814b0ea658a42db84710b2e221441495d7001e2fca00fc01f00161e340068067009e2b6c01d8c5d008a001c31799431a4e00a468a925b00b100a693c800a803f002c93c8539003e019c00680291a4e002c3c6804f15b600ec62e8045000e3454be1805983ce170200fc045000e019c006800b00d207f469580291a4e00ec62e87510f1a013c56d85b70b9e3454b14814b08e2165c44288891052218c4548fd1003e11446948a4b312e01645f9406980ce0034692806b009e01a2035c045000e11547b94069801e01140038067001a2b6c692845517e604b4776806b16e9019e009800b00760f4c114878f00c747f446c81c10ef901567b68006808b002c8028012801b003c006804500762f3a022c04500aa0034031800f18462cec0508be100cb0dbc1264063801e011402a83e50e9a00346118b3b0672099460f8be100c61b24b0a40638d72019cbfd404580161b1c1ec804480ab004c3a693a3273a1b24197811c801b0034027c0f9001500360068013005316c4005400d802600a401d800d009e078c64587490da6094c625404f80161e34027812d0052575c0348827105208cc0318fe1109a173c09d945104ee1b4c0a74029801a013c005825f00261e34032808f10fa001c2ec80552f4a00a2047c00b001a097c027960d011d0196005800d04be013c03285d9011f21f40034065809e003412f800b0f1a015443e800720be156cb0d89972746387c88b4055846652a2014c00d191a0454645400d802601540148b4f128a013c0059279001a2e4202ac2730015013e0278a8700aa019412f96e300e5019602a804f150e00ec5848ab503fa58745874055961a013c543800b0d72004ca2f807300aa097c92b832f06722c3c2aa96bc80ab013c543803b1612078455a81fd04ae0d34587404f87b20564039403b802600a620e800b8052013c02a800b00061a4c01d9923024a43ba01dc0550042002e02a803b00ca545c005800f17c1002e02a803b00ca004c00590ef11a2)))) (q (q (ReplayFast.packedGroup 6 0x473c35f918b27125004ab7863709ba180c0ad85e6811b43bc46b87b1000a0bec679822f206a261c65b407fa1de234443d807d001600bc414838b0e5a161c22887270e560e3c87488d70f62004c0028b6700fe33d408182fb196e33cc2668fd880ff088c2aa81c32ace473c99094bd2316001c0e597f50c5501f601790ef11a220a48748013000a17142dd800700fa4ba4669407d8b9243bc4688829001e0312036c0052c4e4ba46ce402f801601fc007807d020e02342fd95f50142192cbc9807f2d4e023200fd66725e607e435b864b0b8629d406e806d005e09bcaa48249003e150c0d581390ab2259439990d907710236b3392f3069501fe0098005001e01f4083807f17ca02345fb83df043630c400580a92fa102364a5807f801e041c00280a10d9a568441c832f07b610a45fb83df17c901f6002801300c21e4400786bf0aaa2f947f6809717ed017e2fe813e809b194404a80bd019a0b3c27b403d92b24f0c7458a3c804761b40054021816a4382008c54f064e004404d937c8023088c04884fc800b004487788d11136001498b8006802300f4a8890ef11a2226c00888db10a6235c3d8883d10520134046805e802300f40a2804d0ec600840b784fd00460b440988137003a14e40028007007a43bc46b886311a220a402682df0b8a1154c0d84ab0962002c131825d2026139403e801106da04a41c5407d9ed613fc73140578d8e142417b8504809713940054021809a1b1c02b80c3044a00f487788d1107a20a43b183d9015e023405982e70f2e008403f8a210c4225946714005800a00f487788d111360134363876307b202bc02592530442008c12b853f0aa24df422891ca8047494c11083d9015e1b1c011853e8097013401e90ef11a220f4414808d015e001446d885311ae1ec4456889b0d8e1d8c0918131026e4d1412b84fd00fa612c025818f012302bc1ec81d10d8e153c8dd83270a1200745ea86a72d19012ec25825709fa0afc02e80af07b21b1c2a8821f0e220074269968d239a017a002c04d007a43bc468883d105202343b180052b1a43bc46888ad009a00f441e8829011a226c3a086cf07b20e14b1188db10a6235c3d8825709fa017c005803188c6012c018405f84ae01741a9834f19fe017c65d403185a2057c018403d801e43bc468803d0142013446b87b10d8e015c078810680af00fc0264053aace004a028c1b920f100f602680510ec6008401f80ea8043013401083f321de235c3d888d111361c0c026984b015e0f64363876301861e5c01e825700ba0614173832f0e121c2c3648539032a4d7c98589db03aa074402b819e807b02bc1ec86c70cc2199431c845101224df40c2850b007a276c5108279043206bc0e84051801e008405c8021009a003c87788d700a2041c1e8818280a30f44363834f040a003c3c994cf002a0fe41fb8209297208ac9c786c91dba5414050404d80260144bbd804c80a3028c87788d11052226c007805100a64c542c297ac80a7028c0268051131a2f041178bb080a3028c05d805100a62daa028c04d0146263487788d70f6202ec02880bf0e160cbc38388d111364af43d682572d61014602680a3131a43bc468889b080e197433991ff009e014205fc0e900a7014c026898d21de234441490e104c6028c87480bb107a226c467839f0cba1d0405f80ff01ce014207fc74121de234445688cf0c7a1b34afa95ff2c6617ec2b184d301f317cc00540e98176013405190ef11a222b444d840716d64af4c7d97bf2b41039e1528f1d06f2475c8b3810503d902ee112804c80a701344c6800f014606d459f82a51e3a2ccc02980b983120282029c98d21de235c3d888d1115a0e7c203956b31f6014cad040a3809a263487788d100264b7405180b9001e08bc10a40b9a1de234496e810c814743bc46892dd0ec603ac026800f131a43bc46b87b10e121c1c07488d125ba004c456889b080e08bc05080a3242a5f6a026c00f017602e402690ef2a2e234446b88db020e205c3d888531fb20ce4ac7953727161b2428a831703ba039c66c95a121fa02844aa8be70d720674bfd87b30f8e0afc130809d23bd03867af868e8177003c05c800b0176008487788d1115a01340838bdb036a249c5fc80a10ca25f4444686c90e7620e4064c3db296102eea8b80b981762dd405d800f166a2d7401090ef11a220a4874804d119e2dfc0da8b7b054a02e42c086511256065c44640bb801e013401090ef119e3f8405d8b33020e0f7c0938741036a25c43648b3f01420306be8800a817f18fc21995fe81770134010951104ba43bc46d8853119e3f8446b87b111a222b441e8829002602d45b68939036a2da405d8b6b017e0a04a9640bf809a004c01090ef11a220a441e88cf1fc2236c4299511016a22b446b87b104ba2db449c80bb16d606d45b48741017e0a043c140bf809a004c01090ef11a220a441e88cf1fc2236c4299511016a2db445688d70f62097449c80bb16d606d45b48285009a004c01090ef11a220a441e88cf1fc2236c4299511016a2db419a833d036a2da415288d70f620e7c1f387810e0e144c0ba8f1c81771d04ad095f52ad625c4c7d833d03d6144c3dd40b587be5b64834944313d603fc9a590fd0406039408292410ef217ec3f68633102620942db92610c1a620a026c00f016a013487788cf2466) (q (ReplayFast.packedGroup 6 0xd243ca8e7b0c12665a014c237001e216c8fe802917f504960928ee726c23aaa01bc1232ed61e5411480370c6a1404b164037ac5a04ec3ca80370112003c89f80ff2ef6031c09680648277003c11b80288273007c006801101a2041209bc11f1f0904d62f3878d0263179c16c876e80cb0034032412b85821b2400686d3018203c2094c04b0015001e24b8006824f14ec00341258936001a08fc49f000d04762528006801717dc00541198bf2002a08bc1b100150456276800a821f1814005410d8c0e002a083c603001503f62b9800a81d315b400540958a4a467200ac00f002900c6018803f058100c600580bf01d2026c35d80950d921c0c0fc8003015e1394859989908a214e42948e6701e224bc0188707117a22ec44d883d1fc2199432f825705320174051913f01f9025604a80e9803e02860fc805b000502561ec800b017e0652047c2bf2319019604d801f01d20b04032809700fa028c009808f01e255743a4879507a622b4b7b40918006095cc2080f0811f0b0405f807d01460c8c0019421032101f612983df0e4e054203bc25f02121b24bfd82bf1fa6045c141881880e7229c474897080d72644440404183fa000a012c36906ce019a00fc01f012a010403e806b011e01cc0098025065e0ce49ce8090804b0dbc3a6801f012a0f94005840b023a4d64426884f10961b242fd883d106e3f8486e959d004a06a414680892e7e17dc2fa82232cb21374a5e8a3701b901ae020807d0016007c04a801300e60f7c00f809500d6024403095670aaa000c1eb80a104be495c19796bc80d7007c04a83390816212c7f093e301e2003c050925700d6097c0d480032e7e0b72020c077003e02540b680728007000c020410580060462081c003050d022600180888203000c11d40ff8006085a07dc00303e903c600181a481d3000cb6b40e780065d3a071c0032c3d03760019844818b000cb5d40bf8006261205dc003129902e600189fe816b000c50240ad800632fa054c0031a95028e0018bfe8137000c5f6409780062f6204ac0031a9102460018dec811f000c655408d800631a2043c003178902060018bb280ff000c5c0407d80062f0a039c0031a0101c60018b6e80db000c68140678006315a02cc00313bd011600189d88077000c5ad4033800632b2017c003173900860018b44803f066c00f83db04f9007e001801f0452375a00fc0130006003c0508bc3003e010412f8d0121c203ec286401f8006340400780a1002608a40308ded003e32ac02c874d07a60da4040883511ce0e9c9f1905705fe0a340d285fb0d92192484791c5279a1a2cb8d964910ae111c07c401f8006004c0308ded04520f4c680800f014229cc13e83db0102239c9f18323034900460018bc50d9a2f0a006c21505810016b33800a800700140fc8002800b00bc0068011000a007c56f800302da2b3200fc02f0e82004c0018ec90b92417446b87b111a221eca7282570fba04b40028cf52a6a1cb4cb081848023004c89f8002801b000c0fc800302de0b7c187800d00223e242d680028023000c01780050b8a16ec00380870066363c349913f00da0e640a68cd2801b000c0068013015a184c00840038026002c001802100c200ec2fd801e8077000c010864b2f2650e2010c0030076000c0808020807b20f441483d3045207bc8fe4021873e43bc4678fe111ae1ec445488d110521d040018061005e002c010803d008a24f45b6893916d6019cad095f512e255ac5b4833d0a260f9c941823f24c9011687788cf1fc22344456804513ae33fc361806719f6099caae87330e6e1cec2ba82bf01ba5dd41ca40678c92013e16e96af0695011687788d70f62336419c958f2b421b24a988cf8807b43bc4678fe111ae1ec43a08b5d136e32ec65e95a12bea25c4ab5833306760662010c00b21de234446d8853119e3f8441e88290e82000c030802f21c243a401082570afa1604c8398412bfe001c361863901ba19bc22f803d00ce01c40228b7d009e2dea038cd430c86351a022c57103f63502004c5f50015000e038802f000a01f400180090b9201cc55c808f15bd000e038807d00061a4c0068013005e0014b138045189e327c0a68c60808b004c038800d0bb6088c002807d30fa00bc8778ebf119e048c4198045279d01f60098071001a47f442d8a6f0a9e423a038c013005e001487788d100e20f4c11791fd10b608a4bbd83db065e020467995a119e901c6017801300fa04bc094812d024643bc4688829000a01fc04686dd000e17140488b79196e438412c8071009217447c440718e8200144f785c521de235c43188cf073e1594aff80951a720a9478e8297100642740d187b9086a11b425684ab01c601c204ac56521de233c441800503f60a546b58d3c81230234017801300fa048c36e80070122001487788d116ce1d042e2812f025204b446d8853102e15f400580950826215406c81dd1bf60e1c17588c7057e18e4c508cf3254e19146788a2d04950256002832f273a0a3a048c02f002643bc468882911b6214c4678fe1107a0082046c005005e004c03e812d21de236c42988cf1fc2234441e8829001e2b34010943c80ff003c002820304462b34b6c943c80fb43bc4688829005e43a443d838b071e1cac396807d0b0e002c228807f002600143b189cd16ce023467a87910aaa) (ReplayFast.packedGroup 6 0x741b48021002243849b7882701e24324328804b231a1b5c15f837f0192459a012c021007e1ae4061800f003a004401881f901660da40018797004a095c870936f104e03c4864875d0ca20adc02689db1c26494c0d4811323ae0afc0284025815e07e41ec86b905ce012cc4c80750a9e045c02b40218002007c050801f001e00740008011073e00fc0108065004a004400e80010d9a01f405a80330c7218f402780028067004400e80010d9a01f405c879b0026010c09680030112060416e402586d2007c16180f101ba190ca2d9931255a4ac445788ad0006410c44e88bd21c2095c12c99070e121c1c19d81270ffa4992010c01f001e0074000807f00420da401280f10c861d24055966e804b000400e800f00420da407d8011004a0024009402585ba00bc00185650e9618f4039400981f6003c010801d00220604074810701fe0914004401d801e02b401f80010022026c00e8071004a041401980410212000a020c64900b2013a019c01f015a0e7c078864319b222f445f88ad113a5574a4e871707c64992012c071013602b40128099006603c436981090006192c19c8cd9117a205c025808f05d500ce01280a500b2004cb749227021a045c0944025889e01c4056809b004a1ae402c814100ee000a012c6b901e21b4c08480030c96096c025991c803b026c056803f000200441cf83d90d8e07e40578003003a03c43a486d3004a4b3412b826300ba0cbc3849357117a22fc414889d261a0e2c26d845306da07b2012c123025a14fc044401d83f2000c02c800100220094009801d00b6007a00ec26b04f20a9436383d9009a0adc4ed8e1324a60444a34801d04325a647fa80f8804b004404d81f9000600cca64884d015e0f6402c80ad09fa5d7c012403383f2000c05786c707b2016405680010022095c02e84fd06860afcbaf8025109a22b4c7d8013003e012c15b91c1313201d44ed80ef1fea045c100402580ba0d0c27e832f0826080c70994b125aa0adc08b91e4800300fc075803f015201b4080806d004a007c1b486b900025a3cb9582bf0352012c8bf803a800301b40d08025003e1ae41b48385107e410c870825701c6000403c8002804b0da41c281a1010e5b8cb8882c304ae038c420800311621b0caae81148023031401f8045008200940338081002200cc043874d0002007cb7180cb00d60242000c38500c21ae4025837d007606a400090cb01c6000a01dc04b0d7204a408c8737099d004601f8041004a01140628067002200ec0a881028023009406280810e9a01ec0298339066a0cf4b7980bb00be03c4030801f002203b4069879f01c2022a02fc74d05ae1b4c47388e9011620a441b88871192575c8279219044e160402f9110810302a4046807f0e9a054400f86b900c2012c07886d32b6a022c00181a90c96133c0944067818a00fc0228041004a019c054808d0e9a04cc47382d712e203c4030801e80cf031402281a100810116020803f00da02b40338045004a0314040807100f60cbc19a833d00ba095c1c4882b2b922384829882903b6027c0a4407babb601eca92801f01e21b240604081aa260d3419c961d0006095c03d801f0d6e0452020c041001e026a020c00f0081018635c804b0ca2625435886c9057e172a029c74d109a212c41e8fe12f5e49ac4b881a90bf603f2020c03f0582028c04b8031025600843a68252807f004c020800f007e02fc01880210136014c030810d021e07ca030c5550d7e018400194bd040607240de96f30a1204a442684d3003e22b48f3403f80c2000c3c88041007e020441688271052227c7f0884d01ca3b242aa807104be1a7c94380d881cb0f7cb7990fd04060cbca5e97352519036600f945301e10206020808107be018400183690e0643a4870812d04be02240728ec911de088c06c872526ca52f2072c36910a6210cb7990fd26aa5a3c07281d9060a0d04411820a81b315f40c380d70e5d02060208061000600fc764807104be02041c488a3247d020640e885300c2000c12f949f025a04bc49080d88083003c05180ad06d200fc00980610f22000c764855500fe097c870923b105a007c44f94530d3e03c201fc041010200fc03f40818082003c0518451021602b4040882d1162004c35f85512316018409c84d30006479c00f4081828e4382020c4510102042c020800f0aa200c4010809b07be1afc00981392746007c36481908217083c0a98002810300fc090808103fa000c009820f08a2042c2ad8089025a527c416881b027e0cbc17780992bc104fe3c891168103020403880610f22495c001832f222e083a090c00f08a2095cbeb8003041e097c04080fb273a4e8c09f832f0d920484017414784ae097cbeb80028217114403081c3021503f6094801e80af012c09480fd1fea015a09fc0712c4e173499080ff297d008e325804b004645bc36b84cf04a204fa0a2c04b2402192c3588325252619ba0a0c2dd2a9a57da09bc1371c6504fe07494fa8277003c01841398096141203cc7490229000632581a90096045c8c69201057e1b2400080792d2e008cb1e40d58582008406a80a306720f7c095929681ab008406a8064822b4e5407840fd81fa045408c406980d2216a085c20f000501a6034810a801b0034008825f027101a61e9821d00d1042e8fe8419257604ec08592508277))) (q (q (ReplayFast.packedGroup 5 0x4e1c7548f691ee216440a18afd1cce2c0a005c03f0c52187c003801f007a00540dd80552036002a00ac03f0c52001c00f803d13520152003c015000e00fc01e803b031642047b24015807e00f401d801f002e1054023800f000e062c80480bd01ea1bf41ec8045002a398400e82d4802f00fc00f803b007a04d2003c03f007600f405b801f0066009402882b1224e04c400b801b091e008c00c8f85000e00540268f68803300fc01d803d224e006c00f80330262123c00c80f501060ac41578025008e003c31486fd3096302c02193af00963c2c72f94b51e660b945464051804a00fc01d803d008e01bc00f800f00b6186c314915501ee1bf4042928f07b2006400d916300ba01440228e4f05b643fc026803f007600f47548f710b22016202ec01f007e00ec753970b296a3d8c0f48f5a80b700fc01d803d008e003c02d9021329e1bf202dcf85004a00fc01d803d008e007c019937d32a2653c283926901e642c480d801905b6393c02280079eb2001c7ad4011807e007c01d803d006604c400840599ed2062c7144057803e004a01fc03f0025007600e89e280a700cc009401d84de0072026c20f0099005600a856e800302c40004051802a1cfa027d0610001013600a987c80970054be34049802a1f2a022c0152e59010e00a871280830054b86403fa052000201ec5d9000100ee2ee8000806f173c00040338f1a0002018c757000100be3aa800080531dbc000402782fe0002012c01507f9008e00081670cda1ddc8cd402184fe000200fd279000100767c38026802b004c0148000802358d4001400d805618c418d4009801238ec0038e3c8013047408f8f9e800704dc7bd40018002003c00487030006035404d400382760006000819b00020f4c00186870025000e0068013000600041e9803700d20e3c031882d045e227c95e801e801b000c00083d3070a0024381825f00e2004c03481a700c600f4197822f117a003438440098002002400a978901110026009800900021b0c0d94009801e000400182c10f2a00dc89f83d30452031c04380e300da007c16180d127621dd2000c03f003a003c01280d5004a008435c801d007e0da4004800100fe03ec025802322de480401782bf0d921d2c9e2968e8003002401280210d72007401f80010022438441688271052206c7f090c9109a663405c804b00463eec0a2916f240201240738451057e1b242b2874b04260bb417491670f0604bc06d809d06660fbc2fe811a802300842c98009804a000c008825f01f600fc00e83690042000400480f10076120c0d485852ac50026012801301f6008400e800901ae0182008c0250006) (ReplayFast.packedGroup 3 0xdc005801523a2000a00ac007007e0044053803100521de401b970505fa0102008c03f0022004e01d80128023014c0038169005a00ac0b581d7019e03348f1978f2f22002c014802f05521bfc2498f1d275e012c7b38e251cfe3d6c771851f062a00d40be80de8017015c01f8007004e00260c9979c800f004c0128009007e00ec003800b002a3a2400886290092389475384a11dc5005601f803b001e004430d80052ead002e01f80070012004431481768013005c00f803f000e00cc005801900521cc493b803f007a01542aa803f007a015430d8009002a38cc01c8124803300f401980950b65005600f803f0076)) (q (ReplayFast.packedGroup 1 0xfc000813d000e024c0b4990b0009000601f8013000600040fe8007007e003c0278031001205ac0b4800d019a0d4c6154003800e00fc00885a30126) (ReplayFast.packedGroup 0 0x42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41194 : (runProg 6 (evenMask 217) (s41194,get4 s41194 0) p41194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h78 h84 h92 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have good : Claims4 f s41194 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,Z4462,Z754,Z754⟩,⟨(R (R Z1603 u93 93) u127 127),Z5354,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6765,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩⟩,⟨⟨(R u84 Z186 84),Z3715,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z906 84),Z4771,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1794,Z5477,Z1794,Z1794⟩,⟨Z2655,(R (R Z7129 u28 28) u92 92),Z2655,Z2655⟩⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,⟨Z1127,Z4872,Z1127,Z1127⟩,⟨(R u102 Z1966 102),(R Z5582 u93 93),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2877 u127 127),(R (R Z7491 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z564,Z4306,Z564,Z564⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5703,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u63 Z3231 63),(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z796 78),Z4506,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1652,(R Z5393 u45 45),Z1652,Z1652⟩,⟨Z2488,Z6813,Z2488,Z2488⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3782,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z948 84),(R Z4792 u48 48),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z7223,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4032,Z436,Z436⟩,⟨(R u71 Z1167 71),Z4891,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z5623,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u116 116),(R (R Z7610 u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z595 u92 92),Z4347,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1355,(R Z5286 u45 45),Z1355,Z1355⟩,⟨Z2222,Z5807,Z2222,Z2222⟩,⟨Z3321,(R (R Z7806 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z828 1),(R Z4644 u45 45),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1694 65),Z5413,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3829,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1025,Z4811,Z1025,Z1025⟩,⟨Z1857,(R Z5523 u93 93),Z1857,Z1857⟩,⟨(R u126 Z2813 126),Z7274,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z493,Z4206,Z493,Z493⟩,⟨(R Z1205 u20 20),Z5204,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2053 u38 38),Z5643,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7671 u52 52) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4374 u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1393,Z5307,Z1393,Z1393⟩,⟨Z2251,(R Z5832 u45 45),Z2251,Z2251⟩,⟨Z3357,(R (R Z7838 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z883,Z4687,Z883,Z883⟩,⟨(R u102 Z1750 102),Z5437,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6994 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z4833,Z1077,Z1077⟩,⟨(R u102 Z1902 102),(R (R Z5562 u45 45) u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 Z2839 63),Z7418,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z535,Z4266,Z535,Z535⟩,⟨Z1228,(R Z5226 u93 93),Z1228,Z1228⟩,⟨Z2081,(R Z5683 u45 45),Z2081,Z2081⟩,⟨(R Z3069 u127 127),(R (R Z7737 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4421,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R (R Z5332 u45 45) u93 93),Z1558,Z1558⟩,⟨(R Z2289 u106 106),Z5857,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u14 14),Z4478,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1614,Z5358,Z1614,Z1614⟩,⟨Z2432,Z6770,Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3721,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,(R Z4777 u48 48),Z910,Z910⟩,⟨Z1808,(R Z5482 u45 45),Z1808,Z1808⟩,⟨(R Z2661 u116 116),(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3998,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1137 7),(R Z4877 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5591 u48 48),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7520 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z573,(R Z4316 u93 93),Z573,Z573⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5253,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R Z5792 u45 45),Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z800 78),(R Z4596 u48 48),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1656,(R Z5398 u48 48),Z1656,Z1656⟩,⟨Z2498,(R (R Z6841 u28 28) u92 92),Z2498,Z2498⟩⟩,⟨⟨(R u78 Z290 78),Z3789,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z969,Z4796,Z969,Z969⟩,⟨Z1836,Z5503,Z1836,Z1836⟩,⟨Z2764,(R (R Z7249 u28 28) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u42 Z450 42),Z4039,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u71 Z1174 71),Z4896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z5628 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R (R Z7628 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4355,Z599,Z599⟩,⟨(R Z1364 u28 28),(R Z5290 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2232,(R (R Z5817 u45 45) u48 48),Z2232,Z2232⟩,⟨Z3326,(R (R Z7813 u52 52) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4652 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5422 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R (R Z6915 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R (R Z4818 u45 45) u93 93),Z1046,Z1046⟩,⟨Z1866,(R Z5527 u93 93),Z1866,Z1866⟩,⟨Z2825,Z7284,Z2825,Z2825⟩⟩,⟨⟨Z500,Z4235,Z500,Z500⟩,⟨(R u84 Z1213 84),Z5209,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2059 102),Z5648,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7690 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4396 u48 48) u93 93),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5314,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u42 Z2258 42),(R Z5839 u48 48),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3375,(R (R Z7848 u52 52) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z888 u20 20),Z4702,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1762 u106 106),Z5441,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4840,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1909,(R (R Z5567 u48 48) u93 93),Z1909,Z1909⟩,⟨Z2852,(R (R Z7448 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z543,(R Z4283 u45 45),Z543,Z543⟩,⟨(R u57 Z1242 57),(R Z5230 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z5688 u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7741 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4436,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,(R Z5336 u93 93),Z1565,Z1565⟩,⟨(R Z2294 u106 106),Z5864,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4490,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5383 u48 48),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2448 u127 127),Z6781,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z4781,Z935,Z935⟩,⟨Z1816,(R Z5488 u48 48),Z1816,Z1816⟩,⟨Z2665,Z7179,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z4003,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z4881 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5595,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2913,(R (R Z7530 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨Z579,Z4322,Z579,Z579⟩,⟨Z1322,(R Z5277 u45 45),Z1322,Z1322⟩,⟨Z2207,(R Z5797 u48 48),Z2207,Z2207⟩,⟨(R u126 Z3304 126),(R (R Z7774 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z804,Z4614,Z804,Z804⟩,⟨(R u1 Z1666 1),Z5403,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u110 110),(R (R Z6845 u28 28) u92 92),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z304 7),Z3806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),Z4801,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1844 u52 52),(R Z5512 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2770 u125 125),(R (R Z7253 u28 28) u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u78 Z467 78),Z4191,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1184,Z5193,Z1184,Z1184⟩,⟨(R u71 Z2021 71),(R Z5633 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R (R Z7641 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4362,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1379,(R Z5295 u48 48),Z1379,Z1379⟩,⟨Z2239,(R (R Z5821 u45 45) u48 48),Z2239,Z2239⟩,⟨Z3335,Z7819,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4662 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R (R Z6969 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,(R Z4822 u93 93),Z1056,Z1056⟩,⟨(R Z1870 u116 116),(R (R Z5552 u48 48) u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2829,(R (R Z7333 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨Z515,Z4248,Z515,Z515⟩,⟨(R u84 Z1220 84),(R Z5215 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2068 102),Z5674,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4407 u93 93),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 Z1541 126),(R Z5320 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2275,(R Z5844 u48 48),Z2275,Z2275⟩,Z3385⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3689,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z895,Z4715,Z895,Z895⟩,⟨Z1773,Z5448,Z1773,Z1773⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7036 u52 52) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3895,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1103,Z4844,Z1103,Z1103⟩,⟨(R u102 Z1951 102),(R Z5572 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2858,(R (R Z7452 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨Z547,Z4295,Z547,Z547⟩,⟨(R u57 Z1250 57),Z5235,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7745 u28 28) u92 92),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z739 71),Z4449,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1571 63),Z5343,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,Z4500,Z790,Z790⟩,⟨Z1640,Z5387,Z1640,Z1640⟩,⟨(R Z2453 u127 127),Z6793,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z247,Z3775,Z247,Z247⟩,⟨(R Z942 u20 20),Z4786,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,(R Z5492 u48 48),Z1820,Z1820⟩,⟨Z2735,Z7199,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z4026,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z4886 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5619,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u116 116),(R (R Z7593 u28 28) u92 92),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z587,(R Z4342 u48 48),Z587,Z587⟩,⟨(R (R Z1338 u92 92) u122 122),Z5281,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2216,Z5802,Z2216,Z2216⟩,⟨Z3317,(R (R Z7792 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4637 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5408,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,(R (R Z6854 u52 52) u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4807,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1849,(R Z5516 u93 93),Z1849,Z1849⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7262,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4197 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1197,Z5199,Z1197,Z1197⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4370 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1389 u92 92),Z5301,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u42 Z2244 42),(R Z5826 u45 45),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3351,(R (R Z7830 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,Z4683,Z869,Z869⟩,⟨(R u42 Z1732 42),Z5431,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u121 Z2551 121),(R (R Z6980 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3863,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1073 u93 93),Z4829,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5556 u93 93),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u63 Z2834 63),(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z525,(R Z4260 u93 93),Z525,Z525⟩,⟨Z1224,Z5219,Z1224,Z1224⟩,⟨(R u102 Z2072 102),Z5678,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3048 121),(R (R Z7733 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4413 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5325,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2285,(R Z5850 u48 48),Z2285,Z2285⟩,Z3422⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3707,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z902 84),Z4724,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨(R Z2634 u52 52),(R (R Z7072 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3983,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,(R Z4868 u45 45),Z1123,Z1123⟩,⟨(R u102 Z1957 102),(R Z5577 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2873 u127 127),Z7471,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z553,Z4300,Z553,Z553⟩,⟨(R u121 Z1265 121),Z5241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5698,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u126 Z3203 126),(R (R Z7751 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4455,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,Z5347,Z1585,Z1585⟩,⟨(R (R Z2346 u110 110) u125 125),Z6760,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4463,Z758,Z758⟩,⟨(R Z1604 u127 127),(R Z5355 u45 45),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2428,Z6766,Z2428,Z2428⟩⟩,⟨⟨(R u84 Z187 84),Z3716,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z907,Z4772,Z907,Z907⟩,⟨Z1797,Z5478,Z1797,Z1797⟩,⟨Z2658,(R (R Z7130 u28 28) u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),(R Z3993 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,Z4873,Z1128,Z1128⟩,⟨(R u102 Z1969 102),(R Z5584 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2878,Z7508,Z2878,Z2878⟩⟩,⟨⟨(R Z569 u28 28),Z4307,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1282 u93 93),Z5249,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u42 Z2151 42),Z5705,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7759 u28 28) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z797 78),Z4507,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1653 u92 92),(R Z5394 u45 45),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2489,(R (R Z6819 u28 28) u92 92),Z2489,Z2489⟩⟩,⟨⟨(R u78 Z287 78),Z3783,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z950 84),Z4793,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1829,Z5499,Z1829,Z1829⟩,⟨Z2746,(R (R Z7225 u52 52) u116 116),Z2746,Z2746⟩⟩,⟨⟨Z440,Z4035,Z440,Z440⟩,⟨(R u71 Z1169 71),Z4892,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R (R Z5625 u45 45) u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u116 116),Z7614,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z596 u92 92),Z4350,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1358,(R Z5287 u45 45),Z1358,Z1358⟩,⟨Z2224,Z5808,Z2224,Z2224⟩,⟨Z3323,Z7808,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z4649 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5415,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R (R Z6881 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3830,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1032,(R Z4813 u93 93),Z1032,Z1032⟩,⟨Z1859,(R (R Z5524 u45 45) u93 93),Z1859,Z1859⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7275,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z496,Z4217,Z496,Z496⟩,⟨(R u84 Z1209 84),Z5205,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5644,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z3020 57),(R (R Z7683 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4386 u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1461,Z5308,Z1461,Z1461⟩,⟨Z2252,(R Z5833 u45 45),Z2252,Z2252⟩,⟨Z3359,(R (R Z7842 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4688,Z884,Z884⟩,⟨(R u102 Z1751 102),Z5438,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6995 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3880,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,Z4834,Z1079,Z1079⟩,⟨(R u102 Z1903 102),(R (R Z5563 u45 45) u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 Z2840 63),(R (R Z7444 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z538,Z4267,Z538,Z538⟩,⟨Z1232,(R (R Z5227 u45 45) u93 93),Z1232,Z1232⟩,⟨Z2083,(R Z5684 u45 45),Z2083,Z2083⟩,⟨Z3071,(R (R Z7738 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z719 7),Z4422,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,(R (R Z5333 u48 48) u93 93),Z1559,Z1559⟩,⟨(R Z2290 u106 106),Z5858,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z780 u14 14) u48 48),Z4479,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5359,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2434,Z6774,Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,Z4778,Z915,Z915⟩,⟨Z1813,(R Z5483 u45 45),Z1813,Z1813⟩,⟨(R Z2662 u116 116),(R (R Z7156 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R Z4878 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5592,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7522 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z574,Z4317,Z574,Z574⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5254,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z5793 u45 45),Z2196,Z2196⟩,⟨(R u126 Z3301 126),(R (R Z7765 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z801,Z4601,Z801,Z801⟩,⟨(R Z1657 u92 92),(R Z5399 u48 48),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2499,(R (R Z6842 u28 28) u92 92),Z2499,Z2499⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3801,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z997 84),Z4797,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1839 u52 52),Z5504,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2766 u125 125),(R (R Z7250 u28 28) u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u42 Z455 42),Z4040,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u71 Z1175 71),Z4898,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5629 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R (R Z7630 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4356,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1365 u28 28),(R Z5292 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2236,(R (R Z5818 u45 45) u48 48),Z2236,Z2236⟩,⟨Z3327,Z7814,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4654 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5423 u45 45) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6926,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3841,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,(R (R Z4819 u48 48) u93 93),Z1049,Z1049⟩,⟨(R Z1867 u116 116),(R Z5528 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2826,(R (R Z7288 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z503,Z4239,Z503,Z503⟩,⟨(R u84 Z1215 84),Z5210,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2061,Z5650,Z2061,Z2061⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7693 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4399 u93 93),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5315,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2262,(R Z5840 u48 48),Z2262,Z2262⟩,⟨Z3376,(R (R Z7849 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),Z4703,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u122 122),Z7003,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3884,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4841 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1911,(R (R Z5568 u48 48) u93 93),Z1911,Z1911⟩,⟨Z2854,(R (R Z7449 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨Z544,(R Z4286 u48 48),Z544,Z544⟩,⟨(R u57 Z1244 57),(R Z5231 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),(R Z5689 u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7742 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4442 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1566 63),(R Z5337 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2332,Z5866,Z2332,Z2332⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z785 78),Z4492,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5384,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),(R (R Z6783 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),Z4782,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1817,(R Z5489 u48 48),Z1817,Z1817⟩,⟨Z2719,Z7185,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),Z4014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z4883 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R (R Z7589 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z581,Z4324,Z581,Z581⟩,⟨Z1331,(R Z5278 u48 48),Z1331,Z1331⟩,⟨Z2210,(R Z5798 u48 48),Z2210,Z2210⟩,⟨(R u126 Z3305 126),(R (R Z7780 u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R (R Z4622 u45 45) u48 48),Z809,Z809⟩,⟨(R u1 Z1668 1),Z5404,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2503 u110 110),(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z315 7),Z3809,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4804,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1845,(R (R Z5513 u45 45) u93 93),Z1845,Z1845⟩,⟨(R Z2771 u125 125),(R (R Z7254 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z469,Z4192,Z469,Z469⟩,⟨Z1186,(R Z5194 u93 93),Z1186,Z1186⟩,⟨(R u71 Z2022 71),(R Z5634 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R (R Z7643 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4363,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1384,(R Z5296 u48 48),Z1384,Z1384⟩,⟨Z2240,(R Z5823 u45 45),Z2240,Z2240⟩,⟨Z3337,(R (R Z7821 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z4664 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u42 Z1720 42),(R Z5427 u93 93),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2547 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3860,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1062,(R Z4823 u93 93),Z1062,Z1062⟩,⟨Z1871,(R Z5553 u93 93),Z1871,Z1871⟩,⟨(R u63 Z2830 63),(R (R Z7353 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z520,Z4254,Z520,Z520⟩,⟨(R u84 Z1221 84),Z5216,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2069 102),Z5675,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z3034 57),(R (R Z7716 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4409 u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5321,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2276,(R Z5845 u48 48),Z2276,Z2276⟩,Z3386⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,⟨Z897,Z4716,Z897,Z897⟩,⟨Z1779,Z5449,Z1779,Z1779⟩,⟨Z2613,(R (R Z7043 u28 28) u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),Z3915,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1107,Z4845,Z1107,Z1107⟩,⟨(R u102 Z1953 102),(R Z5573 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2863,Z7461,Z2863,Z2863⟩⟩,⟨⟨Z548,Z4297,Z548,Z548⟩,⟨(R u57 Z1251 57),Z5238,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),Z5694,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z740 71),Z4450,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1572 63),(R Z5344 u45 45),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6750,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,Z4502,Z791,Z791⟩,⟨Z1641,(R (R Z5390 u45 45) u48 48),Z1641,Z1641⟩,⟨Z2485,(R (R Z6796 u28 28) u92 92),Z2485,Z2485⟩⟩,⟨⟨(R Z268 u14 14),Z3776,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z943,Z4787,Z943,Z943⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7205 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4027,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z4887 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5620,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u116 116),(R (R Z7594 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z590,(R Z4344 u48 48),Z590,Z590⟩,⟨(R Z1339 u122 122),Z5282,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2219,Z5803,Z2219,Z2219⟩,⟨Z3318,(R (R Z7796 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),(R Z4639 u45 45),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1677 1),Z5409,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),(R (R Z6861 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3826,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4808,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1851,(R Z5517 u93 93),Z1851,Z1851⟩,⟨(R u126 Z2807 126),Z7265,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z480,(R Z4199 u93 93),Z480,Z480⟩,⟨Z1198,(R Z5200 u45 45),Z1198,Z1198⟩,⟨Z2036,Z5639,Z2036,Z2036⟩,⟨(R u121 Z2963 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4371 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1390 u92 92),Z5303,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 Z2245 42),(R Z5828 u45 45),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3352,Z7831,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨Z871,Z4684,Z871,Z871⟩,⟨(R u102 Z1739 102),Z5434,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2556,Z6988,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z337 7),Z3864,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u93 93),(R Z4830 u45 45),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1898 102),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u63 Z2836 63),(R (R Z7361 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z526,Z4262,Z526,Z526⟩,⟨(R u84 Z1225 84),Z5220,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2073,(R (R Z5680 u45 45) u48 48),Z2073,Z2073⟩,⟨(R u121 Z3058 121),(R (R Z7734 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4414 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5327 u93 93),Z1553,Z1553⟩,⟨Z2286,Z5853,Z2286,Z2286⟩,Z3424⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3708,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z903 84),Z4768,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1791,(R Z5474 u48 48),Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z7078,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3985,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1124,(R Z4869 u48 48),Z1124,Z1124⟩,⟨(R u102 Z1960 102),(R Z5578 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2874,Z7480,Z2874,Z2874⟩⟩,⟨⟨Z555,Z4301,Z555,Z555⟩,⟨(R u121 Z1270 121),Z5242,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5699,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3208 126),(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4458,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u93 93),Z5348,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z764,Z4464,Z764,Z764⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5356 u48 48),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2429,Z6767,Z2429,Z2429⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z908,Z4775,Z908,Z908⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨Z2659,(R (R Z7132 u28 28) u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),(R Z3994 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z4874,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5589,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2888,(R (R Z7510 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R Z570 u28 28),Z4308,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1288,(R Z5251 u48 48),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5790 u45 45),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z798 78),(R Z4590 u45 45),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1654 u92 92),(R Z5395 u45 45),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2490,(R (R Z6839 u28 28) u92 92),Z2490,Z2490⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3784,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z952 84),Z4794,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,Z5500,Z1831,Z1831⟩,⟨Z2758,(R (R Z7228 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨Z443,Z4036,Z443,Z443⟩,⟨(R u71 Z1171 71),Z4894,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R Z5626 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R (R Z7616 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z597 u92 92),Z4353,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1362 u28 28),(R Z5288 u45 45),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2225,Z5809,Z2225,Z2225⟩,⟨Z3324,Z7809,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z4650 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),(R (R Z6883 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3833,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1038,(R Z4814 u93 93),Z1038,Z1038⟩,⟨Z1862,(R (R Z5525 u48 48) u93 93),Z1862,Z1862⟩,⟨(R u126 Z2816 126),(R (R Z7276 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z497,(R Z4221 u45 45),Z497,Z497⟩,⟨Z1210,Z5206,Z1210,Z1210⟩,⟨(R u102 Z2057 102),Z5645,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3021 57),(R (R Z7687 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4391 u45 45) u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5310,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u42 Z2256 42),(R Z5835 u45 45),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3372,(R (R Z7844 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z4695,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1754,Z5439,Z1754,Z1754⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6997 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z4835,Z1082,Z1082⟩,⟨(R u102 Z1905 102),(R (R Z5564 u45 45) u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2842 63),(R (R Z7445 u28 28) u92 92),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z540,Z4278,Z540,Z540⟩,⟨Z1235,(R (R Z5228 u48 48) u93 93),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5685 u45 45),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4424,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),(R Z5334 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2291 u106 106),Z5860,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4482 u45 45),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5360,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z6779,Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,Z4779,Z917,Z917⟩,⟨Z1814,(R Z5485 u45 45),Z1814,Z1814⟩,⟨(R Z2663 u116 116),(R (R Z7168 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4001,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R Z4879 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5593,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2908,(R (R Z7527 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨Z576,Z4318,Z576,Z576⟩,⟨(R (R Z1312 u28 28) u58 58),Z5255,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2198,(R Z5794 u45 45),Z2198,Z2198⟩,⟨(R u126 Z3302 126),(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z4602,Z802,Z802⟩,⟨(R Z1658 u92 92),(R Z5400 u48 48),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2500,(R (R Z6843 u28 28) u92 92),Z2500,Z2500⟩⟩,⟨⟨(R u102 Z292 102),Z3803,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z999 84),(R Z4799 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1842 u52 52),Z5506,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2767 u125 125),(R (R Z7251 u28 28) u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u42 Z456 42),Z4041,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1177,Z4899,Z1177,Z1177⟩,⟨(R u71 Z2018 71),(R Z5630 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R (R Z7632 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4357,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1366 u28 28),(R Z5293 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2237,(R (R Z5819 u45 45) u48 48),Z2237,Z2237⟩,⟨Z3328,(R (R Z7815 u52 52) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4655 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R Z5424 u48 48) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1050,(R Z4820 u93 93),Z1050,Z1050⟩,⟨(R Z1868 u116 116),(R Z5529 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2827 63),(R (R Z7292 u52 52) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z512,Z4245,Z512,Z512⟩,⟨Z1217,Z5213,Z1217,Z1217⟩,⟨Z2062,(R Z5672 u45 45),Z2062,Z2062⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4400 u93 93),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1473 u61 61),Z5318,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2273,(R Z5841 u48 48),Z2273,Z2273⟩,⟨Z3382,(R (R Z7851 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),Z4704,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1767,(R Z5446 u45 45),Z1767,Z1767⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7020 u52 52) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3885,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4842 u48 48),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1914,(R (R Z5569 u48 48) u93 93),Z1914,Z1914⟩,⟨Z2855,(R (R Z7450 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨Z545,(R Z4287 u48 48),Z545,Z545⟩,⟨(R u57 Z1245 57),(R Z5232 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),(R Z5690 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7743 u28 28) u92 92),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4444 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1568 63),(R Z5338 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2334,Z5869,Z2334,Z2334⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z787 78),Z4493,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1634,Z5385,Z1634,Z1634⟩,⟨(R Z2451 u127 127),Z6784,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),Z4784,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,(R Z5490 u48 48),Z1818,Z1818⟩,⟨Z2731,(R (R Z7192 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z422 65),(R Z4022 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z4884 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z5617 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,(R (R Z7590 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨Z583,Z4334,Z583,Z583⟩,⟨(R (R Z1336 u92 92) u122 122),Z5279,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2212,(R Z5799 u48 48),Z2212,Z2212⟩,⟨(R u126 Z3306 126),(R (R Z7785 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R (R Z4624 u45 45) u48 48),Z811,Z811⟩,⟨(R u1 Z1669 1),Z5405,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2504 u110 110),(R (R Z6847 u28 28) u92 92),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4805 u45 45),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1846,(R (R Z5514 u48 48) u93 93),Z1846,Z1846⟩,⟨(R u126 Z2800 126),(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4194,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1191,Z5195,Z1191,Z1191⟩,⟨(R u71 Z2023 71),(R Z5635 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R (R Z7645 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,Z4364,Z638,Z638⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨Z2241,(R Z5824 u45 45),Z2241,Z2241⟩,⟨Z3339,(R (R Z7825 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R Z4666 u48 48),Z859,Z859⟩,⟨(R u42 Z1726 42),(R Z5428 u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2548 121),Z6973,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R Z1070 u93 93),(R Z4824 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5554 u93 93),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2832,(R (R Z7356 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z522,(R Z4257 u93 93),Z522,Z522⟩,⟨Z1222,Z5217,Z1222,Z1222⟩,⟨(R u102 Z2070 102),Z5676,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3046 121),(R (R Z7728 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4411 u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 Z1544 126),Z5323,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2277,(R Z5847 u48 48),Z2277,Z2277⟩,Z3388⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3691,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z899,Z4722,Z899,Z899⟩,⟨Z1782,Z5450,Z1782,Z1782⟩,⟨Z2629,Z7049,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z366 71),Z3967,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1110,Z4846,Z1110,Z1110⟩,⟨(R u102 Z1954 102),(R Z5574 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2864,Z7463,Z2864,Z2864⟩⟩,⟨⟨Z550,Z4298,Z550,Z550⟩,⟨(R u57 Z1253 57),(R Z5239 u45 45),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z5695,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R Z7749 u28 28) u92 92),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4451,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,(R Z5345 u48 48),Z1574,Z1574⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6754 u28 28) u92 92),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z794,Z4504,Z794,Z794⟩,⟨Z1642,(R Z5391 u45 45),Z1642,Z1642⟩,⟨Z2486,Z6797,Z2486,Z2486⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3778,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z945 84),Z4790,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1823,Z5495,Z1823,Z1823⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7217 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4028,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z4889,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5621,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u116 116),(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z593 u92 92),Z4345,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5283,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,⟨Z3319,Z7800,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z4642 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5410,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R (R Z6867 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4809,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1853,(R Z5518 u93 93),Z1853,Z1853⟩,⟨(R u126 Z2809 126),Z7267,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4200 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1202,(R Z5201 u48 48),Z1202,Z1202⟩,⟨Z2049,Z5640,Z2049,Z2049⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7658 u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4372 u93 93),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1391 u92 92),Z5304,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u42 Z2246 42),(R Z5829 u45 45),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3353,(R (R Z7832 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z873,Z4685,Z873,Z873⟩,⟨Z1741,(R Z5435 u45 45),Z1741,Z1741⟩,⟨Z2560,(R (R Z6990 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1075 u93 93),(R Z4831 u48 48),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1899 102),(R (R Z5560 u45 45) u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2837,Z7367,Z2837,Z2837⟩⟩,⟨⟨Z529,Z4263,Z529,Z529⟩,⟨(R u84 Z1226 84),(R Z5222 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2074,(R Z5681 u45 45),Z2074,Z2074⟩,⟨(R u121 Z3059 121),(R (R Z7735 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4415 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5328 u93 93),Z1554,Z1554⟩,⟨Z2287,Z5854,Z2287,Z2287⟩,Z3425⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3712,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z904 84),Z4769,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1792,Z5475,Z1792,Z1792⟩,⟨(R Z2637 u52 52),(R (R Z7097 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3986,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1125,Z4870,Z1125,Z1125⟩,⟨(R u102 Z1962 102),(R Z5579 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2875 u127 127),(R (R Z7484 u52 52) u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z557,Z4303,Z557,Z557⟩,⟨(R u121 Z1271 121),Z5243,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5700,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7753 u28 28) u92 92),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4459,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5349,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2418 63),(R (R Z6762 u52 52) u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z775,Z4477,Z775,Z775⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨Z2431,(R (R Z6769 u28 28) u92 92),Z2431,Z2431⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨Z909,(R Z4776 u45 45),Z909,Z909⟩,⟨Z1805,(R (R Z5481 u45 45) u48 48),Z1805,Z1805⟩,⟨(R Z2660 u116 116),(R (R Z7133 u28 28) u92 92),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3995 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1135 7),(R (R Z4876 u45 45) u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5590 u45 45),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7518,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4314 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1296,Z5252,Z1296,Z1296⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5791 u45 45),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7763 u28 28) u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z799 78),(R Z4594 u48 48),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1655 u92 92),(R Z5397 u48 48),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2497,(R (R Z6840 u28 28) u92 92),Z2497,Z2497⟩⟩,⟨⟨(R u102 Z289 102),Z3787,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z961,Z4795,Z961,Z961⟩,⟨Z1833,Z5501,Z1833,Z1833⟩,⟨Z2761,(R (R Z7248 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u42 Z444 42),Z4038,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u71 Z1172 71),Z4895,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),(R Z5627 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R (R Z7625 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z598 u92 92),Z4354,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1363 u28 28),(R Z5289 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,Z5811,Z2230,Z2230⟩,⟨Z3325,(R (R Z7810 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4651 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5419 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),(R (R Z6907 u28 28) u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R Z4817 u93 93),Z1044,Z1044⟩,⟨(R Z1865 u116 116),(R Z5526 u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7279,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨Z1212,(R Z5208 u93 93),Z1212,Z1212⟩,⟨(R u102 Z2058 102),Z5647,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3022 57),(R (R Z7688 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4394 u48 48) u93 93),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5313 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u42 Z2257 42),(R Z5838 u48 48),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3373,(R (R Z7846 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),Z4699,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1757 102),Z5440,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2596,(R (R Z6998 u28 28) u92 92),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z4836,Z1088,Z1088⟩,⟨Z1908,(R (R Z5566 u48 48) u93 93),Z1908,Z1908⟩,⟨Z2848,(R (R Z7446 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨Z541,Z4279,Z541,Z541⟩,⟨(R u57 Z1239 57),(R Z5229 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5687 u48 48),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7740 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4434,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),(R Z5335 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2292 u106 106),Z5863,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u48 48),(R Z4486 u48 48),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5361,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2440,Z6780,Z2440,Z2440⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z932,Z4780,Z932,Z932⟩,⟨Z1815,(R Z5486 u45 45),Z1815,Z1815⟩,⟨(R Z2664 u116 116),(R (R Z7170 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4002,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z4880 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5594,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2912,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z577,Z4319,Z577,Z577⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5256,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R Z5796 u48 48),Z2202,Z2202⟩,⟨(R u126 Z3303 126),(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,Z4604,Z803,Z803⟩,⟨(R u1 Z1663 1),(R Z5401 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u110 110),(R (R Z6844 u28 28) u92 92),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3805,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u84 Z1002 84),Z4800,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1843 u52 52),(R Z5509 u93 93),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2769 u125 125),(R (R Z7252 u28 28) u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u42 Z460 42),Z4042,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1182,Z4901,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z5632 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7639,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z626 78),Z4358,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1378,(R Z5294 u48 48),Z1378,Z1378⟩,⟨Z2238,(R (R Z5820 u45 45) u48 48),Z2238,Z2238⟩,⟨Z3333,(R (R Z7817 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4656 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5425 u93 93),Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R (R Z6957 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,(R Z4821 u93 93),Z1053,Z1053⟩,⟨(R Z1869 u116 116),(R Z5530 u93 93),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2828,Z7327,Z2828,Z2828⟩⟩,⟨⟨Z514,Z4247,Z514,Z514⟩,⟨(R u84 Z1219 84),(R Z5214 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2067 102),(R Z5673 u48 48),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3032 57),(R (R Z7696 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4403 u93 93),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 Z1539 126),(R Z5319 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2274,(R Z5843 u48 48),Z2274,Z2274⟩,⟨Z3384,(R (R Z7852 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R u84 Z894 84),Z4711,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,(R Z5447 u48 48),Z1771,Z1771⟩,⟨(R Z2611 u122 122),(R (R Z7025 u52 52) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3886,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4843,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1923,(R (R Z5570 u48 48) u93 93),Z1923,Z1923⟩,⟨Z2857,(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z546,Z4291,Z546,Z546⟩,⟨(R u57 Z1248 57),(R Z5233 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5691 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z7744 u28 28) u92 92),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4445,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1569 63),Z5340,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2336,(R (R Z6738 u28 28) u92 92),Z2336,Z2336⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z788 78),Z4494,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1635,Z5386,Z1635,Z1635⟩,⟨(R Z2452 u127 127),Z6789,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z941 u20 20),(R Z4785 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1819,(R Z5491 u48 48),Z1819,Z1819⟩,⟨Z2732,Z7198,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z424 65),Z4025,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z4885 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R Z5618 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,(R (R Z7592 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨Z585,(R Z4340 u45 45),Z585,Z585⟩,⟨(R (R Z1337 u92 92) u122 122),Z5280,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2213,(R Z5800 u48 48),Z2213,Z2213⟩,⟨(R Z3315 u127 127),(R (R Z7789 u52 52) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4636 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u110 110),Z6851,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 Z318 71),Z3824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4806 u48 48),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1848,(R Z5515 u93 93),Z1848,Z1848⟩,⟨(R u126 Z2803 126),(R (R Z7256 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4195,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1196,Z5196,Z1196,Z1196⟩,⟨Z2024,(R Z5636 u48 48),Z2024,Z2024⟩,⟨(R u121 Z2961 121),(R (R Z7648 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4369 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1388 u92 92),Z5300,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2242,(R Z5825 u45 45),Z2242,Z2242⟩,⟨Z3341,(R (R Z7828 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z4675,Z864,Z864⟩,⟨Z1728,(R Z5429 u93 93),Z1728,Z1728⟩,⟨(R u121 Z2550 121),Z6978,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,Z4826,Z1072,Z1072⟩,⟨(R Z1894 u38 38),(R Z5555 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2833 63),(R (R Z7358 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z523,(R Z4259 u93 93),Z523,Z523⟩,⟨Z1223,Z5218,Z1223,Z1223⟩,⟨(R u102 Z2071 102),Z5677,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3047 121),(R (R Z7732 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,(R Z4412 u93 93),Z705,Z705⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5324,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2278,(R Z5848 u48 48),Z2278,Z2278⟩,Z3390⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3696,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z901 84),Z4723,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1787,Z5451,Z1787,Z1787⟩,⟨Z2632,(R (R Z7051 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z367 71),Z3982,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1116,Z4847,Z1116,Z1116⟩,⟨(R u102 Z1956 102),(R Z5575 u93 93),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2872 u127 127),Z7465,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z551,Z4299,Z551,Z551⟩,⟨(R u57 Z1254 57),(R Z5240 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),Z5696,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3201 126),(R (R Z7750 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4453,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,Z5346,Z1584,Z1584⟩,⟨(R (R Z2345 u110 110) u125 125),Z6759,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z795 78),Z4505,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1646,(R Z5392 u45 45),Z1646,Z1646⟩,⟨Z2487,(R (R Z6808 u28 28) u92 92),Z2487,Z2487⟩⟩,⟨⟨(R Z270 u38 38),Z3780,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z947 84),(R Z4791 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,Z5496,Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),Z7220,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4030,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z4890,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5622,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2928,(R (R Z7596 u28 28) u92 92),Z2928,Z2928⟩⟩,⟨⟨Z594,Z4346,Z594,Z594⟩,⟨Z1341,(R (R Z5285 u45 45) u48 48),Z1341,Z1341⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨Z3320,(R (R Z7801 u52 52) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),(R Z4643 u45 45),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5412,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R (R Z6876 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3828,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z1855,(R Z5519 u93 93),Z1855,Z1855⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7269,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4205,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1203 u20 20),Z5203,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5641,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3018,Z7659,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z683 78),(R Z4373 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1392 u92 92),Z5305,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2250,(R Z5830 u45 45),Z2250,Z2250⟩,⟨Z3355,(R (R Z7835 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z4686,Z882,Z882⟩,⟨(R u102 Z1744 102),(R Z5436 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6992 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z4832,Z1076,Z1076⟩,⟨(R u102 Z1900 102),(R (R Z5561 u45 45) u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2838,(R (R Z7413 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨Z532,Z4264,Z532,Z532⟩,⟨(R u84 Z1227 84),(R Z5223 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2075,(R Z5682 u45 45),Z2075,Z2075⟩,⟨(R u121 Z3060 121),(R (R Z7736 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4416 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1557 63),(R Z5331 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2288,Z5855,Z2288,Z2288⟩,Z3427⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3713,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z905 84),(R Z4770 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1793,Z5476,Z1793,Z1793⟩,⟨(R Z2638 u52 52),(R (R Z7128 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z386,Z3987,Z386,Z386⟩,⟨Z1126,Z4871,Z1126,Z1126⟩,⟨(R u102 Z1963 102),(R Z5581 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2876 u127 127),(R (R Z7488 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z561,Z4304,Z561,Z561⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5702,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u63 Z3228 63),(R (R Z7755 u28 28) u92 92),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4461,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5350,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2420 63),Z6764,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41194 ok41194)
