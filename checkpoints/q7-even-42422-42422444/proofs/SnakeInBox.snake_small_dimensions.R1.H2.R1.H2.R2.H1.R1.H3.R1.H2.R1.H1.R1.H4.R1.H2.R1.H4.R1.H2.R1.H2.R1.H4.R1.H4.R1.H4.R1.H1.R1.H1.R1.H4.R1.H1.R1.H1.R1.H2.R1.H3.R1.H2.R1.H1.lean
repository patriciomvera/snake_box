import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38954 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 1130534362850115672) (lf 155653)) (node (lf 12819095703) (lf 1080989264223535204) (lf 8781650069469870669862) (lf 12819095703)) (node (lf 106115691389105) (lf 1035922480751755308) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 1026937269984608340) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 765686708141637640) (lf 1400971)) (node (lf 12282355879) (lf 1035911484024504344) (lf 8191327250706466537534) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 981883681927544884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1117018060370149476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 954862086377865268) (lf 101164465569804) (lf 1812111379)) (node (lf 16040468655) (lf 8412526031313100505116) (lf 16040468655) (lf 16040468655)) (node (lf 6510223377) (lf 981884782781349942) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 1103489670777962516) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056275853262868) (lf 1080969473014235200) (lf 855766397270605846) (lf 1261056275853262868)) (node (lf 105015642742935) (lf 810742498040643628) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1117018059967332410) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 1130534359494672422) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3457387) (lf 7010429355525432049672) (lf 1204363)) (node (lf 15101075609) (lf 9329164394) (lf 972878686393663536) (lf 15101075609)) (node (lf 5704884293) (lf 9150404814656219037748) (lf 5704884293) (lf 5704884293)) (node (lf 15369789603) (lf 1026940568519524438) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 810733704162213916) (lf 7231979435594699227144) (lf 112711552966797)) (node (lf 96768164659336) (lf 8486457120597125791768) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104460) (lf 1035926878798266420) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584210993) (lf 1130485978969063432) (lf 7584210993) (lf 7584210993))) (node (node (lf 29138736029701) (lf 1116991672963498036) (lf 7453160227091591118868) (lf 29138736029701)) (node (lf 91882494649641645491191824) (lf 1008892084880883740) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698586323) (lf 9150666024534118629430) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 1130511268676403222) (lf 2007261) (lf 2007261))) (node (node (lf 14563877001) (lf 116557561380948) (lf 7010528444612839030810) (lf 14563877001)) (node (lf 16711622839) (lf 94563771826220) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8486457142587358347328) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 1130507971886301232) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8191029983444245594120) (lf 9463472261)) (node (lf 11476983971) (lf 7822194189957278826520) (lf 1071961177267748926) (lf 11476983971)) (node (lf 1026937276964839556) (lf 864790090273521716) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 131949851967574) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 810742494416699403) (lf 1071931485487415304) (lf 1302673)) (node (lf 94569476931722) (lf 9150593950447406153752) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 1080963973643714614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1666396739890462770) (lf 1103496267042521096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 116553870163979) (lf 972878684514615316) (lf 117108525670533)) (node (lf 132504104607889) (lf 8486457122796149047324) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 1035940071326974010) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 1130517866014703642) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 126452897726550) (lf 7010555471708161441828) (lf 120407060603027)) (node (lf 34638576050203) (lf 8855301941074556616748) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 9150593972437638709312) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 138003206307928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 702645114081869848) (lf 7453223270889304653832) (lf 1237127)) (node (lf 15369347237) (lf 8486313005409049673752) (lf 999913478834339920) (lf 15369347237)) (node (lf 729157) (lf 8265096207105371308084) (lf 729157) (lf 729157)) (node (lf 991333) (lf 8855464099248444571744) (lf 991333) (lf 991333))) (node (node (lf 5435957261) (lf 1035922481624170540) (lf 7969669056758351577100) (lf 5435957261)) (node (lf 1062944631225090188) (lf 774704903586414620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 8412634131997808754742) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 138001058463756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 131950724382778) (lf 8191048005539336503318) (lf 84023517546404981246148614)) (node (lf 1098979476296319140) (lf 9150620974244193681436) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 8456421434) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 1103500666968145956) (lf 3260687) (lf 3260687))) (node (node (lf 14832345229) (lf 1117012563684425818) (lf 936849888703545382) (lf 14832345229)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 9150539935839179931724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178833) (lf 1130525565414785092) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 5682227753418909384712) (lf 548883)) (node (lf 12953313437) (lf 126453166194790) (lf 7969786166841337839658) (lf 12953313437)) (node (lf 106115624272048) (lf 9150666019036560490540) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321425) (lf 8412724220483030745172) (lf 15101321425) (lf 15101321425))) (node (node (lf 42333143965709) (lf 1035911486239457304) (lf 8781415865796572561416) (lf 42333143965709)) (node (lf 11879637157) (lf 83571339903000) (lf 972885277557702724) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 8486511179185817124916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 9150666050922397696102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 981883680853491723) (lf 999900281742016524) (lf 12013707411)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 9150593966940080570422) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 1130517865612050452) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 112159246434380) (lf 972859988790263830) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 819749694074175532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 1117019159478976570) (lf 8120901657) (lf 8120901657)) (node (lf 3178789) (lf 1130507971483648042) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3285391) (lf 7969660047360073564168) (lf 1597587)) (node (lf 1008911880251736216) (lf 6346382606463792283672) (lf 8191210149419573297200) (lf 1008911880251736216)) (node (lf 117111747289283) (lf 954862082686664756) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778560549) (lf 1117012562409111638) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 954848891969896476) (lf 7969849198544423469064) (lf 7527046286980976582794)) (node (lf 1400875) (lf 981868287690981400) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 9150666023434607001652) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107185) (lf 1130494775062216712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657363) (lf 100064618528822) (lf 6493992585651732906004) (lf 86321931657363)) (node (lf 132503030849709) (lf 1116978477548388380) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 954868679756480570) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 1130522263792844822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1026937272601968724) (lf 936849887898239002) (lf 1269787)) (node (lf 136902151184565) (lf 1035922479140782124) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 1008911876090413120) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 1130517867491098672) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 828747002958528520) (lf 10000375941)) (node (lf 15235113123) (lf 8486276976612030644248) (lf 972885284000301124) (lf 15235113123)) (node (lf 5973270597) (lf 8486367063997741006900) (lf 5973270597) (lf 5973270597)) (node (lf 130857387704486) (lf 9150593986731289870426) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1433739) (lf 94561892663307) (lf 7969930263337716285448) (lf 1433739)) (node (lf 3288703019) (lf 9150611964845915668504) (lf 3288703019) (lf 3288703019)) (node (lf 8707854107422429315212) (lf 7822284278442500816950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1103503963624030216) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 119855827861562) (lf 7969849205141493235732) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 1080949679992782876) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 112158642372666) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 1130494776941264932) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 136348502523990) (lf 7231979450987862016036) (lf 981870491076804746)) (node (lf 483357) (lf 918828890439909420) (lf 483357) (lf 483357)) (node (lf 14832803997) (lf 8855464081656258527296) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 138001460543550) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1677860873) (lf 819738704125280280) (lf 828753600028393480) (lf 1677860873)) (node (lf 125906229502117) (lf 810731504266543128) (lf 1071978769453793374) (lf 125906229502117)) (node (lf 5973352457) (lf 8855392017465150701620) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098538) (lf 8855473106447699329120) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 1080958477897957420) (lf 7969732107153134878732) (lf 9731940489)) (node (lf 3288719399) (lf 8486276978811053899804) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 8412670160794827784246) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 1130514566540247052) (lf 2007221) (lf 2007221))) (node (node (lf 100615985504407) (lf 9060728890) (lf 8781397859094644441110) (lf 100615985504407)) (node (lf 1098979476296204436) (lf 9150666010240467468316) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603545) (lf 119853881704506) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 1130500274633703462) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1026943869671735392) (lf 7231979452087373643814) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 981879285223211052) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708908190) (lf 9150593979034708475980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 138002668585030) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7010393326728413020168) (lf 1138821)) (node (lf 15101075615) (lf 1117019160754192486) (lf 7231979454286396899370) (lf 15101075615)) (node (lf 5033746499) (lf 7084369478396991160372) (lf 5033746499) (lf 5033746499)) (node (lf 15101272273) (lf 9150611997831264501844) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000833945388945089052676) (lf 1080947482781679640) (lf 855785093397463048) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 8486367048604578218008) (lf 972888576092618822) (lf 11879637129)) (node (lf 981897982089117834) (lf 1008905281033994292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957436235982) (lf 131949851967594) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161207443) (lf 1026919680415924276) (lf 7969876222341210996748) (lf 14161207443)) (node (lf 1450033) (lf 7822239228152575868956) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 8855464076158700388406) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708437688) (lf 1130488178931875862) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 119309428007063) (lf 1026932874555457612) (lf 8191327228716233981974) (lf 119309428007063)) (node (lf 106115288719541) (lf 8486322023603420708908) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762026649) (lf 8456585274) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227943) (lf 138000118366250) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3359091) (lf 6272568599774962565128) (lf 872488965)) (node (lf 1335331) (lf 7084252369413516525592) (lf 972874282441424944) (lf 1335331)) (node (lf 117111747289221) (lf 1026919677798334516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 1117015860944044118) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385041) (lf 981870486713761803) (lf 7453367386077380771848) (lf 385041)) (node (lf 58827831861283) (lf 83571340132376) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 918834384642457654) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 134702523547656) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670547) (lf 1035927979182309430) (lf 6494019607249497178132) (lf 117108525670547)) (node (lf 12953460909) (lf 8412580074508629049372) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522516036) (lf 1026926274868150330) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1130494776270176282) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1117009264881107028) (lf 7969849208440028119066) (lf 50031738740763)) (node (lf 12953526425) (lf 94566456180780) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 1116998268757917760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408183) (lf 138001461477438) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 7453178234893030866952) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 810731499703140376) (lf 114361557975110) (lf 10773132750418740527108)) (node (lf 663623) (lf 864790092957876276) (lf 663623) (lf 663623)) (node (lf 7584145509) (lf 8855473103149164445786) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695879) (lf 918828891312324652) (lf 828743704692031500) (lf 1695879)) (node (lf 97318390292645) (lf 1035911485635477528) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 8412580088802280210486) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130488178260787212) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 125351036928011) (lf 7969876226739257507860) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 8855446047466539712540) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 116555346772026) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 1130500274499485732) (lf 3178765) (lf 3178765))) (node (node (lf 1946378261) (lf 9329164374) (lf 765703200816054310) (lf 1946378261)) (node (lf 434221) (lf 8486457131592242069548) (lf 434221) (lf 434221)) (node (lf 53332690034767) (lf 1035933475868033088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260747) (lf 1130525565012131902) (lf 3260747) (lf 3260747)))) (node (node (node (lf 684626317392527492) (lf 864774700667502616) (lf 7453232278088559411208) (lf 684626317392527492)) (node (lf 1368103) (lf 8412535036313332006936) (lf 8191237178713918963774) (lf 1368103)) (node (lf 50033081294923) (lf 1008905279020646452) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 1117015861346893920) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187977) (lf 819754091852234763) (lf 7010528436916257636364) (lf 1187977)) (node (lf 4228243499) (lf 6715425576528734748700) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1008906378532274230) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1130488178797658132) (lf 8121147479) (lf 8121147479))) (node (node (lf 819738705199775878) (lf 105562445103168) (lf 828759098526138390) (lf 819738705199775878)) (node (lf 11437512784544503578646) (lf 810742494819418156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901719) (lf 1026943867054456890) (lf 8120901719) (lf 8120901719)) (node (lf 3277079) (lf 1130511269750145062) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 1080987064931844192) (lf 909818389160575014) (lf 6375858207)) (node (lf 864796144030826654) (lf 8486529189186280128556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610177917086) (lf 8855473095452583051340) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408215) (lf 138004682096710) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 7969624018563054534664) (lf 1138823)) (node (lf 12953297041) (lf 131948912394251) (lf 7674728333653995716650) (lf 12953297041)) (node (lf 14161633475) (lf 8412535051706494795828) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1117009263874359380) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 83572212875288) (lf 936849886690279432) (lf 95118293082253)) (node (lf 12416491657) (lf 8265060162915189489688) (lf 999917870841004102) (lf 12416491657)) (node (lf 42336231399437) (lf 1026919679543509044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 1130480481410842632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 1080962874132037643) (lf 5682272796012252938260) (lf 1220629)) (node (lf 62125695672337) (lf 864776894657544220) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 8855473083357955145782) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 1130500273559961622) (lf 2056411) (lf 2056411))) (node (node (lf 101715094446217) (lf 1117004867103031372) (lf 7010510430214329516058) (lf 101715094446217)) (node (lf 12953526455) (lf 819749698637578284) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554264) (lf 8412634137495366893632) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162411) (lf 1130522265135022122) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 675614715594063880) (lf 2483134469)) (node (lf 11208532131) (lf 702645113209454616) (lf 104465953243198) (lf 11208532131)) (node (lf 954875284410613892) (lf 1116991671687921716) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 125352782102614) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 1035913685262712860) (lf 909801896486158344) (lf 647215)) (node (lf 90068884532267569981440010) (lf 981868288764755992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1008906378532044854) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 1130511267736879112) (lf 974947) (lf 974947))) (node (node (lf 99516071190661) (lf 1116992772475125814) (lf 855785094202769428) (lf 99516071190661)) (node (lf 132503030833297) (lf 8265060165114212745244) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 1116998268757737530) (lf 119311307530437) (lf 119311307530437)) (node (lf 3285391) (lf 1130507970409906202) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897477251082) (lf 119856096297046) (lf 7010528450110397169700) (lf 85232590957989897477251082)) (node (lf 9150449853405433594008) (lf 8265006130714777223212) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305051) (lf 981890278997311552) (lf 15101305051) (lf 15101305051)) (node (lf 3211583) (lf 138002266783818) (lf 3211583) (lf 3211583)))) (node (node (node (lf 188423) (lf 9060401163) (lf 6272631650169745866760) (lf 188423)) (node (lf 125905692565667) (lf 810731501582188568) (lf 936859785516154954) (lf 125905692565667)) (node (lf 581641) (lf 8855355988668131672116) (lf 581641) (lf 581641)) (node (lf 925799) (lf 9150666044325327929434) (lf 925799) (lf 925799))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 6051207673089068548108) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 9150449851752004452406) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1103475376589717516) (lf 2056371) (lf 2056371))) (node (node (lf 47830836387863) (lf 7114014727) (lf 7969930269934786052116) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 9150611967044938924060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 123151745466426) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 134701180829732) (lf 3293453) (lf 3293453))) (node (node (lf 14832345243) (lf 1035947767908483083) (lf 855785095410728998) (lf 14832345243)) (node (lf 35738356244535) (lf 1026915279752052780) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 9150666030031676768320) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391821) (lf 1130514570298343492) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 83571944112152) (lf 8781397851398063046664) (lf 352267)) (node (lf 10847144912193109417990) (lf 954846689523875864) (lf 999903577189695550) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 1080962874132316212) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 1035953267077333092) (lf 15906480301) (lf 15906480301))) (node (node (lf 1712273) (lf 864790093830291508) (lf 792710504929165324) (lf 1712273)) (node (lf 7449600047) (lf 7822230220953321111580) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 8265123229802647207990) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 1103478675661520916) (lf 8523800631) (lf 8523800631))) (node (node (lf 13745439023113) (lf 1035933474257109003) (lf 936849887629803542) (lf 13745439023113)) (node (lf 105015777091751) (lf 8043591158634331406380) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 123153758814266) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424537) (lf 1130517866820010022) (lf 3424537) (lf 3424537))) (node (node (lf 1826975) (lf 1117015862219309152) (lf 1071947978161831974) (lf 1826975)) (node (lf 864796144030826654) (lf 1026915281496997932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818520) (lf 9150666036628746534988) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359067) (lf 1130534361910591562) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 1130534363252768862) (lf 286725)) (node (lf 14966579351) (lf 1117018061242564708) (lf 828759099868315690) (lf 14966579351)) (node (lf 12953575609) (lf 1080958476085968940) (lf 12953575609) (lf 12953575609)) (node (lf 15101321437) (lf 1080980466318360660) (lf 15101321437) (lf 15101321437))) (node (node (lf 1663115) (lf 1008889888743620632) (lf 7453250292487068925960) (lf 1663115)) (node (lf 15503581351) (lf 83569997725720) (lf 8781623061066245931070) (lf 15503581351)) (node (lf 113813212455107) (lf 9150566944242804670516) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574823) (lf 1080990361923174502) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 98965106901044) (lf 909828289194442764) (lf 1812127763)) (node (lf 11745452199) (lf 8486313007608072929308) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 8412724203990356328502) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 134700107087892) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056275853262856) (lf 1116998270033264704) (lf 7969849206241004863510) (lf 1261056275853262856)) (node (lf 135802505322663) (lf 8855247897879028072492) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967257) (lf 125352782102586) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 1103478677137915946) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3506539) (lf 7231790284410349322248) (lf 1335435)) (node (lf 15101075601) (lf 1117024658312331376) (lf 855780690921766960) (lf 15101075601)) (node (lf 6778626117) (lf 819754096684089396) (lf 6778626117) (lf 6778626117)) (node (lf 15504007363) (lf 1035947767908483158) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 819740903148535836) (lf 855758700689211400) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 8855392002071987912728) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495237412451287052) (lf 1080962874132480052) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 1130488177992351752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 100064886734902) (lf 7674521155976508391444) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 1026906483658801180) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916739) (lf 1080963974583681078) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 137998776188950) (lf 1941725) (lf 1941725))) (node (node (lf 14564139161) (lf 981901276328181844) (lf 7010555466210603302938) (lf 14564139161)) (node (lf 136901614297241) (lf 981879282807029804) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 9150539929242110165056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 1130511270421233712) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 6125012661583527231496) (lf 10000343173)) (node (lf 12013854883) (lf 774702704563159064) (lf 107764488126532) (lf 12013854883)) (node (lf 6912925767) (lf 8043645206227906461748) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941351) (lf 136347898544214) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 810742500255236140) (lf 7674755336560062316552) (lf 1433745)) (node (lf 95668988559498) (lf 1008889887871205400) (lf 95668988559498) (lf 95668988559498)) (node (lf 8117504253868195217548) (lf 1116992771199549494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 1130517864806744072) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 116557561364538) (lf 999900282278887444) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 8855392004271011168284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330671253) (lf 112157300195386) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 1130522264061280282) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 126450683002891) (lf 792723699068698660) (lf 711654513434574986)) (node (lf 532539) (lf 9150449846254446313516) (lf 532539) (lf 532539)) (node (lf 15101305037) (lf 1008911878103760960) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 138003608961118) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 774702708119928856) (lf 7969732104954111623176) (lf 1368199)) (node (lf 12148056197) (lf 810731502924365848) (lf 1071971072872398928) (lf 12148056197)) (node (lf 5973254153) (lf 8412670159695316156468) (lf 5973254153) (lf 5973254153)) (node (lf 991345) (lf 9150612004428334268512) (lf 991345) (lf 991345))) (node (node (lf 3288473609) (lf 94565113888779) (lf 7010456379322219577356) (lf 3288473609)) (node (lf 1062946280693858444) (lf 8043555121041219354652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 8486421108292781178934) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 1130507969470382092) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 136348502523962) (lf 6272631657866327261206) (lf 84023517546408279781031942)) (node (lf 1098979476296319124) (lf 1035913684658733084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 1008926169741606970) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 1130525563267301412) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 119855828156506) (lf 972878685722574886) (lf 990878240020267148)) (node (lf 69823216705567) (lf 8412697176895033917484) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658223678075989245982) (lf 981896874993303628) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375445) (lf 1130534361507938372) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 6051162634893771505672) (lf 548899)) (node (lf 15100797085) (lf 1080990361923141643) (lf 101166478835754) (lf 15100797085)) (node (lf 1597507) (lf 1080958477025542188) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 9150593983432754987092) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42333143932933) (lf 1035911484024225803) (lf 7010555456314998652936) (lf 42333143932933)) (node (lf 12416508069) (lf 7822284261949826400280) (lf 999906875724578884) (lf 12416508069)) (node (lf 927853687049044106) (lf 1008905279691817012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332299202606) (lf 1080990362862747750) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 981883684142137396) (lf 7231979437793722482700) (lf 14161191059)) (node (lf 16040452263) (lf 810733703289798684) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 1008906380545622070) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307161176) (lf 1130522263658627092) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416393367) (lf 981896878281670732) (lf 1071939182068809750) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297584173080) (lf 126452293746746) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3195173) (lf 1103489672254357546) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3309935) (lf 8191020976244990836744) (lf 1597603)) (node (lf 1008911880251736208) (lf 6641530511643681980440) (lf 7674728336952530599984) (lf 1008911880251736208)) (node (lf 125907840311491) (lf 98961818337332) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 119855223881814) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980775231620) (lf 954848888546885643) (lf 8191210127429340741640) (lf 7527046286980775231620)) (node (lf 58826892337187) (lf 1008889885857857560) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 1080962875072053300) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 1103475376321282056) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 1008906381149601846) (lf 7674584206371291693076) (lf 99516071190675)) (node (lf 12953460911) (lf 85770363158556) (lf 12953460911) (lf 12953460911)) (node (lf 981901281160872082) (lf 105558888153146) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563640382) (lf 1130525562327777302) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 32437673631771) (lf 1035944471588290644) (lf 972878684917268506) (lf 32437673631771)) (node (lf 12416622745) (lf 94565114003500) (lf 12416622745) (lf 12416622745)) (node (lf 1558295504352788506) (lf 1026926274868330560) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 1130522265537675312) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 7010456377123196321800) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 9150359763266782461976) (lf 999906881764573252) (lf 8338730055520019054755)) (node (lf 581701) (lf 864790091615698996) (lf 581701) (lf 581701)) (node (lf 135255434215590) (lf 9150612001129799385178) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1695883) (lf 94567328596012) (lf 8191291192222633558024) (lf 1695883)) (node (lf 26941055131661) (lf 1026904286380720152) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 864791189785149494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 1130525561388253192) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 119852807700491) (lf 8191210134026410508308) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 1116978477548617756) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1008922871206674490) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 1103475378200330276) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 136348770959446) (lf 7674728330355460833316) (lf 981871590588432522)) (node (lf 532533) (lf 954857684774584364) (lf 532533) (lf 532533)) (node (lf 14832738461) (lf 1026926276613275712) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 1130514569895690302) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 83571943882776) (lf 7010510420318724866056) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 819738698957897752) (lf 882809985267433534) (lf 125905692565637)) (node (lf 663561) (lf 9150539922645040398388) (lf 663561) (lf 663561)) (node (lf 1630363545428901930) (lf 1035951068054077536) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187981) (lf 1116987274916986924) (lf 828753600296828940) (lf 1187981)) (node (lf 4228259887) (lf 774704904928591900) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8855392018564662329398) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1130517865075179532) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 9329164346) (lf 6494019608349008805910) (lf 100615985488019)) (node (lf 1499191) (lf 1080949680932519964) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1080983764853276730) (lf 6510288983) (lf 6510288983)) (node (lf 3162391) (lf 134702523793446) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 8191210143922015158310) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 8412724198492798189612) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123160269373598) (lf 8486529206778466173004) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490133) (lf 134704670638150) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 630578719320277000) (lf 1204357)) (node (lf 10537345169) (lf 126452897923174) (lf 7453340383171314171946) (lf 10537345169)) (node (lf 13624713411) (lf 7527091336166825705524) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764496) (lf 1026937271729553492) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017446539126980612) (lf 1116976279532273688) (lf 882806691161735176) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 9150449835259330035736) (lf 1071967769371164742) (lf 12416508041)) (node (lf 1679437) (lf 8486529193584326639668) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 136347898544234) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013756563) (lf 1035926879402246196) (lf 8191237151226128269324) (lf 12013756563)) (node (lf 35737416622125) (lf 8855256896282189807644) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823360118928) (lf 9150611981338590085174) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1121531563521802424) (lf 1130493676490096662) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10268876937) (lf 1035940071326973963) (lf 8781650060673777647638) (lf 10268876937)) (node (lf 12416639157) (lf 819749697295401004) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930329) (lf 1117024657037197370) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260711) (lf 1130514568553513002) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 828744803935240200) (lf 1409359877)) (node (lf 2617548835) (lf 8486204919017992585240) (lf 8191291214212866113584) (lf 2617548835)) (node (lf 125907840311429) (lf 1035926877187293236) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 1035953265466703958) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253963) (lf 1008892087498440732) (lf 7674728314962298044424) (lf 253963)) (node (lf 90067113590792198824411146) (lf 8265123213309972791320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 954863182198292534) (lf 130305886871693) (lf 130305886871693)) (node (lf 1085498367919390896) (lf 138001058430984) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136283283) (lf 100064618692662) (lf 7010528441314304147476) (lf 117110136283283)) (node (lf 16174686381) (lf 864776897476165660) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522515988) (lf 1035933474257109050) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 1130496975293464602) (lf 3219847) (lf 3219847))) (node (node (lf 50031738707987) (lf 1117009265149542484) (lf 8191210137324945391642) (lf 50031738707987)) (node (lf 16711688377) (lf 7527136367765052981292) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 105561572687936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424567) (lf 134703329247300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 7674539163777948139528) (lf 13221798021)) (node (lf 11611185315) (lf 7084360455804573614104) (lf 118759604551750) (lf 11611185315)) (node (lf 5436399625) (lf 7822338320538517733428) (lf 5436399625) (lf 5436399625)) (node (lf 8121016421) (lf 1035947769519194202) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433759) (lf 954857688331354156) (lf 7231790286609372577804) (lf 1433759)) (node (lf 97318390292621) (lf 1116976278525526040) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8486367065097252634678) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1103472078054785036) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 125353654517818) (lf 936830091722801172) (lf 1237015)) (node (lf 12282388627) (lf 9150593952646429409308) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1117009263874179130) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 138001058660388) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 1008926172627337306) (lf 8191120071929467584550) (lf 1279038238836817932)) (node (lf 434205) (lf 9150539918246993887276) (lf 434205) (lf 434205)) (node (lf 69825498701915) (lf 1080969471202246720) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293515) (lf 1130534361105285182) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 918817895927611416) (lf 7674593206973476683784) (lf 1138699)) (node (lf 10846928735012479320070) (lf 8486322012608304431128) (lf 8781532989073698357310) (lf 10846928735012479320070)) (node (lf 58829174317131) (lf 1026919677798563892) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 1035953265735155812) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456905) (lf 98959939239947) (lf 765688907164893196) (lf 11879456905)) (node (lf 7449468971) (lf 810733698726395932) (lf 7449468971) (lf 7449468971)) (node (lf 5436465229) (lf 1026920777310191670) (lf 5436465229) (lf 5436465229)) (node (lf 8121147447) (lf 1103472078591655956) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003801809030) (lf 981890281211904064) (lf 855785094336987158) (lf 819742003801809030)) (node (lf 11437512784544503480342) (lf 7084360466799689891884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401625) (lf 1035951066443415610) (lf 5973401625) (lf 5973401625)) (node (lf 3293463) (lf 134701315047462) (lf 3293463) (lf 3293463))) (node (node (lf 1302683) (lf 1080987065200279648) (lf 936839987327451174) (lf 1302683)) (node (lf 105565935550638) (lf 1026915280154820652) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 1130517869235929162) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 8190984947447971807240) (lf 1204359)) (node (lf 15100780689) (lf 136348770959466) (lf 1071950177185087530) (lf 15100780689)) (node (lf 15235375299) (lf 8486322028001467220020) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 9150666041026793046100) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 972878683709308936) (lf 112710479126669)) (node (lf 12416589961) (lf 8855355973274968883224) (lf 1071978764487606342) (lf 12416589961)) (node (lf 44535388872717) (lf 1035926877456089140) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 1103463281693196296) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29138736029715) (lf 1080962875944468532) (lf 828744804740546580) (lf 29138736029715)) (node (lf 62126769446929) (lf 954848888547131420) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167571) (lf 1035927978309894198) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 134702523662358) (lf 2056429) (lf 2056429))) (node (node (lf 119307280490633) (lf 112159515197516) (lf 747682205236772890) (lf 119307280490633)) (node (lf 106115288719513) (lf 864785690750566444) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354006204568) (lf 954868679890862144) (lf 136354006204568) (lf 136354006204568)) (node (lf 3195179) (lf 1130525563669954602) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 7453160220494521352200) (lf 4630618117)) (node (lf 11476967587) (lf 6641602569237720039448) (lf 936853188446388286) (lf 11476967587)) (node (lf 1026932878448541828) (lf 98964502691892) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1080990361923141718) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723245044590002182) (lf 1035913683047514123) (lf 936823494653034504) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 8855419023669752184856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1026920777309962294) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 134699301781512) (lf 974899) (lf 974899))) (node (node (lf 117108257235077) (lf 100064887291958) (lf 882806691967041556) (lf 117108257235077)) (node (lf 12953460881) (lf 9150503880653881835548) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 105561572507706) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 1130511268944838682) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 123154362794070) (lf 765702101304426532) (lf 85232590957989897410068490)) (node (lf 4228341803) (lf 8412580083304722071596) (lf 4228341803) (lf 4228341803)) (node (lf 14832853205) (lf 981890280339488832) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 134704134553680) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 136348770959367) (lf 6493992579054663139336) (lf 319495)) (node (lf 125906229436579) (lf 8043591147639215128600) (lf 972888582535184458) (lf 125906229436579)) (node (lf 5973352517) (lf 9150503893848021368884) (lf 5973352517) (lf 5973352517)) (node (lf 991335) (lf 1080983765792981082) (lf 991335) (lf 991335))) (node (node (lf 1187857) (lf 1026915279751708683) (lf 6272568601973985820684) (lf 1187857)) (node (lf 792728653582860428) (lf 774704901707366428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 864791192469504054) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130496974353940492) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 9060565050) (lf 8781650059574266019860) (lf 47832447000599)) (node (lf 101716973740197) (lf 1026906485403975708) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 126450683002938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 137999715713060) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1035947770391609434) (lf 882806693175001126) (lf 86322065875085)) (node (lf 35738356244511) (lf 1035922479141011500) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451359) (lf 1080969472141819968) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440973) (lf 1103496271069052996) (lf 3440973) (lf 3440973)))) (node (node (node (lf 614411) (lf 83568655269899) (lf 6494019600652427411464) (lf 614411)) (node (lf 88859811120685952352403462) (lf 981868287690752024) (lf 7969903271426765963326) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1116991671688151092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 125352782151780) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14027202705) (lf 918833285130780683) (lf 7674638245168773726220) (lf 14027202705)) (node (lf 11879702699) (lf 810733700605444124) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 8412697182392592056374) (lf 7583965261) (lf 7583965261)) (node (lf 7986798679) (lf 1130500273425743892) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 1035933476740448320) (lf 972878684648833046) (lf 48929945346069)) (node (lf 105015777091735) (lf 8264952087519248678956) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 1035953265466703930) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522841) (lf 1130522264866586662) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 123154631475296) (lf 8781559997477323096102) (lf 10671579287)) (node (lf 105015575691422) (lf 1035922479409578028) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556818512) (lf 1080976069211586636) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391835) (lf 1130525566220091472) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 5460866824533992112136) (lf 548869)) (node (lf 14966841503) (lf 125353654730852) (lf 7010555475006696325162) (lf 14966841503)) (node (lf 12953575601) (lf 1116987273641803820) (lf 12953575601) (lf 12953575601)) (node (lf 123710025179345) (lf 1117009263874195540) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 1026904286984699928) (lf 7674611221371986198536) (lf 1155085)) (node (lf 15503646887) (lf 1080947480969297944) (lf 8781650082664010203198) (lf 15503646887)) (node (lf 120410416455883) (lf 981883683269722164) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 1117019159479009382) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 98961818288139) (lf 936849886958714892) (lf 10134659219)) (node (lf 12819226795) (lf 810733701947621404) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 1008906379203444790) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 137998641971220) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 105562445430848) (lf 8191210135125922136086) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 9150395803058917769260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 126450951569466) (lf 6510288921) (lf 6510288921)) (node (lf 3326235) (lf 1130500274902138922) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3162479) (lf 666607516339306504) (lf 1597579)) (node (lf 864778000343957648) (lf 131950724497520) (lf 7453340386469849055280) (lf 864778000343957648)) (node (lf 6778691653) (lf 864790088797077556) (lf 6778691653) (lf 6778691653)) (node (lf 15504007331) (lf 119853881704534) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 85765799510027) (lf 7453340364479616499720) (lf 7526974222789667537028)) (node (lf 101166882275464) (lf 9150539907251877609496) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920055308) (lf 1116991671688314932) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7583965233) (lf 1103472077786349576) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801187861) (lf 864791193341919286) (lf 7010456383720266088468) (lf 46732801187861)) (node (lf 11216124835161333661712) (lf 85769020981276) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916691) (lf 1116992771602710582) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968348) (lf 1130514567211335702) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 119309428007049) (lf 1008922873824018516) (lf 882806692369694746) (lf 119309428007049)) (node (lf 12953526453) (lf 1008900880973905964) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275530) (lf 954868682575216704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 138000521019440) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 6272586614173472079880) (lf 11074084997)) (node (lf 15235080355) (lf 8043555118842196099096) (lf 909834889216999492) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135255904018658) (lf 8412724223781565628506) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1695889) (lf 819749699509993516) (lf 7969903241739952013320) (lf 1695889)) (node (lf 1417261) (lf 8486529178191163850776) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 100064014319670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 1103500665089097736) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 5771837451) (lf 855765297758978068) (lf 117110136283269)) (node (lf 3691421747) (lf 9150539909450900865052) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1080976068271767610) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 1130525562596212762) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 126453166162006) (lf 7969786163542802956324) (lf 8043492070650799079562)) (node (lf 483381) (lf 864785694911365164) (lf 483381) (lf 483381)) (node (lf 15101304989) (lf 8486529200181396406336) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 138004682702958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 810731504870522904) (lf 8191093033839028895752) (lf 1122313)) (node (lf 15369412773) (lf 8855247886883911794712) (lf 999917876880851032) (lf 15369412773)) (node (lf 565257) (lf 8486457135990288580660) (lf 565257) (lf 565257)) (node (lf 61030076604459) (lf 1026943868799320160) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 94567328989228) (lf 7010501415318493364236) (lf 5435957257)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 918834386655871030) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 134699570216972) (lf 2007269) (lf 2007269))) (node (node (lf 87421443301523) (lf 136347495383051) (lf 6493992586751244533782) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 1116978477548781596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 1026940568519524410) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 1130534359360454692) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 119856096591962) (lf 999900283486847014) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 8486484153190006341676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 8265123241897275113548) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391829) (lf 138002265882694) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 6272523563778688778248) (lf 77978150488493595035746308)) (node (lf 12953313433) (lf 1080990363735162982) (lf 936849888971980842) (lf 12953313433)) (node (lf 4765294659) (lf 1116987274044571692) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 8486529211176512684116) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217805837) (lf 1035911486507892760) (lf 792708305905909768) (lf 42334217805837)) (node (lf 11208532105) (lf 864774697110732824) (lf 7969930296323065118788) (lf 11208532105)) (node (lf 981897982156300426) (lf 8855446060660679245876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507192058063) (lf 1117019159881777254) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 7453340366678639755276) (lf 10403111059)) (node (lf 16040583343) (lf 819740897981153308) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 8486529194683838267446) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905775325369) (lf 1130525562193559572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877015) (lf 1008918476045942860) (lf 7969903249436533407766) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 8043600165833586163756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 131948912394298) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 1130511270018580522) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 8781316786604770230280) (lf 7158066364012550996100)) (node (lf 1008911880251703440) (lf 6715317487938654404632) (lf 7969876242132420296752) (lf 1008911880251703440)) (node (lf 125908377182403) (lf 981883680853540916) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 1026943867054456918) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 954848892238331932) (lf 8781505937789120135176) (lf 139275)) (node (lf 58827831877675) (lf 1026904284635775000) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 1116991672091082804) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057660081) (lf 1130496974085505032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108257235091) (lf 1035927978913873974) (lf 828753600833699860) (lf 117108257235091)) (node (lf 16174686383) (lf 7822284264148849655836) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 981890277923356730) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 1130534358420930582) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50029725442067) (lf 1035944469373550603) (lf 999900282681540634) (lf 50029725442067)) (node (lf 16711622837) (lf 1080958476085575724) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 1035933474257289280) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522869) (lf 1130525564072607792) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 7231817306008113594376) (lf 13221601413)) (node (lf 1351717) (lf 774702707247513624) (lf 1071964475802632260) (lf 1351717)) (node (lf 4765294601) (lf 8855301945472603127860) (lf 4765294601) (lf 4765294601)) (node (lf 135255904018598) (lf 1026940570264436826) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1302663) (lf 864785695783780396) (lf 8191327221019652587528) (lf 1302663)) (node (lf 24741897609229) (lf 8855473066865280729112) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8043645207327418089526) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130534357481406472) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 119856096297018) (lf 8781505944386189901844) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 8412724189696705167388) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 1026937269984591930) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 1130496975964553252) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 9060728918) (lf 972867685371658276) (lf 1286173)) (node (lf 532525) (lf 8265096202707324796972) (lf 532525) (lf 532525)) (node (lf 1826911) (lf 1035933474525855808) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 1130517868430622782) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268778629) (lf 83572212318232) (lf 7231871349203642138632) (lf 10268778629)) (node (lf 125906229436549) (lf 7084369463003828371480) (lf 7674728344649111994430) (lf 125906229436549)) (node (lf 729097) (lf 954862085505450036) (lf 729097) (lf 729097)) (node (lf 1630361895557480490) (lf 9150666047623862812768) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 94567329153068) (lf 8781397853597086302220) (lf 11879456909)) (node (lf 7449485359) (lf 8855211860285916020764) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 954863185017077814) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 1130525561656688652) (lf 8523817079) (lf 8523817079))) (node (node (lf 6715326495144419672198) (lf 918839886428602432) (lf 828755799991205910) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1116978477951549468) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1117012562409111610) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 138001058676774) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 1035951066443415563) (lf 8781505954281794551846) (lf 4228112407)) (node (lf 106115691372719) (lf 8855446056262632734764) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 9150611993433217990732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539285) (lf 138003608223814) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 7453115184498247565320) (lf 1335429)) (node (lf 12953297049) (lf 126452293746699) (lf 7969849217236121141290) (lf 12953297049)) (node (lf 14161584323) (lf 7822239241346715402292) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 8855473099850629562452) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136398098442) (lf 1116976279800709144) (lf 101164197134344) (lf 81000834017453136398098442)) (node (lf 12416589989) (lf 864774699795087384) (lf 972891874627551302) (lf 12416589989)) (node (lf 44535388921925) (lf 8855464075059188760628) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 1117024657439916144) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 1035926877187244043) (lf 972854491232124940) (lf 14161240211)) (node (lf 35737416605713) (lf 9150404801462079504412) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080987069898670224) (lf 1026920779055136822) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1121531563521802424) (lf 1130494776001740822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393365) (lf 1080976069815566412) (lf 7010501423015074758682) (lf 12416393365)) (node (lf 101717107974297) (lf 8855256905078282829868) (lf 101717107974297) (lf 101717107974297)) (node (lf 136354476007636) (lf 131949851967546) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 1130517867088445482) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 7010438362724686807048) (lf 2483101701)) (node (lf 2885984291) (lf 8855139800492854706200) (lf 8191327243009885143088) (lf 2885984291)) (node (lf 125908377182341) (lf 98963160514612) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 1080989262411497558) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385055) (lf 1008892087766876188) (lf 7969876220142187741192) (lf 385055)) (node (lf 90068884478223274941366282) (lf 8412697165899917639704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 100061329965110) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507124760752) (lf 1130507969201946632) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 99516339658901) (lf 100062672109579) (lf 7010555462912068419604) (lf 99516339658901)) (node (lf 106114751766673) (lf 9150449837458353291292) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544182333624451366932) (lf 105560230330426) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 1130500273828397082) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 116557561708628) (lf 8191327230915257237530) (lf 85231410240267290920763402)) (node (lf 136902151184537) (lf 7822284272944942678060) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224362949183415074970) (lf 8412697187890150195264) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522871) (lf 16443179078) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3473791) (lf 7969687068957837836296) (lf 1105927)) (node (lf 12148056227) (lf 7527082313574408159256) (lf 122058139484230) (lf 12148056227)) (node (lf 729159) (lf 8412634130898297126964) (lf 729159) (lf 729159)) (node (lf 843877) (lf 1080983764853407834) (lf 843877) (lf 843877))) (node (node (lf 1695903) (lf 94567328825388) (lf 666609715362562060) (lf 1695903)) (node (lf 95119232770189) (lf 9150666008041444212760) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 864791191127326774) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130493675819008012) (lf 2056419) (lf 2056419))) (node (node (lf 30238247673875) (lf 126450682773515) (lf 972858889278636052) (lf 30238247673875)) (node (lf 819754100241744018) (lf 8486529180390187106332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641470535) (lf 116556688949306) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 1130507971080994852) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 1026940571136852058) (lf 8781415882289246978086) (lf 10537361557)) (node (lf 368669) (lf 981879282807259180) (lf 368669) (lf 368669)) (node (lf 69825498701911) (lf 1116998268758081600) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342667) (lf 134703328313412) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 954846692946640920) (lf 7969741112153366380552) (lf 106507)) (node (lf 10847144907794593103878) (lf 819738703521300504) (lf 936853181466984510) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 1035926877187522612) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 8855473108646722584676) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940553) (lf 98965375107124) (lf 7969759128750899150860) (lf 14026940553)) (node (lf 4228243495) (lf 7084360458003596869660) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 1116992771199778870) (lf 6510223439) (lf 6510223439)) (node (lf 8523800679) (lf 1130494775867523092) (lf 8523800679) (lf 8523800679))) (node (node (lf 819742003734659206) (lf 1026926277485690944) (lf 882806692101259286) (lf 819742003734659206)) (node (lf 101717107957927) (lf 7822230229749414133804) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 123152416636986) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 137999849930790) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 1117015861950873696) (lf 972868784883286054) (lf 1302679)) (node (lf 105565935550622) (lf 8855464070661142249516) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018385) (lf 1035940072937799756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490135) (lf 1130522267282505802) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 5534689829625983565832) (lf 1335431)) (node (lf 15101075613) (lf 9060728938) (lf 8191327239711350259754) (lf 15101075613)) (node (lf 1017928978064244931) (lf 819754095341912116) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504023779) (lf 1080980467258097748) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 810733703893778460) (lf 999900281473581064) (lf 95118293049477)) (node (lf 828759099600830600) (lf 954846689658306584) (lf 8191327257303536304202) (lf 828759099600830600)) (node (lf 1495239061920104516) (lf 8855473082258443518004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 1130484879457419272) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1116991672695062580) (lf 7010438369321756573716) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 85767678803996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 1116992771199942710) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 138001058545686) (lf 2056413) (lf 2056413))) (node (node (lf 119309428007061) (lf 116557292945492) (lf 8191102050933888303130) (lf 119309428007061)) (node (lf 136902151184567) (lf 918828887084318764) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007576) (lf 8265096213702441074752) (lf 136354476007576) (lf 136354476007576)) (node (lf 3244331) (lf 1130534359763107882) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 7674521149379438624776) (lf 2483200005)) (node (lf 12013838499) (lf 774702702684110872) (lf 972881985465417790) (lf 12013838499)) (node (lf 1026937276495052932) (lf 7527136372163099492404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 126452293746774) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187979) (lf 1035913685531148316) (lf 972852292208869384) (lf 1187979)) (node (lf 783720904639398026) (lf 8412724187497681911832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1035927976698921014) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 137997836664840) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 105557411708939) (lf 101165002440724) (lf 117110136316053)) (node (lf 16174817457) (lf 954848888681562140) (lf 16174817457) (lf 16174817457)) (node (lf 121510599237829) (lf 981896874993221690) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 137999044624410) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 123154631229526) (lf 7969759141945038684196) (lf 87421711769747)) (node (lf 4228341787) (lf 8486367059599694495788) (lf 4228341787) (lf 4228341787)) (node (lf 14832853197) (lf 8412724209487914467392) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 138002669437008) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 702645113813434392) (lf 7010501413119470108680) (lf 581639)) (node (lf 12148121765) (lf 8264952076524132401176) (lf 999910180299456586) (lf 12148121765)) (node (lf 663621) (lf 918833288486420532) (lf 663621) (lf 663621)) (node (lf 8121098341) (lf 1117012562812010586) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 1026915282369413164) (lf 6493929530858903093260) (lf 1140957193)) (node (lf 1062946280693907620) (lf 7084324429206577840156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 918834385313693750) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1103478675124649996) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 7114014731) (lf 828747003898052630) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 1035913683316555804) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 7114244154) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 1130514568150859812) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 119856096428122) (lf 101166210400294) (lf 10537312397)) (node (lf 69823350956091) (lf 1080958476085805100) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 1116998269160849472) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457357) (lf 1130517868833275972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 83572212547608) (lf 828755799051681800) (lf 1155211)) (node (lf 12282290339) (lf 1008889885857628184) (lf 7969930293024530235454) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 98964502921268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 9150666049822886068324) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 954862086109429812) (lf 7969786150348663422988) (lf 1204243)) (node (lf 11879702695) (lf 8043591149838238384156) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 8486484158687564480566) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 138001058529300) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 105560230330379) (lf 999900282413105174) (lf 48929945346057)) (node (lf 135802505339063) (lf 8412526040109193527340) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 125351439925306) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 1130525563401519142) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 1035953265466703883) (lf 8191327237512327004198) (lf 12819095707)) (node (lf 1581121) (lf 8855473077860397006892) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 981901273039814740) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440987) (lf 1130534362313244752) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286739) (lf 3342687) (lf 5534653800828964536328) (lf 286739)) (node (lf 10671595673) (lf 126450951569419) (lf 792726997603581994) (lf 10671595673)) (node (lf 12953526449) (lf 94566456573996) (lf 12953526449) (lf 12953526449)) (node (lf 15101321433) (lf 8265123246295321624660) (lf 15101321433) (lf 15101321433))) (node (node (lf 24740957921293) (lf 1026904287253135384) (lf 8191120055436793167880) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 1116976278525132824) (lf 936856480001867844) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8412724202890844700724) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 126452293779558) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403094675) (lf 98965375336500) (lf 972878683977744396) (lf 10403094675)) (node (lf 16040452267) (lf 8855247889082935050268) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 8855446061760190873654) (lf 132506252353743) (lf 132506252353743)) (node (lf 136356019617974) (lf 1130514567077117972) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 101715094462613) (lf 954875280517398604) (lf 936831191234428950) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 810742499382820908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1080990361923141690) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 138001058709546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3244399) (lf 7674512142180183867400) (lf 1335443)) (node (lf 1008893188419813520) (lf 136348771008632) (lf 7969849220534656024624) (lf 1008893188419813520)) (node (lf 55531042086981) (lf 918833285130829876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1080983764853276758) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 85771235573788) (lf 7674701293364533772296) (lf 7527046280383705464964)) (node (lf 101166882259080) (lf 954846692342661144) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 98964503085108) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107217) (lf 1130493675550572552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 954863185621057590) (lf 6272631656766815633428) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 1080949679992553500) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 918839882200645690) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 1130517865746268182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7969822186296669536392) (lf 1008922874092453972) (lf 101165405093914) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 1026915279751823404) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275482) (lf 981890277923536960) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 1130514568956166192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 6493947543058389352456) (lf 13221568645)) (node (lf 12013887651) (lf 8264916047727113371672) (lf 936856486981271620) (lf 12013887651)) (node (lf 5436399685) (lf 8412580087702768582708) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720846502) (lf 8855446081551400173658) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 94561892663303) (lf 8191264170624869285896) (lf 1302667)) (node (lf 26941055131685) (lf 8855464059666025971736) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 7527136373262611120182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1130522262853320712) (lf 2007267) (lf 2007267))) (node (node (lf 6641530511650192507012) (lf 9328836666) (lf 7453340371076686266388) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 954848891365916700) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 1117004865827602490) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 1130534358689366042) (lf 3383707) (lf 3383707))) (node (node (lf 981871590655615114) (lf 131950455947350) (lf 972878685588357156) (lf 981871590655615114)) (node (lf 483373) (lf 8043699245025388494892) (lf 483373) (lf 483373)) (node (lf 14832804045) (lf 1026926275271098432) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 1130511271360757822) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677795333) (lf 810731505138958360) (lf 6272640657369000624136) (lf 1677795333)) (node (lf 15369281669) (lf 9150395792063801491480) (lf 1071975470918910040) (lf 15369281669)) (node (lf 729169) (lf 954862084163272756) (lf 729169) (lf 729169)) (node (lf 1630363545429098570) (lf 1035951066711900256) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 1080958476085461003) (lf 738667309400621068) (lf 5436219409)) (node (lf 3288719403) (lf 8412490002516081475612) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 918834387998048310) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 137998105100300) (lf 2007253) (lf 2007253))) (node (node (lf 100615582834835) (lf 136348770959418) (lf 828753600967917590) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 85770363551772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 1035947767908483130) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 1130496976098770982) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 1071957877524906022) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 9150566939844758159404) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160269373646) (lf 981896877409255500) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424597) (lf 134704133701702) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 6493884492663606050824) (lf 1106053)) (node (lf 15100797081) (lf 1117019159478976523) (lf 972878685991010346) (lf 15100797081)) (node (lf 5033730115) (lf 819754092120686644) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 8855464092651374805076) (lf 15101305041) (lf 15101305041))) (node (node (lf 80999653353768227677749252) (lf 1080947482513244184) (lf 7453277314084833198088) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 8412580072309605793816) (lf 8191291225207982391364) (lf 12416589991)) (node (lf 981896882577490058) (lf 9150593965840568942644) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192058031) (lf 1117024657037197418) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 1026919677798285323) (lf 7674728317161321299980) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 7084369465202851627036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670284) (lf 1026920777712959542) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905708437720) (lf 1130534358286712852) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119307280507017) (lf 1026932871938015243) (lf 7969930271034297679894) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 8412535047308448284716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 136347495776314) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211559) (lf 134701583482922) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3482023) (lf 5682272789415183171592) (lf 1089541)) (node (lf 1008911880117485712) (lf 702645108646051864) (lf 936845484885590064) (lf 1008911880117485712)) (node (lf 125908377247941) (lf 1008905279020417076) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 1035951066443415638) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 253969) (lf 85770967367708) (lf 882780298453483528) (lf 253969)) (node (lf 58827831894059) (lf 1116976278525362200) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871749) (lf 864791188308705334) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990160) (lf 1130500272620437512) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 99516339626131) (lf 1035927976698888203) (lf 7674593213570546450452) (lf 99516339626131)) (node (lf 132504104607919) (lf 8265006121918684200988) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1008911876090232890) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 1130493676758532122) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1080980468130512980) (lf 855768596293861402) (lf 50031738724379)) (node (lf 136901614280857) (lf 1116987273641410604) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675210) (lf 1080969471202082880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359031) (lf 1130534360165761072) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 693629114103578632) (lf 11074183301)) (node (lf 55528894341157) (lf 6715425574329711493144) (lf 111063023042630) (lf 55528894341157)) (node (lf 5973352519) (lf 9150449850652492824628) (lf 5973352519) (lf 5973352519)) (node (lf 1108016365720846502) (lf 1035947768177016922) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 918828887084204043) (lf 8781650052977196253192) (lf 1433735)) (node (lf 26941055082509) (lf 9150620972045170425880) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8265006136212335362102) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130485979237498892) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 123154631229498) (lf 882786895523250196) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8486511165991677591580) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1035944469373550650) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 1103478676735262756) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 8456421387) (lf 828755801064947750) (lf 15944730714125)) (node (lf 532509) (lf 8412670155297269645356) (lf 532509) (lf 532509)) (node (lf 53332690034775) (lf 8855473088855513284672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 1130522266477199422) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10268844169) (lf 864774700399067160) (lf 747672309632122888) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 7822239225953552613400) (lf 7969876249829001691198) (lf 8412526040113556504708)) (node (lf 1663051) (lf 981883680853770292) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1080987064327864416) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 819754097288069172) (lf 828755799320117260) (lf 14026940557)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 1071978771065200842) (lf 981884780365398070) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121147495) (lf 1130534357749841932) (lf 8121147495) (lf 8121147495))) (node (node (lf 711652314142883974) (lf 105562176667712) (lf 8191120063133374562326) (lf 711652314142883974)) (node (lf 11437260579116744491030) (lf 6715425585324827770924) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348761) (lf 119855223881786) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 1130507971215212582) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 123154631311456) (lf 7969876236634862157862) (lf 6375596055)) (node (lf 106115691372703) (lf 1008900882987483180) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269275294) (lf 1026932873683042380) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359063) (lf 134706147213382) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 7674476113383164837896) (lf 1597573)) (node (lf 15100780697) (lf 126453166358630) (lf 8781505956480817807402) (lf 15100780697)) (node (lf 15235326147) (lf 819754093999734836) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 9150621005030519259220) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136196747268) (lf 83571944439832) (lf 909828288926007304) (lf 81000834017453136196747268)) (node (lf 11879620745) (lf 8043699234030272217112) (lf 999913472794427462) (lf 11879620745)) (node (lf 44535388921869) (lf 9150611980239078457396) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436039342) (lf 1103458883646619656) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7748434236364146507923) (lf 98963160465419) (lf 8191327223218675843084) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 819740902544556060) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898653840) (lf 1035927976967716918) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905573990584) (lf 1130496975025029142) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14563877013) (lf 1080976068271767563) (lf 828753601236353050) (lf 14563877013)) (node (lf 136901614297269) (lf 9150404810258172526636) (lf 136901614297269) (lf 136901614297269)) (node (lf 123159866671256) (lf 136347898544186) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326247) (lf 1103500667370799146) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 7231799291609604079624) (lf 1409392645)) (node (lf 2886000675) (lf 9150287705672744402968) (lf 882809992917844030) (lf 2886000675)) (node (lf 1026937276964839618) (lf 1080962874132086836) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099008066820014244) (lf 1117018059967332438) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647199) (lf 1026906486276390940) (lf 8191237149027105013768) (lf 647199)) (node (lf 90068884532267570048622602) (lf 8486484142194890063896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 981884780365168694) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506990543024) (lf 1103489669972656136) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117108525703317) (lf 100064887128118) (lf 7674638249566820237332) (lf 117108525703317)) (node (lf 132504104607917) (lf 864776898818342940) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257522401300) (lf 1080969471201902650) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 138001058578458) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 119855827861590) (lf 828755800930730020) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 864785692227010604) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 8486484164185122619456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162431) (lf 16845832262) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3506559) (lf 8191047997842755108872) (lf 73735)) (node (lf 15369281699) (lf 7822230218754297856024) (lf 130854232637510) (lf 15369281699)) (node (lf 5973270537) (lf 8486421107193269551156) (lf 5973270537) (lf 5973270537)) (node (lf 8121098343) (lf 119855224012890) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695919) (lf 981879286095626284) (lf 7969660049559096819724) (lf 1695919)) (node (lf 97318390243469) (lf 1116976278928293912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8855301946572114755638) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1130494775330652172) (lf 2056403) (lf 2056403))) (node (node (lf 30238650343447) (lf 126453166161978) (lf 999880487445512212) (lf 30238650343447)) (node (lf 1482805) (lf 8855464061865049227292) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 119852807929914) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 1103489671851704356) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 1035947770123173978) (lf 828759099599880230) (lf 10537361549)) (node (lf 1564735) (lf 1008900880974135340) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 105561572851776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375437) (lf 138001863196740) (lf 3375437) (lf 3375437)))) (node (node (node (lf 221195) (lf 954846693215076376) (lf 8191102041038283653128) (lf 221195)) (node (lf 10847144912192639614982) (lf 864774695634288664) (lf 972881979022819390) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 98963160743988) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 9150621013826612281444) (lf 15906676909) (lf 15906676909))) (node (node (lf 1450129) (lf 864790088797028363) (lf 7010555458514021908492) (lf 1450129)) (node (lf 7449468967) (lf 7527082315773431414812) (lf 7449468967) (lf 7449468967)) (node (lf 7583965263) (lf 100064014549046) (lf 7583965263) (lf 7583965263)) (node (lf 8523800663) (lf 1130496974890811412) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 1035933476472012864) (lf 101165136658454) (lf 1253401)) (node (lf 101717107957911) (lf 810742496698466348) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1117015860944044090) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 1130514568285077542) (lf 3408153) (lf 3408153))) (node (node (lf 1564831) (lf 1117015860944044043) (lf 999890383050162214) (lf 1564831)) (node (lf 105565935485086) (lf 9150611975841031946284) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457315920) (lf 1117004865827848268) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178841) (lf 1130525565817438282) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3441003) (lf 828743704423596040) (lf 1597575)) (node (lf 12953264273) (lf 8456585227) (lf 101166881488944) (lf 12953264273)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1008926169741606998) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 810733698323546123) (lf 1071957875511640072) (lf 112711552835717)) (node (lf 101166882275492) (lf 8265096191712208519192) (lf 8781650096957661364312) (lf 101166882275492)) (node (lf 12248998395249496195084) (lf 9150620987438333214772) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211025) (lf 1103464381204840456) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 1116991671687872523) (lf 675621312663830548) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 981870486714007580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 100064014712886) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 1130507970141470742) (lf 2007277) (lf 2007277))) (node (node (lf 12416393353) (lf 116554004594699) (lf 8781397861293667696666) (lf 12416393353)) (node (lf 12416639129) (lf 954857684640153644) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454554264) (lf 8412670166292385923136) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260715) (lf 138001058758704) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 7969669054559328321544) (lf 4630683653)) (node (lf 15235063971) (lf 7084324427007554584600) (lf 999903583229689918) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 7822284277342989189172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 1117024657037197398) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187975) (lf 1116978478555529244) (lf 999873890375745544) (lf 1187975)) (node (lf 95669055742090) (lf 8855446045267516456984) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886822541) (lf 100062672142390) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1130514566271811592) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 105562444922938) (lf 936849887495585812) (lf 99516339626117)) (node (lf 16174686353) (lf 8412670146501176623132) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237781) (lf 1008918473160097850) (lf 121510599237781) (lf 121510599237781)) (node (lf 3416479) (lf 1130514567479771162) (lf 3416479) (lf 3416479))) (node (node (lf 120407194837147) (lf 125353386082390) (lf 8781415881189735350308) (lf 120407194837147)) (node (lf 3959775259) (lf 864785693569187884) (lf 3959775259) (lf 3959775259)) (node (lf 14832853149) (lf 8486511185782886891584) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 134704671424600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 702645106632753163) (lf 738665110377365512) (lf 1122439)) (node (lf 11611185285) (lf 8412526029114077249560) (lf 972891881070067792) (lf 11611185285)) (node (lf 5436383241) (lf 954862082821095476) (lf 5436383241) (lf 5436383241)) (node (lf 925797) (lf 8486529217773582450784) (lf 925797) (lf 925797))) (node (node (lf 3288473613) (lf 1035922479140667403) (lf 828744804203675660) (lf 3288473613)) (node (lf 1062946280693907596) (lf 7822194192156302082076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 8043699250522946633782) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1130500272888872972) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 9329000506) (lf 7010456384819777716246) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8855473069064303984668) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 136347495612474) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 1130517866685792292) (lf 3244303) (lf 3244303))) (node (node (lf 14832345237) (lf 1080983766665396314) (lf 909828290939273254) (lf 14832345237)) (node (lf 69823350956087) (lf 94566456410156) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 8486457149184428113996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490125) (lf 1103500669115629636) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 981868287690473483) (lf 7010528434717234380808) (lf 1269899)) (node (lf 15503515811) (lf 1026904284635545624) (lf 8191291221909447508030) (lf 15503515811)) (node (lf 99740291233317385855918090) (lf 8265123228703135580212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1080989263351119972) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 954862082686615563) (lf 882806691430170636) (lf 1543675923)) (node (lf 12819243183) (lf 8264952078723155656732) (lf 12819243183) (lf 12819243183)) (node (lf 7584096337) (lf 981884781439172662) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 1130507970007253012) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 105562445267008) (lf 1071957876451164182) (lf 48929945329673)) (node (lf 101717107859607) (lf 8486313016404165951532) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1080989262411497530) (lf 5973385241) (lf 5973385241)) (node (lf 3244315) (lf 1103512761730449446) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 1080989262411497483) (lf 8781623047872106397734) (lf 14966579355)) (node (lf 4362592305) (lf 9150620983040286703660) (lf 4362592305) (lf 4362592305)) (node (lf 193520556769360) (lf 1008922871206690900) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473755) (lf 1130525566756962392) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p38954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c9b683f706120fcc6038bb1016606ac1fa86d90d9a3cb41c5937907420e4c1cf851f181a2e1c52686f1255a0d1c95a883b109e20c29b6c2050402400c7968ff10aae2f7a9b5c08126d52f5e9b683fd17ae07dc059871900f24dec801938705ca0c2417f8f811f5e016c9be538787fa0fec1b583811f02016c11b82ef04e61e3439787a3080a3ebc9c3831ca6f701e49b683fd17ae07dc059935326f60fec1b583811f02016c11b82ef04e61e4439b875f017610149c3c0db00c23ebc06f80e31dde3b349c2c04127070624038537ba6a61c6406480d705ca0c2417f93671f023ebc7a3805b26c6168c9ad80df26f63fe29c0c4ab09194db69b68bd6a6f712347fe84ab1ddd2f5e0fb871917ae400c9bd83f726ff035c2f85379a6f24ca607e810326514dee5eb90031e5a0164059871907fa4dec17282ff060a3ebc7ce807926fb4d6c9638ffca6f707dc9be52ed81064bb25ebcf2d00b207dc059871926a6175c5eb807b0b463d1c03f81cb26d603f47ce937907fa4dec9bec3fb07323f129bdc07f0e32071c05982e505fe3ebc9b180df03ae3bba9bcc05907e60fdc1b582e50612058c7c093778ee608dc13993758e7a1e525ebc5d30bae07dc38c8ff901064dac7ce8bd717420efc7a381c7039600a4248937381ae08741fb537190a22076425881ca6df1e5405d873d0ec54db65ec83f2a6cf1c649b3536b860a0afa9b4d2c7200502ce0598f4703ce3cb47e2935986f64d1620183f28167079405980af0e3201fc0e381d5039a075c7878eef006e023c3a987330f4a079405a80af268a0fdc1fe8405063a3eba9a5c23704e54d160f287190192035c9b48ae38be2400a0d5c719268a0fcc1fe934f26a24d6406480d301ae0b9418482ff060a3e047d78f9d00b608dc03c934b015e0c743d1872f0f320acc9b490030bda4dac7a381b103560874571536b8e3208740e353698e3207bc0f58f2d1e8e4d9e08681caa6970ff438c935b1ffa4b1c801935326c6037c0718eef1d9a4d2c0519365842a01c29b1c31d26c302ec9afc7a326bb211c3ad535b81ce0c743d1872f0eb602ec2688ff0a6b34d149abc1f707f54d5602480a2a6a713747f85351819a033c1fd534f8182030c1fd5345a68a1b3436283a10e214d362a0814ca6971c6c36a86c5008a011c31a534981d201c29a2c71b0daa1b1431893490cb6198c38d934b1d9a0a5c9a286b117f94d2e22c8ff0a6931b54362871b0c624d145ff871b0cb230243588297268f3fc422c8ecca68b1b5436682850c8d4ca63a28f4697d7099497f47458e321cfe03f81ca87eb1cfc1fa8bf70e8a0de47e24bd986f63f123a2c6d50d9a191c32d8bf087eb1d141fa90030c0e4ca439f43f58e322f8c1fa8bf88e8b1c645f18bf917d6174c80182050e8a035c2f643f58bae2f621f9c3f501a60fca39fc8dd174e4d1418486d50d9a1cfc3238bf0a68b0afc1fd8f9d03fa0efc7a3473f971e1c645f18bf907ae1be439588510e7e20cc5d3834917e6186c360851f17b14d0e186869b01aa0fda3dac71b07da0cf43a3c6b10d6e139c34d4745840a1d1c1fd42458e8a1ed2121c243048a1b829a0c6e307661c4299dc3c915cd4cde29987eb0e161d0e3a18842a6334cec426474787ae2fac2e6933717ee2fe4376933d109a1d1c41d9318a67f026c265533d8dda1cb23d5c84b0f554cc63749330a6771d1c41d870aa67303e41155337a6564cd638186e3073a1c42999c6fb0886156a998c34b06c54cbe10283f7265b035c2f75329a6524cae5dd83c3174d4ca638186e3073a1c4a993c6e30e211c3e371870ea64b1bb43855323847a00b2990c7e70a654c7e37c872c8f5f213c3d7531d8bee4c6e3f2884b10154c662c1870aa62f056c1b853158dc60ecc3894835906a1b023f3c8410fcd4c4e08986e08ff3213c3fc47418e821ecc1b853118d821ff44208834a61f156c3f7c7e30683213c3f7432f86820cbc06c530d8dfe15bc0ad855ca6171b5436392ba85770c1415d530986060af2983c6cf0d8e16343874517907e2104406450f8a1e031428b53058aca4c0e28d8530a603004c0148438a5ff1ba41d28360a5fb4bf4864845121794bf6233845521754bee18f92f98f1a4bde42387a28f6f211c3db52f5818a035411352f380be03c40c98070a5e31f1c977c8290ee108fe06580d1005908f611e823f0dc14bb62748490a5d70d7c0a352e980be03e496e52e781e207d40c48224a5cb1abc35b83010a5713b406c410b821614aa971c5c3098d1c563808714a5c3133c28145fb8ba617ea96fc0f100be4b760d08070a5b7168496392caa5b3065c2cf52d78b86132a117c0bf019a08aa114c22f018208a296ac6790e491c5e3718716a5a7139428a52d181ee0d0a967c60f0e494b363008724a5973afc2d18ecaa5931ba41328636a58307e411386030e4917ae04184132581179e2f580d50bcd4b1e0fc92c58c1213942f652c380be03d403852c1894e138c24452bf84da096c01652bd8de6161c38552bb8b961c9295cc6d70d9219e495bc5c30e494ad630c86c0a5671cac958c83b255f213c42652ad8de215d438552ab8da21b241d185930e254aa6379870aa54f148c292802ca50b4a1493c864123d54a961208303050d4a8e2e7851f0b4936a62b885831b5133c62b8858319e14a866d8856b1b8137a627d84ff1bd1) (ReplayFast.packedGroup 6 0x4ec406981e503fa3cd403b80bb0ebe1cdc3c8863d04ea08c411b82c31f094ec69b9807d104a3da405993df27c23e149f180d727ca4ec49ec53e5846e0bdc02d93e527cf09d43208fa4a7cb4d9c79a93d705ee016c3c887370ebe02ec0f593cb1f594f8e4128f6901664dcc9f08f85046e01f49ef93d705ee016c38c86d90daa1b341fb83fb07320dac9a880eb071609cc06c93670f223cd439b875f017607ac7d684e90c9e3e947d386410cca36140d88e4ea7c301f436c86cd060a0afc16a83f707f60b0c1cc8015003a03ac1c5938305394f7e03b80791e6a3e143a2830527bb009c16153d9a7ae0bdc02d80bb0ebe1cdc3c893dd06d60fec1828f85046e4f629eec05b04e64d2c1188f85060a0b0a9e9c36b27a54ec69d293b0a7b708742f653d98c7a09d29b9d37327a70fcc2018f9ea79f011c0385373904a02cc36a86cd03ee191c9e78fa91ed24e549b58f85046e0bdc02d836b04e61e4439b875f0f1e1ccc3e68edf00ea4f5c38c86d90d9a4dcc05d80db01ba3abc96393d31f5a0e2c78c839f07320a641168f510c220b3431e8fab0aa22f6a9ebc4df1f494f4e9b38f3500c24e549b58f851dbe01d438c92c701f23eb427080bb01ba3abc0c493d127a60fb49eac0d9004205ba9e9d3670e3a4b9c0f192f380864bca9e8c4e109c63e9c7d286650822168c24053738e324dcc9b38f3503d64b1c7d653cf9ed24e549b58f85046e0bdc02d836b04e61e4439b875f1dbe01d407084d5017607949b993671e6a07ac9e78faca6cf01fc9b353cf80b601d426a82f70f221cdc3af80e1017607943c787330f9a4f2c2748fa71f4a199424b841108f94f2e38c85f0a6e7079478c93b103de4de49b98fac904b02cc1848825272a4f2c9e881e507ee0fec1cc8381050a3e7c1fe81e5015e0bcc03c80630e323b8416593cf063a1e8c3d2872f0e661e643a993d3258e03e49dd80d926f2075427181cd011e000c01b82b50cca3c1a9e9c71b0d661a84605cbfd1816300a9e8c0b3279620949ca830900c607dc95a83f707f60e041428f9f1dc20ff438c82cb279a133426a84e1279e036407c82230bda3fea9e7c8ed11ca1a144704c0b8d0a302a9e6c0790596037c9db53cb904a4e549b583091f0e0de49ab53c981fa040c5ec8f32a78f01ac000815ca773039c26a93b886430c8405d53c5811e0c749e1c75310921e929d3c4e301b120969d3828b03ee20929e0c8390edd4efe6ed8dd30d0a373a9dec76f275b20e43af4825861203ac9d3807d2746018c05983f707f603641fe8381274a4eb41628824a77302ec35183218ec60c8439ec73d0f512096266871b0e324ee405780b5275e4ec418e87a30e5e20949dd92c709d21acc9de81e71e4e3c9435186651b1a06c472a53bd9e823cfc79e86a30cca18ec34453bba7763d140f78f10a777079c0f58f2aa7733e7c9da84cd276e038c38d8719051a0a147518ebd27661ac427192db0d4218ec72853b785da4d8c02c805d1e454ed603b80791e654ece07380e31d854eb611c804b00fa1c6c36c86d70daa1b14053935506c6045c137823f085618ba9d3c30900fa4e8c03180b30e361b6436b82dd274e07dc1fb83fb07fa0de41c080eb01b24e949aa8117275a3e1c78e8f9f1e6e0bcc0f38077099a01f436b86d500b24d8c07380e31f7a3acc02084e3014e08fc25c841ca7633cd40f38f18a75f3ccc0f38f16a75b3e7c9d68f52a6ab01f40ee9354a75b0b1c7c3476b908e1daa9aec06b01764d743a453ab8aae058a9d4c8290f014e9e184827d26ad4e8e12082c2a74318e4222539f88020de41f9433586d60ff49ce40b381664df47d740b3866a02cc38d831105ba0c1495a8fc4a7330ba402d80bb26c61d7c1fe873707e61e441b58272866b07dc19a5329a6960ff41b583f287eb1c649ad93631ffa4d4c9b44335866a05dc9cc93a51e8e4e8c1b5939f1d9a015c05982d71f5e0b547ce82e707ea1cbc3b5878d26963e041c08f2d2652079c0ae43f5866a05dc9d1939901660b5c7d7939f1d9a038c02b82d51f3a0b9c16286d90d9a1d243d1806b27420c7401983fd1e1e0fdc0ca830907150cd69d1836b273202cc16b8faf273e3b34071805705aa3e74173833507ea0fdc112830903ba3e04787934b00661e34397874900d63f140bc837b1e594e960eb9378a7470fd41f953a180ae05dc0c2806b00663c3a9cfc2991f894e7618e92f904e54e6e423878ca73302cc9be9394a72f21243be53958e360b7c1718081060a4e4219ac0b30e3602f406080c307ee0cd407582df27270b8c9c8c23b05854dce0fb87190be24dcc2f3538f896212ac7f88fe3088e3ff29c6c4e90be14e2e05d93898efa4e1e424875ca6fb07dc17f840507ed02ce0598fc4a6f71e0441487d0a6f31c649b6c07f038d4d4636c86cd00c2018c1c59350816702cc95a53458e5e1d2403552b583ee2f9e20183f697b307f43a240b381664d125ebc10502d902ce06180c926d63e7405982ff1f5e0b1c7b282cb1dde012c05183091f020dac1bd8f2d03ae07747a3810303ce016c78782991d9a05e401980e3148b057403587698ed6211c3a441ab90921da2059c3f507e62f6438c81ab17d207dc1fa83f706120fcc059936b1f3a1b6436683d71e5a0e2c9bc83a1073e1bdc5f38a450e564ac495641ab83560fd62018fc483570fcc5ec936b1f3a)) (q (ReplayFast.packedGroup 6 0x1ec38c93af1e6602ec3ae87330efa06dc2d185f11f3550469b580db01c6037c7568edb00be067c97d540fa6d65044a0793aea823016c17686a126c1503e9b581fd0e8a041c77b9379039a016c1768403274a0fcc76d836b006e023c3a887530e5e1ccc3c687a504f20c7c33f8683180d4e569ed940500b602cc26d807b013202b4176871b058a4e54a0782dd05323ab435080e326c207949d293aea81f02644129402a81b50140598099015a2094a0694031e2d5036332871b0daa1b3435886470d424fce31e8e82a7b7026478e88250132500406b81f70d9a1b641c583f327e6079c0f787191e6e4f6c7e153f3904a0264a00830501921b3436c838b07e60ff40fb934f280a02cc26d807b015a0bb438c8f870cca4f3477093a51e6e040c9f992c71f86168ca0680e31d6601049748fc11c4b1544712540d846e016c9cc80bb058a0b1c3ae8f530e66012c3be80a3039a06da9f9c0b3104a0264a0083051f0e1994a0284db00f602b4176871b0d663ef407386a327e5502e1638ed4a80b2094a028f6ca81300cc03554078e32079c0f78f311efa4f6e9ed9378a80b02cc41280ad0132500c7b3866508061c6c36a86cd0d62191c3508d8d07864efaa01c30528031b6436681f7256a0e2c1fd53ff9eee19047f253fd90921d4a9b0d361063d4fee07380df1ef2209c76b53f7904e1aca9f9c23700b61c6472a8d8d27e606c439780bb0f461d7c191873707fa1e441f993f586d64d2a04cc0b3013220949fa93f6a7f31c6407392c71ef14fde31d8f74a7eb02cc31e8098a7e71d6c3cc80bb03620ae29f7c3bf1ad14f863208f90a7af03bc9d8c04b01454eb603c805b046e11fc9c0c2b50f1e4d66424879aa5f701040384be5a75a1e420c7c05b08fd0266056818f059202625ebd3df1d0502665eb818f00f220949b986cd0daa193c1009367016602b4176871b01323cc411b847f0f1a1e3c39787330f461e6c15a86651e7e209c3598f4101ce1a8c9c040998e36063c5f28bd700f220949b986cd0daa193c05980ad25f61acc9ac93b10d420262739c6811ca5026603e820126ce0bb438c93e71d0639446c38e8b01324f9405086872766123406b8e72a76301e438c8ff327c63ddc07386a3046e4e6472881b11b0d4bee0c78bd7104a4dcc36686d50c9e08049b380b3015a0bb4077882725f64d6435093e727ca30029acc665077e361297dc71b0d6130067bb8ebf08fe038c97d4be597ae063c03c88250d9a1b54327820126ce02b4059871b0e322f945d48bfb18022f6c15886650d0e1acc07788271eee3cfc0d881af27322ba407193e525b52f5e10080ad01661c649ac8bd709aa138426f8fe9258e3fb29acc06101b6038c06f8e99031201c4009816e97af4e540c78079104a4dcc36686d50c9e08049b380b3015a0bb438c8bd7018603141fb93b104460b2c2f693d697af4e540c788250d9a1b54327820126ce02b4059871b17ae1acc5ed82cb1dce3b4477586a308a64f9c9f28e9897b72fec600868118152f5e9ac807926e608049b382ed0e321b3436292c727ae0b2c5f28c0127622f5c3898bff17b6175c2b88ffea7af01e476b8ed11dda4f5c23f53b185da1c645f28ba917f630043408e72831f20949b986cd0daa193c1009367016602b41768719031e4ec47b38f331f223ab426f80e327de114c22b844d1f2a3e647c685eb1f2603e49638bd727c23e6c2d189da97af08049b380610e3a0634308822d044e0fb45eb81e2a7e31d6c4238750a7df4fbc0c7882527623ab47c8807d08a611347ca8f8d01de12e402680a6a7df02b40c7882527623ab407180b31f22137c7b3937305da4e5403e845308ae11347ca8f991f1a03bc25c93e101ae184428853b181020c1415f93b12729063e030818f01020c1415f82c3272a00540749382831f209436686d50c9e08049b380b3015a1c6c799818f01ea4f9435086b127cd4fb606f82cf063d4fae03e804101454fa66c586811b094f9e38c8e511b0e06bc5af53e580c24e0c9e7c71d0082010c0f1418f81663e4426f820126ce4ed441293730d9a1b543278061015a0bb438d87190d663e5407386a31ca2361c739844f088e030c7cc8f8d031e4f3a413c4e3104d4f8e26d84df1fc94f8610093671e664ed403083fb01b20dac27282791f364f5e3c881eb27a71cdc9e8c75f01754ec603e8201060a0afc1fd82d506f60a729c2c8390f8939ce100936707ee0fec1fe836b06461e8c397875b0f1a02ec13c8e72a7033a0c6c382ad063d4dce02d805d1ee939ce0d88f308e7308c4161447f846e09d2056c82501664dcc9d880db0e7201849c28f6904024f847c2823726ce3cd406d80ad05ee016c38c8eaf01ca3ea49ac92c7053a3eb4025847f0e661e3c9f3447f80fa4f5c3cd87cd27a2209c7d386650b460ad423f82c50926029a413c07d0e324e0239cd3b101b602bc9b980b3104a3da417b805b1e3207dc9f08f85046e209c75793a527a63cd413981030f261ce43b8815d02ee05e47cf8efb080607741124827904a02cc9b981f727c24ec406d8f9f00823da47c2823700fa4f5c17b805b0e361b5436686c505321ac43238f510c620b7431e80a704ea1e4439b88271ce63ea434f8bfd0d124f7e1568d869ce712e42558fa31f4e18a43328e72a7b310442ab8444a7634dcc03e80b327ae20947b482f700b6) (q (ReplayFast.packedGroup 6 0x256636a86c5052a1c6c3188959051e1b345df8dc70666374c328864b1b99256619883b3067a300c5f9865d18091d369b3833b0db21b341c4874d0662301c4ac8b928e9b1b64366838906761d3466a8dd712b30f847d8474d8db21b341c4833b1f620f741ec8d1e86771b643668d9117560ccc1988d8d1a6a4df419d93670e9a0e24a19474d9b1a1b1436a86cd0e360a3c14a86311afa19443258d848677364436286d50e363ce41ef8cbf1e6e0a541d086311b1e19746be431386764df4189433b86260f1c6c886c50db21b5438d833b1e723cdc14a8f2f0c6235f41278c3525fe0e4c69a874787be32fa19dcd910db21b349b38747071232fc19d94291a690cee4ad895f0e3235a46c8871d0e360cac19e833b03e636340e393a501b208746ba85d31f86139427484c71f7a13f46a147478d8a1b5438d82950c6235f41e68d3507660cf46c7865d1b190c4e1e38d910d8a1b6436a86cd0e362f9ca109367286a0c4c7d087471a6a0f7c65f838f07260a2c61a8f510c62093c6be4747858a50947c293671e323e84a1a8399197e07cca11836d05163da2189d435062634d41d283d118690c4ea1a93671b221b64366871b062e363418983df197e0e3c14282810e8d0c4e18a8313058a50949b3895d12b23c7c7c4942d058e0b2c7b78f551dc608dc14c941d05723ad477f879d283e05e441c874d00d550d69b38d910db21b3420483891a6a50ce65f942987be3ec2a10cf371e6a0f1c5f38f3912be364416287192842030c06980d728523cbc16382cf1e663b441608307002a3d1c05380a30e4e3d142f694331b1a0c5c10e8d34a8671c6c28486b2a8530f1c5f38f391e6a50844af82c505160a6475180e328523cc406b8f391e6a0bac4ae89591b223ccc187823705721e743cd883910921e443d2934b08fe0f7c31c943186461a74348542185d60f1c4ae895f12b2364416282bf1e660b1ca108f2f1d460a2c0718f31046e0ae43ce879b107221243c887a5269611fc1ef86390c7a0c8c7a3869d0d252f9ea0d8be7256a3cda5f3d41b03fa4f245f38f9ea85f1bdc2ea872ca85b0a2c1478f55058e3e82a15cfcb09b63f4aa12c07f284950a611d82c0a84f07f41fd542585820afc01380d30e89508e1548407274a2f5c76f82cd1ea1508614d82991e6a0b1c797536783f64d9aa0ec07f0e325072a0fc07f0e3200c40198ee31dfe507608381db0391506e186941985fe02629e4c1fd26ce1b64366831101320c345f383fb07ee4f241c5535581d64d52426c84f109a4cf2a0bcf330cca3cfa965d2cb1d45176e26684eb09ce13b42ed936301ce3fec7f985a31e81176e0d885db1e892f2638c8c0717d22f7c5e4855708ee3f92a0ac7190e364b1c276940b8d6e1a5aa02c31101320c349ab940528160c449a886d90d9a0e2c152829f01e206240228070a8271b5436694118c961a6aa07c4e701b1502e1888099061a502c0fb83fb27930a143da8692a75701647cd8f91279207bc9d5540d88220032a05c3f3050a4d0aa04c4dd1ee9501e100837b07f52f660838bd8a80b501418692b4a80b0c4404c5403833e100c078822497af2f5ca058edaa733020418282bf05860b141189398a7f70ff419153e180b64d2c9f08278a5bb20e43c84f299e2e3bdc7568c0b82f205725edc0e301be3a625ebc2cf05963d3239bc8390e991cce02d94088e5f19947bb40ad80b202ec9de8162813320940598719015a0bb404c873317ae3ddc78a93fb010601647ba84df0e5e500c7b3807917b60fcc1b581f7256a035c248802917b23cc40f3810301761d7c39b876f02c6155c2f88f7c97b72f5c41287331eee02cc056809908061cbe7ba84df1e2a01649fd82ed0db21b341c583f303ee50041fe80d7060a501c7b393cd00f23b5c05d88270eb63de439786a30f460c8a5ebc099016602b441287190db21b345eb935107160fcc9a794010192035c1828bdb0922005c014841317b2302c7918f21089a112475092dd1e51302e9da83fd00b60bb47c38fb71e6e08dc26f864103ce09d49e687911dc21cdc413875f1f7a300607380ba97b72f5c3998fb897af016c39980b3015a0bb4412871b0daa1b3460582990d62191c5ed86a10c7a4ad41828f9317ae30025edc2990c7a50145ed825d0d42361c1e28c9ca80b18f4a0186a117ae3ab49f9c4591f21302e3998099015a2094059871b0daa1b34358864718163d74a0186a10c7a0b747a68bd717b5302e36a86c50e3618c415093f328060b74350808318160b1c1678f911db6190407480411cea029c31484b11f19500e0418719060a0b0c015849101aa2f9a9f9c71b27fe4fcc5ed940305b94fce16282c726d63e4a9edc0f90c2208b29d9c0e301be4ecc4138e98a72b03541fd53298e32020c2468ee709563fa2399d3db08064ca4a029395046e02cc332805b00f602b4176871b07e60dac9a5878f0e661e6c15a831506321ac46e9532981664e5433293db280a01ec05682ed104a4ca4201871b0daa1b343588647275e0c5c9f953af9b9a4efc3418dd6a65308dc02d82b50f321e6c39787330f461e3c994831ca72b02cc056809900f6136ca0293db281a4e54a08940f26d64f2402d82ed104a1c6c36a86cd03ee4ad420180c301ae0fcc1cf8225039a4ebc9d281d51db63bdc1678f4d05321ac43238ead0d4218f40bc8acca75f) (ReplayFast.packedGroup 6 0x3dbc17880d5289a3e0434b869d03f23df4a048209289e3da42038f6ca89f07cc798807703ca0304063805701c60c8416282cb058e3b5c9d88f48a89b07e47be80d302a650047b786d90d9a0e3c0f98f310e4e51347b383c1198a34ec1068a8902b63582a26c1f91efa034c0a994011ede1c9c17c940903e63cc403b81e501aa031c02b871905860afc01582c509223ddc2d18dbb1eda101c7b480e326c5512e02b944a87cb0f041f245db81a6031c11882370bb5512e01a806aa8933e746eb8f64a88f015c9ae544585e20b9c7d0534580ae4d12a0ec03100663b5ca0e8ef4a8870be47ce54419d223e1c1458f4ca743035406980cd018e1c647e584911f9200ac205855727420a1a9e3cf6505163f12522c057278e20143ca8273000e000c52253c780ae1d3c3b993c6a87f13849a94be597ca09e2680c7191a020f7465b543d8e4e0fa2a1dc0bb07d21d8441487bca68b4d143ad5439a7463b3aa1bc4dd1e4550d67d0836d1e3150ce17f9426a85b040c0f3807907820db40da8d1f28534f043bf5387801a02ec9c38730a8471d8c15987a1900a1e829c8cf511f0a02049c85421a8423d1a6ebc23b1bad50861e08f9ca7e308ec16f53b985f63d9a9d1c07d05a60afa9c4d3f101754e063ae80baa66f0f0405d938903694bde18086ae9de33e141e08fa09d2302041814dd781020b441604dd3880e0e226e3cd1907c23a2a6bec1791df91cde39b87549a3f040c0ae4d1d87820aca687c51f0b9e169a682c1fd19ff0bfc1fb4cd580f20aca603c3c3186930163468c038daa1b343224be78e360b8c1708a1f85f60b0a4bfc7a112fb20143ac42d780fa03b416b93b092b34df479a430384820c0c16149359e561c9c79649338d561a5a41fc51d0b024cda3a1c7430fd51fee28b85f88fcb21443cec84b0ff51e66420883e8e773ce49b38f1e87b73c7419dd3671e6d0c4e3fa881110ad071e42587e482370c4c19d8be7038e046a15ac71b01b21a5c07786b6838f1cec1ed93671e3e01647d0871903e6072c0e393a5004e00a408381cd1dc63bfc03a80df006e023c3a987511092211c3ae87a50f320ad416180d705ca0c1c248831f1fa63f2c35184db1f9a02ec96381ef1fa10ad677180751f423e2417382b5046e08d47b78f5505163ec22edc2c31f110f6e9b3873b0e321b54366871b07b6176c3ce893308120ecc1d281f303964e9401382df05c60b0c1458261060e191c49a897d126a0f8468e8d0f0ca6345a49acd8f1afa194c6c245db8e761b64366871b071e0e2414093a305160e6416e85da87b71cec36c86cd0e360ff42ed8747071e0e2414093a312b1046e5f38f3907b6046c3a3c3fd180a1d1c6c8411b86262f9c79c83db0f3a0cec79a82eb0e3624cc204811b1e664ed44bf82dd1e620a6411b8ea3056a038c3cc92f70639046e19d8be71e720f6c4998409074a046c79a831306060c1c7988f4700b6287c49a897d878a329a49ac2eb0e320f841f18727126a3d149dc92c71e810f6e08d833b1e6a2f9c79c82eb06261b64366836b05023cc41c3805b07320f6c1838f471e6a0bac38c8a1f07fe375c1f187271e8a4b1c7a0897d2771287e7a38f350e321c6c6c887271e8a4b1c7a086b312b71a8c6c645db9756301c1ee8bbe87b7016c79993b5046e4e049a5411b97ce3ce419d831312b63cc408d83db08120e642ed495b9e721cec9d1897f12b62eac60383dd177e28761cc840892b71c6c4ad497f9e721c6c3ce895b85ba0a2c79b4933980a34d23ceccd517550f6e189833b0e762f9c138811b07fa10241cc83b307620f6a39dc71b010201f416f88e48bb71c640fa81f904223c447a2836d1a3e33fc2e98d0487b7016c19d8f3517ce3ce417583130e320f6c39d89331a3e24d467f8dcd0f1a211c3d1831d01b6039c06c8f410bb64b1c7a387271e891cee1ed833b1e6a2f9c79c82eb06261c6c1f0836d180e28747498f1102da009c1618f3305ba4eb413086531cf50f6e19d8f3517ce3ce417583130e362eac4ad8cbf1b1e0db4788816d004e0b0c79982dd275a09843298d7c82373cc402d833b1e6a2f9c79c82eb06261c6438d8dc707b636446b48bab12be257469a83df197e373479b87950f220e4c1cf8805107230d4541873b0f3a0adc79982c3005608c411d82e301d608940ee80a11de2123c6a1812102363cfc23a800c87b7371c5f38c0300c23cc419d8f351e720c4c36c86cd180a0e1c1cf83db01b6038c11293e51d450f6e602836b00b60bac4bf83dd07b628846e687950f1a201442387630f460c7c34e8dd3143e02ea6e9c4cd01b21a5c07c8f4709aa3d026e6c05b1b9925fe02d897f063a1e9c41c87911b9b4d2c13987391e65371e5f381f518073cc479c86d90d9a3c441c7836d180a32fa5f9c1f707ed2f9e19d8be697271e44139495985160b723a6c4011e6d0cee189937d06761b1436c86d50d9a1c6c3a68f3917260ccc1988c0512b20f747488bf3070e0a2414286311d0e194473d4bf38d8a1b5438d8295074218c4749865d1cf5256619d874d1e722e4c1988c05064e0ccc36c86cd17e60a144ac838697e71a4c9d78f4697271d3479c833b0d8a1b6436a86cd0e36301c1ee83e1177e2e4c19e839918060e1c14482850c622fec3288bf299ab301c1f08b92980b30141ec83e11bad301668f83dd19a91d363a6833b0786)))) (q (q (ReplayFast.packedGroup 6 0x3a44412939126a650ec0fc8069104a3a449c8943926a607cc9da81e500ae02ec3ad88470f464edc3938f9b1f860a2ca278f62a76f07cc0348e91276a20949c881e500ae02ec3b088290f7a07d4a1c83e7276e3c5c1e08f10a76f07cc0348e91276a20949c881e500ae02ec3b088290f7a50e41f3875b108e1e8c3a481f526a61c6c9db8f8728820a2c01a82dd063a01ac5eb817926aa3bda9dbc1f300d23a449da81e50782046c15693b6a6a707cc0348e91276a079402b8f9d03f2400c9a980bb0eb6211c3d193c7289f0b1c18e543980ae07cc03488251d224e441ff9438a877138426f81f91fd950e674893b503ca07e479c8fd103ea3c8478f80bb02061d74424877d2742168ca2b53a183ca3c8405d875f10721f149d0836b1f9250de2ab80aca7c74f8c7f884d71ff14fbe3ad80baa763209c7e55391a88a0bac7c44f4d9e9a02ea034c1f500d14dbe9da8f33046e25f29afc4dd1e793d369af83229e4313747e44dcd86660afa6dccdb905ee0be47b74db99f020bd47e94d1f8b463e9a680c3bd1add102e38c8f891f261c9c2d18e528643190423f42d78cca35a2034c1f900d207cc0f280d300ae3c4478a8f2b00ee0b5ca1b83211e2e102c79682f71a0225f407180dd28723c62680c6411e45102e03481f31e2207e479580c701aa034c1908f171e2a0afca1b82d700ee079402b869b0d2e18e4205897d05d20ccc78c497da6de09d2190c06903f23caca1b8f1505ae07cc788807703ca0354069805705de0c84796869b0d2e18e413a8795100a1d8c05d840b81c6039478c86ab1e4d0c8603481f91e5607cc788871906423c942d183f58cca4fba190c0d5018e1c642488f230826113479042d781a6031c118823705863c5a034c6d90d9a054c190806908160f5c1b6838f1b9a0fd468f80dd03f20db44be810306da0bd406a80d3018e015c68083c107d209e41398639046208cc34d82c327223d347ce8edb0e4e0b5c1048cda87d3079438c87950f22201441c87730f76058c1f485d50bae36ec1088cf89a3f0db46e6810300ee0bd40f2805703f225f46dc823304e61e543c8880510721d8c3b987bb0176058c2ee83e892fb3f0c7d684071b7625f465743f5864201a4205836d02a61b6436683d7071e373417a805701c6347c1fa81f9200601dc17a93b11f360f046629451197d4ec60f280d501a6031c38c82c3057e00ac162849126c6136c7fb43f580ae0bd41b680e31a3e373403b81f303ca034c0638d0107ea1c9c270943a87eb0fd4a1082c5057d347e06a80d30d361a5c31c869d1a3e09e26e6c2f503e6079406a80d3018e2e4c6e6878d0f22211c41c87a30f760fa43938f470d2e1a749d88f3501c60c8a9d8c0d501a61a5c0f986ab275f11ac7a04db981a634041e093911b72101c6dd8cdb035e174c587820b199d36e67c38dd71ea5340638c944f196d102e0f994531e720c840a980d303f2340403494551f624ec42058fd301aa034ca0945db8daa1b34325440b83e63ce403b85db02a6079406980570e320bdc27093af286a18f413a8795100a1d8c3e480bb081603747e58ee30b464e8c6dc93cd8cca3e229d7c2f700ae038c05d875b0ebe211c41c87a30f220c8c13a869d0cfe18e49d753b183e63ce403b85db03ca030406980c700ae0824203943501c60ba4a2c8fd309c24d8c16282bf1f124f341638ee327623d52a2cc2e901aa034c34d86970c721a7413a8d1fa5f20c8a034c15303e6034c03481f91a3e500479c4d1f81a6054c0348d0106420354063945328aa516417482ef05ee347ca1a54598bb6040c02b945b04ea1e5440287c908163f2c2d1945888170354063871909223f24205855709ba1112a2dc0d501a618e434d8fd30c823f22a2cc07703ca1e0ca2bc3cf036d20ce42588330d8151562ed810303ca015ca2a82730f2a20143b981630aae3f22a2ac0d501a6031c17482ef05ee3e8468fcf891fa6347c15f545382a6034ca004d1f86661a5a680d4011fa101a61fe832102a607cc0f280d3018e015c36c86cd0e360f5c17a836d071e34043a38069172601dc0fc8d1f1f5a038c52281791e1a514466283c1035e3e6c58b82c3057e077411d82e2a8a3079406a80d328a209e43ca88050ec602ec34394132005514606a80d328a1347e1b682f503ca0354069805712fa331468f88050f2a09e4a28c6390d0a1a6c8014d1f820601dc02b87730f06347c0da817702fa07347ff82290c2211ac7fd497d80ee0bd406980c700ae0f040d78f9b05860afc9d18231058a3bb413980dd0062023c4be8794972707e47a2406986da340417a806917260f742eb8cb4972707cc67b85571e79174641c8b9280d334040f280770206513c1ee81af162e081c1058a751a16173c2e880690159513e081807703ca33142ec85d30bae02b465c820f00d229aa190c15303e6035406980c70e321b643668f31280207e41c78f6f1efa0c84a2685a31eee12447ba802b0aae0b0c7b383c1196a0f7c6b0544d8e3234041ec83df1add0c860fc8f7d2812034c0a994011ede1b64366838f03e63cc403b81e501aa031c02b8719289a3e0434b869d289e3d9c16182bf00560b142488f770b4636ec19b8f6901c60bac1904dbb8e3233346dd83e11a59513e0fc8f7d01a6054ca008f6f03e63cc438c83c1289e34ec69685d71a55513e06981532802) (q (ReplayFast.packedGroup 6 0x51e606785a31fe63fe438d83c10e4e51e417e9480a8f3168ca3c8ff8a9073fcc7fc871b060a0bec7e586b31f4e1c9c35183bd1b2913be2d18ff301ca00647fc943f03d601dc034805709de51f47c982f301761d743af8761109220e4414879b0f221ef4a3f806329063f2ca42d37d1049520e7f98ff90e360f04393896b01b203dca40c6b31f4e1a8c6ca547f85e601a47bb947f1f960fec1b5947aa8ff3ddc11b82f303d601dc1e0872705660f341f3547d80ae020418182c31eee08c417b93ff12f913be00c84eea8f7015c9a55479878207ac179872707d60dac2d18f7728ef0db4a328fb9289f062c0b953b7810613ac38c8491003e3fd67fa86968033006422c8fec85931a4434e82c926c14be619192f926950efe2008fc280330efc00c80d70192168c38c944f091a129c22c93b6a8eb038c06e8edea8e33e347c84fd788a63f321dfc01906160c0417280d70192168c0f580770e320efca388491082651d4229845f1fad51d67f48fdd889a3f72a38c0571fe63e9c7bb80e509a608dc05d897d0eb618e442386910f461a74164831e877f006418380cf077d503638c940c83674df47d340198b46006403487190366139c34b86ab056a4fcc6ae940d8106124400f8ff49abb01a427386970d560ad407c8d5d01b2018ca094d5d9f4e1c6ca0642b581020b0c00e8d5c836701a438e87190e3606cc04184eb091a124400f82b4a81b01f477482df0596232a7fac719010651842464d5d8e36020415f82c301b208ec7fa42b581b2104c15a84ca8367168c0d943bf877e3e420d9c2d71fc900660d881b31aba0064067830d281a3f4200cc0191fa24ad47e153c78d3a0c8a00cc3c1281a3e6c00e8019058535760d781b100ee015c6ae93c709e251c41728301061a0c1c9d88f891e423e8406e803105964e240475471a78e139c03487190d2e51c4041848d0922142ca39c01f01b151c62d1944f88b23f929e3cd5d0e3a1c6438d93c7010613ac24684910826132c042944f061a4ec4a35c4531f91513e38d93c701061c64275848d0e3a124420984cb003e01a406c82b581da0ad29e3cd5d0b463f2c18692b51f7135762d187190782357400e8019003e033c06882c3278d503603b80690e360f047cd808106060c1c15f8fd905863df47fb823104760bd47b18035281a3fec273944ea81b015c07284cf01761d744248731281a3fb2a30c50b01b1517e07580d89abb168c1e08d5d1f223f647f2544f8d2e03643558ff581de0b8a7ecc081060e0b0c015871909d61242712c63912f935761e085a3035e06c403b806900ae1c6426e83bf09e203e4273820f1f2651a4041848d01ba00c406c849301220b949c443bf8b4601a438e87190e360b5c04184eb091a124420984cb01d6114c06c83071f290b5e2298ff2841f139c36a86cd01020c0c183941080d3034c06a81f3077e038c06e80e500d23cd47688f41104e24cca274069877e039406e80e301aa034c38c81f703f21164994820f074601a46ae8fd11fee400c1e082d69abb01a410783bf01ba039406a8459265207dc38c8d5d1ad235bc712872728bd389610787191aba35bc06980d5077e038c0728459074607d47968ffd1aae15442ea90010c22358a6aec06901a603541df80e301ca11641d1820f01ba4ca40fb81f50e320f0478f8fd31f9619946ae8e251f9d35760fb80d5077e039403483c101ba3b8c7e680c10c22144425c8d1f88ca3f1a034c06915071164a3043a38d2e3e943558fe8841f0efc06e80e501aa116499481f903ee07d407180691d22034c7e48f9128d60f0468f8ff1041e3fdc39383a31fea15446b043a388b203541df80dd01ca4ca41078ee91fe603043088511097211947ec420f88b207e406980d500d20efc07180dd01ca347c7f88e911f2207dc7e483c103ea51ac36c86cd0b461994a388fff1aba05f4541820d041e34d46ba87470ada0e241d18d8ea8e30efc07281f91ff6037477680d50182184428884b908ca3f8268fc6971a3e3fa2a37d0030aae3cb2715c7191f123c5c7cd8f9d0aae1c9c715546d9dde209c7fe53b19fa23f3477185a3276151aea328ecf104e3c9aa34cf9b1db63e542d188271f25519e1e085571aad347e3558edf1f5a209c68f54639e5a3f4c08183c103751d963b280ba877f11641df946300d10ade1e08665056d519679585a31e49518e1478fb6a8c33a447c8473590721cd2a2ed43928b9517e3328fcaa8bb3e241798fd2a8b711342098fc6a8b3114c7ca4935a76a1c64a2c8d6f0376040c49a5459a8420f0478b8f9b0e4e155c2f1545781aa0304063871d0e321c6c05180a9002e013424884c0a8ab11342098f3aa8a7124c246545182f2057a15bc3d5056d513e0348e9103e6510e08d94171e8d51067748eef0b4650ee3328480a8730bc4a214f8d889a3e329e3c4911f250efe1df84591f494e8633282b9056e001c1ea81b4877f0354069871b077e1a5c34e86b709e24e840fa81f9278e11640f980691d224ed417581e500ae02ec3ae88490efa035479e8fed1f223c8c1e0810303764d842d182cb26523f929e3c71b0d6e1c6422c8fed09b23f942f593b788ca3f5a9d0c1f726a711647e443bf83e601a474893b503ca015c412939126a607e479c8fd31f123f440fa943b1e3e02ec081875d274221242d1877d077e06ea9a9d43900d2) (ReplayFast.packedGroup 6 0x8c44be86411fd90fae17c80bb0eb6211c3d183ff06450f9e040875d10921cc43ad88470ea206cc03b805705f64e8c15f82c31dda0b141188031062f4e3c0478475035b06b400641b3803206cc1f58969062e0f9c06e80e5290a4ec21f3c3eb003206cc4b4831701660bcc041943f03d601dc02b871901761d6c423875107ce20947d08fc908a63f3468f93b08d170b2c5ae43e780320fac0d98969062e01a417e84ef07ce114c7f143e79f9a4e7c7de431783d601dc1e087bb05fa51dc04187190f76035c248841305fa0bc4154943f00ae1c6c05d8fd30ec21d8c3938829100a1ef441593ab07ce4f4c41382df17623e8c3458b67062e3e927d1c71b1b2219fc3588d9496cf1a2c18b844d1f451eee3dd80dd01ca51b43938b6701ca01a4041806301b60364271863b1fd12d9e36a86cd28f91eee17882a90e3250fc03480570e3602ec3b088290f7a1eec7e9872707ce4eac9e988270bd62d9c16f8d9517620c5c7d1844d1f494f4e38d86b31f521a846ca53ab8e3613c43598d950d46114c7d24fd3a87e0bc402b80bb0eb6211c3a88ff11f5e114c041871928da3ff468fc2cb09c62d76a29938e8f7750fc02b80bb0ec6201441580690e3613bc3dd87271b222d7433f86af1b292d76345869d290525a600c81b307d625a45ae80830e32035c24884132832347a5aec0830e32035c248841305520f5c1e0830f0d9a1b543278f8d0e4e362c6c8867f065a36524b4c1b312d22d7407180dd01ca4ec49be946896bb0fac00c896916ba3f4ca1f807703d602cc179805701761d7c41c8791064202647b74fd381323f225aec019287e01dc0f583eb12d202cc179805701761d7c41c8791036601a42778fd316b93f8e9be8fc89fa701a42298fb79f920fdc2008fb696bb2d747f444ef81061c642774b5d85e601a402b8f791f9a08dc32083fb06d609ea4b4c01903660fac0f5807707822d743938d910d9a1b543278d8b0cfe365438d806916ce25a43594b6789c650324b4c7271b221b3438c86d50c9e362c33f8d9512d2020c034871d0e362d9c246849101b25034602c41301da132a5b3c7271b221b3436a864f1b1619fc6ca871b09c61aba5aecb5d01ba0394a364b5d9f0208dc1788719010650fc02b80bb0eba21243cd82b30f763ebc7c682cb08263bbc258848e8f771c647f8808300d2114c7fe84ef89c603eca39849087d700641f584ef1d2252147c444ef87d606cc041871909de1eec06b83050922516c7e447bb89de00641f580b3036601a460287bb1b720bb417b83f71ed210047b647bb8e32020c161802b091e124c24884e3057e0b1436686d50c9e50fc0f5807700ae1c6c05d875b108e1d443f0938f0f7612c49d180a10d662d9c2e98b5d27ce140c7bc86411fd12d76340868327d206bc5ae40b381663f4a277c3eb03660064a1f81eb00ee015c7ce8f671f120bdc7f18c0527a613ba7f1c1b301061c6406b8491082651c2277c76f00d20fec1b593ab1e2e501c7c343eb8366020c38c83eb01ae124420984ef1d2251c2277c1b301061c641f580d7092200ac27782fb1fc60b02a3bc0e301ca51a6a3a88271f513f8e00c86cd0e3206cc36a864f01061244209848d1f1a1c9c5b383bd1b22362c33f8d950a1235e42e78d6096cf1c7438d84cb0d6602845b381af1b22362c33f8d949f1b3fc42268fe289df00642778f9c87d706cc00c8719180a0fac7488f9128d217ac7c654699d223e7439383bd0e361abca414c05810601a406d80e301ba0394a3482c3003a03642718fa927463baa1f5c01907ae36e4366871903661b543278083287e07ac03b80570e3602ec3ad88470ea20fac39384ef057e0b0c162802b0922123c2718493180a06bc6c88d8b0cfe365435993a30f764e3e0188092980b124c162805701761d6c42387510d9a1b54327871b012a1eec9d180a10d662d9e5b58b670cfe2d8a3ddceeb08a63b9a277c72700321b3436a864f1f223d9c32083bd1b150fae04180770e323e7415f82c3058a00ac11d848f1eca124c9c7803501263bba0d9c5a3036652042d184ef1f2606cc17280191ff250fc0f5807700ae0f0439383eb05fa3e9c07180bb0ec220a43de85d187fe0f9a1f5c0190b463fe439384ef1f260f040d982e5019e07ac0348f77046e0fac1b5947687d7015c1f585d10f7513be0d982e50186033c06480190b463fe4a1f81eb00ee01a402b830506060bec7e58f771f4e1c9c07180bb0eba1d8442488290efa1ef427783eb07ce0dac1b683fd28ca3ee40c5822502da073407e81b489df06cc2d18305077a3f2a0d9c4ef0032168c7fc943f03d601dc034805728f23e4c1798c0529123f2c0d980bb0eba1d7c3b08849107220a43cd87910f7a5214a3f41b381c606caa44cf9307821c9c4b5896928f703e406c4c058032168c7fc94791f260bcca1f81eb00ee015ca3d80bb01c63e9c9be8fcb07821c9c6029482a90f101c7dc4c059fca301431d8d8aa8f700642d18ff928f23e4c17980690ebe20e43c894871f960fec1b5947b290a3ddaa43c763100a20ac7fc82f3287e0f043938fe51ff2520c34e863b0d15520e6c886d50d9a365433f947d8c8a362aa3cc0190b463fe4a1f81eb00ee51f407180dd1f4e4e8c77444ef8032168ca1f81eb00ee01a402b8ff301ca13bc17280bb0ec220a43de94831f2651e4a40d41b1f95))) (q (ReplayFast.packedGroup 6 0xfd47e547bd8e723a443de845309e2002c38c871b1fe23e441e08d691ade1a043578d6a8f7b1ce4748800b00ee015c27693b908a63f247c883c105e202ec3ae88490efa1e6c0dc81bb000e1ef29dcc1e903d63f4239cd37d0e712f965f280ba9fa70bbc9a54f718e3202049e689dc9a3f0c044994739a6a6002c03487190e7213342f88d1e9b6f1c647b84d1f899a347ca1f900309be512a68fc4cd1ef51ce639c846b0366002c38c86d50d9a032c06b84e509da13a40d6939f1ef23fcc32786411c9e359c729866507ba1a047e98db71ca2278e19b82be8e7311ac00580690e321ce47bd8d1f1efa3de47c0872701f635bc4f189e501b20f049dc4d1f83d201dc02b87391ef636e468f80baa8333fec7cd80fb28d1347e6dc800b00d21c6436a86cd0c9e512c68f864113ae393c6b38e5307821c9c3408f9b2832394268fc75d10921e6c3be81e9001601dc68f4739a8e636e46e681e900ee015c05d87611052200c00587190daa1b3432787391efa3e04a03c727280e110c729473983d201dc02b80bb0ebe20e43c880d70196002c38c947d0c82359c72983c107c21c9c7cd873904f551f60f4807700ae02ec3ae88490f361df40058d1f9a3e0f04a3cc23728ef1ef40dc547388d6139c22c8fe8a8e31f0ca36c8490f9951a604082fb01b1516e041848ca8b3134c7f6545381ee0362a25c7190daa1b347f68ff10c9e1c9c7298d6f1cae278c33f83c11cb63e44a0cc2fb281b020415f833901b1502e07b82269a031c9c68054078e4e178a6e6c0d70196002c38c86d50d9a3fb47f8864f0e4e35bc72b8e53078219fc7c88dcd1cb54fa67b382b71dad4f9e77182b71f114f4e38c92c6a76302ec9de815e806b1c6c186940a8017002c38c8069006a17c29d5c719258e3f329d1c38107f54e8638c9351810612427dbd35101b100d601a800b09da4e847e4809900d2035c01a8fb7274300d400584ed09ca114c7e6809900d2035c01a800b09ca114c7e683f708023ef26a4d3e91b0d350638e871b010a125c2638d431a921a146a0403580161c6401a80e508b23dc29cfc4e51fd14dfe03182fd01b14d3638c92c71f514b1638c92c720033bac15b8f949fc73e7415b8eee9ef71b543668f7a9fbb0c2ca054fa381061c64274849108264b1c7ee40358e32002c034938d00690b5e04187190922104c00f848d0e360bf427780d901da4b5a01ac00b00d21c6401a84cd0be100d601a82f103d201dc02b80bb0eba21243be879b05ae3f8c7d18fe49fc70b5c00580690e323f8c2f84e2580ae389223ac1e900ee11d27f1c4ed1fe10b5e00580690e320b5c2f847bd87aa0aca16bc03505e201dc0f4805701761d74424877d0f361ef47d1800b09ca0b5a7d1c3c105e207a403b93a09ef70c04a0847bd8016114c03487190be206b627284ed1ff900d600580350e3201a49c6403580161ef49f1800b006a3a447c881ad036701a49e541ad9d221394a2c40359f460be40f4800b1fa606b40d9800b03d201dc17c8057017601a438c937f00693d6e040875f10721e443ad88470f461d2417c806900ae3e947bd82c50582009c118823b04e63d6c1b5836d28963c8c0bb816c9ef70be438c831f0d463dc69638fe8806b020415f82c3058a08c411d875b108e1e8c3c482f91f4a3d6c01a831784a20f2c18e41b381020be403b81e900ae02ec3af88390f221d6c423874900d20c5c7bb93ff04ea09e4118800306d60db4161806b1e4a033c0d9431780ee015c05d80690e32104418b937f1dab02043ae88490e621d6c42387890e9201dc02b82bf05860b1400a8027046208ec7a48035001a01ac128810102ee0d5c22b844d1dea3dec9a68f70862f020402b80690e3219042f880d7058608c44be41ad810201dc02b80bb05f6375c15b82bf05860b1411881ad1fca1d7442487310eb6211c3a8807700ae3d6c7738035062d06b603b805701761d7442487310eb6211c3a88ed5006a0fac7bb8ed7082206b21f5c05707d53b563ae88490e621d6c423875100ee015c7ae8ed5082200c40d6c1ad011d3f4e7c880690e32114c9628f949f47002c3de8ff100d21c6422b845320023ff46cac4e50c0a17b268fc75f10721e443ad88470e923e7404083031f020f5c6dc806900ae512417d823328960b0c1398177003a009c1b5836d02da3cb25b3c36d1489083e5b38fe51f22133c1078fe896cf135c2688f93041e3fca5aec2eb05ea3da24b4c71b060e1a5c15a86b68f7b1c6403485d08f771c642e8c4ed0be111d6081836d01590fae320897c87cf1c6c27886a30d6636543428d8c836705dc0b9400b8366002c00cc7191fda11342298fe10bd63fea005c0190366400c36a86cd1fee002c07180dd1f5a3bb49be8fd1056e3e6c33283c11fda191431d8d84877f3df480186d50d9a3fb432782b98c82361215bc2fb2745002e0d98ff700163f4400c81b3013201a417f83bf07ed002e00c81b32006136c03b805703d20be405d875d10921df43cd800b1d223e6c33283c1056e0ae400381b4801700640d9900309b601dc0f4805705f202ec3ae88490f363df40058f9b0cca0f0411b82b8801706cc7be80192006136c03b81e900ae0be405d876110521ef41f38fad07d61a743518ffb08ea030c06b851309260ef42e884db01761d7442487cd0d021a0c23e800b12f911d604080570586) (q (ReplayFast.packedGroup 6 0x1df43cd832106fe00247e4939f27224f5c03b8719078235a44a681bb037211fc0038101039a0acc16282cb058e4ca42f086651fc900261bf832108d64f5c03b805707461ce40d98e91272202ec3ae88490f9a1d6c423875100161c640048fcd016650ec7e58083104e138c3458ee280130dfc190846b27ae01dc02b83a30e7206cc748939101761d7442487cd0f361df400580690e320f044a681bb037200240038101039a0acc16282cb058e11fc00c85e1290a51a22f0cf0f1dde3d940278e7280331c6400583c1129a35bc03b80c509ca138c00c94410e4e028c787804f1ec911fe38c8d6f1ad21c6c3598d6b1ff90dfe190846b07461ce40d98e91001601a438c871b1f3a3e247c3837f273e17c47f687270d621a8472d437f88fe06cc748846b1f2a3e2419093d700ee015c1d18739272202ec3b0882910061d74424877d00c6002c0d480690e320dfc963944f12690dfe748871906fe17c4715447f83663a442358f951f120c847ce93d700ee015c1d18739272202ec3ae88490f9a002c38c84e51a020062190c46b27ae01dc02b83a30e7206cc748939101761d74424879b0efa2a0c9a9830b00c611ac39c800b00ee01a438c83c1129a06ec0dc80070202073415982c505960b1c19084e701b203bc22c8ee686433c247758f5f1ee2013c06280a2836711ac9eb83a300ee015c7a48db901761d6c3ae875f108e212441c87490f461df43cd879103660c847e4800b08d60aa49cf8db927ae01dc38c83c11ad206ec00382b305964ca423f872f1f0111fe23593d700ee002c1e081bb000203f438c89491ade01a402b934b08fe01ac1b58ed502ee05b4a31432183663f240d98f75036611ac9eb807700ae3d246dc80bb07461ce40058d9506422f9406780c30bc23fc276ac7190d0a1a0ca488d688bc31d8441488030eb6211c3d180690e321b643668f5b1fda1c9c72b85e10cfe17cc19183fd289a0e3c1c3818b045936560d98f9097cb020405d875b108e1e8c5f2897d06d608c4a2682c1058a0c72190c0811b2a0e8a0d9c46b27ae01dc02b8f491b7202ec3af88390f221d74424879b0efa0e8c39c800b278e06cc76a83c11ede0c840594ed58d9a1b54327800b00ee1c646b48d6f129a06ec0dc8d67000e04040e6868505663c3c7c682c5059601447778e7381de028a0d9c6cd1e921b543278db908d64f5c1d1800b00ee015c38c81b31ede3e2405980810c82393c4be8e5304621a0416082c526c106ce005873908d63d249e386cd0daa193c9eb807700ae36e405d87611052200c38c8e731f023d9c76a81b3280e3df276ac0d709c63b542088f769ce7002c39c846b1e924f1c36686d50c9e4f5c03b80571b7202ec3af88390f221d6c42387a3074601a4a1893e101020ad40618e730d3a4d8419182c5289a0b041b5823104e539ce36686d50c9e002c38c94790c8239cc72a547980161ce423593c700ee015c05d875d10921f3438c8f8d0bd63fe42089478a7c31c647ce93e10c82359c1f08e52a863002c39c846b1e924f1c36686d50c9e4f5c03b80571b7202ec3ae88490f9a0e8c06580d709ca138ca188d958586365415f54319f3a0064320840aa78f1b3436a864f0e321c6c7bc86b31ffa19047398e509e9311ac9eb873908b2522ca2293c71f9201dc02b80bb0eba21243cd877d08d652041d1800b0e320f046b7894d037606e400381cd05660b1416582c71e92015c05d875f10721e443ad88470f464d2c71283df28614f1e23593d700ee015c39c948b288a02ec3af88390f221d6c42387a308b252041d1800b1ef23f3411b934b1c4a0dac348944d278d522e235845929021ce4a458f90a7af07a49d593b89e933b5c9eb8f48a8f311ec24985129b2b08c4162948e87471ce41d18d9501313bc618282b49b2b0e8c23587391f5201a418684e70d360fec36a86cd0c960de47cf43a38e723e9439c8fa103d201dc02b83a31f5e0be405d875d10921f342358fa9001601a438c8ef11d223e143de8457003236547d54ef19f52516427281b287471ce42358fa909ce3bc4185845907453bc623587391f52139c7d081e9001601dc034805716ba3da405d875d10921df43cd89691f0a3bc4a3c549387820db465b549187ba0c8aa47c07700ae02ec3af88390f22002c9b1827306d65132a46c7190d461c9c72d548b80d225a2739ce731c9d51fe3518e54a8b31b3436a864f0e323e847b48faf1f5a3f7639386411ca53dc638d8fdc9ad71a046b54e558e32396c72a86851ca11ef67d094851f5d1ce603483110e720bf43de84cd1ee251641d1943f28e736dc7f654599ee2133417e84d709ba0b5c2778d1f27c50b5e38c8ffb1fe60b5c2f64f71899a1c6426884cf28b217b416b8fe48f7b4df422c87bd0e720bf474880630622002c034939f07463dc4a39947f29113dc67e680b301f613bc7b880d8a8ff1c64a3f54898e323e747c48f950e4e03ec4f280d8a73f4e7c7c894831f923fb4a42c71907821c9c6b754839fe252062738fe8a8ff0f046b7894d0e4e036407d8ffca8fb13b42738ffa8f7b4df43de4f719ee23f2aa39c0690e3217c47f647bd88a61ef439c82fd1d22018c00580690e323f247c883c1129a514aa34c5f10033002c03b90031f360064a1d8ff68f7b4df43de543b882250ea9e6c7191ade358c2ea8d568f7b114c3de8fc887eb) (ReplayFast.packedGroup 6 0xfae004846b1506035c065811b00d21c641f594831e7a072c01382c31f2219947f284ef1fd12a0e06b80cb0012046c034871909ca06b42748f411fe6072c332802705863e521f5c6cd03661b54327846b01ae002403483eb09de3ff47a08f791ff619049b387271e4e25262ab8e3c87d7002400581b31b72035c065811b00d21c6436c86cd07d64d9c0e5838f004e03f408382c31292037439c87bd0cca4e9477447398d9a1b543278f9b0f1a1ce21f5c4cd01ae032c004811b1e8e3cc479f941700f60adc1618ed1046203741f54949899a002408d8057129201e405d875f10721dbc4eb86651eee3c943e28f0693af015c7968f0f0f8a3e024a4c4cd01ae032c02b8065016e3d9c78b807b06da02ec9de8f28926b07b47968f25104f199478b47c586da302a3ded3a51ddd1e367ce86411ecd1ce67ce8f671e2e1c46393836d1a351a1e36c86cd050e0a3c1c4437f85ea3d9a0d9c303036651ac7e641b3860611cc180800900d21c640d9837f1e82178603f81cb0036514a1bfc30308e606cc004806908a6178479e807f06fd1786181847303663dea239c00900d203740728eeb274a3d020d9c00909da002c26680cb03660bc403c830300d2015c38c80bb0eb61d7c42388390e921dbc23984531e8251f49b381cb1e4e03f4083847f8aae51447844473801201a402b87191e7a4d9c0e58f23020e3c141fac03305af05e403541b386060c040d98e9105ae3e521bfc0f726fd0b5e0048f3300fe114c16b430389ce347a00cc00900d21c6479c8f8900fe00620d9cf7b06fe0c0400480cb09d613b40d982d7016e002c17a830286ff03740729000860701ec266800900ae02ec3af88390f8a114c7a0947d0c7e4d9c9ec8f2685af002403487191e7a00647c841b3801201a438c8f3100323d9a05bc00900d21c6479f8f9300334f740e5400b83da07c479593671e890026034800901b6038c072800b003251d47d4807d013200d618684e7256a3eda00cd37d0017002407280e30016006405b8035269a1ef47d64035816e01a4005800901c603740728019006a1c6436a86cd03660bf427782d701663f2c7e486650c8a18ec72742d7816e0f04005801903661c6436286d50d9a1c6c144828f0c6219143888d651ace194c6b641b3816e01a4005800901c603740728019006a1c640d98ee30166209c1fa42b59ede02cc38c86d50d9a193c7e486411c9d06ce38c80690012036c00580b7078225344a480e500320aa40d980d9064e0cac5d183cd1a5906ce38c8d6f1ad21b54366939f0c9e359c34280b98c7e3e0205bc00b0012038c0728019016e51d49a68f8500fa0c0ca2c8fa4816f01a4005800901c603740728019006a1b543668fe3258a4f9c05b80631d220bf47cd84ef29124e7c322863b081502de00480dd27d2039496280191fc601a400580b728961c6436a86cd0c82193c4eb8e530e4e506205bc01908b2373201ac7190daa1b347d48fcd1ffa40041e094851ad235bc7fd86650d0a3fcc6b384e905ae193a00cc01909ce347c00480e300d2036ca3a807d0e32002c07281b31f420f044a480d906163da401a84df196e102449a943481634e5c3e1403580d200642738d1f0012039407181b31f420f04005871901b651d403e894901b20c2c7b480af016201dc02b86d90d9a0dac1c7838726960e640c5878d0f29006600480e501ba038c06d800b00d21c647d48fcd1dd6400418083c100fa252406c8019051e3ef200cd4810e321b543668f790c7e192c6b340098e7202dc04c80b700121334235873900d20c341fb83fb0d361a5c1fe836b0d3a006401a93b7050a02e49e982b5064250247be432180ae4be215acfa709b23eb201ac739001202dc266803480330c34266806903660ad400c93b71f2613649e98f9a816f0024005871908fe02dca1f837f06420f046b48d6f0d0e4da2190c009016e50fc23580b306423f4205bc47f001201a42f080b700c60c2c9db84731f92135c7e54473899a1a5c03493b700161c641e08d5d1ad2253423980d90a1634f205bc009099a01a438c80b71e4217762f88fd0816f178438c92c70bba1c64005847f078225242f080090e7201a47be80b7196e137c1b684091e5624d61d88172816f0f040058f7d016e02e403b806900ae1b64366836b070e4d2c1cc839f0f2a20143c181b901f2073411245dd88fe0f0400587191ade00242ee8d568f1b20141128783039a06e2397d3ab1fa11a2e1658ba28bc311ac7f4800908d6135c26e8ff31f463fea26fd44d1b7511fe004846b291650fc1bf83a309be51ca1d1c71926d10dfe004943f08d63ff47fd832189be36da15ac4cd12d106ce7d48f85060e0ad2004c739001206cc04c40199f2a0c1400c41b380120e8c235873900d20c341fd81b305ce0c841bf84e70d360a14004830d0e7211ac03483fb074606cc173832106fe139c34b869d07ee0ff403b805727a63df40f58f4c86ff0dac03b8f7907023dc4793948128fa040c0f3943686430e8c0d982e700d2002418683fb06d60fdc1fe846b00ee015c9a587950f1a201442387630f4602ec19181eb0d3a51f434b41b380d2002418683a308d61ce400c84e71de24fca00cc06907f60dac1fb83fd00ae3e54040830326d60b0c7bc82c504620ba49ce4009874611ac39c800b00ee015c9eb81b31d224e4405d875d1092))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec03c807b016d0f6e00c806906120fec1bc836b00ae1d7c41c876f07b635f40ae43db803201a418483fb06f200241ed43a3a6fa006219dc019059201a418483fb06f2002479b42c980321b6436682c905ae4d9c2468d05286610041c542d781c6006400489588593006416482e505ae4d9ca0042d7803201a417283f700123cc4174874d1e690b2600c82c928364d9ca008018859306cc0048f351e7e3cc416484d9099e3d149e98f408593002479f807b003201a402b80bb27321d7c3438f3310720c343c893f507f506ce00c800900d21b6436682ff07ee0fec200833b07150066004806900ae1c640d982c91e721cec03f936703961234013802901fa041c16b8fcb09223f2406b84cd09d6138c2748019058651747e8807903de11fc05d42d780120b2439d8f390e3201fc03481cb020e3bfc0bc81b3091a507c08d807b05ae3dbc7488f890bc2199405983a3288e07bc7e883f589da4b1c7b843a389ae3f2216bc07b00120b2439d8f390e3201fc03481cb020e3bfc0bc9379039a06cc246941f0e661d2c424875305ae07bc7e893ab274a3b8c24b809085af06cc1648fa100121cec79c871900fe01a40e581071dfe05e424687330e92211c3ad82e900f6015c05d84cd09b21772164c1b3001201a438c82c907ea3a442f087c50f7a1c64041800900d2015c38d82d71fe23e9479e8f9101c6072c03c80290922123c26684e309d2124c05d8fe90d663fb43ad86a3291a1c9c4238e410fc2173c28142d78e32020c034805705ae0e8c0e5848d005203f40838491099a138c274847f017601e403a8be488ff015c3af88390ede114c793847f1ff5209e2298fa885af00249b382d68f8b018c275830b1fea3dc21fac7190592002403483f50f7b4e3400543f583662d7438c82c90106002403483f51f4a3cf47ba80e326ce072c083894887eb0b2416a8719010601a436c86cd07464d9c0e5838f0052124422984e309d23c9c7bc8ffd1ff60db4393855719ed0e8e00482d785ae51549d042d78012138c2298f4085ab002403484eb274200a420987451e76113479e42c98012046c16482d51d221a1c9b3893505920b5474886870e3201fc03481cb020e06cc24693672872015c16b8f251e0e3e4c019817900f24d1405d84cd287e17c47fb42d785920b5474886870e3201fc03481cb020e06cc24693672872015c03d82d70176133426c84db15c50b5e004811b1d221e4c02b875b108e1d2416b866507ea3bda16bc75b108e1d2402b83f51e1d0b5622c8a8326ce0b540f68f2285ab06cc16484591b722a0c38c807f00d2072c083848d26ce30141648db90366116454193670db21b341c787bd05aa136426d84cf07463ff216ad42500f61c6403f80690396041c07e848d26ce015c05d875b0ebe211c41c87490ede275c3e282d5283a3c5416b8ef485ab01ec02b80bb0ebe20e43c8875b108e1e8c3a882c50012046c18f93630cfe51344be827908ee000c119836d01263c4c16a8ece8f8b015c78c8efb0f8a3da23dec71900fe01a40e5810701fa4d9c60187bc8f27209c79644739f4e3e143328fae859306cc004806908e6116416480631ee20c2c79e807f28f50b26239879308e601a438c85f1036611cc164807f26ce01a424687190396006c0838969060e2d7402b8c0b1ece507478a8ef51efa01e40bc940926b9302e0d9847308b20b2403f936700d2123438c81cb020e2d744a4496980d21c6c34b80d901f21ada4a4cf2312923c12164cb5d001201a438c8f3f1e6217c4004806912d23ccc11b807b1e6a038c02b800b1e8a4d7c71282c8980b3ddc7928f0712930db40bc8a448f27002403487190be2002a246c069274a51d2239c1b3001201a402b87190196035c26684e709da11cc005848d26ce072c01381070586178422c8fe51e463c1403d803302f24d722f0d44527223e12277c6b70d25123600483eb89ce4eba0d9c009023601a438c81b307d63ce4059807f039600a424686651f9612447e484e31fad12361f5801905f63e221f5c1b300d21c7438c871b07d61e4c74882fd0bc213bc34384f1010612342488c0526fd1e4e1f5800900d21c644a487930106124479e802903951e4e4a481b31b720fac03487190db21b3454193670bc20e3c2f887928f7b015c7968f9d1f0207b41b6937713ad1e4e17d871900fe01a40e5810701fa4d9c004811b00ae002c3de8c031f223fb47bb8f251e0e08dc393836d02f233140ae82ad0ee22e6441483290f26348c33f827a98071c6403f80690396041c07e93670012046c02b807b09b619947b38ef71e2e05e41b6815d0ee220a43b080bb01ba2f969d28eda8f7b0024005871900fe01a40e5810701fa4d9c02b8f9d2006275c03c943f0ee220a43b087bd01752a0e0048f3c92930fac03487190be20fac00480690e32252404184910052104c3a2844d1e75252636681b30daa193c6dc83eb0012046c03486d927c6114c54193670bc20e3c17d873900f22f9433293ff1fee3c94393894897cb1c6403f8069039603f49b3800900163cb4a378f8106da02b43dec0dd0f792a0e36686d50c9e00240348f411e8e3cc47a2868701f61c9c320808105f6284c06c45e18e321782343c00928850fae23583eb01ae03440d98e9109de4d9c38c80cb00d2072c0138c030d0d13be004811b00d23d047a384ef282d) (ReplayFast.packedGroup 6 0x32f468b8d1b07820f743408f9319a6278c68c41b383663e6a05ac20f001202d2107c2b505520b5c9f38dd71eaa00e47b7805b041e50ac0598fcb00ee36e404082fb058608c47e484110c820eec78f810303ce003439888490eba1f0c05d93d901c21cba1ddc0091d6a0ad404082fb08160b0a16bc1e900ee083c15a808105f60b0c00e86d90daa1b3432783db071e100424682d71eee3c947fc93ff06da0eea16bc71b0e3a0adc26380811bae0bec15f82c50586007403b81e905ae1b3436a864f26e608c4154847f0922177414d8f6c8bbb1c6c38e84c706da3c9c7678f23092e350432083e11be9124615b82a909221a1c9f485dd1ef1124638c849119f91a1e3208fe91dce177624b8ce50d0a339a248cd1708ee338a23fc0771e5a3ff47f194491fe2040c24844018db21b3403b81e907b60e3c10786d50c9e10047bb8f251ff24ffc3888ff688030ad404082fb057e083c03b81e90d9a0f6c36c838f07eb0fd416a85dc87eb1b3436a864f0e320fd47c08f751efa168c31d8cfc87eb1c641fa8cfd19de18f4a378ff087eb168c801863d07750b5e9f1937300123afc1fa848d05ad0f6e366820f27c64dcc15a808105f60b0c013801d057e0b1415b8dd70db20f6c246840108fd123607d84e501b10f6e10782b501020bec161840b05af1b3436a864f00121c647548ecd1d7a4b2c7ee8eca841f0ad404082fb05860adc004871d0db21b3438d8303098e0b5c276820f1e8a3cf479c8f3f1d463cc47a08ed10816125c1c78f1106da155c66e420f856a0b5c276871b0e3a0adc18184c701020bec16182a900121c641078eb51f963f349f38fd11f92102c24b85a31e3e155c6f142d781020bec161801d281a1a5a107c07707b60c0c15a808105f60afc16282c3056e375c154937305ae083c23f840b091a3ddc7928fe51fe63ba47fb82f506da040c281c55701c202b2246c2d70d9a1b641c7937300ee0adc181808105f60b0c11882bf058a375c24681030a06168c2eec33109bd140e7fd8fed1ec63bb4248c4110072125c0708093001a1cd43aa448d8e361c74263871928ca3c9c76784971a7a379c1f08cde88ff00241fa8ebe8817009c00e86d90d9a100614d838702e90fd60048ea91d863a9c74c82f50072125c07082b9a712024a15ac6d50d9a0ae41ed944303d23f2c7b78f89016619943278fc9056a19040d88d8487b70f6c79c82d700150f6e16b93b8877f20143b9816285ab168ca32836d1ef90ae600482b905930f6c75a42b98d9a0b5436a864f077e510c36c82c9071e0f0415c8f771e4a3fe49ff836d19790ae61df82d528861b6436682c9071e0ae21f5cb0d07be2c6215cc3c107d61b3436a864f05723e0433287471eda101c69a42b986da3c8c796879305710fae36686d50c9e32fc65e86651f0218fc7f843bf85aa510c36c86cd05920e3c7c48f671e2e0db436a86cd1f22193c3c683bb877a32f216ac6d90d9a0b241c782d51e723ccc7988f1106da0b5c79e8f450aae0eec65a42d585920b5436c86cd071e0b5c1d183bf07b70a6c7d843bf85ae0c0c1e083bf28ca0f6c7bb8fe51fee0db42ab8cb4877f1c6426f8cb71aae0efc203822114f6056c78e43db8e3a1c6ca3285a31efa3fb41b68cbf196a11dc2a98cb11ffe131c02092de877f1c6465b93cd1efa0db479543a38db21b341c780090e323aa47508eb52596524a16ac6d90d9a0e3c7c48f931ece3c5c1b68f170e320b5c7c88f9b0aae168c67742c985aa0b24a21433b865a036205cc3c1017219946c88727077d02e636686d50c9e3fc480185a301710b2616a82c906760cd205cc7190782521405c8d66866b002436a86cd1d523ad475f8ecd0782199432782b91d790b567bd80f70602002436a86cd05aa3a8c1d1833485ab13b407b800907b60b547658335080e3f0a1edc0f700123afca438335a7ca4b9a16ad373099a0b2405b93b505aa21243ae878f01760cec19a43a3867a0dfe32586928677062403086d90d9a05cc14d8386866b168c9b984ed06060184004871d0e323aa475a8ec3078214046b18613031a4fd40b942d58b4613b426680cb01ee0c0c38e87cd0032062416a8fcd1f92104423d8493092e3b8c02080a725be0cc4309822c85ab13b416a40198f361df42d1800900323ad216ac79b0efa168c00cc3c1003251da164c0091d5a0a6c7c341b39f3a1b543668f910c9e1e3420540b7816e0bc41778f6e816f0dfc7c440b59d460a6c79b406985660066003823703763ddc2d18f7c801300649be82c9003202d49e4800900320e8c4128069016a01fc184806326f20fdc1fd821901b213b41c080b71e3207bc7d640b580320024034830907f60e0474880b70e324eec343937d07e902be2768f7080130b5400481b30032026400c9367061a5002004c1b3016e02bc05a8019001201a402b8f311e6a0cec040936b060a0b0c16283f707f608c419a433b801202dc05780b5003201a43438f33061a0fdc1fd83fd06d60c8434e83eb0d2d0b5e2768f7a816f006403480b705ae0e8c3e2882485af02dc16ac1b30593006416a8098816f006405b82d726fa123205bc019059201a418483f71d2202dc19d807f26f20e8c4128219006a4f244138fa4867700640048f3305ce256205bc019059201a418483f700c6015c38c833b00fe4de40e58bd901fa086406c84cd07b6)) (q (ReplayFast.packedGroup 6 0x1c6c1ed406980d2006405a840b03660efc7be86d50d9a1c6c35886470d4218f49df83e99a920f7474543bf8daa1b3438d83e886ff002475692cb290a3b2a0d9cfad06fe168c0d983be88172d740f4807700121b643668ecd1f02400c02f805b0b460efc26f819f05320dac1c78f6503ea4b9c11981cd04e61e544028783036e03f40b74069803202d436a86cd0e3601a47bb8fa71ff23fdc39383db8d62191c350863d1d1501a605a840900321b54366871b00d20f6c2058f7d07d31ac432383e888170f6c0d986d50d9a1c6c1cc86b10c8e1a84200c63d1b8e35221fac2cf01be4d8a1f4c7190b461c9c72a8e570cfe394a1edc1b307fa2d740f4807700123b34801819f053250fc19a8eef0082002418a8ecc866b3d9406f82cf05ad06ce04080091d5e03c40cf8299036600540208be7058106ce00482b71d5d01a605a8409003200241bf83e903663aa47b38f7d07ea0f6c0349484836702d400c837f07d2102c00c80b50e3206cc19a83c10cca10040348d68881702d41bf801907b606ca1f4c0090e321c6c7668f9d2842400c14c85a305ba3d941d1c2c717450dfe0048eaf1ed23e14343840085af3e0402d9362835b016c04080d7035a0afc162935a84eb016c13a42d581021c6c9c982be856b0f1c58c4019816a1c6c00c8081060e0afc161801d04760b8c07582b500320c1c36a86cd01aa504215ac0d90173139c36a86cd0e361adc1bf401983d21b64366801901a6035434d863901723ddc7c981f503f20e3c79282d71fed02e600c80d501a61a5c34d80c1019a02d436c86cd0e3607d40fc838f01720ad41e083a300821adc974870f00e2083426f85a305aa3ffc661857119690ad60fc81f50c722d747b38f9b1e2e016c2d1810306da51341f48278817302d405c83db07461a1c15a40b98e360b7c36c86cd071e002438c8ead1f0a3d9c7cd8f170b460db41df8b8d05322f5a00cc0b516ba07a403b80191eee3e4c02d8237078202e40048ebf00820c541f2c19f1f710c5607882b780be01c2159c0e709a602ea05ccf931f4e1c7438c871b05be3ba416580df17460acc5d8879b10921d7405d85d91fee4b1c7f984c709e62e7200cc0b50e3202e496380f90bba1a1c1ed801900be010415b806980821a1c1e080f90e324b1c5ae81e900ee1c6c2d18f7d00b601a4424875d0f1e1ee420580bb07ca0c547e1849126950f9602f80f90e324b1c0f483e527060b52205c04125d21c649638fff0e3a1b1436b847908e2350c25c92f31fc2152c786852f1aa101a603b877d0f36102c034401981f21c6496380b516ba07a403b80091d520e8c9658ecb00b608dc1df8019031621243c787b90d164fd426f468b80c201f41e081e900ee002436286d50e360ff41f2836b02da009c00980fd03761e04414879f05660b1416380a71d4e12e41d2862f04dd0f6e1e080b516ba07a403b87190e360b7c34583db0596037c5d188c71756168c23c8f7d017608dca11468b80121c64965868b1d311a1e1e080f90e324b1c004871b1d5e3eb402f85a3077e067c14c82dd1ea22e8c16692fb1dbd177607c8719258e2d740f480091d5a3e147b38f9b00be016c26c85a3077e067c97d80091d5a067c38c92c71f3603e403b8edb01be02ec3ad875d0ec2211c42488290ea21df440185dd044e17cc30885df1f32153c7c845dd81be01dc0e681b7053200045eb808e89230f7c5d8829905b911fe3b080ba817302d438c871b017212447b383c107ea13b42f685dd08fe0b7414c8f6c8bbb3da47b38f790e3a1c6c16f84c71dae125c1658b9c87eb0fd47be4491816a02e43dd8400891b133c600447f808203c402f93eb042e01c2200c05b16ba07a415a8401078208dc1fa8ffb099e11fa1fac2b5008203c402f83f488ff03c403b8fad01ce02ec3ae88490efa1e6c159840b858a4fac9aa81cd1e1a04040da4401808203c402f8f9b07eb168c15bc3bf033e01c215ac71d0e321c6c16f84c7056a0f041ed82b71f523fec16585a317450f6e38d82df0e323b7c77685a317462f5c14c83bf8db21b341c3840909bd0ade38c8497173a34f416585a31f590ad638d82df0e321b643668f851db63e6c7ca85a3092e2f1c69e8de717ae0f8414c838719bd02e65ae81e900ee00247548ec31d5a3abc02d80e7099e0f0411b80bb0eba21243be879b05660b1416582c71d323a9c03e804b26aa03ac74e80a3020207340da40b580121b6436680b5018e034c06080d503ca02e479c8f3f1d463cc403d805b05ea0ad4a218f471bae0adc15f82c309b63cbc76882c5002a00e41df82b901c23d045c9872703ea4ba41c78f111e860db42a88cf6877f124c24b8f410666144a15acf3105ea016c79f807b03ca035406980c706061a6c7a08639099e0ad415b82c31da208c41df42b59e7e0c0c7a084cf01a6035434d86391e62002475181e5018203341fa80e11da201041ed82b487eb0bd402d936e87b7081c03842b581aa034c34b830305690efe070897c8777016ca1642d786da040c17a805b0e320f0411b8cb7198a09ec2eb83bf0f290ad61999456841f1c6465f8cb708ee32c205cc0b900120b2205cc6cd016a03547bd86d50c9e034c06386d901723ddc7fc93ff03ea083a05cc0b503f21b6436682b5071e02d406a8f7b01a6031c05c81b307ea0afa15ac1f50169083e1c78f2506da) (q (ReplayFast.packedGroup 6 0x181c05ac1f90bdd02ce97a85ee815f03e428940718baa2f52034c7bf0fa900669be800b80e23ee400580711f61002e00c81f326f207549d2807b03521b64366936700e20e2408d80af081202dc26f847908ee002c74885e11e3a01640f68069051a2f5c7a98efd1dc200f406f82b880d302bc0388f9e801700640d486d90d9a4d9c0388389023602bc20484df08f202dc38c807f03e6072c07e801326f24e9403d871d0d8a1c6c03480b316ba02d426384c9258e4ba416b800b0e2605dc10b8f1d02ba1dc44148761017606b406f8ee0835b3eb47d5855119e233d2038c0af00324d9c00480711d7e3f2c7d38f2505260a645ae80591eee3d741b6823304e61e54402875903e64e949bc8ee9039a01d406f82cf0072023a038c07f0e3206b402f81f301e2067c0e5801300e106b60048eb5016f01ec0f9937903aa07349d2936700121c647578ea117b63a6474e82eb00b207b401b80b7011e1d4c424875d091a02ec76184d9258e3b2a05bc009058a0b2ca128eac815f0024057828f05223aca057c01926ce01fc00487190db21b341c781f30396009c50f80b7059201fc38c81f30396009c50f801326f2075407b93a50352046c9b3871d0d8a1b5438d86d7015e083c059829717ce18c418d82b303664b1c974854703620cd426481ad1ff23c947748f5d1fee0b343938bc8866b00a4009843c83671c7438d84c703650c6e9b381a9023607cc9d2807f0e32072c0138a1f015e4de41078013003603dc9b240af880e0a6c05742b38e3201fc0e580fd003606a408d93670e3a1c6c180830301b2131c26684ed001602d47c98f251fe63ba47fb8fe500f2140a05ac0b509bd02ce0598f1c841f002475940af89be002438e871b1d523afc7508ead06da11dc33280af1d9a0c0c26341b3835a3ee20d8c7391f2106b626f879308ee02bc1b68f670cca3e0205ac477015d02ce1b68f6c815f083c663406980b2016c78a4019801200640348ea305263cda034c019001201a400c8e910e321c6c05980b5078202bc149828d05ba3ee40d692c70d6e06c40d9871b0e324b1c35b86cd0daa19147e28fbd07ce35220d9c4731f5e4d3434f8d8c83630c2ca0a41ad87821c647cf8fc30b462e8c1638f52815f02d41e080b300323a4400481ad015e06c41458eb28363002475787190e363a9c16e83a2815f002496592db015d06b60048eaf1d7e1c6438d8ecd06fe4b1c35981b2816b006474880091d5a0a4c7c340b380320a44004828f1d6501a675a82931f61006638c871b016a006479c8f3f1e6a2d7403d8069258e3d0426780e7077a3d1c35986a31e6e3d1c798805b00123a8c36a86cd05323cbc32382330c7a3a2c4be83e31a9101a600c8f3100b63cfc03d80b51e722d740058f4500d23d1c39380b31e6e3d1c79a80091d461b1436a871b033e0a6416b8f2f0d6218c479d86a10c5239fa059cf470e4e3cfc03d8f3500123a8c08d871d0e361acc7a0948d01ce0acc35184770eb637ec42384c70fc2010496f92e10bea3d0a034cf3901660cd479b8f311e6a139c7a2935f0016002475180f100be2d7436286d50e36067c14c82d71e5e18c479d862900d206b406f81b0835b08cc02d897d26c218e416381ad0d3501a679a84e70e361a74034869706360c6418382dd17750cd67988f351e8a4d7c79c800b00123a8c078805b00be2d741fe8409033e0a6479783f503634bec76840b39e8a4d7c79c800b1e62016c5ae8f3500123a8c38d8f4101ce02cc79b819f05323cbc35b823312fa0cd431c80d30d2506b61838f3281673ce40058f3500b63d14159875b108e1e8c07383fd0d4a0c8a034c05b09ce1a5c34883070c724dba00cc0b50e321c6c03b80191f963dbc7d081ad016650ac03492c727561acc07381b1077e3ec20d8c0b31ede1b54366864f1f9251fc32081b11a910efe0048eb505323d5411982e900b618f44be406980d206b60d683bd83f21eea0d6cf6f00ee4ee47e884d90b463ec40048eb501e2017c36286d50e36067c14c81ad05ae3f1c31a83bd01020c1c161801500e10ef67aa8fa10e321c6c7c482dd058e18a45f142d7808e4b0a0d6cfa100123ad414c8f5504660ba402d871b1f9a039c4be8639035a0c1c27741ad9f42039c7aa8f89058e1a949b040699fa2168c0598fa10daa1b3438d86b10c8e1a8472a401980ee02d4004871903d22d7400c806903f24b1c0d68ebf1eee3e9c7fc8ff300b6135407386a301761d6c42387a305ae0f9419ac0f100be0cd216bd3fb1f4d06b600c80b50e361c6403492c70d6607e436c86cd035a0efc16b83bd070e0ffc1ed8d371bb60f8466b43db8d463ef21dec0b5003201a40fc81ad00120f6c1de8ea887b702d400c871900d24b1c38d86b3035a07e41df82d707b61b5436686470d4218f41f443db8daa1b3432386a1277d083e10783dd19cd0efe7e280091d9a0ef6078805f033e0cd611293cf00e106b638d8719258e1acc5ae81e900ee1b5436683fd081206b416b86470d420cd49fc8f7906461ea4402876326e6123219ac39908010b5e38d8719258e1acc36a86cd1ed2191c31e83bd1a9106ce0048ead1d860f04332895a835b0ff438c92c703f200247668faf1f023ff40788299099e039c7b2833505ae3bbc16282c727d63e7410e81ad0bd901a600c80b500d23fe47fb87271ff23e9c7bb86d50d9a) (ReplayFast.packedGroup 6 0x16f450f88df172602846024d01874e0da235ec07b161a20f43ce81d30e8e33c44d68579103a071c03c86bd0a6133c650a807700f601d45f185a913b216ec246841f085e264c27c849e99df10bc2464ce7867a1ac2671ca1500f601e433a866f1326282c50389d7197e19aa5c6c26506d12c3650a86ed161a1c2a20ac6db0b621514029841508712c362b889c283a72e4c5c681d313b204640a18135135a222c2c08cc683a701ec03a81d3161a282c4b4c66f12d219c433989fd1046264c46f86c519c5074e0e989ed12aa16e438c83c5122a33963748724961b19745864ce389460f541e88427117624540a189ac99af281c335c6810cd533161ef897883a704640e989ad0af201ec03c8cd7198a20f266bca1503a626b42bc9324997f1a2c3eb4813838e1754399c80b0bed074e65f8119142a1bb403b80750e66074c45d81371116161c2ff85178a2e1c2a399c7331026335c2ff4cbf997e335e2b689c2997f285465f8cd699bb18840164cd789e22854376870b107a20ec40e92af0e5219f434f8a0b12d21aba2d4c5d30b512f8e03b807b0a3214845f14cc780ee01ec4ac851d26421ff2662c1c7103a14cc35ec6bd0cda281a65fc5d513850ae637282b8996305042464c0b8c42187c0164c05899613c42ff4c038a421522600cae313f92f9e46f83d5079a22ec5f2c21d12f12f8e2d589d896bb2d743924bdb82860d9a5eac8230d8a2f525ecc26506c12f5e03d807517ab13ec2504bc980ee01ec2dc85c1178f27645d1c95913592e4e45d83c912a92e3648a83c512a92d763398a7a963308ec15e49d780f601d44eb4b0d93fa19dc53d4ae3940e256e03d807912b52a0e33c8a7b91be287e1e3895493c70cc420449d789fa12824bec7990e1525a603d80790cde27f4503895b8c3219b24acc51d0b5525261829426926b01f4a2f48c78b7a152a427c04d0149212ea2d935108264b5a424c84b03ce2122425c84b22be07bc8d9484b83da07a40f891608fc303e43f0484983d607a48c2484781ca037407190fa908301642ab876f25e2058a01dc0df093200ec04948398082029241bc3010d56139c34a48358cf21322418c1ed06da0572083c10703e607540e1482f83864db408a8548905b07dc116482b840205ba414c60b0e49209e27285ee90431aa41a1481b8b8e205e3738724902b1724392481183ee0892407c07905e24cda403c5c3098120163c5843883c30784392480386960d82400c49301211ab635687248feb0374018806a8fe7035c28847eb81ee144428986ad259d1f86304822a8fbf19c439247dd878207a40da47d98ce60b82295c2050a551f5607982b6821305240a8810906c11f3608281748f971e2c21e452b861a14aa3e2c5c70a8d1f0621e867525c51efe015843a8f7b1b8c392476782be1dac3b347bb825e095401647b986d60fc23d9c20102e51eb62e38724847b08f413747a98dd21b8c1dc479f808a0ada3cdc10502d91e56013810f06c609ba3c9c0ef0972029a3c8c0f9044d1e362e1822a8f17105c20a86e085b3012c16c84bf014d1e1e39785f68f030ba43bec0df00720b3c3bd438d81f214421c2c3850da60e323bdc07527891de602d897c8ee7010c15b432185d20c823b8c0791a3900d60fb803488eb0bd423a476f89b24f623b1cda9254102e606b80b88ec301d49c7475f85de4eb23aec009259501ae02b806a836b01dc0da409380ea024a04bc075012d06de03b81b6837701dc0dd408f80ea023a23ec07b08f9111602e8444837301dc0dc427780b609da13dc05b04f509e602d827882c701640b1415f80b2057a0b0c05902c1057602c815c88f701ec23d409180ea024204ac0750129120603d84808eb7210441a475990821fca3aac8410f651d4e42087788e9b210440a474790961f6239dc84727dd1ce642387ca8e6b1f043d647338f821e1a398c7c10ef51cbe408880e8e2b2044400471390221fd2388c8110fd51b1640887de8d8320bc41046a5905e1f72351c82f102d178642785e08d17213c40d46878f7e20b231bc7bf100d18d6402882a8c6720a4401400d90920032318c8490f1518be41b86c08bc320c4360400d8e6200322eec05b1fa517661af804f032a051a2dbc1f7280516d604093088577020415d45b38dc61c52244c083091102ae03e80aa814f01f405345b18dca18c21b2c6e906c90d9e37483668917020c245448f8106123a143c063050d0b0e04082c2857b020415e42bf81020afa160c0810581151e37385468b5f1c642d8454d8e3216ca2a5c7190b69152638c85ae82db01840b6417580c205d2052c07d0149028e03e80a2815301f4054416f80c205ba2a2c6e50c5d140e372863689e71b9431944ef8dca18d226fc6e70a991356373854889231b9c2a2448d8dce152a1b1c6e906c50da6374836886c31ba41b044798dc61c4a0e2c07f0389070e03f81c2839301fc0e444738e3216da238c46f0031102e380870e8803011c96f43ff80c64a921fac0091d950fa60048ec687cf002476143e580123afa1f1c0091d790f6e0048eb8877f002475743bd80123aa21d1c0091d410dfe0048e9c8637002475142c980123ad215cc6750e49061e0c382b3820a05c6030817084e7038c39941cb83ea05ce0308172836705dc0d8c04100be4d220d6c6110451046e0fc8607044d02ee07c8514816f)))) (q (q (ReplayFast.packedGroup 6 0x232c1d98d4312461cd43b488a6908b01f404083371ad51da61d287688e6b08746be894f049a371c08c835f11ea0d141ac8735108a4af41d8886c9b8f01f4040807f03c6101c39182de9b770f1c1d283d111e936e616682c721ed36de87282cb238136a6041807d0a12131a6c2c0c9018e020c1fd800a92031b741b348ad8af6228628e853290ef020c03f85bb1b09218643088a110ce049443b48a1823e0474480486190c2228409188ac9b2b1bfc98b4d918a3615a42994d439a86259a3f7c6ff02b615a408f855d0fde14ca6c6c3c711d5350e1d28d429b0b14842a54d7d80fa020420382da9ad719cc16f4d699ad224ec1ee89249ad30f641f089849abb097417047418e82214a122c371048a21126abc515098d261e4c68579130d35464d1857913a535261e189829a870f144904d418042031c0ba476987a623d20aec76902b9092602680a6848f091c12486e09a474a8c2b6866b8b9e19aa240c4d708221114a38848094f7040c53d4d1f80f6136439d4d1d82720da2678c6f50e55335e0fb80d8895f170c2578724997f03dc0fc80d89803492422f925e97cf101c2019222909b37141e68bf08fcb213441d46bb8c3218aa1b9c7e50b4d0dbe1b786bb06e52f962d1847a92ff0b2c4bf4bd7809e05324bfc08f12fe33525c9c1e7020606d25aec8cd0796230a571c737011d200606e80310fc2182428881cd10010c16040830501b12a0e071806a94f701649d84a1f81fe073c0f381b52852057a50ac0530059283e11a82cd19a9282e38286e08fff4f0c18f471583f604340ba43978e060e5c23c46b98e2a215c3ff86c10d02199c35c872885ff0bfc1fd4a07875e0d8a4fed2af0e5127b61e58c3a93270ed44c949d9876a275e2c8871693872c6c1e78d28935b146c2b185329327164c38b492f8a3624ba4bcc5d5285e25a62fc89558e5e215a497c563285e14cc3f6c7e710a51cc63f68731030124561d9871691bf04d41b148bb84ba0d82445c13d074e0d8a3ebc5c10e49127e2e0849082a31bb441f414b82a2004c0a544418d021caa0e9cb930882127c4ec8a1500ee01ec2b081d30fae27b20e9c49f13b22f940e98a0f142a01dc03d888b13da16344e189ad0dee175c4ac871510ae1cb41ee8954911728542b0807700f61f5e2e985a90cd71e7440585f8893f074c50786e30e3216fc392849f1416285403d807914f619e450389930cd6208c3628bd689431484248449f894216fc38c849e894316fc38c81d3141e1b8c2508b5d141512862df871903a6283c371872509421f5c4f689d71506264a3ebc4a103a6283c03d80750d1626b45418993143e128c46f84270cee27f2345c58d0d79128650a807b00f21f5c3458cd6893f074c50786e300f601d44b487248883285403b807b00ea127c4f6844115c626b42e385bb132612844ec44418882222c0e98a0f122a26b424888bb0da24c544bc4915893e27b450f88df0882074c50786e3125e15dc4ec87190e4a19e433b86731326143c4fe8a0b084613ec946449f97ce32fc22081d3141e1b8c24f89fd0cee1c9460086d7092226b224fccbf03a6283c371807b00ea245439286790ce6264c5058a070846127a65fc5c115c626b248ac1d3122a283a220c44119e226b44458543143e237c33c8cbe99e3110450f88df0cf2300657181d3141e1b8c49789d90e321c92497c07700f624bc4ac4bc98cde1ada24fc4fb093d11064c98bc9083e01ec03a84a30fae1a2c220842d1801110620f899311162f242a180510876110465fc1d3141e1b8c39289158d9a1c3a45dc3cf079622ec0a189149793264c20f807b00ea2f244d6444180f601d46788cbf094510de21b80170881127e24f8cbf12b5345e36a872499c703bc0534be3809a12c45d1c4130871222e44589ad15c6074c50786e300ee01ec5d1895913b21c645f18724998b1b742774be3911626b403d80751506264c2108bc997c6128a5d1c88b135a24be3ff86c103a6283c5d1841f084a27f4678892e97472e8c3fe4b0d876e11e2571cae313da2f242e187fd13261f9c2108b0c95c701dc03d807515c625644ec85bd132613e4210849f17c71f6c5d1c7e7161b4c144e14ae380f601d43ff86a515c627642de899309f2108424f4ae38ffa1f9c2bb872303a6283c28e8531083e10944fe892f8a8a1b3c387488b942a01dc03d80750d7a276444585c70b82264c4f684a189f216a43ff86a50941222e35e89d9142a01ec03a84df0a8e14645f189c30ffa1c543ce86f70bae1d6442b880b15c61574396888b13da179c2fb929d222e13e4258899291171b440e98a0f08f2074c5078b0d1116056c1d0892e961b074c5078a1525560ed4662892e95c7285437b86d103a6283c2b5857313da222c9558479125e0ed44bc83df0e591af62dd85210a8d074e0e9883d1619074e0e989fd103a2b8a0e9c1d3161a20f43ce86bd13da2f246718993174620746788bc78dca1c925d1c07700f61c645e389d9085e2e8a682c5210919338e586883d103a338c678ca1500f601e43378cd71415338e586883d0f3a1af44f68bc90e8e1b940e9807b00ea128c20f8bc70e4930161348366978f01dc03d86d70e3212345e346bd961a20f43ce874703a633c44d686bd180a10844c94c058d7a107c03d8b0d107a1e7403b81d30e8e33c44d6895913b2338c2bc88430e5e) (q (ReplayFast.packedGroup 6 0x6d677a845100be425423492531d8e4954030917700c6477427a84f90a0213fc43280cd023205e401980ff1dfa1d243a5874f0ed64ff40d5873d106248e477f9101063e06d40e681270a5a165218fc06122ee018c8ee80bf00aa003c90f82e9063e0b1405380a30962493c03d873b03ce075c8d34eff80be42540198119019a018400e80910ec2073416282bb036a482c165921e9dfb017c84a803300c245dc0bc806a9deb11ac77a49958dca1c9433a866f132933be2e38cee9df71bb43944ef590ca3bd477bc5830ad6272277ac45100be42f40d1845100be42f4432859c9de319e405084ca8bd314842f44eef90ca1652776c01f001e19c4337843a9dd706742a0859e9dd3068c1164ee7833a1672771c7251dc3034400f8ed09dbf104423d4a7b83ce29ea76dc0cd00364aec0e24ed78b761c9276ac0d1019a017c38c85ed07e93b46338848a9d9f3b1c84a4ecd80be114484a4eb580be1144812486f87423aca432c0cd1d9a02fc75a886490d3018402f84512071219643483b71d9a21bc1d688649d9b0ecc4344ecb8cde15120abc51b266505560ab8155270d3b1e229845f248521a64348a1308a24952761c3b70e2d3afe2bb856513753af675e85730b0a26ea75ec8810ad621e2757c06100be43348208553217d21a643483b31d5d3ae634b864c9d6b05dc1164eaf90d2033405f83b7045921a602f8a13213a21a4509926508ae4952434ca1310d122e695d88b89427034406685ee939b05e48bc486990d205dc06680bf12ee2732503c9eb13fb14fc39249cd939a017c1fa86e301a202fc93085110f5a27ae06880bf0a2a19c428849cd90d205dc2cb4977876608b2496d09d22fa05e48a149138c7e18f494d486990d20edc489492993fa2022489c5910ac23acc4fd8913125224b2489c9fb1d66033406885ef0ac2033c92a891307f248fc4bb86fd088627324bbc97707be284a489c0cd01a217bc92a85910ac24c9c36986eb0e02273422189eb135617dc40581c7042a065c4d688b9140e049448949cd939a26ec4e085f710124abc31d872890d71e1c39648698ac203440668881112e3abc75988690bde21ac1eb8eb490d748fc1f0886a9d6b4c7c3c3c78710ad3ace38193269d5f1c341d6934110de21961e588649d5b19c43d64ea9819a02fc1164ea79d3210f2751c4b50e49227674c888490bb227442e4ea18b7e1c9274ec889088621e2662c67704d233141b0492b876e4c9a494c92b12520d044934e9980c6187432543418a364ccc2fb834110111e0e09189ac8d130c249d14635818a030c34d41b581ee101411582250c0e069a080c101039e06da001c47d0d1218d43e9400187820b2c00181b50002001c4bf40038f064ea43d087570ee2000c04741bb8b4606ea4bfc2e712fd058e0f3810302c523f620d86e08f2f02fc05e841300a200b20c2c18502dd09ee177827a8ebf04440ba468783da058a18cc64100f6199411b877904ea1d7c3cb83190d0e1a22454c6e925a9217642e8875024a219244ec8fd113a048c45448fd823e047447e4e7380c24f5272dc57502b643848c784972319395e291843a9cab0e549984ba38b6215140298ba29c9f0d3c09983669c8300b49538547026204b41124e2b8ba61692712d24d213e113492b4dfba0d2476c22691dc93cb473c8ef866523cd23b628c87350192031c19889bc91cb235428c48e180fa020433b826905c1235603e80810662229e12e82da913709741b447ef8b2211e228cc5190fde259c6a189610e6a248c37988cb11361c2c32e895307aa0f4445388f5043a2e344a781430af2250a44dc8cb07aa229c10e894f10861cbc2c188d51136251a46ac21d0bf2253a3f7c5190e6a1fbc99380cb01921c046e385e7128e255c4b589d312be1a6c342926891a71a148bf489b8b9a173c6ed894c8fdf248c6a080830042004403f821d114e251c44d858d0b26250c0a4886d0a36047c0ad87ef223244842e685a30c1a15344a6489b8e6a1c5a28cc7351a8236ec4f2821d0a320f1c46a889b08f22384472489b9136020c010801100fe16342c9814911a6218c28d811f02b61fbc88c91210b9a168c306854d11ad238606580c9018e1c04470869b07f623b434283e124811f06041807d004a00443e084c29beb047c6c845198a3236326f3c2cf21dd350e39a80c9018e0cf44de49e593ca0f1c46a49bd87f610224dcc9b9137a174c4e849e59a8627942e689d31bb7020c03f85bf0a9927966a18dbb0e6a350406580c9018e0fec2f7821513c927ee380932693cb020403f91ad247e0f841e0889902b645ba4e9c9fb13a617544f249fb8b9e175c4fd4d43878e350a6e3c0cb018e020c03f86d10bde11ca6ddc3c7118914661e385189b53170c6d4462f8c5e1c442984d7d8cde1c9246cc5cb098d234619e86b68a331cd44628d7d11a6350c379821d11b2234428e85190b7e235a468c579010601f403f870b107a210c0e3872f0a6614c408c85ff03c6172c468849b092a440a6bec8c50e6a35046be8dbb10ee235c03f88631b8e226c0d7915d1b9b056c46a4dc780fa01fc0f181431b8d36ee6be807d00fe0f2444d813703c535f62e48d438792226a39ac3b31a8636ec39a8d7d074a371e1e288c28a33020c03f85190a3a152c46b4da98ce236a26bec8450cc60e941e2891a8ed3098416d47359b76) (ReplayFast.packedGroup 6 0xbbc00f801b001e08bc2e185c50b8210e40a785f51e112436378870a829f006c007890d029e05241d789b1133a15f44e4490d80be24348128463229d243622b8449204508be23482ef01a202fc28884b50b8e172c75f8f091d7a24341da822e9e13017c8149155089a454275fcf1d05dd243675f89b1133911a6177890d08d23c2478ec0cd017e077c0ca82269e13006c00785c50b8217d60ca814885df06d417789031dea017c2e68061217642f481c85f50aa2184c4dd490388b2205a177cf0908b23c2403082ef08e311b48c442ef836a11c47848f1d1e3e0024177817d1fd63c8496742ef9e1206d478e82ef0aa221e41d883ab12de0f2c48142ef80120bba790ceeb10613c7e22c846d01a202fc28884930a2a1a74031806100aa006c0079155246246248fa883101c607bc17484a709724a4488a807b09b2347c01893610ea21d2404882cf00d607348e6817725d53c7677e8f089e333b141f487249e13017c78490bd1d8a0fa42258f1121693c267848eeb08aa3c245038f1780be3c561f187249e270344067801f2742180695a800a88e3017c2388601204a1154814460188e21164236915488d31804789915508d2454a789c4570f5b114c8ac460180be1eb4812447188e2034405f805f0c02243477e909521363ac422486ad2126145477592ce921b2434789845708a6497a789d25308d2494277ac05f08b24bf2300c60103693b562ab89c70cc62722418c46508da4a22300c601140e3bd4326c4591fd6118c7ea46018b9a11c439280d1019e033405f8195080e08b430987eb0d5a19e41a141b5906211643268831102e06d432688311daa00243008f1305df3fac2328f112511063e177818e9e2711b44184f118e4a3bae06880bf096e3bb428949b18ae215944d84ed588da4a625b3c1ed16cd20c6326805f10624bf22f4c01f001e17a2486c05f212a426c2279098906306d4326890d1daa034405f805f1dd6144c418845508c23aec8578eed259920c605f80d10a263b54300805f1d8a42f43928eed10613c3633987249dd7193402f8eeb1e1a3c3e41890bc9e1b3bac784c05f1dff115423090ae9def0fc48514ef580be3bbe7628ebb08923ada775c1b50c9a243476a84b7140e4b3276ac0d1019a4f2a503c01f001e1b9c372843c93cf007c00784b50a8610e2486c05f217e1154866464d836a193402f801f001e2434503860507ea427485f819d0896279a509c5411da9279e4f390b6940f19344868a13140d3b9e4d287249dab3c1c757c541134911c6068805f003e4e841f2c47107c9284e02f801f001e114422590b307ce22cc84c4a07921a193402f801f001e0f8c85d9095033a11744f390ae921b119432681b50c0e24324d2c01f001e10f433a8438921b002400f800f121a114c4d2819713cf15042f4c43d0bd210e24d2c611251d243600f800f25164954459c541087a10e40ce85e98cea3c1a15cc01f001e10f415c8438863f19d495d41b58c9a17a40da88b310ca017c18f8ee7117f112c84948b390ca114c5038ef4836b17a422c81b501a203344dd85ef1d5d20c622590b48bd306d443289f500be20c42f489a50afa3bbc85e8465251117a6418864d0bd211ac503874e8bd319342f4886500be3b9c84a45e980be17a445990bc8bd320c406880cd017e22cc94c928908be4a5428885c70bd21242418c1b510ca27d445f89a50afa165441848bf836a193443289f5117e10bc33089e6916706d443289f50c9a16244408137027a22cc1e9890c917f034405f805f003e003c28884390a8222fc2338817217522fe06880bf0a22007c00784390a82017c85e881788d611b494a464d80be1934812881708d6454a44ec1c70a6d205e326805f204a455c06880cd08da455430285ee8c9b116402f902b0c9a205c4328ebd0b3a40a240bc05f0c0e18243d6d029089e409a326c05f2056018480e901f036a068c814844f0aa6409c30489ba836b017c2f9864d036a284c81541b5902e17cc76a88650c9a06d402f87ad217642544f58f092179205e2f98efe8f5b219445f81b50c9a3bdc786889d1daa219402f87ad1dd6167c29f891d1daa27ac40b47ad81a202fc02f801b21923b14831851113d60d7c3d68bd69e1b2274326805f033a284c866489d80be193484d886508960c7c849488991261c2c32d86eb1112198444e4ef78c9a3bda781c61d0b613bde77b89eb01a202fc288824d00c6017c1518ed510ca3c0c784c19d0b3e1b9c4fe4f0380be3c0c39284551d893c0e00d800f0b8e172c7818f078036003c0a681491e0b1ba495d4ef7836a219402f8f051dee4322782c05f036a42644328eeb123b112c85948bf8b0615dc2c289b1112604f409b891d07a622fa418c0d1019a17bc94c464d8c9a20c40da8a079daa034405f845908da11945038feb25124a5428889eb1d45281e76a88651dd606747ea9287140e167a781c3ab029d193622c81b51daa034405f91531e0614444f584651d46453a324c64d0d9e1922774c0cd017e3ba2418c83108b244f2418cf05032e20c2782c1b51daa034405f8eff1f7e494c92f844d0a2227ac75192489dff219477b4efd88da3bf2418c8651062167a77ec45924a53bd62ca88318a821d3e232845924851cf622692468a031ab415241b590ca017c2288ef5212a11a47639253036a44f418fc5410b29))) (q (ReplayFast.packedGroup 6 0x2408c80d1017e018402f8511015b1844304909b034e42742a7887880ab116400e403d83de155c0af401d803a00f43a78055003a0024030803d22ee05e401980d1019a02fc00d846b24a2184428884930972440406e806b0e964ff404881cd039e070c8d34055803a3bf401ec01d0012056401e805508da48c202ac03d015a281c004801d00aa017c1f180d1017e049c40b819d259e144202ac2f70232205c203847108da05e407180d1019a02fc031805523ea06ac94882e904e6100c3a4874b27fa20041af929888e3007c007845b894e17ac35e8438880f11b488a435f83de347a17bc06108e100f60568a070012007402f83e305b2056406780cd00c600f40bc82f708063ba4303846b23e648bc94b82e901c607bc3dc8a4485ef00f4031846b23e648bc93a82e901c62d9a01ec061007902b600e805f07c602b441882d9045d0bd6110821d074a217216cc0d1019a02fc0d1860b0c22089c95d85108357038c0318061231247d493b82e916cd05660d580ad02b106ae203819d0c1606ac117c4650bd106ae06780bf003e003c77683430cf219dc21d419d9e42205a0acc11901a202fc00f800f02b2067440b88310a2210e421d860f0a8e1b6c14a85b0833b101c774860d1e2d05662038f17029f033405f85cb0f19049e40b84b9106102b6503803f88ca3f5201ec46b230d007602f8009212a007402f803d217a018481c80ff1d760f8c06880bf007e049c05690bb0a2227ac95d40ad9dd2017c03090390806428c0f6806320de101c84682e906da00fc073814f015a11d403a904f03ae404a0a7c05f1d760f8c06880cd09a613d426784f7217e42e44f885ed0b5a3b8a093c05f00c240e407f803d217a00fc10e86110c0e42ec85f887310b22724093814f211a198432d8663137e27044e382950c3a3bb42d8414f80be018481c81ef09a6018c83780cf019a0ba407380ad06d60db477b412780be00f44db90bc807f068c031805f20de018481c80cd017e046c1128227217e101c201861103de423485190bb05d2039c1b684d310b202b201ec05f019a02fc00f800f007a14b42bb852f0afa42bc21c8127007e170c1158227076a27d201fc9a5007d049e01e852d003e003c02f852f215e10e44d285cb007f017c0ce403d80be018481c817b0232033400d8159029e404c01e904f03ae071201ec05f00c240e40bd811902b2053c8098ebb07c602fc007803d014a028c33c872500be12ec25e90bb08b642ba01ec05f00c240e40bd80ff03ce057c3b681ab029e404c0e68127007e00f4857905f017e0b6402f8ebb07c607820a7c05f00c240e407f822f209e079c3b3814e845f033400d873e82b3158435e899c803b017c11790bb003a119c85e414f806e073c093401d80be08bc85d814f00c240e484a8ebb07c6007c007835f02b605643068607217e1c9400e86790cee10ec509401d89a6018c02f906f019e02fc43a801d05d20bd417b908d17ce2084860401d9166018c02f906f019e015400e93d125ba177444748b3819e017c00e8079111f0af48404875819e02fc02f800f01c2039c809908d014e19c4203834290e7017c3068ebb07c61634459435f90ea08bc0a7835f0b82163402f822f21763aec1f1872512ee21cc27d888f1dda3b848578495217125de44986710cc6223a1afc05f1d760f8c1af85c311673b9c509487580be068c84a45f58b861f7a117c22f029d0d7e43a805f003e003c4398439084242ba117c05f00c240e43048611217e154485e41b58a8a1b6c246419d9d763c520a7c05f212a053c0309039033a068c85e419d8aa215ac2b8886513e9053e02f80cd017e3af485e89770b39002606880bf00be06d40a7822f001227f4757851113d63ad4459835f204a017c0ce83e30be90d7e45989eb00be1d14225835f20453ad6004822f1363017c4d84eaf845e0024509c05f13cf24744f390ae93fb0024117814f136f017c4db90af0c22279e22e90ba936f017c308891c936322fc84a491d88a224723a2c5cd01a20334030805f003e006c38c83a327421d142ab875d136d22ce02f801b001e1ba43738e9b033a0532004c4650011024e16780928c1718444f5400988b208bc00485e988d64a1a004c22f08b2490c0a7914f0012034405f85e90a2227ac0ce8fd50beb27f478345e98c22053a1bfc66f0c3a15121afcf1d0e490ae62ab8878845f053c15c822f08b2017c00f800f087215041bf853d140e3ad47889026845f08bc0a7801f0036003c2f485411d5e067421e814d06be16c40ce86d5142517a62f482b908b2017c1bf8a07204e3bac75145e988a20ae2234c9c71dda1c9215cc05f057211a48a9846b204911a602f83e3045e053c00f800f11650ae60a782b90c16017c1f184688573017c1f180d1017e144425a8468845f281c11782b91dd6017c256c20f0e4911a677582ee8573053c02f82b90a82407c89e8453227d0ae6117805f041e0ae2177ca070e4908be02f820f029e14f4234822f05de44f2234c05f041e14f480f82ef832e17a2117c05f041e1c8c00f800f029e14f421c8a070b7a3b6c25684b5036a0184229917924b246a42ab85a3136d053e06880bf003e003c1778469029e08bc2fa84b50872170428845f580be17d484a8463248517d622b8449212508be0a7846905de017c8a0909b24a6279c2269248829f) (q (ReplayFast.packedGroup 6 0xe641c2499d9d16195473f4997804e00a416180d726a126560fe83f6910b0f14442498f8052005c0a64989878630b24bfc3c3185d25de1e18c3290f330bc1e18c4490eb21d41e2887892df1b9495d495d878a34b24adc3c51add25461e58dca86b30d141ac493d8a12184a493c33305c5247637c83df0e55246610380d8922f175c638490f88364d42481c3c915f923ee388881891df106c209854491cf0f4c1e58b3491c72c241e78c4e91b718744604831866220c2467c6f50d061ca2464c1a1044d0b4615282d1054523063808644917f1a043428e6891731a043428e149167174c2ea8dfc915f04940918a3891471a043428c9c912f147471548938a62156c22385f6911f014c21e48898bae48fa3fccc01213517f62fe87f910111ace27586b2910b0f2c69c4881980e312a43cc3cb1a5121d661483c3187d21ce069822c8fcb1f943854869824a26b2410c4252609205e410881690cb0cc417148338c3220ca42ec6c110aa1caa135c43304d613ba42cc1f301b121061e98b209073109435d483184c20b8a411c3d3078a2c82410c3d3078a2c9240bcc3507922c12001c4db00050c66173831880030bac00047bb84c61eea407c1e9101d1e5608287948ef7037c3bd48018c9e26523f7c0df12fd1f866dc8db68f8307bc42047b981ea1dca190c0e30641024e01c80928f1b116448e477588b220c23b8c5c30f8106ee0f581ba8edf0bc43b8403581f200d23b3c05d0edd1d862e58ef0830b07d40c2474f876a1fba344c2010d111d261ef931e8e8b07e43f046c5874a2e32349c0dd0ec116d603b807b1e7e3cf403c8f331d223cc47ec8f470daa1b342da41c98e320724014936d01aa4d440fe800a8c9f033402f83e30e3203443a285f107e9190609a8e548097012c137460ba8b6122c2908413091901d630580750b5917a6276830701b116d6320864f03a501d61e886930bd201ec03a86c511ce19bc2da88da8d8b17a403d80750cee19cc2da89fe8d27286433988e28d230f2c1e2893c8c1716b430583c512b919b62ef86378e864ab2305c3c507a2182c33b88c88c170f142f4807b00ea01e43058bd50cd9182e30c89508bd317a433b86750c1517a62f4898f0cf20f4446d45e98cbe17a431b867107a2239a31bc5e90c170f4446745e98ce619e44cb45df824636422d6c07b00ea16b448c86710cde245c47d890f0b6b256c41186c50846128a2d6c65f121e19dc46083c711e514be380934089ef1b7432544f58dbe0e2a267c4ed040a17b213dc23704f512ee1e283c314a511d64e183c307922cb2238c4270d7511a61e983d51709101e2e08546875f1bec37886f71d190e8e32f86590cc639da1afc61d0c890c7e48192fc85ef385c2138df280d700c403540e981d220e217ac5210b5d0bbe312802c848309042da406b81ba2b8c03542d9875e4c9a15cc5c51e1900ce0198a8284e708e4143419d8d22035c3494127809a028a02ac5690ade15d4705401d808e0ada004c01d0012015422c806100be115481f405580c2017c00483a300aa007422c8e9f05b2049a0acc47b26f606da093c8692079002600e8459001102b630886e70dc6167a00fc5c70919002600e8055015a056400489b7003d02fe0eb80a4803f1674789805f0dc60b6448e400f8a3a14c2004c19d02b202b402a801d0012049c0bc800f017e017c00f8eed1dd616743038ed52195007e0bc800f0a7a3c4c177400f9e26281c00f800f087a10e44d282731d321c342cd427380c6017c139863f05b241ca139c9ab023e22e205fc70d140e14f42c688650e8a155c05f89bf0cbe11a205fc0d1017e018c02f842f1d3214444e0863f20e5049e0ac80ad003a049c139858d057109ce02a80ad024e1c340ac801d003e003c139412782b202b4093859a829f1b34392412782b2224c0ce80ad0ac2049c440814f11110ae615c886484e73a9c74e4127824e056421786611109049e0ac80ad0ac20074031801f001e10e42c681271d3a224c2ab85590c9219f444b81aba6321ca20cec4510039056605681a300a902b600e84590159053e421872f0bfd02b600480ad02f600742a9805510f2053c110821712de0f3c457414f9376160c1db89c8815b007477a80ad00be3b14031907507d2015400e800901a202fc0ce851113d6053c20190a902b21c941b6839b074e08542e3892711460494477414f80be007405f8009015a06740688511029e27ac78c419d81fe033405f805f0036003c2f98609219a07bc26e8557007a21e43ba82170c6e22bc2ef85a1038a41540e785a32032431425580a4815b017c76283e900aa00740048119019a02fc0bb80ad216a111c864819d045a0894307860909be43342ab899d084210944c4831f137d067608c81590c1e137c17a415981a2033405f851113d64aec11340ad803a3bd402f8ec507d23bac9678eeb01a202fc05640558012017c02a8159033a05e40bd909a833b056400e806100be40cc22b917a82b3002402a805f041e0074030815920663c6c226845322ea06744e64159801201540bc89b100be01540048179041e3ac40ac819d81a202fc3058611015b3a8c288405580be015405681599d9a4262093c58f10f102b602f8055003a22fc02f805500c63ac410780d1017e049c25a80ad0a021452056c055003a002408c806100be02b2093c055003a) (ReplayFast.packedGroup 6 0x33327fac5c50f793eb63768fac9fe7031406a822c9fe317240d185469fdb0d4c1c34919842624627f4c1e317ae065c0f148358b9620d27f2c5bf0a913f8e1a3834519713d966968d271eca34a26d3cda71a5d3f267ce87bd0b7e1222622c4f91f9130fe6228c43187a30fc2e98f649fc301840668fdd87ee0e127ebc5290b5d3f4e3778e3c9fa330441f08c249f9b13e462c4fc9884215dc9464d9b84c20b82546c5c50e492a2e545857f0aca2a32545cd9b0ae62a2a7e3cfc70ace3f1c2c08a8c9f8f366c2ba8a8a90973f242bf8fc689074b8c425848325d92a762be858915393f2e0108fb097972f2c2b3858114852f2e5e5857514813f26702857315493f1e2b28aae9f8b1b442484fc3818603041fc4fbd854a1e7c14f4fb98caa3a227dbc4a306c13ec6008814d1e4d3ebe37b8fa90e513eb637b86f919e93e8e32a8fa286e71bdc2eb851f06e61ca27d3c5c90a8d2e3e7d38b8e85df188c1774f498c4a3d225e6ca4702a22f327d5c42909191d2637b815b0e923ea6189855c8fcb1bb43f249ab8732300229bd42f1356214a251c25504c600b2238c0850945109e213853708e13e9e1e88c188ea30f2c60c47398e721d427d2c26306cd3d5633d87249e37086406c4e6f90a2071c6c84df39e3637ca45fc8bf1eaa39ba7d1c52f1ca13e7e2e48f9e97f32fe41e88c989f4325a43964f9f8e9e1b447c84f9d8b963c4a7cdc3d117f93e660a183629f2b15ec2fc4929925217e2038c5d300e13e4e37b86f9182d3e4609b85910a8d3e362e985d51551369e2e98da690bb217430c866896cf13ac47e9350965b2d9c1e58b2c96cf2d9c6234f898b9e17e23f7c2370fdd3e1e024814c9f0b0d147c0c6fb0a3618ba7becf310a953dee959870a9ef303542884f77822205c278acf15254513a6274945a9eeb09942794f718aca15fc5554f6f8ad6161454e4f69827e09b41b34f678aee204e4099304893b15dc24e4f65884213e42bb931d001d1f9e3fe87e7001d3d8e7a38f5f809a078a7aec51f0b9e4c327adc6d3264d3d5633f8e6a9ea703142f74f5189d2122a7a6c42126093d2613f864a9e6f187427947338cde3c0a352c66f0a05127628e842109f212740078477038e3cdc39945318a3a11dc2bb849d884213e4298849d0d4a1fa27a3c1e301d6029a7a2c015005610e2715c0470541282e372861d1415136e13385028633496c93384db063113be21584ee9bfb38ac6fe4d9d8b0636727a0cf41191e15dc6354f418b0615f46304f3f89ca12142604d5780fa020c05e80cb1aad382e70585770b063cfa02ace0b0aee160c55280551c09382e705857d1e81382e6ff85711c153d0e07c8af49e8315947184319a4ca499c8bd925323c64884907925b03de0c6279fc56b1c093cf637686f30dde346a79dc16f07093ce6310825709dd3cde65385d319013cd62e48137042609240f145fd9a1e173c2fe4f338a3e4c32798c4e90bdd3cbe325864505061a5a796c5850ad62962637cc6f190a173c63e4c6f8baa174c6374d2388ee348a2d2c4770b493cae05e80c704593ca62c4857115553c9e03f807d03c53bae2e48eeb09213c960f180eb045926ee4dd84c89e470bec15e4d7d8dca35f2790c41309153c7e14593269e3b497492584992211369e2ea8da69df71b4429c870e8d73175c77d45a58a3e175c35c85a49e370f441e58bb88b5706a42d54f198836151278bc15b076645f278ac7590ff93c4e33887bc9e2319f43584f09879636fa783c3cb1b8926c62e989b09dfb0f7ca174ef58d1e192417e86b09bfb37f46274ef18e0a18943704eed8bae174c7184c4b98962dfa775c48d026e1672774c2b7054d3b9e27c85f69dc70f445de4ee1826e06d276dc46708c211549434ed58ff61c2a766c5711c593afe2348b0895d30f445744ebd8c42095c2d84eb589c63abe27586b49d4f014c751c04f091923be33788ee9d3b0ecc19e829e95071a14541937119e13a6633786ae95fb19bc477848e947328e41e583d315f929161e98a4495eb172c99f4a3994722bd2745cc49079a2dfa6dbc4e31b6d38ae1e58e2a9be737cc6224e558d0a1bd43944e2b87a22f0a6fec3cd170937ce1e68b7a970f2e1c1e583d117892e1e5c383cd18a136e61e58dbc9b6f1424a2d4d6f97322f7c0ad8a4c814703ac0514d1f823e29a266ec6c30d8e191249ec89313d520662e1893c8a6f14dc40c4cb18baa1ca2625c3d516052c061ea8b008bc30d1437e85e0980f140c2d8843319b9300619e840891274bdc35b47118e5e1c4c38886f70a3617544494be78e0a0e2a5eac61d14331c1450c4b8d81a608925b3c3d117752cb61e68b7c8e63056c3984b058a121aba19dc33f06752bf61e88adc95eb2b641e68af495c70f4457748fd883223f2541c61b0d0a199a51cc3cf147129161e88ae694730f545b94a19850a192a509c3331399281e16e82df0d6e097c07780a48a6f1c4429b49ff854e03a417146b389c61aca4fec4e3091527d619986b693e3109c98149eb89d61a6a4e6c26105b922961e983c51149272644f83c911e522ae1e988aa938f049466349c38b8e129c27184910a4614849a849c189c614524dfc331053e0a841d882b691cf020c95384910a8e104c098802c91c7239c47149bba6a2138c26549b781aa0fe24d8c5d51c4126b62e38431196126ae376897c934b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375c2b08f2b2031375e2e48c3f0a82345a61fcf4703e608b25d1c6e503b20cf420a826704ae0a5c14a820f001210b4316870724123cd401692a726251056196833f067a076433785030b6210d436d8621050e10545d0c3b9056e0a8a20ac5c9026e151c7f884010545076633781d906fe1054372854514d71b545469190882b19bc0ec84db067a151430f86d51e7210543728a8d1b3a002461f914f229208fc0168213818e17ba0ecc66f0dca07641098eb50d621adc2838a6b17aa45840058a8c94d7076433782130d6e141c3588eb5260210543728a6b05ae08741f983b900160a941538239061618b41aa869b0c861b82535c21703b1084e0ec866f0dca084c316829717460f94546480587ba29aa109c1d90cde1b942d886d51519076610981d90cde2e8224ec20507ed084e33784150dca07647a083f30426099c3168ba300163674402859520e63abc5c3849d0cfa19241459156900b19bc0ec82130c5a2e8c20a86e51e820fcc005930104ae0d547fd42138dca19bc7a08f030b621b5436e86cf0c42201402382a705420ee4143821301ae0c2c7b241d9867a076414b82951b3a165468bd25308b2426a61fcb871bfa30fc1e68b7883b3076433783bb8dca345c2d841d98cde07641dd8ba197aa46421ddc66f250e16fc19f832d0776095c6eb829705120a5457e8ba11d0d4006382864a9d0f1abc3248f79218a0fdc2ca8e0b24ce478c8ab925b241e18f43328e8687770cfc124832d03b219bc943871d0dca16c436e86cf0c42201415e804707762e863558595063d0eee33781cd0d5e14447f9859502ee0e7c705910700d6483c16691c683b319bc94385bf0e3a1b940ec86b1232219f478182671c1612745c341d98cde4a1c2df871d26021b940ec84390056187c1aa85b1100a0a246ce8b87093a19f41dd449da60210e40158355100a1bac20f8dfd20c64c921ddc6490e0d076619f832d0cde00541338047057a3c0c14391c5054619bc94383b902ee16fc78183f3039a07640d1818b1c160eec5d0849d20012e8670391ad17414a1e19e8f41843243926cecf41079636725f4c43517d1497629085250e7d48262e48f27026e3caa12cc62104b216c281ec6dd0d9e40f2902c0c310e5480e0f9873e9c931414a304e079dda381c72451c5a18a1abc276869aa2bb45746ee4dd79bae0b0c06180d7060e3d927e9d45b00153d9628886b4819b1cfc066802c987f30fc1e28d2f1a5a174c7b243af875e3f4a44bc2e105c60ca416147e78fce225a8dec3c316e146dea0283be96f34c9441d92af236e0f741e2933d16f6174c5bc51b787962dc28d6c3d10cb63a2a87ed0e10459379e9018de7236d43d690792210596441a5dbd23724961c9c9264ba1a64a20ec9578843176e0f0c9188ba1267943c63f0920521e20b3c8dc4f51810646b275ac48f11de3d44757c66f082a3f9475a91b2891f23bc24793510a0a3aba874d0e9241243f416691c4a1d343a416382cf21e943a687482cb237948c61ef83dd17112ede5da8bb90e222eda917c3bf280a002a911c8270a99487e5cd83c516e547d609a822ca3e70f646114df38da2192a24ec3cb078612746f94fd783823f5a8e6c2fb057d47062f7854ca36723bc2454f7981823de28c8d0e50c6a1ac20fdc1fb02dd08ee11d82c087774a048c891fd236a0eec90e51ad882600b28c7c3d1078a2e928c6c0ff02bd309e19b82e2893b30a4616849d184d461e9d0800a90570e2c4158386a2df1b6c2a55161861a1a6a5d0cba50baa2e828afc1bd03ea045a53dc55714f545766cb83d91a4945663208f3aa21344245e14ccd999a174c667514f8b7e453a8abd23d24ca1c9c933514f8a5207048a48f510a9545262df8fe50b5e122c0e0823e837f06fc2d751438d66516a872c6b721ca1ac2122c6ed048a4c927fecffd22913fde385883b255e34ec65b87291fed34ee1e383cd1a75448638280cf0dc138a67fc8e28a23335dc2ea8d5ea22b499c907925324b6104431d80038cca000a884c3c71a713ca62c18f28a20314847f250fb871643de08886e0a1c3030c06083f6a047114423590949fc316c436e83609c9f16c436e861f0c420d9c097c12f00592fbe1a6834f00592fa62168e4e819f0d44870406380c6033c7f04793809a1e4a5efcbef17d2173c5ef4fdda0461a6c06a823f02ce3f72811c0cf061a408c01650ef8bce148483950e589ce1442870c353005943162728510a17b1a6c35a50bb951a1ac49a1800a9ef71bb47bd50b3a152116493b50738bce16fc2a581bf0bde13b427286b4a0c720f441d81c7255e32dc3958c3f19920f140078d2c83571bb40d54e4f8286393a0edc5c90a42152c0ed86bc9c5334e41f08cd89c0f175471448b39166381a81ec387207a0e2a82acd3b078a314281ec20107ed393e7278367069a00b2812cd8f0d0a3622811c1670709369e0a183688e531cac39483e11b4d32de3958cb70e5140662e492a7005a04c42a3500383c6081c39f4cb7923a0f7465c85d3196d236605088d880d7426c03591069b4704d41b44cb587ba0f7c65a4d9d9b3a368c2bb8dc09b3b15f46ce50019bba196c6e84ffd9ffa460a544c3d91511381e6ff85d71c0d3ff60bc90a89f1b3e3455985d715553dbe2bb8f6e9563173c5584ffb8e0e1b82664cd2907c233227fcc3df07ba330a7fbcccb06e6) (ReplayFast.packedGroup 6 0xee4924844b24a503f603f80830a95036e33780630b9600042a2861f00d626ec2cf81b100e3382c001c7751e1d00060358063006a1bac2e5866f1d7a1b942158dd700061b6c30e862d00023f5c0e0854b090a02d2000c0db05821b3c36e86d50db6375c08981110bce382c07e859f09260734000925324ca496c8d584dd0822168c0f581588003172c0008105021500062e58117000243841bc82b705421ab42cf831e800304642f38e0b0b3e07341c78849051e045425c90e900022f7c7038071179a2f8208ac5cb03ba131a089c6cf0dba00840de810d0222044c1c790e1132a0adc19682a082270a0472485cb03ae131a088cff3121d036e1dc80db01860cb477440db87720a1c5d0833f053d000e3378ebd00d6000c16080630b9619bc75e86eb006a10ac6eb85290382152c24284a717c63f5c07e81cd0222286406d41118cde16c407e80db0bde4cbc069816b0d3604a435a40db8b3e0ee41f98d9d24be46ac907910724a648f4268807703d21f7417880e100ba4e2a04dd29908b24332001c063006a36743378ebd0582036c2d880630dd600d4035842b1bae03f42cf81cd000618e42f38a1907720fcc8d5920f24ca48f43ee877f25ba063c8f18289051a123c910909b24b6015c071880e800719bc75e80db00c61bac01a806b0856375c2cf85cb0dca000c0888105021e026c085c16b1e49000e031842b0bce19bc75e80db0b621bac01a806b1bae03f4010841f0b3e172c24981cd0226033c00186d1021603445f980d31e4903461c4828b071d000e33785b10b3e1b9408b8119000643843cf83e90dc20df468b40038cde16c45c3859f0cde3af416085e70252123c08a800301a218d44394115a356483c8bd926524a648f492d85a328cd03460018ff30d35000e145866f0252179c2cf84930d3a1ad400184f11166381c7c680d10cb605441e18d6682270ee4089917b24ca155c92941138cde3af4160869d07720fcc8d5920f22f648f417887dd0efe4f04343836d23c60a24143848f0616445206dc063006a36743378ebd00c61bac01a806b0856375c08a8113021a06f4010859f170e179c3378ebd05821b940b2863914320ee41f9920f247a45ec9328fc122ae01e417881ed0dc21a3c321868d24a6478c06c84dd046e036c3bc41658bce19bc75e82c10b621b9404d823f02ca43844ca8309065a506c7de837d0dc10596337812902c908fe31a822c82cb1ad41878e4882530a54256409b87721c1c7e086e080d7018c2e5866f00d610bc770406b8012018c375866f1d7a01ac2a286db0dba187c04d896f005a08fc06385ef1bb5026e337806b0a8a187c36e86db1d7a018c01a86eb0b9626ec03e809b005a04a47058a0b022e059c0b28595170e179c1f9866f0a8a187c4dd807d0a060dfc75e82c111de3cf4992883b255e2bf4260850501b20cb4187867d035632dc3948ccc861f455c145830e95fb19bc2a286cf0dba1b5428186e5091e2d9c14a9156941719bc2a2861f0b96075c4dd496f8b9604a47eb81c1022e152c0b284850bdd0c660b3838a80d7018c03586d50cde25ba035c0630cde3af416080350b961b942d8831900fa020c03584c68007000c90e82f1250101ae063807f0106488c06483f7001601f40108177039a3fa480186ad25e6065403e8d9d21ea01aa477ce0722123fe49404003a43a4a6494f91fd253a18fc20880028633018c375866f1d7a10ac01681290b960c6429481c1118e2f8c0f1431980c61bac3378ebd085600b409485b1058200d42e586e50b2a382c2f38a0b11de0e7c0b38a19034e0a3414b8fdd0631203e26c880e94d71b443698116941704a45f1848f03c60a5c14a810d034d23be2e583f300161c92375c66f0866136a01ac5cb0cde1b9419e8ce726161c9435b8545094e10bc00582151f9600d2300d2f3063d018e33786e500c609841998f0314d616c2125c61f085a15120ecc29707c9000688b921d246a46d494080df0001034632d8da11b7e3d9c6d640cd8a0616c430f843880c719bc37281d900c6092c06880cd0d621adc346868f0a1a46cc10b82b7151a180410740cd8cde03440ec837f085a092c0318ebd1e820334904826780124062066c1d901a20dfc216824b00c619bc75e853904ce1a348d980cd21de4522066c0d104ce1a348d9868f0cfa0dfc0ec85410a72158433780631e8210b41258ebd0c3a172437292091e8e06a44ca800b019a044c3708a0b0dd637f47fb8b8716f2487a133c66f00c61ac2068c0630cde099c068866f0d6e141c37290bb151a23bc9d042678cde018c8c8424b8cde10d426d40d1843a3d02031c66f00c63c0c14b8295041e07642e48bc680c719bc19e832d04ce0344031866f0dca2a3438c8afd00310346281854505120a5481e406384ce473419f81d9086a03442888063026e150415b831e81a310d4216832d067a19bc06580d101aa033c1fb824b01a210b421a80cb047e40642ce839f02ce12b61c282890b62105636e86cf0711018e21a842d239a0cfc19e85c9241230fc1cf8063019e1054125c62104ae09f412544158b9210d47a381f3241210b433786e51c82100425642678cde1b9420a8297052a083c546841504ae099c19e81d90b9219bc0048ba30a8a1b6c30f848d026204dc6ebcf2b00592e8e20a833d00120a5414b825704ce0cfc0ec842d1746)) (q (ReplayFast.packedGroup 6 0x1fc8278081210203240638011004641bc11b818f0f1e4d646e6905f04de0b144624dcd8102420411b807f209e01f480980c9018e0b34462c76f1ded05b6063802107420edc0b690390102420403e828f0516423416d905f058e37344624991818e02f401280111fd2400c7fb899120320ecc1db822d1b5210ea80cc6550cb228024c8c08300fa404c85c90af0932264411f80c708c2000c1d983b727b5264632a8990a00719545014ffb804a00444cc843f08ee21dc4f04ff9944e032c06389f90bde42fc2ea89ca9fef4c9c06580c900461c0c34d82871fe3430431e906e9fd32844063802110de24c484a83b7111a05b481c815b13893f760409081010642e486086651436236c5044c078cea301a1aac02b00520d527ebc6750a893f2e0d882e29f5309746d14ba18ce61ef2463c0290a4e231c5d08548978f19dc5e34f9181da029239bc25d05b91a4e39b869294df03c43cf4a2d949e29bc0928a2c82c303fc0b04277846609da7c6c1af185136e66dc8c869ecf12e44274f658c2e17827a3d3fd01213d060f6918c9e7f2d140918b089e133c24644470787be1c1a79ec6e30dce1ba479e8c7b1c0a048c0928aaf1e7e2d2a196c32d05020a9279fc6e30dce085c7054f3d8afa1b9437386611c013ce608a86ae9e6b31ec0918aae959f2b3c0918c9e9e4b1a3c3584f0f83e6502a774c3a518013b861d989e2902b1b9c40a4ed7870e0e2c10090fb02dd1efe00a87be9dab098433b82e29d6b098433b85b09d5f03c4113411589da045202cc05700b2017481c4ea98dce1c6476b4e878dee3ea43964e4f8a361bdca1785d50ac63ea2459c5c9116539268c384130015390602884909baf4c0c28d930e915b22b498d85fa862f1e3c96e86310f4e0c5a6d6c6750a0536862e4848c90070e4c40148078a12201a6cec081060e05626b3d2390c7e476266acdd11a660f846694ccd860e0b0a3aac399050a0a7a1b8c7550eb20dc435f855e997f16343874cb7996e47c431d91fa996f18fc31e9292849f280c475824f12411f5e37387d6987f009421d4bf38062023a5f1c10302bd07162d081c497c30b2c173831c97bf030406a8512979b138c7904b7980262de25d1c3c517592e860ff81c2970f080c0b94b79805210ea5b3c02b00520d543c54b5185ce0c8a5a7ca5d14b2175453441fb83ea3c92086c10d03f52ce6021814c965f03c41164aff8cde339a57ec1b105392b9633982dc94170ec460045df838e177a4f5c13d06d126ee029826e92df1a34323490f875a0994464cf5b06c120d61d588348a6f15b429b48b597de00b40958362906b19bc1328ebd259216c41b2841700a204ac016480f8ff64c92400c7190b7e1ef23c0cb2f0f022004407890f16a622d441a8b50916b0ecc19e8c010e2e0a9c0fb80f1119120d65a78835167219d445a483589262d3c4b7833115ca1a741d9867b264e1b4c5f5883492df0ecc3288b4d264e1c5c15386cf080213ca487c80f169e1e04487865716a1243e33786531699203e3c08801165e203c339833d15ca243c600829f03ee0a0c477c28507f5203e5978b510a5e198c5a94801965e203c5a688010ca22d443398ae5121e194c5a988ef1069243e1d28834901f19dc40748ef8a5e0cf460081f7264e1c5c3698363032e4bd4113916101f21ad2459d2a70921224e13287408f031e04597480f84ca20d457247818f02203c5a8889316a6195c32e8b4f1e062d32449c52f07664c9c5a786cf0b6222d2407c7810c6a2d3432a88018cc22d3c2978b528c6b0cf439986b70d62140c273869b0c6a0c2c14f82a1076200723c0c78115ca203c5a7889316a220045a986531165200619e8ae5100222ca449c80f169e1e045728893116b19445a6480f8f022b9440788b3969a224e132883587a22bfa407c52f101d1e061988781169a2004407c66116a5200645a80090a5e0ecc5a7840903ee19445a886b70d620c340ac47818662098416e877f16a616c430e865b169d1dfe29783b3266a0ffc14f477987224cc23a0c39110051ca60298f508e0f1be43a0931e8d0f07cc03f80f9274d18b60f981c2812b104426b805d00f6079c3b2938100d24d649fe847b19aa06bc04a457983de15448c642f58b760bd226dc6f70e8250ba268c51b0ab513162bc8ed4898719cc19b86b0895b029417144a1a0021b741c7448f848e0b0a21cc0a110690dfe2e48f9086fb19bc26d426b8cf209aa049c0df01250de62df8fd684b319dc12c430f8b7612820c2c1050309055602c8154847f131439184c283d3014421c416b82ea05961a7836282b303e4a0741518cde16c2094c58f080d04561808cbe8227450484d817922f504462e9931e8217030c062869681fb034c06a869681b748848e391070f02478a000c6e50cde00041328fe10b620e941d586d50dba2a347b48f2b00c7002472740018cde018c00080a104c2249a000c0630b96124c34e800101fa200421780da81fb19bc28488930d5e0dfc4f584c081b719bc03185cb000214246d486b7067e036c10b859a81b7184c10592e48003018c37585cb0cde3af4000842f0496151436d848d026200d4035c009005900d603e8083099100060358063006a3aa4035859f00c600d437585cb0cde3af400085030a8a1b6c36e86cf0c3e036c70580fd005a3f5c79f85ef0406042c99780d08217) (q (ReplayFast.packedGroup 6 0x25ec49f836d0c7e058c835438f800e057c06580c907021a6c080838f0cde1ac2080c0c901961a6c011828702023fc21c7c0c901961a6c5068a171262282434083df21590e0606580c911b605b43378696810f021c0808a0886db020403f908110c6413a080c63f020105b630e87010c963c7c781415f82be0db41e1816c86f701f404090f082db0db449180c9004605b4993896b0e020f7c1438d6712ad05b605e801102d90db6127893f049e06ec13dc3c71199093e03e80810ed214620afc09b02bd06ee03e80810ed1026e3c68dcc800f001c04d81ba84270324063824e837706ec501865f0426288a127c51907e1084e6a1815f82be260a0e7c6d309ed06ee00881b9076e4b7c38b41b9817a004415b4175810601fc3688dc70b72152a0b6c3b7056d026e4378a0302da288c3288a110e0a0a1404d416d800e289c06580c90102286c0b683fd02ea259c1ee81b907260d2c45d88eb055a06ec1428a110d361a1490b41bb818e00841c2915925cd06e6040896700fa004401181b904de0a5c6b541b980fa02043ec808111d6093c15691b882eb0ff406480c707ed05b650d8a270196032400880810046260c19e884512ce23ac156816d049e09bc3aa8a110d361a148df416d9306001c979877882bf0f0c4b340b1851a379a003c0b1000e057c437900282c7020403f90670782410a0afc86f142102c600380b102d905564bd83c312ad04060648023050e032c063808100fe419c82181010d320fec8358d43078224fc49183df12d504060648023050e020c8388081020241e431d8a08816303240118287018e0fec0438937141228844af863f07c241aa043cd410192008c14380cb01021a6c04380b1020218fc4988a1707c2255a080d0670cca41e2058d07f0cca42b2043c0c900460a1c04190a5207641c465b836d1261001e06480c7000e021c38283fa810f021c04d80b1000d026e06580c91d71021e04d88c5010e001c1eb816d0192031c1fd886f0106289c4f08a1b1396154c2ac8557218e11dc4cc8da913f2114443540b18192031c477409b800e0324063808300fe02c404d84728163001c0aa80c9018e020c03f85b90a96026e36886db11de192a043c16d004a0044043809b118a21dc225843d206d026e00380cb018e020c010807f02ea17bc2f883810b7245bc8004087800e020c040807f010e41148419031210e168c0584087810e001c0638021013605d4041837b212d026e00380b1018e008404d847702ea1c141bd9327143502c6063802102ea020c03f870506f60e0480086db08e64c9c4f0409b82da104426b80070c72031c010809b016211ec3e792dd089605d41b5838104f641b2058c07f089641342d190b6813705b4003863901361684003863902da031c0128021002201fc21d81010f924dd405841018822135c31c80cb0192031c010844502ea0dec1c086490d2e36a44e9909c816305d41b5838104f6410c2d190768137104426b80c7004a0084008847b0f9e4b7422a817502de10f41b5838110ee09ec83a859113c1021e31c816d010601f4012801100fe40bc80390412076168c26e81eb0822021c23d87cf0fa24e149d484450202153c225901d207e40dc2a0843c810f020c81d807d200e00940088086800f05b402e808300fa01cc0128011010201fc1c787e11a82084c0af8849013640bc8039031208240ec2d184dd0822001c23d80878926126421d9036800f0bc42d183c10fa61f4403487a127521d940dd81b9010e001c3b7409b8e021f844fd8d41042618e403e8021010201fc058901b20ae421c1e082f101361f0c9ac9397141e2e4c83281cd039e1764815409b8106431c20884d70196031c05e8025002211142a9844b08a2026c85b90cb087a32fc2c885151a8608b2058c1ed0e0218e404180250022020403f84dd0aae02c4828908307820bc40b18445081a42c421e8877197e26e20b1c0830102420c03e901509ba017403987c3270a4d649e88a0f01be418414a908e816318e403e807f0ece1f0c9cb80b1090240241e08103037502c63b387c70c664bbc2ab84dd03da020403f90450206168c0b180b107c2178a240c6390ece4e1426e81ed00ba032c064807300fe0bc404493d101be03848239053051e24cc32442138c72020c03e8073010201fc80890a5209641fc0af9035011242aa0afc701004a00440aa8cbf0c0a1c3a0aac0cb042502260f381030822135c2ab85a30f821d9c24087c30f8e4e5ca3692ef037606dc23d815f055e0ac4044808b02a92646040907c8fc31c041d08990871f032c06480c7017a3fa43f08705050a0e7c80086dd1ce60e3a3f0cfe9144e18e40b689390f1a260c1ef87e1079624823f0c083214a104426b808120fe01f4808893906ae0eac6a08895206a056c22287c30f9218c49ba818f20d60a2c147905d0fc200e411a82509fd3289c7f48ff78e0a26427f4c9391dee37344c14ef787be42426e6c9e30a312646142864b0dba0e1a3c6c3990e691816302843d0f1902c6040807f208a40c48438767016206ea11bd00d20b20b3c83d416d932205b411b8a1a918b032c06385f090c70f0485142378102420404190b90cca430450180cb01923fe434b8da913323fec21190ae82db1c049938081210201f429783b7075a0e8411b828f051605b484682db20be0b1c43142378c72) (ReplayFast.packedGroup 6 0x17b40ec8671087e0ac41f8847306f622644da8a211336161c21344739aa2268c4ee842713150fc644189a713de26342c0842686f7001c041807d0ba6203c78e89868563221c4ea89e9140a161c2e9880e83b323941c8874111aa11cc20483d70ef2031c05e8381044e050c23f8119000e0dec1f886ed03b2103432e869f110e27a43958587263107660aa80070902197444889df13e622b44d7416391ca1de43a081630dd2020c0ec82b119c9120644389d513d222b44d442b1817a020c00882b1001507660ec872488ff224c472438191ca23543a0839108e6224c1c04473818e008420282891e750e0610e80bd1f7a0a141c0847307aa2372239c661000d10361e3896087e3001c512865d14090e0600388bd0ca622da1bdc00711d2197446e42b1856e46da0b1c0c7017a008400881df044e17040a44155818e02f40418021002201fc43b8155044e08940a485b90a961b7c0b187790e6a0d8a0b1c0c7017a0554112807f0106089c2dc854b0dbe1b442a68609023600840b7807d0102058c19882db11da0e641c5828d063d058e0aa80c7017a089403f8083044e16e42a586df0da21b242a68609004205bc00887190046146496081630cde09bc15884051ba50ac628c80cb01921ad43aa869a82c7031c05e8155044a1e3405e8155018e089411385b900fe020c2a6802102de152c36886df0a3221dc430811b00220524003838b050a058c8a085750b0226820b1c88d0cae22420aac877004216fc7d88007056208746ed86070c1201fc04185bf0a961b242e688770e321c940aa838106f6058c4c283c312d5058e1f8867502c60fe64ba865d13010fc6063802102de020c03e83f102c625c44388e5b12d9058e0b187e5079a2f2a1f8cdbb12450dee1c0815500fe020c2df854b1bb6001c158821d0c0e182436f85cd10ee36a41f8837b07f21ad433e81ab17960f347e343f9852e0c7a1bdc0070192031c1fb836106f60a6c18f437b8d6a19f40d5837b1f8d0fc6063802102de020c03e893b1132266c72d89d086f706ac0b1837b17950e062df80c9018e0ac410e83f700fe020c2a586df0da200840b7838082ab01fc04185bf0a961b2438c82b10e4a032410e80cb0ce61a5c0aa438187260e220aac6df0db61b4400383810c8e196c0aa42b18b7e02c20bac33304dd02c606580c7010601fc8e0409b859a0b2c894408b86661ac2039c6792575001e003886f0561001e1fc80730192031c011828711ca0fc40038967127e255c1d6896b02c6359a003c07311ca0fe400380650786260c4bd80c9018e0fc401182870196020c040807f075a0a8c6b4825d01364c9c0ba85f10d3632dc04592850b4602c446b43f980e60ac41c7c3ad13f50e0603e808104ba22ec1b6c28f05b50bc636986dd0c890ac60398967056223546a442b19b1a259a039c00700e624841e28966855f0ccc11bc07d010235aa117c1792271058e1ee83df1245026e8d7863f233101ce04d8073076e058c4378985127e032406383f70196249499383e102ea17c44b8888912e5058e06480c700e6026c1db83f70196058c1e588f507ba4c9c0ba85f1120e2224485416380e60edc04d80c9018e0fdc437896b12760f640afc459247101ce0af809b019603240638021004605bc4378163045e1c5c387870102ea0a1c34d85f100e60abc1e1897112e6261411b897a855f031c06585f1128e25344b58957046f175c489422f818e02f411685c5004216347d8421388b208ba0b1c0c9018e0fe20afc09b0203031c05e822481370324063933507f6026a043c8290d6d01ce06580c9010201fc380870d0d3601cc8fb91d323d648048ce83c10c76255a039c0c901961a6c0398a1713b6175c4e24073810601f4039808100fe022c65b84d9010e43b48fc919f22d247b48ff80dd05e205f453d408780fe18ec332919b0b462772003c08710de001a058c94d055a2772045c2370c7a18ec8e84007800e084c0dd808b010e020450d8a1111d602c44b382ad02020abc33786b702c60e7c14c82d70a0502c60038213037623ac50d8967055a02c40af828b132102c603e8081052602c2157c08b1422286c06580c901021a54511867f046f08dc90d42138116021c06580c90102084c99a833d0662286c50889670d2a288c47582ad0cfe422490d8291046f18fc8ea42138116021c003808110de286c5088213066623ac4b382ad046e0a4414d8162846f0204840863b211220dc22890848427032405e807d010208dc1a14163a39e18fc905408b810e2f540034087800e032c064808b010e058c14b82910e66084a0b1c61d02c63ad428c42138d2e19220b1c61d0192031c1f88eb5019202f41a18733052a0e0449c89831dee289a080d0810c7e419a043c2af0426001c04581630196032434d8101010e3f72157c007049f19dc03e80811b35058e03e808102c608de33b8d9a82c70a5c14d80c9017a14641a1866f0b621b3c99380c9018e0fc401182871272260c4b38a1107b2359a045c007011601f476a821282bf01f40408095846e025480582c7201d025616582cd20b5022e003808300fa01cc040807f049e057c0b1885b1272286c4c18d4112ce0db41ec904b20fe4044852908b206a0abc15682b101be135c20881e70206025423f938708ee4ea404581b682c7001c0af824f0192008c1c78381050e)))) (q (q (ReplayFast.packedGroup 6 0x3ccc640480992d6263464544c5902e31dc4b58c8b10123204262898d8baa329a262c96b12d219cc4008ca511d2319c63b84c51915202663b898712d625a464585cf101217dc27888bc901331dc4b58c8b07ae2024957942f194d262e2e9886a898b1bc4262498792d615ac64549858cc632924c1c52f1fe502ce0fc80b293030f841a484da8f9b0d246ca475f8ebe1f342a3497b850a26924bac6590a5e326a4b9c5931d8525c627380e092db163448a496b9102087440b4637823e18dc157496997020f1c61a49618cee0cc44e6495f886e10f402692e292b7256c74486851d1d256e34086831d09255e7468e950cfe3a4a18bc2cf01be00e418b495389ce300407c80e0929b0eb446e49478ae22a724a1cf390d6d24fe7b78f71153e15cc6ff493b8b8e124249cc541120d2406308838c8bdb24042f690da926f01442a09301029924ce184828692630ea4494c3610da611e2493c58d0e2d24961e28bae92470f845d7492188f6191a48dc56d1219244e65483c51b25244627691608d531aa439242b5856a2b741e18ada856b0f3415a490b87aa0f245d7490780a2263c21e4901810a17b48b182cf22d523e600a8027029123d60618b8c91df009c0158f45180e10f2475c0510f9511fe23f88eb023e049453048eb9542047463240a981d602a226cc4d917c923a63398ea8809303ac02480a491bb3d6c1b148db8eb220347c448d9996a332a46bc5d31251189e7038e7087470e8c31386610cb639d2313c3a31cfa189c1d18fb891ab066c3dc48cd8756368a465c6f712d232c2462c5c71e25230e339825f124d22f633983370d6d22de5f78366915f240427948ad8862007a44cc741009e1de21cac34b072a04e41b2489384ba200a444c67905c5220e0148017028d21de43b811f02462c1a43bcb43023a31a2255c4e30956516a438cb69023a32a2436d179227e05e484c48638d3e1a8491947858f0a3242418c8311ab121864ad8c848227044c430911b02fe40ca430c17d02f6407a42dc2ad0886482a424d193219e05e48ad483f866e102241bc6730cf2144a418c3c518e109161f0834902b615d4122482987ae3dea0a7c6c3029d203e1e38c2e8f0b0f146bc4757840a17ba32ec02d254e10a46d044d38cf2236223dc6dd0d9e0e1a239c67704c23c0a070c30d19ad01a6239865d07be0f8453b400589a6038424b85a3036e1e149d480690eae11ec0028090900b12ac671801713f90c5618a90d48fdb129c28947e181f61f823f2d351091616f42d74315862a116480247e18602503a3ecc18d27b51f3e2e0848c862b435418a90d70802112c8694315862a118486943158f9e011c18a47d3821e43da3e8c78b14291f3e0cf90d084eb18fc13a47c9894e2f323e0c3612662013c0a447a1a0aa0f0c4f6478d96b60f246c1476f97860f0c5d747378ce60ccc39b47698ab60f1c1e68c248ecf33546c583d91a351d9668a8dcb07b2360a39ac73519a20f84698473587be0f7465d46c999aa0f7c1ee8cbc8d2b1a545c58b9b07c22f1234ad23117320f645d8465d88e62a2454a463384e60a9a239c47314e91816714915c8bf7333c1f08d2e8bdb17b416682c721b917b686c82cb22c9178e1e18b9e8bb310fc55345818b02176456f812315b1176608e811f16e916065208a29024a28ea0dfc5bf037d156e1e583d1078a2e6a25dc4bb14ee0f2c528455994fe0f1452f44f783ea05ba17bc2f71ced137626e863d0c7e3fba26ecf7f0c763dca240c45108d63aea23fca331682048c5814473900a29b221fc8af1a3e2c2a206c3dd07be32e21fcc3e110d50fc66768d5507b236920eccd6119ee0f646d941bb8a3e156a0bac7ed001d058e22e9294804b0054015843c800f05d40ec866f004a001c13283ab1fc1001e0ba81d9000e1c240008163037628e20b1c1d91a8605d40b181d8872325542fd4175800e19840ba437b867a0a9a11bc14306f505d60ba8911046e0f2c4ba423782ea24440ec884507a223720bac95303b205d41e388dc83b3076411b4381850a0a92127c41f1fad07660ec824f081a23a21bdc5c91e4d0ac609a8f2683770ccc0dd42af8a36159c29940358cea00d213dc393266105d603e80810ce635720aac2650e6500d62e3842f006900960038155004a05d40ec827b0cb6283430e8eb507a223a213dc025046f0764003866114010766331800682eb001c331891a818f19dc418402582aa031c05e8025045a21140ba88c3078e23d20bac0c7017a00941168845078a0f44465402583b2055411b802502ea09ec03e80810fb105d6008802302e908de01281550022008c157823704dd0abe0ec815500fa020416d827b96ba0f441e688f883b3211428c833d002205540128023108a09bc05e82b707320a9a012c025108a14640b1c33d0cde032c06486b117aa1a6a012c66f0dca031c05e82250b8a032c064802507ee461c392415582aa031c05e8163044a08b42e28f27028609ec08c81d905620f1c15788cc84f705540b180c7017a08b411285c51e4e04640a181d904f60f0c1fc800684f7055406380bd02c6089411685c51e4e050c470811903b209ec158c15502c6031c05e822d044a1714793811902860f0c0ecc007128621b44a6883f0de2251a0b1c8e50e82004423f824d0ef204641c88155000e032c06380bd004a0e04113814302c6) (q (ReplayFast.packedGroup 6 0x13a251c009094528060048a00825b0024096483f801220fa17cc00905f107f600481fc928700244a14809801220223f6c0090fd90cee004833a916f002445b48ef801223ba177c00905dd1f4600487d08e53002439447e180121f82070c00901c11976004865c963b002478d4b1780124482587c00918152c1e0048d9c82b300240ac468780121a1a41ac009106922d600488b4822b002408a491980122462580c0091ea12b9e0048bee95cb00245f440cf8012033a473c00911cd24d600489348a570024295432f80120cba570c009257d036600480d895bf002495347998b9e1e624bec6f10ace25f22d5c6790f7910e6050843903c611bc2d54add843a165a553c67901420b82552c67301152a8612e8331074a0da497982a6953f00247db44d38ce24b5a242c429127504be004813f025d0ca600480a10f760ca419c85cb03c6216428284d3090a225c01392028fa71f4c0b74a9d84d219dc7f04a8982862f6c36f8da094f7050c5ed86df0a8d29e637c83e11f4128ce3388ce4942715a49814981828636824b1c5bb1a0923b604a90e902fa17b2445ccbf0b1a1b4420344898b421222444c143055d1f6e51991848f770284444474f82863684323c6df06c513563398ce4894b1704309408d9466460a030c0511ebd017e5228b0116f900b632f8e6c803f0ec444d8215005a164400f808d0762226c10a801f078e0f243308ae6805b04f41d3933100be2394016405f80be01840d3402d827a340444586df09aa014c2a385c7069e04a4369874f0f7600b421683a71a024cc4369872301561b7425286450745129636e86d3094a0a244c044a5894a102410683fa894b035c1808a1281570cf410f90e4811b0f24323401f8442222c369874f0dbe04f468083a714f212942468da1003e16ec44d826504c602ac3ed8d811a8e2ca46af8d6d175e108c27c85cf011a443c96391128fb704f46808265074e226c44586df094a368433086ba8e9b13e427f8d44894b0e9c09e889b027a340402983a7266223b4445834f0f761294035842d042a1aee5d383d51645129609e8d0100a6107c53c83a7266223b444586d30e9e09341a786df0f7619845d78963005a266c10a8d47165213e404684a50fb61d3435d8d8e94f30e9c09e933111da222c369874f1a020d3c3dd80091aee29e4029802d085a29ea53cc3a711161b4c3a78d7714f2331453dc6611ae129e609e888b0dbe368459083d517491eee1a6888a836b19d421785c703690abe2e484de84f7047c157401b8052006c13d87bb1005216603f885894eb318c2108c54922f31bc48b8c7e94db19d478141638896058a531ce2d055e38224dac6f1136929062e084de946f4a9c2464a339466155c2a89276946749e42a9928094533a4416f4a278e321b84294c5290a4e00b24efc6db13bd28960fb822a944707e43094a2187920f14584422f845e4242245c4eb0915285e29481168bd302042f44a159bbe10946f549dd8182035428a43eb87d627745954a138812087c0704917922e324248ed2a925622472508d3270b35256e43b8a35024a29924abc3d315c1242e4858b290c8f0f1c577409b81360c52093c95b12ad03b62e185090d6e131c076812689471b7c291852509462f6a2a7c54f0aa24602260c6d30dba191a093c4c7024e1302396c6f50ba61cb2507c1ff26d9024e04993c327d9283627385149413004461f4a0584c20ccc3528bc912ea0b8a2ecd02102fa447221fc43f0bb22d1c08e8c6c940719846da43eb93ba0faa500c25304be00b24eec9dd166e0f8458749d5940227545284a01823a047c61449f393e63cfc08f811d18d527ce5528a37024a299a4f7c3df13db0f7460749e9a3e630ea4efc11705dd21c64388ad493bb0f741ec8b1693b7142435b49d593aa2c6c0918a2e93ab049408e8a788ecb37241e18d7e8e6b1cd43b249d39a620f3c59149d18da61b2c36c86df091d273636e86d30db21b7c1238e91199a191a4e2c9c518560f2457d49c587a60f1458e49b9878a320a4dac6f30dda33da419c8330fe126be3738eac93533eb437f8d2492e3381c72e412d825a04ec01642f981f225c20f8c1f105f11c462b28710934f1bdc65848c7890e231a4d2c0df17c118d63378634928f009c4a349a38db637ca4d0c4d71dbd066e0cd87728ed30b143b447d983ea1f624cdc5c71f5526461d58fa8900f19c4403498f866e2b922bcc17b0af10ebe38483ae931b19cc61349878b76300a024c1dd0091261636686d51303192c0ce464f81f2193c003897092eb03bc7b348978ce6225a4b5ced11f9125a632f8fa2928f004c8a748e78b92239a3cac0130f290ebe37683ae9097251c42549538cee284a427c3511de118ce31982a4861f03ac42740bf81d602fa027c04f2645051e0a3814b00a20c3a459c1e717c509d61748274833306643dc47ff85962fca3f6c04f005a051c5eb826f085a22ca258c04d082612c421d430589c61fb217cc2f9287907f60fe8304811f037c3ff808e89eb1b4427a48819d9e4942435c5c10b1a184a41fc14102620bba40bc7191d4113162628880902b1754435480d8ce62052262c4c519462614262897519452026261895311791fee0ad89808f331fec48644c592d6322c4b4867318ee261c262883f102e085453188090bf220343cc8759121a32941ce8801183a) (ReplayFast.packedGroup 6 0x1566450897d1c41087e1d78653043e2d8c1e48d8a843f1cac4288853038e087c6a783c717a1087e450897d1c450186490801b0e12001c030867d043e20ec1eb83ed067a15643bc8119020e0be435b87230ce21a6c27684eb25ea15340a183af00aa19842ba8e391cf639347328d231bdd15d6395885110ae071c3978a63136217e22acc00712420e64404883b07da0f5c10f80610cfa006c3a1869b09da13ac97a91010f3215642c38e2d1cca15d47bd45878b0e3dec5fc47998ca61f443cc85750b0e38ba3cccf7b1c7a39ac3cc8e528fa32a041e38a488e87018410f883b07ae19f438480550cc23dec5f1421f9242001c1cd8743003e087a3a1c709124201843a187790b2a3ba409587b583260c7a3a1c39b1242001c10fc80912bd04ae1f6820d000e139c10f80d880e30cf41cd840880c32484384883b07de339c19e86710d6a03e4030877925e601c41138143171610dc2cf800280e320ec1cc8921067a339c00380610ef24bcc15283830e8209541a5871f00361ed4384812b003e065c3e8807080c324841cc883b07de0cf435a800719ce03e433884c300361c244b78fbd044e09f43a1859d00c24bcc09887ed054d1d0e330865b1c66397c6498ac50e8638324b7c9210986257e10a805e90770e64600892090531a343478b1c865f001c1978f2501b11e0e0608f5280bf198402f43e587ca46da3b1c6e715be2c5a15ac2b5079e0f541e48b9a8d730f345d246258e3e1ada2f7c145178917962e385e50a8e1244214812c8bcb171c2918adf025a10c426f45378c4a14da2b3c5ef03fe152a29bc6db0c4604b42a344a18a0e03621cac6710a12257c403433b8ce22c120d5ce410a8d04ee3308d9e809f013c246404580a638aa00dc921008a06ac00d813b17760e542b8833a872b1984623433b924201140d5801b027628dc14286490cfa3dec1ee82018cc230c209dc2850e0a080200dc1ab1242011400d839517760cec2b3813b151d0cee29b81ab072a28dc4148c0a8357248402283cb140215c44908045079625fc00d8285067606ac250867d0a6d1286992883b255e28043828f7b0d720f5c5018a170b7216bc08684a083570a142e6876303550cee4908045079628044bf801b050a0e7c50c8a030c921a3c3468c0b073e0a1400385b913461e0c2f2833b0a551e0e4ca85ae82770e7c14287050632001c09d46378cc22ab229bc2850c9101b65658e130c6e2d6a022c399067a1d541c08a6f07320cf41c08755008a0a1438280070632302c106806f05de0fb44b780d880370a14382806d0a6e006c3c1820186960e4c10047839e522eec3c18bee803728dc00d82288a6f01b4142839f072a28dc5dd853717df19846434bbb8cc231ca547c66118c528de3308c98909f0f3c57d48298cfa20a2036c28500da0f2c794897f109e1e0c500c6611b55213e3308dbc8f074c9441d92af134e1d8e33e86488b07198470941378cc22b2a036c3cb12fe198438487631242302c1eb839f050a1c1418c806d000e36f46d58d9f14321754a1786e70f0636d442b87190b761cbc4278ee71b3204dc2c18333053e231c5004137826e28da4bfc6611b95160e59883d5177511ee2c186611d9901b614287051242001c296806d08f60e6419e88090eaa0e04022897f04de0d2c00d838b0f2a1f024bfc02706a20e1c2b6838a88f715f44bf847b072619845f7497f92fe01b43308c07151d25fe03683cb08f60e4c4bf4bef9932321c6398bdba64a1c44421447b80da0a14382847b069608061c3838b21c2080467f8fbc88f7198423d497f8afa1e844bf932510861cbc1e184bb17de30aa036c2850e0a2484003839f0632302c5ed83ef07da0cf41c0806f00da0364177896e97b719845ed4c0b873e3fda19dc33b00de0e025edc395073e0a145ed4395873e0a143828319000e0e52603cdbd0e8636aa5edcbdb079611ee64c8c8708f631ca5edcdbd1b5611ec6e54395872a0bbc8004a198e0a2f6c36e900082771e0c094813b05de2862601c2ad241d2486330892097e70f4c5af447b8e0a400436e847b07160f5c0a98e4e97df17547ca4be997d20f2c1e18c3697d334dc1e28c4c97cb0f2c63c4bc5826601aa490c6631afe24845e24be399320f146c14bdb8bae147c1c3838b07ae054c7434a178db6400218cc3530631248638483a30cc6006c490464187962a3a0e0c1c1142d006e38286410696001c00d8393050a20aa490cbdb192915b61f7816e8a6f1c1429b856d0cfa0f5c4904be187aa2fc21cac263072915b62ea856d03552f6e1e28d7e979b324c5e5c3d316a92f161e48b56978719ec6724bb184ba1eea5cfc33d19ce1ad4338838c93b719c44ed44a3846e128a5ccc6711e092e4e0ad84da95fb128c2a3486586622bf44324b8d8b8622a25c5c21d1c1510e62e58438848f091c160400996f2002209ec3b11011007e09e801e822f045c456806a9703031406a822489372e0424d8497092a43fa24dd2450936440a5c0d10524b212649234b75a406078a030c5c90d7a151c26f85250a46480c0304b5d8b3a0aba59bc5c9028629ec157840700a6395a595cb6708750186030843a946f26b432e491b85461f5414f41fb821a07ea3c1c6db14311d0e3c18743123500260048a368bd300242f4485980122162513c009144d14a6004852893bf00244ef404f8012))) (q (ReplayFast.packedGroup 6 0x1e7c1dc8f7b041e345451b82b907a60522094c24d0036198439a83f30b1e04a408c824505320d64236845521450d6600d8f7b06b228da122c73507e648e422a8244840301b42e0801b07e619cc19986b109aa1c24256820089ab135439b8fd90015080610082e2895b19cc19986b70a1a276c2e0858f042e176c00b84ac8bb7001c2ed8f490f7e3f122edc2e3025a25d426f432f8ce6130c45e868d065d027e0558473013d0d66385883d0f560f2c1ac8cd08427084c4f3447ba04609ee84c845924a108061dc80ef83620a9a04fc0ab013e198423d801b0e6a2a9433e8f7b00bd027e055837d00da027c14580ef0bb62032077c0ab117a0cdc03688e90ce61c24077813d228616744e140ef8156130c34788bd066e01b4339825304be0b0c16f80ef014a26bc327800a813f130c34688bd131e26340778511013e3a444df40ab80da080405586350cde092c00d873304f61a341f991870fad18d605582010e6619bc13d868d067a2f24197c50d04220cba0b4c3d5147502ae100873304ca080438480ab04021ccc036861d00de19bc13d868d067a05a22a2c5710b1218da100c743040201b400f801b1069080633085450cc218d20a4cb5b16460f847bd406d80da11cc0a482010ca7198c2c1c58307860f345d6458397820f1c69b4149829208742c1806d04ca05242c1820100da1c2478186750a1e0e946d183690b3e18020a4c06d0b06194c13292ff074a0d3c79b836900a208840a446538b06080403683a504ca3c0c33a850f1e6e4c04384836900a205242ca87b48bff099453645838402198c1c9427b8d620a24324420180da11cc03687330e120004132815982b20f1c1e483c515b105660ac8b7107a62b6a0acc3d507a22bca09dcc0f07a22e22045caa1078a3252036c06d0cc2198c0458e7f1c6a383c09d876517b639845508c950cda0884563413b80da04de331866117ea1984331865280db01b4045c6610ae215f4700406d8cc20804339801b02b201b46748583011604ea036c2010cc2006c13d8e391a2a0ccc954883d038e3d346f785ff026e2ec403645ff900620a451b427b8cc208040ac86730bfe09ec397808b06664aa441e8843038e1c447a687d08e5f19cc0458daa84f7006c6798a71066609ec95645ff840219840ac85ff105219cc00d89b506661c2c41e8843038e1cbc3888f4d0fda1f466de89db1b311cbe6d583cb177517fe00d8cf30666243413dc83d1086071c3888f4d1a06276c670415984f617fc992883d1086071c39781588bff2a84404427b827a2a8409b4159917a13c4261868f000e1f440ac85ff042208247168abd04f62d32045c91d0cfa022a100c6610a9a080400d882f106b3ba419e83a503ee1e62417c20100361d8e3b18ee8848b0fcc39a923c84031984596866112be006c09b8b8f0c6a08045dd41379c72160c51b866d026d0806100824514bd20a6374825d07561cdc4e683609013318c1e98b3f10120f2c09d4809800e130c1048828900719843318e7f12a204f6003813c8fdb3c4448e47d1800e130c45e868f041a05623ccc3fb0f1b030c1418fbc8a9b1534995476387e6088410683fb01ae1a3c5cf47438cc24cac330854d879a1532375cbf50ca70f1c6bf45458a8a2df231ac3c507a22e9a2a2c3c7040114a632d8d868a17027406644f388563f5a196c047063d05a61c68bc8826310b4196406f885e3f5a00dc13100de006c0b48bd507cb198c1f2436584ca0d92098c66309e5013e2e48675036a36b4098804e89e7196c329806f078a361a219c5290a9110562288dd687cb196c64e439f96fe0f1c619439b87a20f145d4439387262e0c1e38c3687270f445d1438995be03b21b2c00709e622bc30f86210bdd0cb630e84350ec50a060858a0c81db04b4094404f84961b9400385450db61b54367804e80df1c2400d80010cde281403740ab800228e2037c01b0cde01bc384800117aa03b40558a39000e0cf457f89ab05f22f220f4c3e5001505a6132880282cf0e6c1f78169070902ae75e800707260d2c13292c90b620d9430f85ef03d101be384801b000202ac03782290cde0cf457f86b70257139c1c640ab803601bc0558709000204ac1cf8a390cde0ccc13082dd1d220a7a095c007069620d2055c66f0155033e7bc933880e3001c28185b1086a2c3a037c6530e12006c000806f04521bac1cc833d15fe2f24273850b056e0cb434d406f803601bc1308709050210cc21580070002033c41a8a390cde0cf457f86b7025601c2037c01b050210cc21580070cde3af40358167073e1c2400085b10c6a10541c4806f14490e26153833f14490df600388088503006c33780071b5a151436e86cf06fa0e7c587831902ce0a04144838903ee1adc282c50b0a0a0362329cbd5003518ae25a8d7c86770ccc15c86730e321adc6db90ba81db0cec3388509127a03b22c3c3cb1d1515d65de83c71a6515661e48b308a9b0f1c698401b8cb6006a02fcd830786372a00dc6610036017c7838c93112621321d7c8fb0c55087e1e183cd175102a61e58ca080c316e4392405f9242006c003806110760f5c1f683ef07320cf4404821d13b6088c05480d90a0e1adc35a87230cfa24442758613105e15342b0805f0ef2046410f85410cc2196c24d8dea843f006c1d7821f0f1a1cac4288853038e15646a683c9167d) (q (ReplayFast.packedGroup 6 0x1ae470d8ad516d2047c8a088f90a8a30246c982c1180515d62ba86a28eaf38943ab867f0d0238f4568815b1a3515d64878aa10ae91d5e8ba844b22ed15d632f8574855b35341568bce8d471a8c297890f0dd738ec32a8e348d474cd41d481650f061a8c589815b0a5e2dac0ce88d316bd1a8e99a87570f0637d43f486a30752243c9938aa10da60d8412688390dd51e0e297890f159a195456347579c06387455183a902ca33ac0ad852f033a22e48bf4139844204e22ffc2ad17a510565ac83c91b010a0660483c71b2504e61d387570fae04e42ca8e0b082a39c4340865f24ce398c140925f0bfe37a220ac1390b2a382c27f925f0a1e0a0493386810bfe197c74041398b2a382c74a8e6d16d238fc70d85d50dee49943c192d324be13e46fc84151cfa04e41ea8c08882b109420a47ed89f237e23ebc3a70b2a382c35c47d196d20f246c94757874e1d5c38b47cd9d8e111c849476981ae4e523abc3a7032e2372102c2050eae1cbe06b83fa8d73049c3b44589a1361134929448389061cba2b8d2f5017513be1d4871689072a842f144398b1215c443e442b8b862064284880714464e3219cc5090906206217dc7bb154e0bec247426b878a1312052c339014a225a134ccd1078632ea09cc26b11c209a46628361027210aa007c8a1001e046421c426b84d219e41b3826b0dba13ba135c26911c20d9c45b86dd04d504fe09f83c30d711f2e4ae8c42885710ac573413f827e2ee23e0c61506c51ed61e683cb14751eae2e48252867319cc061833913a20b723ccc95b10ee2a8a3b4c19d24cd01c603883c3079a2e72031c8e10cee16c436e806285fb0bf414347678cde4b22031cf6900c51d963748a8c8e87128c4c046f18796334a100c26504011356339825d06660b8c2e087d707e6002c26a93f68c2b1b7c30a46cb8de226a2364c6cb139907ae06e87fe8047008c0f542018e8608dc10044d38a12134a362c5c914f5187e2de88c689e7187c279466d8a46266a29fc19703be14fc0a5456d8e360b821c5c34b0f81022603d808886e31bfc1b841eb802a23ba002c1eb00090e1e9d0896a81572f7c0b9401f874a02ac00f42b3850a0e2c99881050ada0e1a084c21d0b3901461d2861d04ca3dd4362805102110596159816502e1178e2f183d5078e2c922f1cbab07922baa2a2c331074a22ec12e86e90a8a19b2077c3a51136051419886c91d2203ba063c0c7079a178a3a3c747079e0f0c517474794620f2453b4743846e2b92399c733177e0f1c69a4733879a0f0c5d5472f9a6a0f24599470b8ce61f5a379c283064e0a72170c2e30de60b82384caa70f761bce19382c28d9322ec12e829d03620adc45380c313a11aee666864881df097407788a68cdb0a9c4e680e9114d194e600833d0f3101c60388bb287e30fc466483df078632ca31bc6e911d63e943e546358a2a08fa317c6df13361852129c23704a518561a685ef115a2b9a2edc3e10f99161e1d286df0a4a148c54f457d8b0e3b8c7454439883e10e22bac6bb078e4cea2acc55913a5156e2ad8b27078e2bb22adc3c907aa2eb22a2c6790a8915661e1855884db1a044d3420182862a246d0826d040115161d286e904ba0cc445d89cd05b914a61e98b488a17001c36884ad9e922b7a23bd17302fa4242238cbe51b5d0ffe63983cb1b550f964bb8c48873f0f141e58d328737027446143938d921d9a1b2cc41078630aa10fc21f0ae90d6619e82a7054a09cc184840884a7050c57e413f878e34ba09dc13b078e0f145b7412f827e098c12a812e827f0d841b4813f15cd04be0978ae706c5092e2ad8769237a2dca063cbb5078e34a2038c3c71a4d01b603680c70e120e8c038801b000e198c32d8d19049619dc12c8a9d1d6a4b241d586dd0c3e107c5668c050b124aa408c85ef107a227470a424b818e01b4331865b17fa0f1c29440c780da01c41258007018e094c337826500c6054436e8f6884a71984036865b00e2092c5f883c71af5092e00d82458ce61cdc12e833307fe0b8c150829f075606c2063c06d018e01c413281510dba2fac15a40c78cb619845f08b5480e301b438486610cb601c41f28c930002198432d8c93065e196c62540718cb6198c330824500da006c1298e751a323a0c3798359009e37c41c983650cee0984125850300e2107c4a38e5108ee1c2c1e5883d1b9e1d1c23880c6872715c471d43658cc6196c0368f9a809f10bc027435980da196c3318bf304a701b4129865b0cc21c24000835884a7094c0368364848b094c03686610cc6196c1228e75193a385433b82611d6a15f42818615083e006c68c83450de63854317851b1c750d963398a050cb619845e5424584a619cc32d866100da09141b28c93066609843dd850b05c50d9638480010cb619840368359878a35ea122c06d048a094c197c6731409097e2108a1484a701b432d839b073d091632d86611799080612d8ade813f19e440d408b97ba0f545a4406d811611cc036809f0ca504a613288cc80db022c0368129000e0d940a4c6c517d604de216834d0bdd04a6331809f072502ae13289ea8117027c331866101561d9404f86630cc235fc04f86630cc2022a055c137013f02ac239806d0dce02ac04f85c10ce6198400d8709000e0cbc1f9873506661ac435b867d0a1a26d426a820104a6097c56f81290a8a) (ReplayFast.packedGroup 6 0x1bcc5c0830f06ba1fac18f4049856a226c45d834f0db21b7c00f853b0b8216342a08b810c2218b430385af11520124036945b0749150e54983c3150d14ee00f82288a3335dc1e48b5289df03d41b4449b8e021672241c0c3050d10e63748369036203cc061835c87cf0e4c32a873487531e540b843a7a472114491d434381a603041a142b5803e0ad216cc2d9123502c630f85bd016201aa1d2c49b1a8e0f2459d438b8bce0e2a1cbcf7d0b5d0e2e93283839c0e189c4b885cf1c850dee6c483c717fd0da63cf82b700860da21aec48f05b50d2e5fb83c71b0108be117917286732fdc32f8c0884731c7438c871b00163924401414980fa020c05e80cb0c69042621b82128007000c3ba8efe81170424045844d08be49d2084d26d2142114c93540ef8a1e10dc0a4405194de178a00fc0ef074a007c0288369042a29ba077d2f3003f014410e8051003e08541d481090b2e03bc3a7401f8212014410e8595003e1672084c4ef047201440848215043a1ad41f4831f096e3c12084c051021208743ff42d985fa0a9a129c2b304a610da11cc0511112085431e4149874e117423290c8821308e402882150292042456e83a901dd05262778148856717242e58436829308e402882b300020b640a186c50292151a16cc051000208e410a884b086e0fa451942b3847201442e485cb000210da11cc23900a2085408483a90e9e2b72084c10900a108e602883a5042a13bc3a7863c80a30e9402841498dae148c02989af0875022e8518447214d0146028801f011603c43ab4137a6ae1022099c72f157e13ec54c40efa64e1c5c369854106c5022e02880ef01161704099874106c20da428c86d9069a05146728545029210a409b837b0cf505261098051011604cc1b086df0c22127a099c0510116007c11c8133067a0524152416b82d641a212dc17922ed05261088ee904aa194c49941338472014404580ef0dd21de444c834b02664d540a4853b0a82096c1c5843b1dd20cf420b91b70dc20e0c152425b8ce23aa419c41498116014400f8149093e0e5c16c8586847303bc028823900a60acc28c825b01de0acc28c8051011608e4029835d0b8209542ab85450cf6104c672800b080a46da159c23900a21de409982b3071710b40038ae08567014411c80ef0116014c1ae8397003e0acc1d1435d8b8215043bc83630a321b6457386b919ca10b433d423980a2022c0778149093e08e428c85868473127c36884790db61b5c2e0864706ba051400f86e91dae08e456f82d9800610e41f3420d95aa197c564414984261844045c051003e022c1b083690db205244d7820d0a820b62106c08b06c21b640288149135e1b7c00f86e90716124439188d11ef208321c5c051003e0e2c2ce414980a2022c1b0834d06d2051407787410a32151436c8149026e150c2148bc28293022c241893100a2007c35a83610dbe24ec28787f88117014400f808b0292167435a83e9135e0b6697a838d063d052616c808b8292022c13283a28ec712a420e414980a2007c24185b30d6a01b40a4425b84b610b42a240ef80a2007c077448380a2007c2ce808b80a20ff404584828a8b2b9c2a2472f89f213fc54d46478c8e123235acf290d4518fe2e384c882930ff40a4848282fb478c0be91668c7b212c001463b8c7618f431f92568c77477431d91e68c6f37a46fc8e1b188a39b20b5d1dd08a64782028c16b00a20e942f1d2f306d10e9e946846b21690e2e1d488c882d705ac5378051874a0e9c0b580511dd20cf41528309063e07dc07c82270a0e03641fd802107150e9e0b580510b360ea416cc9fb266a0d62106d2cf0f2105ae02883a702d61f5c1d38297032608842049331041a239416c86b5061a0fea16cc2f90e5e2e7a0b5c3a700a20dec028816b074e0d745f5822114160cf412a8197054a46dc38b8e0b05b21e0c1c1863700050b661d3833d07021d8a0b5c3a706c61b4c16c820d04421654998816a834f38642108df680a32a8402885e282d705ac0d348038996516a3ffc50f063d1fa606180d3044d1f5e0c9836880a301b402847c1950e0f1c5254783854a24cc20443e7912a15cc4e5414980a2022c1d28148857f0f9c1ed844707c5052615f85c1003e088c3ab820f19ca1e0c0a487c08f9b1f3432f8e371c96175c74047cd9c7e39642eb8e948f8318440014149803e03bc25b85130cf6032c0a44783803e088c23d87578f3e0adc0a283688e7b22043e6873d21311ae62a084290f810afe00f82bf0d471a8c2c2856b155d1a8e56085731c61185693192590cca48322abc5c70b0e24ec2a384290266185454f42bf874a007c2ce82be865710bc28742bfa4a61164228844b2136497c16b924882cb143c068c4b71035022e068808a8273155c92b40d18b1a13ba045c3a90e2e022c297819d003e0ea499a81650a5e4c9c369836106c6098c2a092df0ead022e00f80ef0116007c077852f07521a8c20480f70656089c15f81f502721d041a5870301a11a8e00f80ef0a5e0ea499a936b003e059409cc139146a0f2454245758dba10722a2c5ef06c504e62a2815b22da45dc22181388a8b330468c885b172904e69ef8bfc80a304e4028856109de212a028c3a50a8a15d42cd86b900a21a8c159c34b0e0a0aca351c16522f6197c71b8ac902b6344a2c4c589249115162ba859b074a))))) (q (q (q (ReplayFast.packedGroup 6 0xa625b8762800b00a439f817107e607340ee8607247e0514209800508d6116493a41039eb608b2002d0a5206a412c853901102060012116c049033a007c03683f30749087e308808a82530fc439a842502510766448888d0ca2221a053c0a701821cfa080c2a31236120c1b44049803e0e3c01c806d0c0a01241b088bb06c6050c5ec88df075204020c7c3c7079a34e2080c3f31096166c12981010f7211da024c0710072085c178838f02160da400f806d0c0a0fcc02440c781ae26da038c039003e01c4097822d00da172c2df9209031e286c4f0899913f214c44d9407180e2031c45d87370d920912063c01f007201c410f8001018e01b4302802b07e60b040ec8413082e08d41a5865506f508d6014864905e219141b088df09360a34351817108ee155c569421fa64e063c3698f9883b300ac160801f00da0fcc3a78767031e18141a58e0b0b2a49bc0ec9214831f1c5c993818f0b2d07662128250827f40946cb40b79fe602da038c0c700e200e4015823503b2087c00f83f3027e4902128ce190bfe354a10fc01f007201c40368605121e00ac11a81d9043d08d612e8708843f1cd41c986510b0507660638039003e01b41f9838f0c0a0762100c2810cbe0d2a0ecc64905e20d8446f836305121a8c2ce81190286489c94186a10685063e36988de827f160c399867f043d04a61f8815f00d215a40c74071803e0fcc09f800b007201b4063807103b208d4100890f025218140938250846b00e400f83f3027e002c03886e90561076637482f117b222ec0ec4071827e031c01c801f0e9e0ab445d836106c609341328119046a0acc03884790da21b3c20e40718ac201c211ac623118208d2159c01f00da049c30283f3055a49cc45d82f7050219441a542b1856610dc0a1889b1ea90ab636f857484a3167c02a9282827f031c20d82511182243c01c84130e9e1064015801f0dd204fc45d825d13221b643698439054504fe28783f30cf60514058846f0ac2205c09f4145828a49ac22e9274827f1cd41f88695084a0f1c1e68d3b027e1f9c69642518826094401c42879bb20f0c6c942518e9e143c2ca80b0846b165411a422d85623caa063c01f07e600e4063825100162e641164253a4ee114493e422d845a0e3c0ce422d803e0fcc128800b0072031c2e58f0500da067408580fd0c0a094c25f822d11be04d436f86d30dba0d3c5ba8fe509da3cba116c01f0459094e01c825311be04d436f86dd1e4e1074097425380721d3c2cc849084a3031c01c825104a63e74366932684a700e4041812f0056333406382510e6e007c03684130e9e121c01485cb07e618141298129026a2dd42a282fd100a10940a2926a84a700e400f80c7010604bc03684130e9e1814128867107e6167c02a8fcf1e09094601c801f010604bc243802909d61a5c08580fd061609444c28f0484a3172c25991f516e9031e00f8039018e243c38b93270ac21b4c45d836106c6093408c814300e1063e39a83f10726057c28d8617075e14d20b1cd791b860f6468540c58186031434c40c782c600e40c788df02521b7c36e80c704a60942063c01f0072063c0b180c707e6237c36e834d0dbe04a400586e904a2282415986a903420a9418582870d1a2462128c41d000e04ba11ac50f04a602c2063c01f0072063c6d189910252237c1f9816300161ba406381d985663d52063c19d0e9e031a0c7c0390b3a063c3d58001086e000c27780b0831f1674287831f02160da20b1c03902c6063c09a894c831f00e4041812f082613ac0c78039010604bc209874f0b29031e28785ef021101c62a680c70e66109c038415f82be07620c9c0170056020c513945a82c700e4041812f02c6104c275818f8162144407a800282c700e4041812f08261d3c2cb415f91b20f8465a8d2a81d3196c3308e0c81633b6c0b1928d08a24a2201cc2b511761b7475a8038814b42ac93c845324fd00e615a88bb0da64c9c15a80a511761b645c682b504ba00e4199867313fd01260af909080730ad4024825d13d6007c1f984370c3e01b431383a311760d3436986d90dbe226c12e82ad02ee1ba41ab8639016200e48e440b181d202c41ae40e983261bca01cc2c5064e3e44161910b242200e411a82510f1218c49cd874b031e1fd48f48291214102c607482a6814b0ad445d80a5003e0124156834d016209744f583f30c3e01b42ca8e0b0bce0e0c940461f8e6a198430240a580920ad412e89eb11760d3444d801f07e60ab403680a50c0a10dc287861f0c4f189c3168e108c3f49b40cb863685fb01b41a542ad84c63472151c2a705fa0a8a058c0b10c3e008445a41a7a4de48540d38627055a18b621084251bd9189e21184251bc115162a28bd285b3067416c447788ee48f22f7c28d039d124602a923c8687386c7368e3f125e3a52106c0d3068618ca0a2c451089649b2080c14504190126024836901ea031400f8fc3036208e406180f30dd20ad445d825d0dbe1b4c1ae40498092007c0804049803e0fcc0248491056a097449485e3109648f22f1c06d0c09161e036890a8aaf49ec90a8665250515161e38d528a7749bc23290a88923012415a88bb0da62842030c71900c10e9630282d9824e49020a2c6630cc22b1a024c01f0a761ba42e082b51176097444d86df0db21b4c1a681450bde0124248848505b2) (ReplayFast.packedGroup 6 0x1acc3d29249220e496c9fe803a80af038c02b81cd06d601e419082e716a2478c3d287a30d124ff439d917b03d6079c88381d72355063e1cc826318020e8a075d33501d6063c1f78eae831f0e6435a859d0362441c13183a30d3a0cf491080df03e103ae99a86b50b3a0e6484d80eb07461a7419e922101c607c41f7859d0d6a089c07c818e83e348841fe836b247a0bac3f492f501660c8c93287a30f6e07c434d926681d70e64382828504be098c075920f05a20aea075c26307de0e6414291e307fa0dac2ee92dd0f4e502c11380eb2442269488342638732098a1a7c4ff06810b6616c8885187106d633b826112c23a44432412d90de0ac2037c12d0c4201ba096c4f3025a06d21a6c2cd240d0d2e2e98342869317541a1c5f712aa233a193c5cd06f2245a18fc26f13763a8a17ecb01098d0bee3358d0e85ef11a457140298052143a04dc31501360b3c89842d987860f1462742c985d21dea160caef023a292a15ac8830cd90a2636d86df1dad03f607e818503f5058e0868163051103f61428be7070a13d407e84c084cb1094629422d845a099c218814109bd04161a9810504c904264ed81088567288461c83d316510ac61588b85078e30e2158c3d112490ab62bb86f5088617546eb42a39bb20f2c65442898b7609c2143cde90fda39b2140c5910b6509c6290839684cb0a145f341ff83fe209a040c8a3098901f6040807d05bd098e142870512f63fb427b425f804e0d4413e882a84bb0e7c1f24255a8360fea128c251056d094e45e8b070985094607a8af4849b09c432442458016506c9ab423d867a1d5211dcb7707aa2bea11bc3d316d5050e8c78142846b0edc4eb422d8a46121208bc66d022d087e002823c842f1bdc40a420d839a2752101c3c51a95080651583c914a107761aa88fc83b32c0421941c18b8a2f1a083c52112c6041c1cb41a7800a05620c7d25324be114c84d416384060bd20aac0050495026619880988287203c5bd40f381e60b8a09fc6930fe904d60af8443072504be2e38d5715bd01c636e89de80732dd401c8f62800b01c41d68eb3000901c6036801f00e20012085c7f10abd03f6186808680e3224c03840e99c0a110c70b40a58136449a045c2890d61021e4ca849d0b5d00e6026808a800b007c00283ad00da01c4043803902aa0912043c005075a007c2f18039014a007c1f9800507561ba407e825d066619cc17184d501d206c423a85590e8e0b24212857f0bea10dc043926e81fb007c00283ad01dd03a63748765102e002c1648db705361ada052c039000a0eb400f806d0c0a03a4038873705523a4405283c3198636046cb86f910ba19f4324813e814b007c00283ad00da0eac2a1860519b2377469c8dc106922e4c6d8406382c610342fd4039800a0eb400f806d050e007c01c8265000a0eb4052806301dd029600f8005075a042c052865901f9029603680a4821700e400283ad08e6161a07ec06d079e2d82077c06d00e102960528d3881d337541e18d8e814f3a4435d40a587922cd201cc005075a0e8c00283ab00720a6414980a5039e0d9a052c043056e042c3244039800a0eb400f86e901fa03bc01c825d026a0d9c1f986df0db21b4c36e834d069e01b417d8605086e1b240538b0105e23cbc27384ed014a261c3e640a7813a0db4325403981de029c07e85c5000a0eac1d6801f0dd204d479380e9094601b41f98605059204bc0a1825504c60a2c1ad8f551e4e19748af8173038200e42e8864882870b2437483670c5e3d52074c6e9014e03bc00f8005075a01b430283f3059204bc1d5859b109603a209ac0fd000a0eac1d6801f0286166c425806d07e61814859412f825e4b3a077c0fd003e01b43a1800507560eb41f9860501dd04be25b867a81fb01b400283ad01f904a613f82a0820717b40bc809480731f3401c40fd882a197c3e840ef8b36212c29d40bd9c862b5c0ad8d24814f00141d683a3000a0eac00f80a705320a4c9798367098203f459740a7800a0eb41d580bd014e007c00283ab045103a693e846b215102f600283ad003e0eac37480550b3e03bc1f4822900e601b410040a78b3a1eaa038c18f0edd014631380e90cb6097a024c1f50ebd00e693f845124f100a64e084c8800b00e400f80710dd2001410b83f3005219c42fa8da900c21b3436c800b025e4c9c1b184130286166c2154029803e01c401c804904ca097410b824d04760ea40538029124e4c9c3698363023204a421b871707e6014410f402987e601b401440a78092099412e80710072085c1d4823b003e0fcc036838f0053181401481430e9e2cdc200822f0f81022e0538b748093007c1f9803900e21714374800500da085c1b08da70dbe1b6436982b90bea35f499382470c0a00a621b859b1096069a002c03900e2001409780111b0a350410b8237019602f400f806d07e601241b48029121e3fd421e83e7020620dc04541038cf61dc40ec81018c2211da014c60507e60b62002c07100721ba4116890f000a149c030802911360d8c33d86d3090e11e43038fe4805300e40248071045a001429386e900c2243c00b802b003e0fcc09a83e702024c9c12e86cf0cf600a41d3400580e200e410b822d11ba01c4116890f003e0fcc02480390232050c028810311760d84126812905923fd433d8717264e083436886cf000a)) (q (ReplayFast.packedGroup 6 0x4560fc82bb0bd2473c068912d01fe073408a91970fba05e48ec821d099d04560e680d1225a01fc0eb811521d6475c01b80df012105e60fc82bb0bd2473c068912d01fe1f748ec830d07ed05ae8ee817b23be104426b916701ca051c31d844482c307e415d822b0e8a181c0bf91e0807b05ec8ef91dd22ce03940a3841109ae1114068912d01fe00c415d803d11663d048f2919723b201fc295863a828f034489680ff02f6477c20884d700620aec3e187c728da4bbc23e8161007a22cc7a0836b23ca465c8ec807f0a5625244f240e5a2ce05ec8ef91dd01ca47840a391db093243ac6fd804125d205e20a3d1dd08b241a4200818481cb124c0bd91df23ba0aec24b849521d6476c026830f049202fc0e69197028e0394834840102fd051e0f380d1225a03fc8ee817b23be05ac3b693c1272e051c0db82e50b4647940fc893509da479c17682f323ae0b4c8e7416b83ce13c4068912d23ba00c48c6855302d6478a0f6c5670bcd077e2d09350836718440d082d082f705ec8ed844b23b905ee0bd81b302d710040b541b383da05ee8f1817b20d2115c8ee417b81a205ec8ed81df02f9062615d81f5031206ca0bec17d02d610048f0845d23b505f60be91e283db138c253890083bf104c023845a832f16842f540d1a3ba03440c2c45523c505fe22791e282fb119c8f040d18576066c0b5861101a205f40cb859682fb03448f18e0b1d8624fa068c0d123c205f423391e282fb15048ed80d123c20aec0cd845f20d1034606891db02f623546fd417ba3ba05e622491e281a3034415d85410a22139c38b86490c760376036817481a3477406e8f6d01a2478c22491da81bb23542a08dfa806305ec834817d057605dc0bf91e10c2200c41138f6b04523db40bd906903ea459c0bc912d003e14fc4ee87df1ef100c60e6817f23c218440bd81771ed63db417081d503be465c17b91db0a020614875817b20d200c406e817f23c20aec969851523ca138c0f642f7800a18442a08939126e4b6433a87bc85c305fc8f0861102f641a47b58f6d225a05e48b387d905c20bdc1c680bb096a1f7a17bc17b20d244b40bc916703ea05dc7b680cb05d7001402b817285c305fc8f081770c220b820bdc17f23c205dc15d82d702f6235430882d18f3e0b44170c2e116ba167a170c6110b2e4c9c3688da085a31844113822913ba3a742ce417ba3c605fc8f0817705761ee415b912d002605ec27b916683670adc009816e830b06cc158417f82fe11748ed8177057600720bfc4f102d505f68f1817d02fe061489641ed83da477a15dc0f101ee0a92158d06908b24772157c21910b10a7629781d91dc2067404c42898e02166a140c6e50cee09dc1308dad04b21c9425e82e082af15940ab41ab835640a2017c277005d09e6050867704b2098417042778daa3ad2131cfd30e4905d66c483c504c504460ba811084c7001464f425f8ade0bea128c4a70bd60c1428787bf086e2de43cb868a827349a409c917e81b70014066c06d019a036c30987230d6e0a5438b40db8c26171447188bd03c9023606d808c819b184c39184a510320944352832d0199094640c84a5086e02c20fdc573266507c62ea8787134d07b6207849909b21ce404841038ad2158c52e40a58206026e04d80a483d716842f341e585ee3afa0edc3d71dc107661d9837c836b24540d08358831f063c1db828083571eb48aa418f8da232fc11485c90a4a14845ba415d92462e5a0a6c9fd0f923c620a3c05d00f6135c9e840398b921af47d382af0a4a00e2096c83f1b41041684b909d0b46412207ecb2d0caa15f2075c5630baa232a074c3f3001500be372802e81c73fcc06288730d31036e2a787da818711ac22890a2810f3fcc1c6404b9ffa17640bf817b2069010e7f980ba8067030c3f9402f8cea4ada00dc01b0066015c1b580db008618e438285b304be1ad48f1838b1f7e012c0438105028e07340718907029a2f5c7c39249005e471c8838627092603a459c909a81d309dc06e8f470f1d038e2df81ab01d63baa043c5b30d6a0e2c35e914113e616fc07e404381b600cc02b80e901c61ad41d1822907163efc2df804b010e241c92486270ce216240218250810f058c1c2808721c221ca071c0db01c503ae0b181d9265e0e12074c0e30d6a0e2c074925281c71c0c23c40db90de1672019c01b01c6015c07583330ce6036c437859d0d6a0ccc9108673071600cc114839b025a241c2c4412d84fa239c0ed8a2880670e2c35e914113e616fc01940eb90de015c6fe40e98d7a45040748acf08863cd2071c2851d660e8a06dc28d1f9500ce0fd917b006607940f690fd247901e603682b080af006c01d8399036a04b2025c6d1051100ce8bd909b06d6044c8a0803301fe057201dc04b00ae0a1401d8399080a088c7de4057a66a0e641d1837d007608740ac404b80760e64108804b0e0a0a144bd8fed02dd012e99a8a1d067a0e8a01dd3350732167435a80eb039a063c01d83a30c721c14142825f0732478c1f683fd06d6101491082e904f24b743d3804b036229bc06d404ba3c64884174909b053a038c18e82c51632012c87a403b87de0fb40e6839907fa0cf410c922101b200ec84d81b114de441c8e3898d0efa4dac173920e80771334910869d1f7e0ff40718057241e4dac162880d0ce601cc192843703c2) (q (ReplayFast.packedGroup 6 0x22c0be4077800a07e2030c06d00c101d600c812a80c30184002869111ee0f0c479406180ee087403b8205122a007c2c9856100f601d403085ad00ba227c3de811f0b72331c4844061922a007c2c9856100c101d60e485b480c31b8c03a806101b6217c4e3887e81b7048c66383d3116101ee03b8205122a163400f88ab11fd01de0a18137040a001448a856100ee055c0b0807b10f6147c2e78d0f0ffa1d64999822a80f7036c03d807703a64a8c2d489ce83a71ff43ac83c50a5e074c4a2851f0b9e07ea06dc07700f60174482851f0b9e343c06d87fd11e21d641ce81fb0459055e0ab816192120f144a54157922a16441da8157078a08c20abc1610ffa1d64482815711fd08c60b087fd0eb225044a281578b9e055c116c9fb03a5058603b807b12b24a8c4cf414393ee00140b08142845714bc0e94205800a081209bc005026e081648f83c512c904de00286e3026e16b440b89c8826f001403a86e3102e2292064cd2b078a0014620401b800a21d2008c1770022006c0648a6f04790326008833d02ee1e3409b401b80220cf41528381050604da008c37d067a006c1538359054a09f4102801101922bfc137420580360d640bb820f00ad006e0bb8a6f02ee0cf400d829e83732ddc1e38c2a80530284014876081e74fc4171403d836203cc15b401b8522006c35b871b051a08143a081b900ad006e14682050e8200f410e82930812001c14682d70d4a0be4412801a807b00f41498408807b06e4078830903ee128401e420585260a440788409061207dc003876901b1080e01e840884030b045c241fd9f5a1b2c72140c39eee030c37041f980ba0f140684097945a025c588812315e1079e25b850e83af4bcc07888ad056d06fe16d8e91054106de0b08150836708ec1e88956831319cc4fa418587960542073c4ff0ad603fa072c8bf1ccd037e42380e701be405a068c00501ca29fc0be80d1029a12ea072c0e50caa2a02072c00501ca05f20bfc005077105f60368a8682f70f1453f41798a5e21bc1f941718666276a087c4ff069103362e4822c8187043c061406f8dde033201ac03500dd05ae0368ca8825f04bc3e2416997261afc3a4416384b22a94666895282570a04261812b117905861e2800c82a3050c0368c8e828721e40a88c8d03b2050a0a8c1430cbe321c0a88c8f08e6195c64441518286197c6438879029b0cc44b082610efd04e63088042820f0e641be400d820e21bc0838005185e05341d98915027200342cb414d9a5e00141e58c2e820f01b46bb400d94fa003408341399ab2164401b801f185e0ed499a89fb264e32e46b986cf02721f8c4108f4d260a35c41278d3e8273356401b851b0bc2186c6ba410782ee04e405981390bce16ec65c8d5902b605dc5c3917300c608240838271104e07548bc91770d7a100422990328273356465c815b02ee21046bc8d590272358c2eb81cb22f904e60b182f5130e45cc8be80630e4e04e4275840906020aba006cfe314fa32e46ac815b129e0f5c3d98d950f62177c1e98037164208148be8d79269e1da42eb8d630a420bd40df81d503fa036417f911b22da0c248b881d7024200343f790de822b292c5c2812317a5040e5d785ed1abe2a1c0ad8cc281ff1a040f840db9e2a3d72045c3c50115034602e83d11479022e002805d80ba2994045866314cd022e02e80d114c901760458a6900ba03fc52f405d80320172045c0db0116295206dc201020629747968b4f0ce2036c46288010dae179c4d68fff25be0fd2081c67110ce14240368a67128621aa045c08b14ba01b4533858d122a12ea045ca6909f203fc52f8f2d0116000452c8a51042e0f741f0811514a5022e07f8a5f09f2040c5338a59011607c453081478d0a1312081c6ed0a2e28ac0b48ee70ba6040a08ad335149d040e4748a5a80bb045452b8a5902062d3c52e85970e22210c02e932514cd01763888857134e19f42058a61055a0d0421284f100b9045652b8a5902062d3c52e8a65022a297c27f86630686299c0458a60822b197c53240ff81fe195453040ff80da299c072c52f0975036e0368a6681a312ec297865914c1032e16b879f0a0500c6437803081870ddc0b840198cde006430886b70186183414a829701a1006633786e50196182430189430d6e1abc04180190d51032e337881901b6053433786e5259e032c32780190d6102461f9815f012103461078d7c819b1bd437d8e42818719bc37281510daa4b3c337800501860eea065c6e50cde018428485070c1e098a064c0c901961a6a061c60d0c060332060c0d50182034c0fc88590fc9028e0028c16812f047c08e8c148123030c93a8459214d022e30e852f14a63ad43da405d9d32297a007c51d001d0106015801704dd00f60fb8eae806f00141018c60806309cc185808a801b00340c482b0801b47748b382b1001a154c8f1840101a20aec0d9817c801b0394068912d22ce03fc0bd91df23ba104426b805d00f600f43b6946d27fa268423e85a1006247942d19197008207340eb90eb006e024406f8097001a475c162823105563c8c8e7404183e64db2018d1dd02f6477c20884d722ce03940a38445007a1db4a3689a10b424ff49cb863905620aec0fc816b0bd2473c08a8161122247640188a0f232d00c631c80d1225a00c41e08a1f21d60104051837d0339) (ReplayFast.packedGroup 6 0x2d1206bc06d1b1e001413540bf80da0a1c0b140b986f2008a04ec52100450266096814280fb00a4406403b805200ea02dc549004500f617a802280530854014871b06620b8c04e803d00521c6c19882dd1d220b8c04e87bb058a0efc10783bd00b60ba438c83fd080602fc005831b28b613a49d993b903f500a638d8029052e0a3403e82990812086404c80b901c100a6107871904c2100c0058029095612c415f40298662082400587190e36087407982df05aa265c06b872928b6094c01441fb899a07ea131c11f1bea15a439840278ce2055a004c0270011093e6c083c5000a325a124c6790b86055a123d24b248a168c8d2424380ba0f442c04053886e014c19a85c30cf20bf20eec0230e3201ca001c00303b908ee0018b2a8457000c78641938006064a10fc00306750836001824683c3000c3e941cf80060ae20dbc003091d06860018b6680e7000c039418b800607820bec003048505d600184ae82db000c356416180061e2a0abc0030e49050e00186e0826f083458d812315e504561ba81ce815b00140db408598f604745a540518b7a008a027c001034d011e0018ea7043d008e011805102ad00fe00f822a804702140118177008e04540e5804f003e00fc67c8e1f02b602b427d822b1c8d02b60118115009e124c023801f076608ac09b403f828604542f38023009e124c00f804709f202b401f85d5076608ac2879260807f011c01f852f027f196410240ad8046011c00f80ad0a5e08ac10286511c4d02b60238143022a179c04285d50caa02b42978cfc815b02140118177008e072c78b40238046085402781150926011c48a85610a5e2adc32a8ab5015a050a027c04f022b087401140db829e4d02027c04f008e245401182150b2d013e023802301b6013c09f804700463e7c0a1811512d2011a09fd3410d9a3e7208ace45010a359467d8ab50ff6388206dc04700463e7c0428cdf1a7a379454b8de30ff6050a056c04700622acc5548abb152e13f407f8ab8810b21bc0234051879605f2014c5cb043200a2023c06d02c100fe71080311c4d008e0028023078a240a011cb1f07a630b2001c00319ba008c38f86b102d9000e036803f0006008c37186e70e3e1ba4078819f05324bcc15b81b1002a011c1718051022a036c18382bc80a31c7c01182e30dca1b8c7798ef91e020c5431482cf17ed00fe01f80511f7500fe7da8455015a3efa001c03f08da00fc2b08eef027e00fc00186e50dc61b9c21b85091c1500fe042803f1d89021622c8feb007f1b9c37185950c0e000c37286e30dce04fc01f80850c9a10dc2848e0b08b23faa042c13f010a00fc09f80030dc61b9c0ba8e0b000604fc01f81750dc61b9c2ca8fbe82eb1b943738509086e11947d9403f9d9205d474f81a11d8a15440c58f3d007e3a6a0d0c13f0dce000c37185950a121b9421b82591d6d05d637186e702ea062c2cd8ec483171b8c373884a82eb062c758413f8006008c312403f832a3ac2001c03f000611642358fe6807f000c76084511d75000e056803f00460a8400181a102ea12e409f41a188c2119476241759d6e11b47ef40038dca02b43738437000504fe38f802305c61b94371806d04820ce406dc02301b63b7476982c71db102b637186e7049d00fe01f828b0d861b1c32586e300da05d40ce84dc810b068c056403f84763ac2011c13f004600fc37286c70d861b8c32583a30d56068475d80851fcd068601186e50dc60e8c355803f08a2098c760413f807e04fa011c03f004604fe148828f1d61008e66e80230dca1b8c1d184dd066605d43308bf0808301b46fe403f807e1b9437384370926008c371846b08da11647f58fe70b3612e40bb813f1dc900fe032803e80471b9437386e9058a008c0208297111e00fa011c2c50046068412482650f2600fe137803f1d7509be22584591d6d099677284591d2d092614886c30d8e192c37286e307461aac26e80dc83430684124826385363eea124c1a11d8211647f341a18902021614d805188a23ed2011c1a1010a0b1401186e50d8e1b0c37186e704923f5423284611d763fac14885950c960e8c26980508047116404287210dca1b9c38f844b08a2098c7ed8ec1086e0cd4011804705f9098e22a844b0dc61b9c1248fdf049f18442ca42498dce008c79141a1810a1c8437286c70d861b8c373871f034210dc19a824f08b2008c1248291008e192c58083a300da131c0ba86ab09b9092675582cd1d49068612481a1049d096603686268343112422686e30dce09641668f6103423a9212cc6e30dce3e5c75581a18342166a127cf59059a3e3a124cf57059a3e2a11ecd971b261a046c7423b88b23ed20b6c6e50dc60e8a02bc00500ad058e28792628077085401d41558b9e0d3a057c4e7015d032e1c8872c806300c419e81548063006433786b7006203d406590e512561b34367862b1d9500c6337816d00620ecc0aa4031854a00c4153415582c60552118c001065d08b681690210e4e40aa102c005040a31d2115c3b3002108161e28d5a80c301849b041fb80c24d8a0fcc4ff1f99074e3f086488323108c132417d800a26220b0cd6d000a26e20abc0050f95050e0028860826f143c8bc412b85960b3c8dd40db81b60b341678f8281b73d2c1658f4e818706443d480c28077001401d408b96d22d943408b6c80f7)))) (q (q (ReplayFast.packedGroup 6 0x170400380ed0b1e14dc36880af0c89002e002804100322f54020801908e610b40168007001603ec07a804f071200fc10e81e4809f095c094403f805a05fc01f400b800201042178bdf001600642398793085a00b400383050a261394273850b0c920d7c01c827f048201ac1c480ab00f60b5c3b4804f043a0a945358541056a0a3c145810311da0f140b1404f80f6178c0bf810080171f2412a800a808301b432f8001005a00140b580fd054500b60168001017500b600c84e70c920a1406a8001065601b4016807b05ae01042a0879b0cbe094c16c82c08083006427386490082000400c81e70a1e09fc218812e80831674016c02d0032139c32480010a82013a016c4e500020cac036804102a61c5401e800501de158432f802d04a60b040b583450dfe173c28f80d710661572077c01909ce1924000804e80830064273864900020104027c0070a1e09fc2f240418032139c178864909ca138c000832b00da001c29c853d0cbe00b4287805b04a60b04002827f022e1bfc2e7851f02d6035c0d485a7068a18649884001800200140b481e48073082402d4001800200e41cd80ee80730e6c0a08431042a08742ce80388003001c00085c9000a00640278283050a09fc56f81730c8604c4209842901ae093c3c9831f057a010419e8215039601ec16b821d1ef2126c35a83fb11da155c0ae82a082e70064027827f050a0a0c00280070262055c20b864482af139c0d0864f1c9104c6000843b04ce142428282070b39013e2e480190c92139c34786a72826055a01fc6110569006601f801902620cac118804f026105a603e82ce818f15ac0f8405f8ade17541ef8168807f031c018803f06d600642788005046a0b5c157817304a2017c320805c80bf017c6238c9902a23cb463983df1dfa110c0ad826986e2214a02fc3ff00be36e40ad834506d61cd426d4251840a39e472f8c93158a37142ea834502b61c1a0b9c655040a05cc0548dd082e73c242b585d506d60e4c3c3942e818f006428785c703ce036c00c850f0b8e2774195803f06d605cc13482c9018e0944413875f011a1baa128c03f02e60064195899d0df2143c2e3825113ba13c42b085390b22209c375805b0a3e175c4c58749157d0b260b98019065609a401f83df133909a66e786551b91031e7e180c70a2900fe0b9801904d221bc195803f1a2109a6437826913b20b5c157c3b306b109a60188269007f19540b9886f1a32001411a8c1b14e600fc378417382e61a7400c86590cbe143c217886f1a1905ce34e801906d6196432f89dd0a1e10bc15785410b220b5c56281731cf200146498205068a397c2ea8b93104e24b41ef83b31b890abe32f8659000a324c48a8f06815300140544187813a08242a340fd843a0f4c1574019859225cc1648cbf0d9a25b400285c1030e00645d080fc830f0b244b68927000a222c65f8703030e06642c693070596081416d82d107960172168c2050ae60b440ad8d190cbe343475a83cd17210b6e5488cd305b315cc0ad82d1a312116481f42cb859225b4002865917d10b2606e8659058b001406c413181ba195403640ab803210bc09880aa856b0b5c68b82d708da115484a42898b360a24993428d85a20a342e78294855716842f842a58b424db2138c5a10e7d008e2d7802284b3152c011421f8b7e008a104c5bb0045076638c802283570ec40d54011800a004206cc0d905b90006018800081bf0c4406f41b583b200a2081c2db020506ae29781b4834b087410f41938836064a073c0e701b205aa073c26505660b6410e815101ce035a0cdc56303e104ae1e382aa819b167406640e781ce0ae2033c067025643cc16390f8825704ac1a6413da44a468c2d19228820f066c24685950b2e069499340e1868e0d1413840d985b201d6014807880cf46ec87382cb2385015600282d8805319cc014821d108a0cdc45e84c313b6281c283850d060e084406c402980fa01d4339813d00f6167c02a80e1039a00a40398259086e062c19b922d003e00441fe82c5131a444414c828b216a47bc03382c881c3007c09e807b002201f402a859f00ea19cc16a814b1e16055c0709151086e12f425a898d053206aa070c01f00da109415283d301c101f6083807d11d2007c19b867304121c2c110807b0022100c00591430d660ad48c34209827a01ec03e88e90046082417082e5079204b2172c58505ca0f240fd42e58ba629e2104c01f05560f4c10442e3878a0a5a127c07d05b1085e1ef821680db01b4127423d80da08f2042c06d01090b86036851885bf01b488c420180da0802045c06d011507f603681fc85bb01b4489410380da040a0aec06d02b90b6603682d8854701b415141e580da0792159c06d05650a1e0368286817b01b405e402d80da00b216ac06d13e50b4e0368870824f01b409342d180da3bb2167c06d11c50b36036858a858301b471f42bf80da33d215dc06d1abd0ae60368c7a856f01b462d42b180da2cea157c06d16d10ab60368aee855701b461c42a780da3082152c06d18d50a860368c0c853f01b4684429780da365a14ac06d1c850a360368e70850301b46a3427d80da2eba139c06d1b2509c60368cc284df01b46a9426b80da259a132c06d1959094e0368d20841301b459441fb80da2db20b1c06d1709050e0368b08825b01b458a40e180da) (q (ReplayFast.packedGroup 6 0x172448a85910dae123410c804480df00342e480db001a0ecc03740758cba0bbc0be864a80df00344b68915266a27ec2c88219003a0d640f3806f00ab02bc02a406fa12a0004057406d93f6003201ac03515622b0a01ac5d7006901ae035806d2146118c93b406d88921134854406ba4de428422b926a80af01a41f883eb0d2a047c04d405588d64942020c1d5045100fe27f834a8077041422680ba806b174c555402d801a172438b800d122a17041db8228802b1c5c006c055009e00140068041001a001400a83c504c90056006802d051a00540fe806d000a0f140a882a7011e15ac1fc400d80da09cc00682bb052e13fc01a402d800a01e4036800501ce0acc1e2802d001a0aec14b874d006b08f4063402d805a082433c8d57014201ac19880f2802b0014073803f002a001438d8057042a0aca00ac06d002a0a1c1cc8015006a1c14036802d00760764104809d0a1e01bc01c80ab03da13b406b81b70c2901be0168035073200ec382808300de0a140b3831900ea3cc401e4075842a070a037c03b03b2015a01dc39900da0054287828d03d6498200ac03517aa00b403685c71aae0054002803b056501b60028074806b0014016803500fa01e201ac00500f200140738127033a00d402780d701ba00b403685cd051a00f40ec807f00ae186c016828d0b9a00e423786670d82215440f803d021a01bc070875b017a2a0c16f83e104a60a7c13682be817b0a5405e8555231501b600280e705c6001409380dd01ae186c72a8851103a19a4154896100da194406c4035817e0e8c01a802c817f013c093819d076202fa069c443037500e604e80388157034c996402d81560d5c15982c500aa00b410e83c5001a0a5c13780ef04f211cc07480dd0d06066c15d40ef80da197c16240ed88424c0a074c00d09fa0a0206ac5770221033e98d930281330bc404c40cd88a6096c89e40c38012041422980bba4aa469c2d1924e815f11642289098815700140734095a46e113491c408f82a213fc0b5408b83ae424422992388113409c22c9152810b430c2d190ca80f715ac2fe406b842a0332004c00924b1013e1108028808b1dcc1074029843a00a400282b280830f1415c403f878a09aa016c3d1078a09f2015d11f203a114c8914029843a25b41d98005001600860a58011802244ec89e845908a2407c16b913e8023112c89e400b80160874002822105aa0ecc0108011036a090a00cc3e10031008610e80050016088416a852f08fe19643cc4019826e034200ac00500f1002e110821d002a25b4005401592da00fc110807b000a046400a821d05a6008452087cf0c220274014801909f600ac9304029844225b408c821d000a00843e786d7049200b41004021844600fc110801d042225b403d8119002a087400280850ae60b4c2e080410a8e1844010802b007a043443684fb003233bc014401980320ada010c96d044201ec107892d02de00841754041813a14e40159264807f046400a821d000a25b42e0822100f602142b982230422046c26f84071f82007436886db03c2044a00cc11d0561005608c8223043a08441108019002a046c27684070556027200ac01912da0884002821d073201ec04285730cfa00fc00a809c807f01ec08c80850ae619f42e0848d002a00e40ec84eb02ea3c8200ac085002a00ac28f83731f5e056c0e8812c805b0f44073402b810a175c00a4019803e00644b6822100f6087408e802b07a20802015c21d044225b4169807b010a0054045802b0562027c95c81d7268d00ae4b680d70b8216940ec8bc70053197c036401992da039a005c07b003e006408e800a803325b4014812b02c5002e00f896d028625b4014800a802b099408e81fa80170f441564009a4c2168c8d4400796be0f246c34001803200043808cbf000e00c41954007800221bc000802d001601041bf80190e0232fc4c18001005a002c2e480190e0232fc003802b05de20fc004803f002a02ea01fc2ef037a07d4038402b800200b4005804106fe172400c8701007e32fc31c84f1000e1914325867d061600ac002852f008a4c9c0ab869d0e1e1aac145806b0f920b0c0f6843b0ac2150419480e90072124c25c8015018606f40278089012a11640334089948e29340f88a42809f0fcc0528695027a013c044808f012742ac22c9278811f073419381210b46484c88682e7011d02268ca91a121c60b9c049404f862a44748a59145228e44940449132808b0dfc02284290a1d011609c8266805700ac0be93a1060648ba020c01900021c0400384ac805b000400c8701197e00b427280410a7214f43e481ec808300042058018805b000400c8701007e32fc016803d008201142e384b70f79011607c8f79019e276411340418f921d7201fc2d70b222c32016c1c9000200643808cbf02ca000400c8701197e1c3c77d853d0f9200b412c81ff007100b600c8007005a00fc0e2801516f100fe00c80010e02072465f803e805b000400c8701197e07ac387859105ae1f243ae802d007f23147bc402d800200643808cbf03d61c3c2c882d70f921d744fd80050016001c00a843b047604540b04015896e3bd4282400b800200643808cbf08621c3c2c8852f010d000600c8001005a002c00a8017086210d45ef806d000a197c0b58041008a0a1407e803e808b001c0e980448083) (ReplayFast.packedGroup 6 0x56c05b844322ed00460b18015022202ac0028065004200440b28065002a044491c934f02bd059623f84431389008600280150156044403280208023001400a80ab00ca04440a58011003310fc00c809680cb0054032861108f5019600a86110436007c22e806482c700540558111051101960328015022211440244095a46e111c91c4035812a4242011c02300d200d491f40db81b613fc0804049a486007484a402d805a01220b0c15109fe327203ed34f00f9014602889e901c1006e2e785d7003504d600281408243040c7a44057824210940954007800e015a018c00702690036018800c810f001c043415f800e20420aec0070359056600392048273001c09c415782f20032048c007012105560068007031d010e003804281c7001c0714153800e3caa031c00700c50536003815e8287001c5f44141800e092a09fc00708e104f60038b80826f001c968413191160032097c00711e904b6437800c8257001c39a4129800e0e4a034c00700d1049e0038694824b001c3d04121800e0fc208eccbf0019046e0038b2e8233001c7f94117870e003208ac0071515044e205800c8223164c006410d8e1e0032082c70d0019040e380800c8203001c6df40c9800e032207fc007187903f60038dc881f7001c6de40f5800e0892079c007045103be0038a9481d3001c62440e7800e3132072c007188d03860038c5081bb001c6e240db800e373a06cc0071821035e0038cd081a74c9c00640cf800e28fa063c0071779030e0038bbe817f001c66740bd800e336a05dc0071b9502de0038dd08167164400640ab8b1a003204fc007195d023e0038c2481130224006801f052644bc14c912b0466023c89b82e9076e06c418a831704ea454a047c01f05360222042c3b70019020e00380b680ff001c1b24041800e010203ec0071059013e002804e80a3001c4f78fd0809f001c0068051003e0e8402789ed182101460068007003e013c1ef83a11fa1013e0068051003e0edc02e80090afe013c03dd275089611649368401214d01460068007003e0e841f9404f800e003400f83a107e649f201bc00707e500be003825c803f007c92f845524a1007e017801e806712fc0c5402f880209ea014ceb30019007e923844b24a1006e002878480170e8400640098036001e0068009000e013c00f800b006e0f4c03f400b801a00a40288005001605340d94029801a00a4005814d00fa00bc00f89150ac201ec27f810f01fe0f445fd4029801a002c0a680510066156a005c03300a2007c0418529001a020c03e803300a2007c48a85610a36002c2ea85f91016071c9818869084a2d5a005c00d0052013c017801f122a15840058e611a0e39a42998f650fc5020e042865f01050216017813e8107003403e804f005e24542b080851cbe020c0ed8978810b003403e89150ac2043c03d407d80fa021432c802f0cbe39e2042c03300a208dc00f407d801a05340198051003e0f4c03e8b6a81070144522801e80ff00340198007005e014448a856116862d1c5a0810f167901f60178051003e1964574407b80a2013c411801e8017002c028801f000e0ff401b81250f0101e637a86f704090146006821d042a01e2022c05108a20112028c051217d01e600385971229014685c85a3209d00a699a800c803f003400280290a5e00cc00f82050cb231e200fc00d000a00a400f80330a5e014462c865918ad00ce019800c80a30034002802913260544028852f000e24542b0807918d2327437d84431bae17546554079801a00a44c9800502a213e403d800d0a5e01e203dc00d000a00a44c9815100a214bc00389150ac217541a485f7019e3192028c00d0a5e0014014899302a2001c00f89150ac2014401881f9098a01ec2108c6518d20d24636407b801a00140a8801f122a158462c80ff18b9014600f8005000e00fe0c88a74803f00a410a801e805f14bc006401f801a14bc00689150ac200140d3807d00fe007c13b802f0b560544028807b18fa00fc102407b801a13fc48a8561000a055403d8b03035e30ca00fc00d00fe007c48a8561000a31cc6498c99021e013c0a8407f834e007c002807f036a325203fc00d034e24542b08005006209dc0178c79193a32ac2d581510df6175402888db01a501f600681a7003e00140038af918be318c0188277005e31a42d5815100a213fc7c6807a80f30014655806f8cb2328200fc00d003e00a4019c86f035500a60068009800e002448a401f801a001400f805d076a003400286550cbe27ec64e401f801a001c48a8177001300a42cb4007801a0ecc0068915000e14f42a080330b2225b400481b5003e01bc04f8bc716f2278c97a8401016607dc3058039038a030a037c29d0019007e00689150b2200cc4b68570801300cc00f8158800f00349a086d1076614bc01989150b2225b4037940b067a277439e87e925ea1a640598f0f007a502c4ee87d50522075c00b848900f218ec004800709fe0392037c00d122a1644019896d0fd214bc1d99335040618ca019c00d076600ca022c08520a500ce00680330b9201bc99386d1091a00ee979873c806700342e48045266a25b401d8f1302da00cc7bc89bc8077003448a85c900de4c9c368848d11aa053c4b6850f13ba12a4413803903aa00ea03cd24d24c6111c92b403b8076091a022c00d00de))) (q (ReplayFast.packedGroup 6 0x2144007812d012d003e3ce81c7001e0772008c001002204b400284c500a204947c98019183e305460b8e6f088100660008009000a04b400884c500a204947c9801902b636443f192af0f5e1cac1b7867d049a228a00cc005002201fa00bc12d00a10056000803e80230f2c008812d078a027a009c12d0275004600083cb00120044064815b0bbe1ddc0c04011800215fc004400382460022000c12d006e00042f98003003e04640e58159016a004400a80130baa174c01e803903e61a1c08d8090802b001c03c85f3004602342e982051f4249e422780ca8027024c93c8401089649c2001c0070002053409486fb0022006c00180b30026061c2b588d68007001c0948011003600040a685d50df617cc002811901e6056403480b50ade235c0ec8023007a00e400b88590006045c01880c52535004600281248003004403180ab021a04c43688001093d004601b8021002a14b42e080ab005a007407c86090022061c26f8407032e009c014801900960092014d27b2502168c8d8402783e64972012c2cd0fee1dac012845724f246042bc9144804b42ac81a8579204100460008010802b0054010c021015a00dc0124011802201aa012c0ab0c1200b40464021815a00760558131000202c200cc0190039006e002814707960f441ab86850d0619f40a18aa5018500460cc80108033067c0084017820a0042009c19500210006000860080171b640208244800f004400581130346004c09780f326ae0574081811d006a001c21b8771066a100409e86070242072c00c81091e5e005c02682ee802f001400b80531375006600881030226068c00980f3023a00d40038437027a04bc14780f70c92192c07a86970db6188c0608394802f0044005800502121a5c0df805902960af400b8019013602240158d6f08d608b200bc14b21e216048a6914b226a022488e84e10d3e0bb40f780df00c1001e00881030226068c00980f302ba04f40908005023a052c097800b008e084c149829b053216dc32486970586062400381448027004408981030036184401080250ec2009c979829325be005c32586db0026122c32440138022068c0d8860d03c64b7c0098607041609c402d40278226006c308802104250096008801b001600dc01081130c22040c08e80350346048410980a703620a6c14c802500ae117403d4025806e0094228807b2432472c91582c7024d009601b8067024e49aa010c01b02261844081811d006a04d4012843700e60284029856c8037004408981a3004e021c2cb85c90232002c01a80b5005210047908b790a72016c048801b004207cc1384021808a008422c92968053004408981a30b2e040c023821325e603c40aa8106804f004408981a30b2e172408c8159020600a433880b5004e3d0c42c803d006602840d88047031620140f440338022002c00284cb0c7e077c33680030f720f8c22583da804f004408981a3023200a4005807d0b2e172472480268053004408981a30272165c08c81590016040c03e86970052052402382390066027404c40478022068c0d88212806700440058005047208fc00181de8053004408981a3023202d40ac8697001601f409c85970b92072c01a81030a82100472485390862054c03980331e5e0244023820d00ea04dc03880b90352006c014825f109202944318bec8083064c8c3403588e604d2014c03700d2034487883c3019d008e0c380410079007e0428010802b001441840118052004400a818d003d00862358044803f072c008c011003e098409a401f8022007c2d886cf01a5007e00880050cee0502008c00500da008c00882050cb204fa008c0110042008c00f806d00f2001401a8185006a00542b085d50092043c2218dd709a210943898d1110ae3bf2024c0150ac2012473a8d0d09fe085a024c0150ac2001421288130796058201ac0150ac2012401a80db01ba109440940358baa043c221803501f9012608080fb00ca02fa011c01f00da008400a80790022158401180c90092015408080fb017e185c2128f8480ab175402a842501ba110c268871310ae04aca1740558baa204c6eb84f107a2110c0c480c6809300542b0800502a203a407285d5088600d62128dd68047034c366801f00da008403c8011000a008c21283cb02a200d405183df01aa00ee0dc83cf0456087c57d4035802a158400285d51026375c27883cd088606245bf4023800a1d4400f806d0042005403c80110ac200141e58151192631cc22185d51dfa0c4c268401f8012005400880b301e6172403e803b0046007c01a840100d2025201ac015016600ec00880f30b92008c00f806d023200d403e81590e7a14e4024813300d2022a024c0550091008e008807d02320054041815901f2034c42c86d1004500d600a80b300fa001449c92f300d200d201dc015016600840368011000a01f405480af127200ea057c01f002a02cc08c80f301060564066804901c602bc200845d176d02be496822f0e4e427a024c0150166034c85e86d1067e368420f801d015e0122054c0150166004407985c9010e010c338814f01a5008601083cb0152001432a8c988153008403680a88043032403680150ac2001401080bd016e038405d80ef068a185c0598009084a3e02032c51b002a15840028617084a194498180e70bc21f8a010c0bd00da) (q (ReplayFast.packedGroup 4 0xbc32a80010022000c004857f0ae63802001c0030022007c0bd400980020024001800b0796032437e851b02b6110c2ef810a801704b4008865501ae0f2c001c1250016004c001400b828204b4001818902e2141c00681a5039e040c0ab800a801b000400f805d025a00240068c2318fa098c585400d801e213c000812d1f26000c0b88009001a0054552867d003e017450987e3255e014439540138002003c00f805d02a204b47c980130146317c1ef857b1f42174c0ec803a80270004007801f00ba0544096805f182a03ac1e6867d154a2dba007c14100060004004801f00ba004c0a8857b001e2a94070867d03e20322009c001025a036400f805d0012038400181710192045407f80ed0fc61ebc2ed808e80230034001400f89e20624001c01f00ee0014000800f00060042007c017001e00042bf857318bd003e0078007002601bc00780070026020400086f9000e1cac4288853038e1d4c32c8c65040a056c1b89303089a060a009ccab193a31e400d844302b609a4678400f801e04b40bb8c1f184600040a884ff0086013a007c0130032003c0968c16803304b4611400f8002003c0968c14801f131437b800f088204b460f400f8ad2004408f817710a2071c0078019025a307c60985a513e207640e08c18803303b457b400f8002) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38954 : (runProg 6 (evenMask 217) (s38954,get4 s38954 0) p38954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h80 h84 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38954 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z6700,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4684,Z7631,(R u71 Z748 71)⟩,⟨Z1637,(R Z5306 u127 127),Z1637,Z1637⟩,⟨Z2482,(R Z5755 u107 107),Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R Z6822 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),(R Z4821 u93 93),Z7791,(R u84 Z948 84)⟩,⟨Z1897,(R Z5393 u117 117),Z1897,Z1897⟩,⟨Z2827,(R Z5862 u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),Z4276,(R (R Z6994 u28 28) u99 99),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z4946,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2048 36),(R Z5487 u127 127),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3046 121),Z6138,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4460,(R Z7258 u99 99),(R (R Z569 u16 16) u28 28)⟩,⟨Z1384,(R Z5204 u117 117),Z1384,Z1384⟩,⟨Z2258,(R Z5575 u93 93),Z2258,Z2258⟩,⟨Z3446,Z6448,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,Z6739,(R u65 Z28 65)⟩,⟨(R u80 Z803 80),(R (R Z4720 u117 117) u127 127),(R Z7693 u28 28),(R u80 Z803 80)⟩,⟨(R u36 Z1723 36),Z5325,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2542 121),(R Z5790 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z4060,Z6848,Z293⟩,⟨(R (R u84 Z1019 84) u116 116),Z4863,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5411 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 Z2885 52),Z5964,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z454,Z4308,Z7047,Z454⟩,⟨Z1206,(R Z4972 u93 93),Z1206,Z1206⟩,⟨(R u121 Z2115 121),Z5506,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6204,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4556 u107 107),Z7334,(R u80 Z590 80)⟩,⟨(R u84 Z1429 84),(R (R Z5226 u93 93) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z5612,Z2295,Z2295⟩,⟨Z3524,Z6500,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z6761,(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4774,(R Z7740 u28 28),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z5343 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,(R (R Z5815 u107 107) u127 127),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z4191,(R Z6868 u99 99),(R u71 Z320 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4887,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,(R Z5428 u93 93),Z1971,Z1971⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6010,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,(R Z4383 u93 93),(R Z7133 u28 28),Z484⟩,⟨Z1228,Z5016,Z1228,Z1228⟩,⟨Z2177,(R Z5537 u93 93),Z2177,Z2177⟩,⟨Z3333,Z6276,Z3333,Z3333⟩⟩,⟨⟨Z632,(R Z4602 u107 107),Z7513,Z632⟩,⟨Z1461,Z5244,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z5636,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,(R Z6556 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3976,Z6800,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4794,(R Z7760 u28 28),(R u84 Z903 84)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5375,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z5840,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4236,Z6913,(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),(R Z4928 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z5458,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6064 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z517,(R Z4412 u93 93),Z7185,Z517⟩,⟨(R Z1336 u94 94),Z5049,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,(R (R (R Z5558 u93 93) u107 107) u127 127),Z2242,Z2242⟩,⟨Z3386,Z6386,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z693 80),Z4644,(R Z7592 u28 28),(R u80 Z693 80)⟩,⟨Z1566,Z5285,Z1566,Z1566⟩,⟨Z2425,Z5715,Z2425,Z2425⟩,⟨Z3689,Z6620,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z6715,(R u1 Z16 1)⟩,⟨(R u80 Z787 80),(R Z4696 u117 117),Z7639,(R u80 Z787 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5310,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u80 Z2489 80),Z5768,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z262,Z4030,Z6828,Z262⟩,⟨(R u84 Z997 84),(R (R Z4825 u93 93) u127 127),(R Z7799 u99 99),(R u84 Z997 84)⟩,⟨Z1919,Z5398,Z1919,Z1919⟩,⟨Z2848,Z5866,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4283,(R Z6998 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z4950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z5492,Z2070,Z2070⟩,⟨Z3071,Z6152,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z577 80),(R Z4518 u107 107),(R Z7274 u99 99),(R u80 Z577 80)⟩,⟨Z1390,(R Z5208 u93 93),Z1390,Z1390⟩,⟨(R u36 Z2262 36),(R Z5579 u93 93),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3488,Z6460,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z6744,(R u65 Z32 65)⟩,⟨(R u80 Z807 80),Z4734,Z7702,(R u80 Z807 80)⟩,⟨Z1743,(R Z5330 u93 93),Z1743,Z1743⟩,⟨(R u52 Z2576 52),(R Z5794 u107 107),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z297,Z4082,Z6852,Z297⟩,⟨Z1023,(R Z4868 u107 107),Z1023,Z1023⟩,⟨Z1953,Z5415,Z1953,Z1953⟩,⟨Z2908,Z5980,Z2908,Z2908⟩⟩,⟨⟨Z467,(R Z4334 u107 107),Z7084,Z467⟩,⟨Z1212,(R Z4977 u93 93),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R Z5511 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6220,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4568,(R Z7357 u28 28),Z599⟩,⟨Z1433,(R Z5230 u93 93),Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5618 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z6516,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z6769 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4779,(R Z7744 u28 28),(R u65 Z856 65)⟩,⟨(R u36 Z1820 36),Z5347,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5821,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4199 u93 93),Z6874,(R u71 Z325 71)⟩,⟨(R u30 Z1078 30),Z4892,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1975,Z5433,Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6018,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z488,(R Z4390 u93 93),Z7141,Z488⟩,⟨(R u57 Z1248 57),(R Z5026 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R (R Z5541 u93 93) u127 127),Z2186,Z2186⟩,⟨Z3351,Z6352,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),(R Z4614 u107 107),Z7531,(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5267 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2393 126),Z5640,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,(R Z6576 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3990,(R Z6808 u28 28),(R u36 Z159 36)⟩,⟨Z908,(R Z4798 u127 127),(R Z7767 u28 28),Z908⟩,⟨(R u36 Z1836 36),Z5379,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5844,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4244,Z6955,(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z4932,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5467,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6080,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z525,(R (R Z4418 u93 93) u127 127),Z7226,Z525⟩,⟨(R Z1340 u94 94),Z5054,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2246,(R (R Z5562 u93 93) u117 117),Z2246,Z2246⟩,⟨Z3413,Z6408,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4652,Z7597,(R u7 Z719 7)⟩,⟨Z1578,(R Z5291 u127 127),Z1578,Z1578⟩,⟨(R Z2449 u107 107),Z5736,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3712,(R Z6636 u99 99),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z6722,(R u65 Z20 65)⟩,⟨(R u80 Z794 80),Z4704,Z7652,(R u80 Z794 80)⟩,⟨(R u1 Z1672 1),Z5314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2498 80),Z5777,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z269,Z4040,(R Z6839 u28 28),Z269⟩,⟨(R u84 Z1002 84),Z4833,(R Z7819 u99 99),(R u84 Z1002 84)⟩,⟨(R Z1923 u117 117),(R Z5402 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5870 u117 117) u127 127),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4292,Z7012,(R u65 Z428 65)⟩,⟨Z1182,Z4956,Z1182,Z1182⟩,⟨(R Z2078 u100 100),Z5496,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6172,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z582,Z4532,Z7287,Z582⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨Z2284,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2284,Z2284⟩,⟨Z3501,(R Z6468 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,Z6752,(R u1 Z36 1)⟩,⟨Z811,Z4738,(R Z7714 u99 99),Z811⟩,⟨Z1756,(R Z5334 u93 93),Z1756,Z1756⟩,⟨(R Z2608 u116 116),(R Z5800 u107 107),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4091,Z6857,(R u7 Z305 7)⟩,⟨Z1041,(R (R Z4875 u107 107) u127 127),Z1041,Z1041⟩,⟨Z1957,(R Z5420 u93 93),Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z5990 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z473,Z4352,Z7107,Z473⟩,⟨(R u84 Z1219 84),Z4985,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5515 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6244,Z3319,Z3319⟩⟩,⟨⟨Z615,Z4582,Z7366,Z615⟩,⟨(R u84 Z1437 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2344,(R Z5623 u107 107),Z2344,Z2344⟩,⟨Z3574,(R Z6536 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z6773,(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R Z4785 u93 93),(R (R Z7749 u28 28) u99 99),(R Z885 u20 20)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5351 u127 127),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2667 52),Z5829,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4212,(R Z6891 u28 28),(R u71 Z329 71)⟩,⟨Z1103,(R Z4897 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5437,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6040,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z492,(R Z4399 u93 93),Z7148,Z492⟩,⟨(R u121 Z1276 121),Z5039,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z5547 u93 93) u117 117),Z2196,Z2196⟩,⟨Z3372,Z6360,Z3372,Z3372⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4620 u107 107) u127 127),(R Z7571 u99 99),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5272,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2403,(R Z5646 u127 127),Z2403,Z2403⟩,⟨Z3666,Z6592,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4000,Z6812,(R Z189 u100 100)⟩,⟨Z917,Z4807,Z7773,Z917⟩,⟨Z1873,(R Z5383 u107 107),Z1873,Z1873⟩,⟨(R u126 Z2812 126),(R Z5852 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4255,Z6973,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1143 7),Z4937,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z5474 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6108,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4436 u107 107),(R Z7238 u28 28),(R Z543 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5194 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2250 36),(R Z5566 u93 93),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3427,Z6420,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4662,(R Z7612 u99 99),(R u7 Z725 7)⟩,⟨(R Z1600 u93 93),Z5298,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5744,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3718,(R Z6652 u99 99),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,Z6727,(R u65 Z24 65)⟩,⟨(R u80 Z798 80),(R Z4711 u117 117),Z7662,(R u80 Z798 80)⟩,⟨(R u65 Z1703 65),Z5321,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z5784 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,(R Z4048 u127 127),(R Z6843 u28 28),Z287⟩,⟨(R u84 Z1010 84),Z4852,(R Z7827 u99 99),(R u84 Z1010 84)⟩,⟨Z1931,(R Z5407 u127 127),Z1931,Z1931⟩,⟨(R Z2876 u127 127),Z5956,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,Z4303,Z7037,Z440⟩,⟨Z1198,(R Z4966 u93 93),Z1198,Z1198⟩,⟨Z2083,Z5500,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6192,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z586,Z4548,Z7323,Z586⟩,⟨(R u84 Z1425 84),(R Z5221 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2291 u107 107),Z5602,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3517,Z6480,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z6757 u99 99),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z4750 u127 127),(R (R Z7734 u28 28) u99 99),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R Z5338 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,(R (R Z5806 u107 107) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z4102,(R Z6863 u99 99),(R u7 Z316 7)⟩,⟨Z1049,(R Z4879 u117 117),Z1049,Z1049⟩,⟨Z1963,(R Z5424 u93 93),Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z6000,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z480,Z4364,(R Z7128 u28 28),Z480⟩,⟨Z1224,Z5005,Z1224,Z1224⟩,⟨Z2164,(R Z5519 u93 93),Z2164,Z2164⟩,⟨Z3324,Z6260,Z3324,Z3324⟩⟩,⟨⟨Z623,(R Z4592 u107 107),Z7503,Z623⟩,⟨Z1443,Z5240,Z1443,Z1443⟩,⟨(R u126 Z2377 126),(R Z5628 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3608,(R Z6548 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3939 u107 107),Z6794,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4790 u107 107),(R Z7754 u28 28),Z897⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5370,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z5835,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4228,Z6903,(R u71 Z333 71)⟩,⟨Z1121,Z4921,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5441,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6054,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z500,(R (R Z4405 u93 93) u117 117),Z7163,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),Z5045,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,(R (R Z5552 u93 93) u107 107),Z2209,Z2209⟩,⟨Z3378,(R Z6374 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z682 80),Z4631,(R Z7588 u28 28),(R u80 Z682 80)⟩,⟨Z1554,(R Z5279 u107 107),Z1554,Z1554⟩,⟨Z2415,Z5650,Z2415,Z2415⟩,⟨Z3672,Z6608,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4014 u107 107),Z6817,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),(R Z4816 u93 93),(R Z7779 u99 99),(R Z942 u20 20)⟩,⟨Z1885,(R Z5387 u107 107),Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R Z5856 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4264,(R Z6985 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1149 7),Z4942,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),Z5481,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3031 57),Z6126,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z548,Z4451,(R Z7252 u28 28),Z548⟩,⟨Z1372,Z5200,Z1372,Z1372⟩,⟨Z2254,(R (R Z5571 u93 93) u127 127),Z2254,Z2254⟩,⟨Z3434,Z6432,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4668,(R Z7617 u99 99),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1604 u127 127),(R Z5302 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5750,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3733,Z6672,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z6708,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4688,(R Z7633 u28 28),(R u71 Z749 71)⟩,⟨(R u80 Z1638 80),(R Z5307 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2484 80),(R Z5758 u107 107),(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4024,Z6823,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z4822 u93 93) u117 117),Z7793,(R u84 Z950 84)⟩,⟨Z1898,Z5395,Z1898,Z1898⟩,⟨Z2830,(R Z5863 u117 117),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),(R Z4278 u107 107),(R Z6995 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z4947,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,Z5488,Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R Z6142 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4464,Z7261,(R (R Z571 u16 16) u28 28)⟩,⟨Z1385,Z5205,Z1385,Z1385⟩,⟨(R u36 Z2259 36),(R (R Z5576 u93 93) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3447,Z6450,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,Z6740,(R u65 Z29 65)⟩,⟨(R u80 Z804 80),Z4724,(R Z7698 u99 99),(R u80 Z804 80)⟩,⟨(R u36 Z1724 36),(R Z5326 u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2547 121),(R Z5791 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z4062,(R Z6849 u99 99),Z294⟩,⟨(R (R u84 Z1020 84) u116 116),Z4865,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5412 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z5968,Z2888,Z2888⟩⟩,⟨⟨Z456,(R Z4316 u93 93),Z7048,Z456⟩,⟨(R Z1207 u20 20),(R Z4973 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2117 121),(R Z5507 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z6208 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4560,Z7344,(R u80 Z591 80)⟩,⟨Z1430,(R Z5227 u93 93),Z1430,Z1430⟩,⟨Z2310,Z5615,Z2310,Z2310⟩,⟨Z3545,Z6504,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z6766,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z4775 u107 107),(R (R Z7741 u28 28) u99 99),(R u65 Z851 65)⟩,⟨(R u36 Z1773 36),Z5344,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2657,(R (R Z5816 u107 107) u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z4192,Z6869,(R u71 Z321 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4888 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1972,(R Z5429 u93 93),Z1972,Z1972⟩,⟨(R u121 Z2949 121),Z6012,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,(R Z4384 u93 93),(R Z7134 u28 28),Z485⟩,⟨Z1232,Z5018,Z1232,Z1232⟩,⟨Z2180,(R (R Z5538 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3337,Z6280,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u93 93),(R Z4603 u107 107),(R Z7515 u99 99),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5245,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5637 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3644,(R Z6560 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,Z6802,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),(R Z4795 u117 117),(R Z7762 u28 28),(R u84 Z904 84)⟩,⟨(R u36 Z1833 36),Z5376,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z5841,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4239 u117 117),Z6923,(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z4929,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z5459,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6068,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,(R Z4414 u93 93),Z7203,Z519⟩,⟨(R Z1337 u94 94),(R Z5050 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,(R Z5559 u93 93),Z2243,Z2243⟩,⟨Z3388,Z6392,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u94 94),(R Z4646 u127 127),(R Z7593 u28 28),(R Z703 u94 94)⟩,⟨Z1569,Z5286,Z1569,Z1569⟩,⟨Z2427,(R Z5717 u107 107),Z2427,Z2427⟩,⟨Z3707,Z6628,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z6717,(R u1 Z17 1)⟩,⟨(R u80 Z788 80),Z4699,(R (R Z7645 u28 28) u99 99),(R u80 Z788 80)⟩,⟨Z1659,(R Z5311 u127 127),Z1659,Z1659⟩,⟨Z2491,Z5772,Z2491,Z2491⟩⟩,⟨⟨Z265,Z4031,Z6830,Z265⟩,⟨(R u84 Z998 84),Z4828,(R Z7800 u99 99),(R u84 Z998 84)⟩,⟨(R Z1920 u117 117),(R Z5399 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2850,(R Z5867 u127 127),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z422 65),Z4284,Z7001,(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z4951 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R Z5493 u127 127),Z2072,Z2072⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6156,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z578 80),Z4524,(R Z7277 u99 99),(R u80 Z578 80)⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨Z2265,(R (R Z5580 u93 93) u127 127),Z2265,Z2265⟩,⟨Z3489,Z6462,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z6745,(R u65 Z33 65)⟩,⟨(R u80 Z808 80),Z4735,Z7707,(R u80 Z808 80)⟩,⟨Z1744,(R (R Z5331 u93 93) u107 107),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5795 u107 107) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z4083,Z6853,Z298⟩,⟨Z1030,(R Z4869 u107 107),Z1030,Z1030⟩,⟨Z1954,(R Z5416 u127 127),Z1954,Z1954⟩,⟨Z2914,Z5982,Z2914,Z2914⟩⟩,⟨⟨Z469,Z4342,Z7090,Z469⟩,⟨(R u84 Z1213 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2131 u107 107),(R (R Z5512 u93 93) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6224,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4570,(R Z7358 u28 28),Z602⟩,⟨(R u84 Z1434 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5619 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z6520,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z6770,(R u65 Z67 65)⟩,⟨Z859,Z4782,(R Z7745 u28 28),Z859⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5348 u117 117),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5826,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4200 u93 93),Z6875,(R u71 Z326 71)⟩,⟨Z1079,(R Z4893 u127 127),Z1079,Z1079⟩,⟨Z1976,(R Z5434 u107 107),Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z6020,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z489,(R Z4391 u93 93),Z7142,Z489⟩,⟨(R u121 Z1265 121),(R Z5027 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R Z5544 u93 93),Z2187,Z2187⟩,⟨Z3352,Z6354,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),(R Z4616 u107 107),Z7541,(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5268 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2394 126),(R Z5642 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,Z6580,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3994 u93 93),Z6809,(R Z162 u20 20)⟩,⟨Z909,(R Z4799 u93 93),(R Z7769 u99 99),Z909⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5380,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4248,(R Z6961 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1137 7),(R Z4933 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5470,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6084,Z3018,Z3018⟩⟩,⟨⟨Z531,(R (R Z4420 u93 93) u127 127),Z7227,Z531⟩,⟨Z1341,(R Z5055 u127 127),Z1341,Z1341⟩,⟨(R u36 Z2247 36),(R Z5563 u93 93),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3422,(R Z6410 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z4654,Z7602,(R u7 Z720 7)⟩,⟨Z1579,Z5292,Z1579,Z1579⟩,⟨(R (R Z2450 u107 107) u127 127),Z5738,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3713,(R Z6638 u99 99),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z6724 u99 99),(R u65 Z21 65)⟩,⟨(R u80 Z795 80),(R Z4706 u127 127),Z7654,(R u80 Z795 80)⟩,⟨(R u65 Z1692 65),Z5316,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u128 128),(R Z5778 u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z270,Z4042,(R Z6840 u28 28),Z270⟩,⟨(R u84 Z1004 84),Z4836,(R Z7822 u99 99),(R u84 Z1004 84)⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z5871 u117 117) u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4294,Z7013,(R u65 Z430 65)⟩,⟨Z1184,Z4963,Z1184,Z1184⟩,⟨(R Z2079 u100 100),Z5497,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3120 u128 128),Z6180,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z583 80),Z4535,Z7291,(R u80 Z583 80)⟩,⟨(R u84 Z1422 84),(R Z5218 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2287,(R Z5584 u93 93),Z2287,Z2287⟩,⟨Z3503,Z6472,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z6754 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4746,Z7724,(R u1 Z814 1)⟩,⟨Z1757,(R Z5335 u93 93),Z1757,Z1757⟩,⟨(R Z2610 u116 116),(R Z5802 u107 107),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4094,Z6858,(R u7 Z308 7)⟩,⟨Z1044,Z4876,Z1044,Z1044⟩,⟨Z1960,(R Z5421 u93 93),Z1960,Z1960⟩,⟨(R Z2928 u128 128),(R Z5992 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z476,(R Z4354 u117 117),Z7109,Z476⟩,⟨(R u84 Z1221 84),(R Z4987 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5516 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,Z6248,Z3320,Z3320⟩⟩,⟨⟨Z618,Z4584,Z7367,Z618⟩,⟨(R u84 Z1438 84),Z5236,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2345,(R (R Z5624 u107 107) u127 127),Z2345,Z2345⟩,⟨Z3575,(R Z6538 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z6774,(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z4786,(R (R Z7750 u28 28) u99 99),(R u84 Z891 84)⟩,⟨(R u36 Z1825 36),Z5363,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2668 52),(R Z5831 u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4216,Z6893,(R u71 Z330 71)⟩,⟨Z1105,(R Z4899 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5438,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6046,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4400 u93 93),(R Z7153 u99 99),Z493⟩,⟨(R u121 Z1277 121),Z5040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5549 u93 93),Z2198,Z2198⟩,⟨Z3373,(R Z6364 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4624,Z7575,(R (R Z674 u16 16) u46 46)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5275,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2404,(R Z5647 u117 117),Z2404,Z2404⟩,⟨Z3668,Z6600,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z4006,Z6813,Z194⟩,⟨(R Z938 u20 20),Z4808,Z7775,(R Z938 u20 20)⟩,⟨Z1874,(R Z5384 u107 107),Z1874,Z1874⟩,⟨(R u126 Z2813 126),(R Z5853 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4259 u93 93),(R Z6975 u99 99),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z4938 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2031 36),(R Z5475 u107 107),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3022 57),Z6114,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4440,(R Z7248 u28 28),(R Z544 u107 107)⟩,⟨(R Z1366 u28 28),Z5195,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z2251 36),(R Z5567 u93 93),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3428,(R Z6422 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4664,(R Z7613 u99 99),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5299 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2454,Z5745,Z2454,Z2454⟩,⟨Z3719,Z6656,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,Z6728,(R u65 Z25 65)⟩,⟨(R u80 Z799 80),(R Z4716 u117 117),(R Z7672 u99 99),(R u80 Z799 80)⟩,⟨(R u65 Z1704 65),Z5322,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5786,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z288,Z4056,(R Z6844 u28 28),Z288⟩,⟨(R u84 Z1013 84),Z4856,(R Z7831 u99 99),(R u84 Z1013 84)⟩,⟨Z1937,(R Z5408 u117 117),Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),Z5958,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z443,Z4304,(R Z7043 u28 28),Z443⟩,⟨Z1202,(R Z4969 u93 93),Z1202,Z1202⟩,⟨(R u57 Z2086 57),(R Z5502 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6194 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z587,(R Z4552 u127 127),(R Z7325 u99 99),Z587⟩,⟨Z1426,(R Z5222 u93 93),Z1426,Z1426⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5608 u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3519,Z6484,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z6758,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4768,(R Z7736 u28 28),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),(R (R Z5339 u93 93) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2619 52),(R Z5808 u107 107),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4103,(R Z6864 u99 99),(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),Z4880,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1965,(R Z5425 u93 93),Z1965,Z1965⟩,⟨(R u57 Z2941 57),(R Z6002 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z481,(R Z4368 u127 127),(R Z7129 u28 28),Z481⟩,⟨(R u84 Z1225 84),Z5010,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,(R (R Z5520 u93 93) u127 127),Z2171,Z2171⟩,⟨Z3325,Z6264,Z3325,Z3325⟩⟩,⟨⟨Z625,(R Z4594 u107 107),(R Z7505 u99 99),Z625⟩,⟨(R u30 Z1449 30),Z5241,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2380 126),(R Z5631 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,(R Z6550 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,Z6795,(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4791,(R Z7755 u28 28),Z899⟩,⟨(R u36 Z1829 36),Z5371,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z5836 u127 127),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z334,Z4231,Z6905,Z334⟩,⟨(R Z1123 u94 94),(R Z4923 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5442 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6056,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R (R Z4406 u93 93) u117 117),Z7171,Z503⟩,⟨Z1316,(R Z5046 u127 127),Z1316,Z1316⟩,⟨Z2210,(R (R Z5554 u93 93) u107 107),Z2210,Z2210⟩,⟨Z3382,(R Z6376 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z683,Z4632,(R Z7589 u28 28),Z683⟩,⟨Z1556,(R Z5280 u107 107),Z1556,Z1556⟩,⟨Z2417,(R Z5651 u127 127),Z2417,Z2417⟩,⟨Z3674,Z6610,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4015 u107 107),Z6818,(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z4818 u93 93),Z7783,Z943⟩,⟨Z1893,(R Z5388 u107 107),Z1893,Z1893⟩,⟨(R Z2821 u117 117),(R (R Z5859 u117 117) u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4271,Z6987,(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z4943 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2042 36),Z5482,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3032 57),Z6128,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z550,Z4452,(R Z7253 u28 28),Z550⟩,⟨Z1373,Z5201,Z1373,Z1373⟩,⟨Z2255,(R Z5572 u93 93),Z2255,Z2255⟩,⟨Z3439,Z6436,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),(R Z4672 u127 127),Z7622,(R u71 Z742 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5303 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5751 u127 127),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3735,Z6680,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z6713,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4692 u127 127),Z7634,(R u71 Z751 71)⟩,⟨(R u80 Z1640 80),(R Z5308 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2485,(R Z5759 u107 107),Z2485,Z2485⟩⟩,⟨⟨Z247,Z4026,Z6824,Z247⟩,⟨(R u84 Z952 84),(R Z4823 u93 93),Z7795,(R u84 Z952 84)⟩,⟨Z1899,(R Z5396 u127 127),Z1899,Z1899⟩,⟨Z2836,(R Z5864 u117 117),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),(R Z4279 u107 107),(R Z6996 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z4948 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,(R Z5490 u117 117),Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R Z6144 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4468 u127 127),Z7262,(R u80 Z573 80)⟩,⟨Z1388,Z5206,Z1388,Z1388⟩,⟨(R u36 Z2260 36),(R (R Z5577 u93 93) u117 117),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3449,Z6452,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R Z6741 u99 99),(R u65 Z30 65)⟩,⟨(R u80 Z805 80),(R Z4728 u127 127),Z7699,(R u80 Z805 80)⟩,⟨(R u36 Z1726 36),(R Z5327 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2548 121),(R (R Z5792 u107 107) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,(R Z4067 u93 93),Z6850,Z295⟩,⟨(R (R u84 Z1021 84) u116 116),Z4866,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5413 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u52 Z2897 52),Z5974,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z459,Z4320,Z7059,Z459⟩,⟨(R Z1208 u20 20),(R (R Z4975 u93 93) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2119 121),(R Z5508 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6212,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z592,Z4562,(R Z7354 u28 28),Z592⟩,⟨(R u84 Z1431 84),(R Z5228 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5616 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,(R Z6508 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,Z6767,(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4776,(R Z7742 u28 28),(R u65 Z853 65)⟩,⟨Z1791,Z5345,Z1791,Z1791⟩,⟨(R (R Z2660 u99 99) u116 116),Z5817,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4196,Z6870,(R u71 Z322 71)⟩,⟨Z1076,Z4889,Z1076,Z1076⟩,⟨Z1973,(R (R Z5430 u93 93) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2950 121),Z6014,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,(R (R Z4387 u93 93) u107 107),(R Z7138 u99 99),Z486⟩,⟨(R u57 Z1239 57),Z5019,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z5539 u93 93),Z2183,Z2183⟩,⟨Z3339,Z6284,Z3339,Z3339⟩⟩,⟨⟨Z647,(R Z4604 u107 107),Z7518,Z647⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5246 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2390 126),Z5638,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,(R Z6568 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3986,Z6803,Z141⟩,⟨(R u84 Z905 84),Z4796,(R Z7763 u28 28),(R u84 Z905 84)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5377,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2735,(R Z5842 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),(R Z4240 u117 117),Z6950,(R u7 Z341 7)⟩,⟨Z1129,Z4930,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5460 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6074 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z520,(R Z4415 u93 93),Z7204,Z520⟩,⟨Z1338,(R Z5052 u117 117),Z1338,Z1338⟩,⟨(R u36 Z2244 36),(R Z5560 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3390,Z6400,Z3390,Z3390⟩⟩,⟨⟨Z705,(R Z4648 u127 127),(R Z7594 u28 28),Z705⟩,⟨Z1574,Z5287,Z1574,Z1574⟩,⟨Z2431,Z5725,Z2431,Z2431⟩,⟨Z3708,(R Z6632 u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z6719,(R u1 Z18 1)⟩,⟨(R u80 Z790 80),Z4700,(R Z7647 u28 28),(R u80 Z790 80)⟩,⟨(R u1 Z1663 1),(R Z5312 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2493 80),Z5774,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨Z267,Z4032,(R Z6832 u99 99),Z267⟩,⟨(R u84 Z999 84),(R Z4829 u107 107),Z7808,(R u84 Z999 84)⟩,⟨(R Z1921 u117 117),Z5400,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2857,(R Z5868 u127 127),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),Z4286,Z7003,(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z4952 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z5494,Z2076,Z2076⟩,⟨Z3107,Z6160,Z3107,Z3107⟩⟩,⟨⟨(R u80 Z579 80),Z4528,Z7279,(R u80 Z579 80)⟩,⟨Z1392,Z5214,Z1392,Z1392⟩,⟨Z2280,(R (R Z5581 u93 93) u117 117),Z2280,Z2280⟩,⟨Z3498,Z6464,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z6747,(R u65 Z34 65)⟩,⟨(R u80 Z809 80),Z4736,Z7708,(R u80 Z809 80)⟩,⟨Z1746,(R Z5332 u93 93),Z1746,Z1746⟩,⟨Z2596,(R Z5796 u107 107),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z4084,Z6855,(R u7 Z302 7)⟩,⟨Z1032,(R Z4870 u107 107),Z1032,Z1032⟩,⟨Z1955,(R Z5417 u127 127),Z1955,Z1955⟩,⟨Z2920,Z5984,Z2920,Z2920⟩⟩,⟨⟨Z470,Z4350,(R Z7097 u28 28),Z470⟩,⟨(R u84 Z1215 84),Z4981,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2136,(R Z5513 u93 93),Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),Z6232,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z606,Z4571,(R Z7359 u28 28),Z606⟩,⟨(R u84 Z1435 84),(R Z5232 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2323,(R Z5620 u107 107),Z2323,Z2323⟩,⟨Z3570,Z6524,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z6771,(R u65 Z68 65)⟩,⟨Z864,(R Z4783 u127 127),(R Z7747 u28 28),Z864⟩,⟨(R u36 Z1822 36),Z5349,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5827 u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4204,Z6878,(R u71 Z327 71)⟩,⟨Z1082,Z4895,Z1082,Z1082⟩,⟨Z1977,Z5435,Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6028,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z490,(R Z4392 u93 93),Z7144,Z490⟩,⟨(R u121 Z1270 121),Z5036,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,(R Z5545 u93 93),Z2188,Z2188⟩,⟨Z3353,Z6356,Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R Z4618 u107 107) u127 127),(R Z7548 u99 99),Z652⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5270,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2401,(R Z5643 u117 117),Z2401,Z2401⟩,⟨Z3663,Z6584,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3996 u93 93),Z6810,(R u84 Z181 84)⟩,⟨Z910,Z4800,Z7771,Z910⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5381 u127 127),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5850,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4252 u127 127),Z6970,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z4934,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5472 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z6092,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z540,Z4428,(R Z7228 u28 28),Z540⟩,⟨Z1358,(R Z5056 u127 127),Z1358,Z1358⟩,⟨Z2248,(R Z5564 u93 93),Z2248,Z2248⟩,⟨Z3424,(R Z6412 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z4655,Z7604,(R u7 Z722 7)⟩,⟨Z1584,Z5295,Z1584,Z1584⟩,⟨(R Z2451 u127 127),Z5741,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3715,(R Z6644 u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z6725,(R u65 Z22 65)⟩,⟨(R u80 Z796 80),(R Z4707 u127 127),Z7656,(R u80 Z796 80)⟩,⟨(R u65 Z1694 65),Z5317,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z5780,Z2507,Z2507⟩⟩,⟨⟨Z271,Z4044,(R (R Z6841 u28 28) u99 99),Z271⟩,⟨(R u84 Z1007 84),(R Z4837 u127 127),(R Z7823 u99 99),(R u84 Z1007 84)⟩,⟨Z1925,Z5405,Z1925,Z1925⟩,⟨(R Z2874 u117 117),(R Z5872 u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4295,(R Z7018 u99 99),(R u65 Z431 65)⟩,⟨Z1196,Z4964,Z1196,Z1196⟩,⟨(R Z2081 u100 100),(R Z5498 u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3121 u116 116),Z6184,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u80 Z584 80),Z4542,Z7311,(R u80 Z584 80)⟩,⟨Z1423,Z5219,Z1423,Z1423⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5585 u93 93) u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3505,Z6476,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z6755,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4748,Z7727,(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5336 u93 93) u117 117),Z1758,Z1758⟩,⟨Z2611,(R Z5804 u107 107),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z314 7),Z4096,Z6859,(R u7 Z314 7)⟩,⟨Z1046,Z4877,Z1046,Z1046⟩,⟨Z1961,(R (R Z5422 u93 93) u107 107),Z1961,Z1961⟩,⟨(R (R Z2929 u116 116) u128 128),Z5996,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z478,(R Z4355 u117 117),Z7119,Z478⟩,⟨Z1222,Z4989,Z1222,Z1222⟩,⟨(R Z2160 u58 58),(R (R Z5517 u93 93) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,Z6252,Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4588 u127 127),Z7392,Z620⟩,⟨Z1439,Z5237,Z1439,Z1439⟩,⟨Z2346,Z5626,Z2346,Z2346⟩,⟨Z3579,(R (R Z6542 u28 28) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z6775,Z88⟩,⟨(R u84 Z892 84),Z4788,(R (R Z7751 u28 28) u99 99),(R u84 Z892 84)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5367,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z5832 u117 117),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4220 u107 107),(R Z6894 u99 99),(R u71 Z331 71)⟩,⟨Z1108,Z4901,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5439 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6048,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z496,(R Z4403 u93 93),(R Z7154 u99 99),Z496⟩,⟨(R Z1282 u93 93),Z5042,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2200,(R (R Z5550 u93 93) u127 127),Z2200,Z2200⟩,⟨Z3375,Z6368,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z679 80),Z4628,Z7577,(R u80 Z679 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5277 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2407,(R Z5648 u117 117),Z2407,Z2407⟩,⟨Z3670,(R Z6602 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,Z6814,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z4812 u127 127),(R Z7777 u99 99),(R Z940 u20 20)⟩,⟨Z1876,(R Z5385 u107 107),Z1876,Z1876⟩,⟨(R u126 Z2815 126),Z5854,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4260 u93 93),Z6978,(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z4939,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2035 36),(R Z5479 u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3029 57),Z6120,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4448,(R Z7249 u28 28),(R Z545 u107 107)⟩,⟨Z1369,Z5198,Z1369,Z1369⟩,⟨Z2252,(R (R Z5568 u93 93) u117 117),Z2252,Z2252⟩,⟨Z3430,(R Z6424 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4666,(R Z7614 u99 99),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5300,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2459,(R Z5746 u127 127),Z2459,Z2459⟩,⟨Z3722,Z6660,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,Z6731,(R u65 Z26 65)⟩,⟨(R u80 Z800 80),(R (R Z4718 u117 117) u127 127),Z7682,(R u80 Z800 80)⟩,⟨(R Z1706 u99 99),(R Z5323 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2535 121),(R Z5787 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z4058,(R Z6845 u28 28),Z290⟩,⟨(R u84 Z1017 84),(R Z4859 u107 107),Z7837,(R u84 Z1017 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5409,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z5960,Z2878,Z2878⟩⟩,⟨⟨Z452,Z4306,Z7044,Z452⟩,⟨(R Z1203 u20 20),(R (R Z4970 u93 93) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),(R Z5504 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6196 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z588,(R Z4554 u107 107),Z7329,Z588⟩,⟨Z1427,(R Z5224 u93 93),Z1427,Z1427⟩,⟨(R (R Z2293 u100 100) u107 107),Z5610,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3521,Z6492,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z6759,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z4770 u93 93),(R Z7737 u28 28),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),Z5341,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2620 52),(R (R Z5810 u107 107) u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4104,(R Z6865 u99 99),(R u71 Z318 71)⟩,⟨(R Z1072 u117 117),Z4883,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,(R Z5426 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R Z6004 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z482,(R Z4371 u93 93),(R (R Z7130 u28 28) u99 99),Z482⟩,⟨(R u84 Z1226 84),(R Z5012 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2173,(R Z5534 u93 93),Z2173,Z2173⟩,⟨Z3326,(R Z6268 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z626,(R Z4596 u107 107),Z7508,Z626⟩,⟨(R u30 Z1450 30),Z5242,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2382 126),Z5632,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,(R Z6552 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,Z6797,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z4792,(R Z7756 u28 28),(R u84 Z901 84)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5372 u127 127),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2677 52),(R Z5837 u127 127),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4232,Z6906,(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),Z4924,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5455 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6058,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R (R Z4407 u93 93) u117 117),(R Z7178 u28 28),Z514⟩,⟨Z1322,(R Z5047 u117 117),Z1322,Z1322⟩,⟨Z2212,(R (R (R Z5555 u93 93) u107 107) u117 117),Z2212,Z2212⟩,⟨Z3384,Z6380,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z689 80),(R Z4636 u117 117),(R (R Z7590 u28 28) u99 99),(R u80 Z689 80)⟩,⟨Z1557,(R Z5282 u107 107),Z1557,Z1557⟩,⟨Z2418,(R Z5652 u127 127),Z2418,Z2418⟩,⟨Z3675,Z6612,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4016 u107 107),(R Z6819 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),(R Z4819 u93 93),Z7787,(R u84 Z945 84)⟩,⟨Z1894,(R (R Z5389 u107 107) u127 127),Z1894,Z1894⟩,⟨Z2825,Z5860,Z2825,Z2825⟩⟩,⟨⟨Z387,Z4274,Z6988,Z387⟩,⟨(R u71 Z1161 71),Z4944,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5483,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R Z6132 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,(R Z4455 u117 117),(R Z7254 u28 28),Z555⟩,⟨Z1374,Z5202,Z1374,Z1374⟩,⟨(R u36 Z2256 36),(R (R Z5573 u93 93) u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3443,Z6440,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4675,Z7627,(R u71 Z745 71)⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5753 u107 107),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3737,Z6688,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z6714,(R u1 Z15 1)⟩,⟨(R u80 Z785 80),(R Z4695 u117 117),(R Z7636 u99 99),(R u80 Z785 80)⟩,⟨(R u80 Z1649 80),(R (R Z5309 u117 117) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2487 80),Z5761,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z261,Z4028,Z6826,Z261⟩,⟨Z969,(R Z4824 u93 93),(R Z7798 u99 99),Z969⟩,⟨Z1902,Z5397,Z1902,Z1902⟩,⟨Z2839,(R (R Z5865 u117 117) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z418 65),(R Z4280 u107 107),(R Z6997 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z4949,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z5491,Z2064,Z2064⟩,⟨(R (R Z3069 u107 107) u127 127),Z6148,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z575,Z4516,(R Z7273 u99 99),Z575⟩,⟨Z1389,(R Z5207 u127 127),Z1389,Z1389⟩,⟨Z2261,(R Z5578 u93 93),Z2261,Z2261⟩,⟨Z3458,(R Z6456 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z6743,(R u65 Z31 65)⟩,⟨(R u80 Z806 80),(R Z4732 u127 127),Z7701,(R u80 Z806 80)⟩,⟨Z1729,(R Z5329 u93 93),Z1729,Z1729⟩,⟨Z2560,(R Z5793 u107 107),Z2560,Z2560⟩⟩,⟨⟨Z296,(R Z4068 u93 93),Z6851,Z296⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4867 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,(R (R Z5414 u117 117) u127 127),Z1951,Z1951⟩,⟨Z2907,Z5976,Z2907,Z2907⟩⟩,⟨⟨Z462,Z4330,Z7083,Z462⟩,⟨(R u84 Z1209 84),(R Z4976 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),(R Z5510 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6216,Z3231,Z3231⟩⟩,⟨⟨Z596,Z4564,(R (R Z7355 u28 28) u99 99),Z596⟩,⟨Z1432,(R Z5229 u93 93),Z1432,Z1432⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5617 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z6512,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z6768,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4777,(R Z7743 u28 28),(R u65 Z854 65)⟩,⟨(R u36 Z1819 36),Z5346,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2661 u116 116),Z5820,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4197 u93 93),Z6871,(R u71 Z324 71)⟩,⟨Z1077,Z4891,Z1077,Z1077⟩,⟨Z1974,Z5432,Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z6016,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z487,(R (R Z4388 u93 93) u107 107),Z7139,Z487⟩,⟨(R u57 Z1242 57),(R Z5020 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,(R Z5540 u93 93),Z2185,Z2185⟩,⟨Z3341,Z6292,Z3341,Z3341⟩⟩,⟨⟨(R Z649 u93 93),(R Z4610 u107 107),(R Z7527 u28 28),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5260,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5639 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,Z6572,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3988,Z6806,(R u36 Z156 36)⟩,⟨(R u84 Z906 84),Z4797,(R Z7765 u28 28),(R u84 Z906 84)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5378 u117 117),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5843 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4243,(R Z6952 u99 99),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z4931,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5463 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6076 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z522,(R Z4416 u93 93),(R Z7217 u28 28),Z522⟩,⟨(R Z1339 u94 94),(R (R Z5053 u117 117) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,(R Z5561 u93 93),Z2245,Z2245⟩,⟨Z3412,Z6404,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R Z7596 u28 28),(R u7 Z716 7)⟩,⟨Z1577,Z5290,Z1577,Z1577⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5731 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3710,(R Z6634 u99 99),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z6720,(R u65 Z19 65)⟩,⟨(R u80 Z791 80),Z4703,(R Z7648 u28 28),(R u80 Z791 80)⟩,⟨(R u1 Z1666 1),(R Z5313 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2495 80),Z5776,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z268,Z4038,Z6833,Z268⟩,⟨(R u84 Z1001 84),Z4832,Z7809,(R u84 Z1001 84)⟩,⟨(R Z1922 u117 117),Z5401,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2858,(R Z5869 u117 117),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),Z4291,Z7011,(R u65 Z427 65)⟩,⟨Z1177,Z4953,Z1177,Z1177⟩,⟨(R Z2077 u100 100),(R Z5495 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6168,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z581,Z4531,Z7283,Z581⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2281,(R (R Z5582 u93 93) u117 117),Z2281,Z2281⟩,⟨Z3500,(R Z6466 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z6748,Z35⟩,⟨(R u80 Z810 80),(R Z4737 u93 93),(R Z7713 u99 99),(R u80 Z810 80)⟩,⟨Z1755,(R Z5333 u93 93),Z1755,Z1755⟩,⟨(R Z2607 u116 116),(R Z5797 u107 107),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u107 107),(R Z6856 u99 99),(R u7 Z304 7)⟩,⟨Z1038,(R Z4874 u107 107),Z1038,Z1038⟩,⟨Z1956,(R Z5418 u93 93),Z1956,Z1956⟩,⟨(R (R Z2925 u116 116) u128 128),Z5988,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z472,Z4351,Z7102,Z472⟩,⟨Z1217,Z4984,Z1217,Z1217⟩,⟨Z2151,(R Z5514 u93 93),Z2151,Z2151⟩,⟨Z3318,Z6240,Z3318,Z3318⟩⟩,⟨⟨Z609,Z4580,(R Z7363 u99 99),Z609⟩,⟨Z1436,(R Z5233 u93 93),Z1436,Z1436⟩,⟨Z2342,(R Z5622 u107 107),Z2342,Z2342⟩,⟨Z3572,Z6532,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z6772 u99 99),(R u65 Z69 65)⟩,⟨Z882,Z4784,(R (R Z7748 u28 28) u99 99),Z882⟩,⟨(R u36 Z1823 36),Z5350,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2665 u99 99),(R Z5828 u117 117),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z328 71),Z4211,Z6882,(R u71 Z328 71)⟩,⟨Z1088,Z4896,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5436,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6036,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R Z4396 u93 93),(R Z7145 u99 99),Z491⟩,⟨(R u121 Z1271 121),Z5037,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5546 u93 93),Z2194,Z2194⟩,⟨Z3357,Z6358,Z3357,Z3357⟩⟩,⟨⟨Z657,(R (R Z4619 u107 107) u127 127),(R Z7568 u28 28),Z657⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5271,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2402,Z5644,Z2402,Z2402⟩,⟨Z3665,Z6588,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3998,(R Z6811 u99 99),(R u84 Z184 84)⟩,⟨Z915,Z4803,Z7772,Z915⟩,⟨Z1871,(R Z5382 u107 107),Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R Z5851 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4254,(R Z6972 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2024 u99 99),(R Z5473 u107 107),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3020 57),Z6100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4434 u107 107),Z7235,(R Z541 u107 107)⟩,⟨(R Z1362 u28 28),Z5193,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2249,(R (R Z5565 u93 93) u127 127),Z2249,Z2249⟩,⟨Z3425,Z6416,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4660 u117 117),Z7608,(R u7 Z723 7)⟩,⟨Z1585,(R Z5297 u127 127),Z1585,Z1585⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5742 u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3716,(R Z6650 u99 99),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z6726,(R u65 Z23 65)⟩,⟨(R u80 Z797 80),(R Z4708 u127 127),Z7659,(R u80 Z797 80)⟩,⟨(R u65 Z1695 65),(R Z5318 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z5781,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z272,(R Z4046 u127 127),(R Z6842 u28 28),Z272⟩,⟨(R u84 Z1008 84),Z4851,(R Z7824 u99 99),(R u84 Z1008 84)⟩,⟨Z1928,Z5406,Z1928,Z1928⟩,⟨(R (R Z2875 u117 117) u127 127),Z5954,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z436,(R Z4299 u117 117),Z7031,Z436⟩,⟨Z1197,(R Z4965 u127 127),Z1197,Z1197⟩,⟨(R Z2082 u100 100),(R Z5499 u117 117),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6188,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z585 80),Z4543,(R Z7322 u28 28),(R u80 Z585 80)⟩,⟨Z1424,Z5220,Z1424,Z1424⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5586 u93 93) u127 127),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3506,Z6478,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,Z6756,(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4749,(R Z7733 u28 28),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),(R Z5337 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2612 u116 116),(R Z5805 u107 107),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4100,Z6860,(R u7 Z315 7)⟩,⟨Z1047,Z4878,Z1047,Z1047⟩,⟨Z1962,(R Z5423 u93 93),Z1962,Z1962⟩,⟨(R (R Z2930 u116 116) u128 128),Z5998,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z479,(R Z4356 u117 117),Z7123,Z479⟩,⟨Z1223,(R Z4990 u127 127),Z1223,Z1223⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5518 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z6256 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z4590 u107 107),(R Z7502 u28 28),Z621⟩,⟨(R u84 Z1440 84),(R Z5238 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2347,Z5627,Z2347,Z2347⟩,⟨Z3606,(R (R Z6544 u28 28) u99 99),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z6776,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z4789,(R (R Z7753 u28 28) u99 99),(R u84 Z894 84)⟩,⟨(R u36 Z1827 36),Z5368,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2671 52),(R (R Z5834 u117 117) u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4224,Z6897,(R u71 Z332 71)⟩,⟨Z1114,(R Z4903 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6052,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z499,(R Z4404 u93 93),(R Z7155 u99 99),Z499⟩,⟨Z1288,Z5044,Z1288,Z1288⟩,⟨Z2207,(R (R Z5551 u93 93) u107 107),Z2207,Z2207⟩,⟨Z3376,Z6370,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z680 80),Z4630,(R Z7578 u28 28),(R u80 Z680 80)⟩,⟨Z1553,(R Z5278 u107 107),Z1553,Z1553⟩,⟨Z2413,(R (R Z5649 u117 117) u127 127),Z2413,Z2413⟩,⟨Z3671,(R Z6604 u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4012,Z6815,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R Z4813 u93 93),(R Z7778 u99 99),(R Z941 u20 20)⟩,⟨Z1879,(R (R Z5386 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u126 Z2816 126),Z5855,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4263,Z6983,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1148 7),Z4941,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2036 36),(R (R Z5480 u107 107) u127 127),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3030 57),Z6124,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z546,Z4450,(R (R Z7250 u28 28) u99 99),Z546⟩,⟨Z1370,(R Z5199 u107 107),Z1370,Z1370⟩,⟨(R u36 Z2253 36),(R Z5570 u93 93),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3433,Z6428,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4667,(R Z7615 u99 99),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5301,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5748 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3725,Z6664,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3805,(R Z6738 u28 28),(R u65 Z27 65)⟩,⟨(R u80 Z801 80),(R (R Z4719 u117 117) u127 127),(R (R Z7690 u28 28) u99 99),(R u80 Z801 80)⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z5789 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z4059,(R Z6847 u28 28),Z292⟩,⟨(R (R u84 Z1018 84) u116 116),Z4861,Z7850,(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1946 u46 46),Z5410,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u52 Z2884 52),Z5962,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z453,Z4307,(R Z7046 u99 99),Z453⟩,⟨(R Z1205 u20 20),(R Z4971 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),(R (R Z5505 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6200,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4555 u107 107),Z7331,(R u80 Z589 80)⟩,⟨(R u84 Z1428 84),(R Z5225 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2294 u100 100),Z5611,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3522,(R Z6496 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,Z6760,(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4771,(R Z7738 u28 28),(R u65 Z847 65)⟩,⟨Z1763,Z5342,Z1763,Z1763⟩,⟨(R u52 Z2623 52),(R Z5814 u107 107),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4114,(R Z6866 u99 99),(R u71 Z319 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4886,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1969,(R (R Z5427 u93 93) u117 117),Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6008,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,(R Z4372 u93 93),(R Z7132 u28 28),Z483⟩,⟨(R u84 Z1227 84),Z5015,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2175,(R Z5535 u93 93),Z2175,Z2175⟩,⟨Z3331,Z6272,Z3331,Z3331⟩⟩,⟨⟨Z629,(R Z4598 u107 107),Z7511,Z629⟩,⟨(R u30 Z1455 30),(R Z5243 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2384 126),Z5633,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,(R Z6554 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3975,(R Z6799 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z4793,(R Z7759 u28 28),(R u84 Z902 84)⟩,⟨(R u36 Z1831 36),(R Z5373 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z5838,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4235,(R Z6907 u28 28),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z4927,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z5456,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6060,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,(R (R Z4408 u93 93) u117 117),Z7179,Z515⟩,⟨Z1328,Z5048,Z1328,Z1328⟩,⟨Z2213,(R (R Z5557 u93 93) u107 107),Z2213,Z2213⟩,⟨Z3385,Z6384,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z691 80),Z4640,(R Z7591 u28 28),(R u80 Z691 80)⟩,⟨Z1560,(R (R Z5284 u107 107) u127 127),Z1560,Z1560⟩,⟨Z2423,Z5712,Z2423,Z2423⟩,⟨Z3677,Z6614,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4019,Z6820,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z947 84),(R Z4820 u93 93),Z7788,(R u84 Z947 84)⟩,⟨Z1895,Z5390,Z1895,Z1895⟩,⟨Z2826,(R Z5861 u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),Z4275,(R Z6993 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z4945,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2047 36),(R Z5484 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3034 57),Z6136,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z561,(R Z4456 u117 117),(R Z7256 u28 28),Z561⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨(R u36 Z2257 36),(R Z5574 u93 93),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3445,Z6446,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z4683,Z7629,(R u71 Z746 71)⟩,⟨(R u30 Z1608 30),Z5305,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5754 u107 107),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3738,Z6692,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38954 ok38954)
