import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s37785 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440993) (lf 7231871362397781671968) (lf 286725)) (node (lf 1008911880453079184) (lf 1053968765970890854) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953452704) (lf 6863008549512073887796) (lf 12953452704) (lf 12953452704)) (node (lf 13134604253569890156580) (lf 909820591472197674) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1269899) (lf 954848892238331932) (lf 8781587024572645507120) (lf 1269899)) (node (lf 2751766537) (lf 8486340029205837201436) (lf 2751766537) (lf 2751766537)) (node (lf 8634004080183119200394) (lf 9371999930721760002100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 7453232278088559411208) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 864790093561856052) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 7527091329569755938856) (lf 1450159) (lf 1450159)) (node (lf 1008921229322190992) (lf 7822338323837052616762) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007677) (lf 7453205258689818394636) (lf 1007677) (lf 1007677))) (node (node (lf 12550660251) (lf 954868683179196480) (lf 12550660251) (lf 12550660251)) (node (lf 12282388647) (lf 810742497637990444) (lf 12282388647) (lf 12282388647)) (node (lf 1843421) (lf 8634040108973627719756) (lf 1843421) (lf 1843421)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3391851) (lf 7231871364596804927524) (lf 1335435)) (node (lf 1351717) (lf 7084306414808068325404) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 837768493448773684) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071983720075411622) (lf 5903624711100845686792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7526974222789667537028) (lf 819747500486737960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 954848889621086236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 8486367065097252634678) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762097385646) (lf 7453367386077380771848) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704491029) (lf 1053941275965161479) (lf 5704491029) (lf 5704491029)) (node (lf 97318524526761) (lf 9371783751342576058408) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728659) (lf 1144016568390025274) (lf 1728659) (lf 1728659)) (node (lf 3416479) (lf 7453367388276404027404) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397517) (lf 112159514984524) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 7084387488397454164012) (lf 1531963) (lf 1531963)) (node (lf 12913288357932668928030) (lf 9371954912317672259668) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473723) (lf 8781370837496880168982) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 8781541981979301953572) (lf 13221568645)) (node (lf 95119098552453) (lf 774704904525938716) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 130307900334283) (lf 6493929528659879837704) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695889) (lf 1053934681110429736) (lf 1695889) (lf 1695889)) (node (lf 33538124898341) (lf 1053928081826021404) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 8634031089679745056822) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 6051198665889813790732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 954863185889493046) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 8855355982071061905448) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641372183) (lf 8486457142587358347328) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7674521155976508391444) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1144030862645379156) (lf 2080595991) (lf 2080595991)) (node (lf 4094074925) (lf 9371810775139363586092) (lf 4094074925) (lf 4094074925)) (node (lf 140202699579599) (lf 1035951066443448416) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457353) (lf 7453367393773962166294) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 3408255) (lf 7305793452179133595690) (lf 1122313)) (node (lf 127005875314855) (lf 9371756723147742019612) (lf 127005875314855) (lf 127005875314855)) (node (lf 180324605132808) (lf 8634040095779488186420) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175177901) (lf 7453205256490795139080) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 963864887586111532) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 8855211866882985787432) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965263) (lf 1080963973644058678) (lf 7583965263) (lf 7583965263)) (node (lf 1859795) (lf 7453160222693544607756) (lf 1859795) (lf 1859795))) (node (node (lf 270359) (lf 954865384912748602) (lf 270359) (lf 270359)) (node (lf 12550824099) (lf 9371954888128416448552) (lf 12550824099) (lf 12550824099)) (node (lf 1761493) (lf 1053947873035321408) (lf 1761493) (lf 1761493)) (node (lf 3260711) (lf 8191075026037589147668) (lf 3260711) (lf 3260711))) (node (node (lf 6509830173) (lf 1053965465221333003) (lf 6509830173) (lf 6509830173)) (node (lf 17114292383) (lf 8634040091381441675308) (lf 17114292383) (lf 17114292383)) (node (lf 15101206689) (lf 693631316683603980) (lf 15101206689) (lf 15101206689)) (node (lf 3473749) (lf 7453223280784909303834) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 7453277327278972731424) (lf 548899)) (node (lf 2885984291) (lf 1144040757645852683) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 7896026217641687826484) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 5534653800828964536328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 7674755370644922777670) (lf 42334217805837)) (node (lf 11342766245) (lf 7527136358968959959068) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 7822257256844736544822) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 6494019600652427411464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403094675) (lf 954862086377865268) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 819747497869492264) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 8265096210403906191418) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1933532) (lf 7305649320498383061004) (lf 1933532) (lf 1933532))) (node (node (lf 18143888236565) (lf 105559827677195) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617260679318) (lf 9371756731943835041836) (lf 100617260679318) (lf 100617260679318)) (node (lf 15101305045) (lf 1035940071327170636) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 7674737328758622568468) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3539307) (lf 7231889378995314442276) (lf 1597603)) (node (lf 55528357437477) (lf 756690506016423964) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778560517) (lf 9371783757939645825076) (lf 6778560517) (lf 6778560517)) (node (lf 1974441) (lf 6493920521460625080328) (lf 1974441) (lf 1974441))) (node (node (lf 253969) (lf 864783496760524840) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 9371900838335818137628) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 7822338321638029361206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317723713616) (lf 7453376393276635529224) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117108525670547) (lf 1080962875676033076) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 8265006128515753967656) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308434414017740820) (lf 9372026955618059157562) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 1080976070084001868) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178115550791936065562) (lf 837764095402262572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321423) (lf 1144030862041186388) (lf 15101321423) (lf 15101321423)) (node (lf 3408193) (lf 7453223278585886048278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7453250308979743342630) (lf 11074183301)) (node (lf 810742502202319010) (lf 9371720694350722990108) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023044291) (lf 8855355988668131672116) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962027) (lf 7674521149379438624776) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 1144006673389568040) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 9371999917527620468764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 963870382527004726) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 7231790286609372577804) (lf 958563) (lf 958563))) (node (node (lf 5838921751) (lf 1008906381418037302) (lf 5838921751) (lf 5838921751)) (node (lf 1466419) (lf 8486457129393218813992) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 8265105220901695832128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3440925) (lf 6272586620770541846548) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 117656804687958) (lf 10805829783) (lf 10805829783)) (node (lf 12953542831) (lf 8633995055385167888428) (lf 12953542831) (lf 12953542831)) (node (lf 53332689952801) (lf 8855473106447699329120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293515) (lf 7674755344256643710998) (lf 3293515) (lf 3293515)))) (node (node (node (lf 756683911430455428) (lf 126452897726475) (lf 7674737340853250474026) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 7822239228152575868956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175202411205714526218) (lf 8486511179185817124916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856929895) (lf 6125057697579801018376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 7084360464600666636328) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096337) (lf 9371981917422762115126) (lf 7584096337) (lf 7584096337)) (node (lf 958565) (lf 6272586616372495335436) (lf 958565) (lf 958565))) (node (node (lf 172041) (lf 1008908580441292858) (lf 172041) (lf 172041)) (node (lf 33538661834789) (lf 1144006672785375272) (lf 33538661834789) (lf 33538661834789)) (node (lf 14967087307) (lf 8855473088855513284672) (lf 14967087307) (lf 14967087307)) (node (lf 3522857) (lf 7305649324896429572116) (lf 3522857) (lf 3522857))) (node (node (lf 87046201075363972919820304) (lf 1144037459983581280) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1144019870952112302) (lf 8634085127377715462188) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 7181475939) (lf 891794098334777364) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 7453250302382673575962) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 8781532972581023940640) (lf 1204357)) (node (lf 12013838499) (lf 1144042956669141003) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8633895980591412068404) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 6272523563778688778248) (lf 15504007367) (lf 15504007367))) (node (node (lf 86321394720901) (lf 1080949681804935196) (lf 8191291228506517274698) (lf 86321394720901)) (node (lf 11879653541) (lf 864776897073512476) (lf 11879653541) (lf 11879653541)) (node (lf 1495237412451287052) (lf 8486340043499488362550) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773485263) (lf 8191120055436793167880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013723795) (lf 1008905279020367883) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 9371765736944066543656) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 8855401027962940342330) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884832141406) (lf 7453232280287582666764) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 33537319477269) (lf 1053947874981527616) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362526761) (lf 7822239236948668891180) (lf 4362526761) (lf 4362526761)) (node (lf 14832803997) (lf 9371981929517390020684) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 7305604289999667413014) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 8191120070829955956772) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 6641602571436743295004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 8265006135112823734324) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355992209000575549514) (lf 7674512142180183867400) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 385055) (lf 963862688294420520) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 8634040082585348653084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 8486421108292781178934) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 8191264170624869285896) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136348821) (lf 1144013270459334708) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 8855301938875533361192) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 918839883811356736) (lf 14295916693) (lf 14295916693)) (node (lf 3211535) (lf 8191264172823892541452) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084564) (lf 1008922871206674443) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 102816283967642) (lf 7527136367765052981292) (lf 102816283967642) (lf 102816283967642)) (node (lf 140202833862871) (lf 8855491114249139077204) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 7453232285785140805654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3391869) (lf 7305793449980110340134) (lf 73735)) (node (lf 810742502202318980) (lf 7527082315773431414812) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575395639430) (lf 954862083760619572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071986469458690218) (lf 6272586614173472079880) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695903) (lf 819749693805658123) (lf 1695903) (lf 1695903)) (node (lf 11068316686594672508940) (lf 7084324435803647606824) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972619) (lf 9371909859828724056118) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 8191020978444014092300) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 1035927976698888203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405331) (lf 8265105207707556298792) (lf 3691405331) (lf 3691405331)) (node (lf 14967038151) (lf 8855401031261475225664) (lf 14967038151) (lf 14967038151)) (node (lf 3178785) (lf 7674539170375017906196) (lf 3178785) (lf 3178785))) (node (node (lf 1302683) (lf 1053959967663112203) (lf 1302683) (lf 1302683)) (node (lf 12953510047) (lf 8265096202707324796972) (lf 12953510047) (lf 12953510047)) (node (lf 1585320401457250336) (lf 9372026976508780085344) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440973) (lf 6051252716781923729434) (lf 3440973) (lf 3440973)))) (node (node (node (lf 92368641532038) (lf 810733703893778460) (lf 7305793455477668479024) (lf 92368641532038)) (node (lf 26940786663461) (lf 8486322014807327686684) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 1035926877187637300) (lf 13893214411) (lf 13893214411)) (node (lf 62129856897071) (lf 7305649318299359805448) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940557) (lf 1080958477897957420) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8264952085320225423400) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 7527136375461634375738) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800663) (lf 7674539165976971395084) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 1035930178205564986) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93091568025196665124454420) (lf 9372026945722454507560) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967005339) (lf 9372026958916594040896) (lf 14967005339) (lf 14967005339)) (node (lf 3260715) (lf 6494019607249497178132) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893777) (lf 128649974808587) (lf 106113677893777) (lf 106113677893777)) (node (lf 1144016572148727966) (lf 1053936877919043628) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 15504007363) (lf 936831194120192022) (lf 15504007363) (lf 15504007363)) (node (lf 3162463) (lf 8781559990880253329434) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 7674755349754201849888) (lf 1204359)) (node (lf 15235080355) (lf 6346436651858344083484) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 7527109350565335220276) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 810740300963545128) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 7822284278442500816950) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017742) (lf 7453277314084833198088) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 98965375451188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 8264979106917989695528) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761491) (lf 9371954898024021098554) (lf 1761491) (lf 1761491)) (node (lf 17114710238) (lf 7453250294686092181516) (lf 17114710238) (lf 17114710238))) (node (node (lf 10478020867438799962124) (lf 954875280517398604) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 532533) (lf 8486322023603420708908) (lf 532533) (lf 532533)) (node (lf 53332690001951) (lf 1008922871475208276) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277113) (lf 7305631311597431685142) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 95119098552483) (lf 7527046286976412385308) (lf 95119098552483) (lf 95119098552483)) (node (lf 112163408068740) (lf 8855301945472603127860) (lf 112163408068740) (lf 112163408068740)) (node (lf 109412288176132714901618730) (lf 5903633718300100444168) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187979) (lf 92368037249064) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8634085118581622439964) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 7896161326730020814902) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 8781650052977196253192) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087519248530) (lf 864791193073483830) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607913) (lf 8265060171711282511912) (lf 132504104607913) (lf 132504104607913)) (node (lf 990909030104334484) (lf 9371864829330008408128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326223) (lf 6051207677487115059220) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1035944469373550603) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 864785693166534700) (lf 4094124061) (lf 4094124061)) (node (lf 17114587351) (lf 1035945568885309526) (lf 17114587351) (lf 17114587351)) (node (lf 3293511) (lf 7453250300183650320406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3506557) (lf 7674737338654227218470) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 810733701544968220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 9371900851529957670964) (lf 4765294601) (lf 4765294601)) (node (lf 16175177963) (lf 6272613635771236352008) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140957193) (lf 864785695515344940) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 8264916056523206393896) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8855446061760190873654) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091))) (node (node (lf 7896026205551422750854) (lf 864793392096739386) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170899) (lf 1008898682219397160) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 8634085138372831739968) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326245) (lf 7231844334202947633172) (lf 3326245) (lf 3326245))) (node (node (lf 1826975) (lf 123154362826848) (lf 1826975) (lf 1826975)) (node (lf 12550856879) (lf 8855392013067104190508) (lf 12550856879) (lf 12550856879)) (node (lf 123710025113761) (lf 1080992560946430052) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342673) (lf 7305631313796454940698) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 864776899422322716) (lf 7674737344151785357360) (lf 221195)) (node (lf 26940786663433) (lf 7084387479601361141788) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198019) (lf 8634112153373526245428) (lf 13893198019) (lf 13893198019)) (node (lf 110621361578709332567638062) (lf 6272640657369000624136) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879587985) (lf 819754097556504628) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8855247895680004816936) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 8486367067296275890234) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 6125039685380314759180) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671595675) (lf 1144016568994218042) (lf 10671595675) (lf 10671595675)) (node (lf 99517749035156) (lf 7527082324569524437036) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060556353690) (lf 8634031101774372962380) (lf 122060556353690) (lf 122060556353690)) (node (lf 3457325) (lf 7674611227969055965204) (lf 3457325) (lf 3457325))) (node (node (lf 864779649745649808) (lf 131950724382820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738221944865) (lf 8855473077860397006892) (lf 35738221944865) (lf 35738221944865)) (node (lf 1053968771877191842) (lf 891800695001890848) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3318163) (lf 7231862355198526914592) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286731) (lf 3473761) (lf 7453232291282698944544) (lf 286731)) (node (lf 1008911880453062800) (lf 1080990363466727526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 1603345245796859940) (lf 891820486613844036) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1400971) (lf 963856091224653852) (lf 7674737355146901635140) (lf 1400971)) (node (lf 3288670217) (lf 8633913981795782049820) (lf 3288670217) (lf 3288670217)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 7674593206973476683784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 864790088797028363) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 7822239234749645635624) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 8486421110491804434490) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958525) (lf 7674566187574735667212) (lf 958525) (lf 958525))) (node (node (lf 12550627475) (lf 963875882433953856) (lf 12550627475) (lf 12550627475)) (node (lf 12282388631) (lf 8486313016404165951532) (lf 12282388631) (lf 12282388631)) (node (lf 1810645) (lf 1008918473428697164) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 7453367392674450538516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3441003) (lf 7453232293481722200100) (lf 1597579)) (node (lf 55528357404707) (lf 7822176177757792567324) (lf 55528357404707) (lf 55528357404707)) (node (lf 5704884293) (lf 8486340042399976734772) (lf 5704884293) (lf 5704884293)) (node (lf 1974503) (lf 6051198663690790535176) (lf 1974503) (lf 1974503))) (node (node (lf 7527046280383705464964) (lf 837761893560287243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 8633941017687197483062) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372022478413690945710) (lf 7674728314962298044424) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704687637) (lf 1053941277911760948) (lf 5704687637) (lf 5704687637)) (node (lf 106114751783085) (lf 7527136365566029725736) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8634112156672061128762) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 7674728317161321299980) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682651) (lf 1035940071326973963) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104750433446281258) (lf 7527109346167288709164) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 105785658228184424395685918) (lf 1035944469373681748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522875) (lf 6272631657866327261206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3473779) (lf 7674755351953225105444) (lf 10000375941)) (node (lf 99517145063557) (lf 8486276978811053899804) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912925767) (lf 918833286741590068) (lf 6912925767) (lf 6912925767)) (node (lf 130307900334251) (lf 7231799291609604079624) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1302667) (lf 1080956278606266408) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1080949679992897564) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8855392018564662329398) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 6124985642184786214924) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838659603) (lf 963870384875814966) (lf 5838659603) (lf 5838659603)) (node (lf 8855301943827497320592) (lf 9371864816135868874792) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672326) (lf 8634031095177303195712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326235) (lf 8781325800401094754324) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 1144030862041055243) (lf 6375596059) (lf 6375596059)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 140202699579551) (lf 1053965465221365856) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490121) (lf 7674728322658879438870) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73733) (lf 3441023) (lf 7453367404769078444074) (lf 73733)) (node (lf 127005875298467) (lf 6863008536317934354460) (lf 127005875298467) (lf 127005875298467)) (node (lf 180325276237832) (lf 8855401024664405458996) (lf 180325276237832) (lf 180325276237832)) (node (lf 15906480301) (lf 7674566185375712411656) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 1008900880973791243) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 9371720700947792756776) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 1144014369366769718) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 7674521151578461880332) (lf 1859763) (lf 1859763))) (node (node (lf 188425) (lf 963872583899070522) (lf 188425) (lf 188425)) (node (lf 12550824083) (lf 1035920280117870632) (lf 12550824083) (lf 12550824083)) (node (lf 1843415) (lf 1080969471202197568) (lf 1843415) (lf 1843415)) (node (lf 3309863) (lf 6272631656766815633428) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 1053965467436007520) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114259631) (lf 8855401020266358947884) (lf 17114259631) (lf 17114259631)) (node (lf 1013431976714698912) (lf 720657312494387220) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490133) (lf 7453232287984164061210) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 8781442900588476366880) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1144040758518464614) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 8264961099116549947444) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 5682227753418909384712) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 1053928081825431563) (lf 8191264204709729747014) (lf 80999653353768227677749252)) (node (lf 11879653543) (lf 7822284264148849655836) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 7896044233139708969014) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485287) (lf 7231889363602151653384) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013707411) (lf 963869285364187188) (lf 12013707411) (lf 12013707411)) (node (lf 1433767) (lf 8486322021404397453352) (lf 1433767) (lf 1433767)) (node (lf 1728595) (lf 8855392020763685584954) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7453223273088327909388) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 105562445217856) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362526773) (lf 6863008545114027376684) (lf 4362526773) (lf 4362526773)) (node (lf 15101305037) (lf 1053954470105088076) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 7674755343157132083220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7305676355290286866468) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 8633832917002489233436) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 7527136372163099492404) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108011688) (lf 7231790284410349322248) (lf 16108011688) (lf 16108011688))) (node (node (lf 647185) (lf 918826692289069096) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 8265105201110486532124) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132620) (lf 7896125297933001785398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713584) (lf 7674737322161552801800) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117110136283283) (lf 1080962874132037643) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 864783494143279144) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685190164) (lf 7822338327135587500096) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3244301) (lf 8191246158425383026700) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 963886877550231636) (lf 121506840682637) (lf 121506840682637)) (node (lf 12550824107) (lf 8486340038001930223660) (lf 12550824107) (lf 12550824107)) (node (lf 17114603743) (lf 8634112170965712289876) (lf 17114603743) (lf 17114603743)) (node (lf 3473729) (lf 7674584207470803320854) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 7674611237864660615206) (lf 13221666949)) (node (lf 774711505958748292) (lf 6715425576528734748700) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 9371864822732938641460) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411765419) (lf 8191029983444245594120) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 1144006672784883723) (lf 1433735) (lf 1433735)) (node (lf 33538124849165) (lf 6641602578033813061672) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989007) (lf 8486466144289054965814) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 7305577262904345001996) (lf 958547) (lf 958547))) (node (node (lf 84023517546408279781031942) (lf 100064618643510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 8634031081983163662376) (lf 3691421747) (lf 3691421747)) (node (lf 14967038163) (lf 963875880085143616) (lf 14967038163) (lf 14967038163)) (node (lf 3473693) (lf 7231817312605183361044) (lf 3473693) (lf 3473693))) (node (node (lf 1319071) (lf 117657073123414) (lf 1319071) (lf 1319071)) (node (lf 12953542815) (lf 8855355984270085161004) (lf 12953542815) (lf 12953542815)) (node (lf 193520556818512) (lf 9371981940512506298464) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342667) (lf 8191264178321450680342) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79174032212100) (lf 756690508633669660) (lf 8781541985277836836906) (lf 79174032212100)) (node (lf 8486322024707362447494) (lf 7896026204447548293148) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 8634085131775761973300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 6272631650169745866760) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 1053936877918584843) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 7527082322370501181480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223377) (lf 8855491097756464660534) (lf 6510223377) (lf 6510223377)) (node (lf 958549) (lf 7231817308207136849932) (lf 958549) (lf 958549))) (node (node (lf 270345) (lf 102261292744715) (lf 270345) (lf 270345)) (node (lf 4094074917) (lf 9371981909726180720680) (lf 4094074917) (lf 4094074917)) (node (lf 14832787659) (lf 9371981922920320254016) (lf 14832787659) (lf 14832787659)) (node (lf 3162411) (lf 7453223277486374420500) (lf 3162411) (lf 3162411))) (node (node (lf 106113677910173) (lf 126452897726564) (lf 106113677910173) (lf 106113677910173)) (node (lf 1144019870952112286) (lf 8855446056262632734764) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 6778806339) (lf 936830094608564244) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 7674611231267590848538) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 7453376406470775062560) (lf 1335429)) (node (lf 15235063971) (lf 1144042957541720170) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 8855256909476329340980) (lf 13624729795) (lf 13624729795)) (node (lf 15504007335) (lf 6493884492663606050824) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 1144000075715018763) (lf 95118293082253) (lf 95118293082253)) (node (lf 11342749833) (lf 8486367050803601473564) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082885) (lf 8855274924974350483510) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 8781415865796572561416) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 1008905281906409524) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 7084387486198430908456) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745107) (lf 1008908577824047162) (lf 1745107) (lf 1745107)) (node (lf 1720444884832075870) (lf 7674593209172499939340) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 33537050976269) (lf 1053947873035026443) (lf 33537050976269) (lf 33537050976269)) (node (lf 532535) (lf 7896026213243641315372) (lf 532535) (lf 532535)) (node (lf 14832738461) (lf 9371999943915899535436) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 6051252714582900473878) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 7231916400593078714404) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 6715389547731715719196) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 864790091213045812) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355992209000575549482) (lf 8191020976244990836744) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 647199) (lf 963862688562855976) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 8855401011470265925660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 8633995060882726027318) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107217) (lf 8781559980984648679432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136283269) (lf 1144013269854748683) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 9371810772940340330536) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804037) (lf 8486421113790339317824) (lf 14832804037) (lf 14832804037)) (node (lf 3244303) (lf 8781559983183671934988) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489084556) (lf 116554944118795) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575931) (lf 7822284272944942678060) (lf 4362575931) (lf 4362575931)) (node (lf 123710025162911) (lf 9371999948313946046548) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342661) (lf 8191102048734865047574) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3416479) (lf 7453367402570055188518) (lf 188423)) (node (lf 1368103) (lf 7822230220953321111580) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442438) (lf 8486457135990288580660) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1071986469458493610) (lf 7453178234893030866952) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695919) (lf 819749699509993516) (lf 1695919) (lf 1695919)) (node (lf 11068316684945203691532) (lf 7527046293573482151976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040714443) (lf 1008906378800791606) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 8781316788803793485836) (lf 1007715) (lf 1007715))) (node (node (lf 963857191810515078) (lf 1080963975187660854) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12282405043) (lf 963862685945610280) (lf 12282405043) (lf 12282405043)) (node (lf 14967038103) (lf 9371909865326282195008) (lf 14967038103) (lf 14967038103)) (node (lf 3195173) (lf 6051252713483388846100) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 1080981567373705302) (lf 14966579355) (lf 14966579355)) (node (lf 17114341559) (lf 954857685714108460) (lf 17114341559) (lf 17114341559)) (node (lf 193520556703776) (lf 1053968763756265572) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457357) (lf 6125039693076896153626) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92368641532036) (lf 810733704162213916) (lf 7453367408067613327408) (lf 92368641532036)) (node (lf 2751782949) (lf 8633895967397272535068) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 1053941275965554740) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574767) (lf 7453223270889304653832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715081) (lf 1144008871808172043) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 810740298614734888) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 7822284280641524072506) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 8191048000041778364428) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404098780955983101962) (lf 1053944574500093963) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 99517816152213) (lf 6715425585324827770924) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966939803) (lf 8265096220299510841420) (lf 14966939803) (lf 14966939803)) (node (lf 3309867) (lf 7231889370199221420052) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938193) (lf 128652189450340) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 1080958476085919788) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 765696607303057434) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 6125057710773940551712) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 8191264183819008819232) (lf 1335431)) (node (lf 12013887651) (lf 6641584557038233780252) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 7822257255745224917044) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 7674476113383164837896) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 810740295393411083) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 8486421093999130017820) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 7896071254737473241142) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372026984762366017710) (lf 7674638242969750470664) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 837761896379007016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 1035930175722520634) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 7674611223571009454092) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 963882479772155980) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 434217) (lf 8633895976193365557292) (lf 434217) (lf 434217)) (node (lf 69825498701903) (lf 8486511196778003169364) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 7453205264187376533526) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 99517145063587) (lf 7822194192156302082076) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561454579844) (lf 9371810779537410097204) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407546245347) (lf 6051207670890045292552) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1187975) (lf 92365687947275) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8855446047466539712540) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 5534689831825006821388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087049461892) (lf 918834388602028086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132504104607889) (lf 918826689671823400) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 7896161332227578953792) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 7231799298206673846292) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 1053958868151468043) (lf 2214846491) (lf 2214846491)) (node (lf 4362575925) (lf 8486367059599694495788) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1053959967663226966) (lf 14967038111) (lf 14967038111)) (node (lf 3342663) (lf 7453277321781414592534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3539325) (lf 7674755353052736733222) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 8486313007608072929308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436399625) (lf 8265105214304626065460) (lf 5436399625) (lf 5436399625)) (node (lf 15906726093) (lf 6493974564656153624584) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731789) (lf 864785690750451723) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 774711501595705384) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 9371954895824997842998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 1543675913) (lf 864793387331960843) (lf 1543675913) (lf 1543675913)) (node (lf 12550856883) (lf 8486511172588747358248) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 8855446067257749012544) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162407) (lf 7305631310497920057364) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 123152013983755) (lf 1318945) (lf 1318945)) (node (lf 12550856863) (lf 9371900847131911159852) (lf 12550856863) (lf 12550856863)) (node (lf 15101305041) (lf 1144042956669141092) (lf 15101305041) (lf 15101305041)) (node (lf 3375445) (lf 7453205266386399789082) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 918820095219302428) (lf 8781541988576371720240) (lf 352267)) (node (lf 2751782921) (lf 7822257242551085383708) (lf 2751782921) (lf 2751782921)) (node (lf 129206509461699) (lf 8855473082258443518004) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361574202983892762670) (lf 6494001586253917896712) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 837768495797583924) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 9371756729744811786280) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 8633941019886220738618) (lf 132505178579089) (lf 132505178579089)) (node (lf 1040507) (lf 6272613637970259607564) (lf 1040507) (lf 1040507))) (node (node (lf 102814874558611) (lf 1144016568389681163) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148048020) (lf 7822230229749414133804) (lf 12148048020) (lf 12148048020)) (node (lf 122060556288154) (lf 8855392030659290234956) (lf 122060556288154) (lf 122060556288154)) (node (lf 3506477) (lf 8781415872393642328084) (lf 3506477) (lf 3506477))) (node (node (lf 1008894837821505680) (lf 139646433263627) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362477601) (lf 9371981911925203976236) (lf 4362477601) (lf 4362477601)) (node (lf 55531981545509) (lf 936836691275677728) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342687) (lf 7305649331493499338784) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548875) (lf 3490145) (lf 6494019613846566944800) (lf 548875)) (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 7527091336166825705524) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 936856482887630916) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 963856091493089308) (lf 8191246189211708604484) (lf 1663115)) (node (lf 10920688686960707141640) (lf 8855274910680699322396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535388921925) (lf 7084387493895012302902) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 8191102041038283653128) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 918833285130780683) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 7896026211044618059816) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 8855355991966666555450) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 208915397509180) (lf 6272631652368769122316) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 6862900449933387776138) (lf 1008911878707740736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 8633886968994110799916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810637) (lf 8634085144969901506636) (lf 1810637) (lf 1810637)) (node (lf 3309873) (lf 7674728321559367811092) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3457387) (lf 7674593222366639472676) (lf 1335443)) (node (lf 55528894275619) (lf 7895963154052764991516) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778626117) (lf 8633913994989921583156) (lf 6778626117) (lf 6778626117)) (node (lf 16175128745) (lf 6124985639985762959368) (lf 16175128745) (lf 16175128745))) (node (node (lf 7527046286980976582794) (lf 837761898996252712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 8634031075386093895708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 8855301946572114755638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 8191237149027105013768) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 1053941275965161483) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 7822284270745919422504) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685304900) (lf 8855491099955487916090) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3383707) (lf 8781532961585907662860) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 1053954470104891403) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104750433446281242) (lf 7822257251347178405932) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12913288357382309134366) (lf 1053958868151599188) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 8781559996377811468324) (lf 11074117765)) (node (lf 99517413499013) (lf 8633850931400998748188) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 8486421107193269551156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900137643) (lf 7305586267904576503816) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 1080956278874701864) (lf 1433739) (lf 1433739)) (node (lf 33538124898317) (lf 1144000075715608604) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 9371900852629469298742) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 6272559594774731063308) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691241495) (lf 963870385144250422) (lf 3691241495) (lf 3691241495)) (node (lf 8855301943827497287824) (lf 8265096200508301541416) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12618104422856248672278) (lf 8855392024062220468288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3375389) (lf 6051225691885624573972) (lf 3375389) (lf 3375389))) (node (node (lf 6375596055) (lf 1008923973335646294) (lf 6375596055) (lf 6375596055)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 9371954918370892693662) (lf 1080987063388242016) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195211) (lf 7674737329858134196246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 139273) (lf 3473791) (lf 7674728333653995716650) (lf 139273)) (node (lf 6715398561535624495238) (lf 7084369465202851627036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 180325276221448) (lf 9371909858729212428340) (lf 180325276221448) (lf 180325276221448)) (node (lf 1080994218401956012) (lf 8191075019440519381000) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3288604689) (lf 94564711235595) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 6715425583125804515368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 8634112154473037873206) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 2214764553) (lf 963872584167505978) (lf 2214764553) (lf 2214764553)) (node (lf 6863008549520194945170) (lf 1053934678895788072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843413) (lf 1144019866924908608) (lf 1843413) (lf 1843413)) (node (lf 3326247) (lf 6493992585651732906004) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 1080987064931844192) (lf 6509830161) (lf 6509830161)) (node (lf 17114259615) (lf 1008900881242652716) (lf 17114259615) (lf 17114259615)) (node (lf 1859683) (lf 738671711003901972) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 7231889373497756303386) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 7305793446681575456800) (lf 1106053)) (node (lf 11208532131) (lf 1080992560946429963) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 819754094939258932) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 5903588682303826657288) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 1053928084040663068) (lf 8191291226307494019142) (lf 81000833945388945089052676)) (node (lf 11342766217) (lf 7896071240443822080028) (lf 11342766217) (lf 11342766217)) (node (lf 1495239061920104516) (lf 8264979114614571089974) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994831) (lf 7453250292487068925960) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 963869285632622644) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 8633895973994342301736) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 9371900854828492554298) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529118) (lf 7674584201973245181964) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691421737) (lf 7084369473998944649260) (lf 3691421737) (lf 3691421737)) (node (lf 15101304989) (lf 1080976068271964236) (lf 15101304989) (lf 15101304989)) (node (lf 3473717) (lf 8191264177221939052564) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3309935) (lf 7453250307880231714852) (lf 1089541)) (node (lf 55528894341157) (lf 8855193845887406506012) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 7822284277342989189172) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 954855489039663144) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 963856088875843612) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792661942320) (lf 8191246156226359771144) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516339626117) (lf 1080962875944468532) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 8486367057400671240232) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 7896125303430559924288) (lf 14832804051) (lf 14832804051)) (node (lf 3293453) (lf 8781541968785162420236) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 963886877818667092) (lf 121506572181645) (lf 121506572181645)) (node (lf 12550824091) (lf 8855274919476792344620) (lf 12550824091) (lf 12550824091)) (node (lf 15101321375) (lf 8855473099850629562452) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 6494001593950499291158) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7453277330577507614758) (lf 13221798021)) (node (lf 810740302977712260) (lf 6862999529118679597084) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583311200390) (lf 7896161325630509187124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 129207851638955) (lf 8781325793804024987656) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 810742494416699403) (lf 1695879) (lf 1695879)) (node (lf 11068316686594672508964) (lf 6715389554328785485864) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040730831) (lf 8634040096878999814198) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 1035927976698888199) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 8855392010868080934952) (lf 3959857203) (lf 3959857203)) (node (lf 14430134471) (lf 8486466149786613104704) (lf 14430134471) (lf 14430134471)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 1035945571099918422) (lf 14966595743) (lf 14966595743)) (node (lf 17114341563) (lf 9371864818334892130348) (lf 17114341563) (lf 17114341563)) (node (lf 193520556818464) (lf 8855491120846208843872) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375437) (lf 8191291199919214952470) (lf 3375437) (lf 3375437)))) (node (node (node (lf 756683911430455428) (lf 774704900767711243) (lf 7674755355251759988778) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094859710474) (lf 8855446060660679245876) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129856929871) (lf 6493992579054663139336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 1053936880133685292) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 7822230227550390878248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965201) (lf 9371999931821271629878) (lf 7583965201) (lf 7583965201)) (node (lf 958517) (lf 7305604284502109274124) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 102263910334522) (lf 1269787) (lf 1269787)) (node (lf 4094074901) (lf 8855491090059883266088) (lf 4094074901) (lf 4094074901)) (node (lf 14832722075) (lf 8855491103254022799424) (lf 14832722075) (lf 14832722075)) (node (lf 3195179) (lf 7674584206371291693076) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954589) (lf 126450683117579) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019870952046750) (lf 9371954890327439704108) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 7181492323) (lf 891795197443751958) (lf 7181492323) (lf 7181492323)) (node (lf 3473751) (lf 7453277323980437848090) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 7674737335355692335136) (lf 1597573)) (node (lf 11476983971) (lf 1144046255808168048) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 9371765743541136310324) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 774711497837576203) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653513) (lf 8633941003393546321948) (lf 11879653513) (lf 11879653513)) (node (lf 121510062301387) (lf 9371783759039157452854) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452495) (lf 7231916385199915925512) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 98965107015732) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 7527109343968265453608) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 8486511182484352008250) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 7231889365801174908940) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10477894764999764770828) (lf 1080969472745799744) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 450601) (lf 8264961094718503436332) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 963886875201421396) (lf 1826911) (lf 1826911)) (node (lf 3211577) (lf 6272613643467817746454) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 6862963500321660567580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 116561924366530) (lf 8486367063997741006900) (lf 116561924366530) (lf 116561924366530)) (node (lf 13355992209000575352874) (lf 8781316786604770230280) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 647215) (lf 1008898684568207400) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 1008892085149630492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 8855355989767643299894) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 8191291192222633558024) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 810733704834072708) (lf 1144013270727770164) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833297) (lf 7822338313941447966760) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832803989) (lf 8633995066380284166208) (lf 14832803989) (lf 14832803989)) (node (lf 3260687) (lf 5682272796012252938260) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 116557561495636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124085) (lf 7896071249239915102252) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862863) (lf 9372026969911710318676) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162439) (lf 6494019608349008805910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3441021) (lf 7674728331454972461094) (lf 319495)) (node (lf 56628540153895) (lf 7896017197248293535772) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 8634031088580233429044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062978719843958954) (lf 6051252706886319079432) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7600842271574581133446) (lf 837764092583575563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068316686594672459788) (lf 7822194198753371848744) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 8486511180285328752694) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 5682272791614206427148) (lf 1007699) (lf 1007699))) (node (node (lf 963870385950048390) (lf 1080963975456096310) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550840499) (lf 8855401018067335692328) (lf 12550840499) (lf 12550840499)) (node (lf 14430036119) (lf 1008911876358930496) (lf 14430036119) (lf 14430036119)) (node (lf 3227941) (lf 6125039689778361270292) (lf 3227941) (lf 3227941))) (node (node (lf 1302679) (lf 1080981567642140758) (lf 1302679) (lf 1302679)) (node (lf 17114341551) (lf 8486457131592242069548) (lf 17114341551) (lf 17114341551)) (node (lf 15101321425) (lf 1080990361923141732) (lf 15101321425) (lf 15101321425)) (node (lf 3490125) (lf 6272613645666841002010) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 819740903416971292) (lf 7674728336952530599984) (lf 1138699)) (node (lf 22542605918217) (lf 8855256896282189807644) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 1080962874132430900) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 7674584199774221926408) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 1144008872681259052) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 8486313014205142695976) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 8265006138411358617658) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 8781343810401557757964) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404224882845061103626) (lf 1053944576715079738) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12148162724) (lf 6862999537914772619308) (lf 12148162724) (lf 12148162724)) (node (lf 14161633435) (lf 954875277900152908) (lf 14161633435) (lf 14161633435)) (node (lf 3375405) (lf 7305676346494193844244) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454621) (lf 131950455947364) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362575921) (lf 1144008871808630828) (lf 4362575921) (lf 4362575921)) (node (lf 15772442819) (lf 909811795379175450) (lf 15772442819) (lf 15772442819)) (node (lf 3244383) (lf 6272631663363885400096) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 8191291205416773091360) (lf 1597575)) (node (lf 15235113123) (lf 6715371533333206204444) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 7896044232040197341236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 5534689829625983565832) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 810740301231980584) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831861283) (lf 8633995046589074866204) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 8265006136212335362102) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855513644349823500462) (lf 8781442887394336833544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704425491) (lf 1035926877187244043) (lf 5704425491) (lf 5704425491)) (node (lf 91882494582086001678942224) (lf 8633913988392851816488) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1053944574500438074) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 10478020867438799912972) (lf 1008918476045942860) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 532521) (lf 8855256905078282829868) (lf 532521) (lf 532521)) (node (lf 69825364418591) (lf 8634085149367948017748) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391803) (lf 7674566193072293806102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 7674728330355460833316) (lf 10000343173)) (node (lf 99517413499043) (lf 7895981168451274506268) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 7822338320538517733428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407546245323) (lf 6124994647185017716744) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1302673) (lf 92368305684520) (lf 1302673) (lf 1302673)) (node (lf 33538393350187) (lf 9371954881531346681884) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 954863183272247350) (lf 6375989323) (lf 6375989323)) (node (lf 16175177937) (lf 5682263784414951669772) (lf 16175177937) (lf 16175177937))) (node (node (lf 7822230220957683957892) (lf 918834388870463542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7084346957107568115856) (lf 8486421100596199784488) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232641470487) (lf 8265096213702441074752) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195163) (lf 7305586274501646270484) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 1080980467862077524) (lf 2214846487) (lf 2214846487)) (node (lf 4362575917) (lf 8633941012189639344172) (lf 4362575917) (lf 4362575917)) (node (lf 17114587343) (lf 1080981565830103126) (lf 17114587343) (lf 17114587343)) (node (lf 3408201) (lf 8781442895090918227990) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 3359103) (lf 7305703380186586021930) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8633886960198017777692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383241) (lf 963869283015376948) (lf 5436383241) (lf 5436383241)) (node (lf 15906726061) (lf 7231844327605877866504) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8486276985408123666472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1035927976699265078) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 188437) (lf 918836587893719098) (lf 188437) (lf 188437)) (node (lf 12282388643) (lf 8634085125178692206632) (lf 12282388643) (lf 12282388643)) (node (lf 999917328870719638) (lf 9371954901322555981888) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211559) (lf 7453205263087864905748) (lf 3211559) (lf 3211559))) (node (node (lf 6509830175) (lf 1035951068658057312) (lf 6509830175) (lf 6509830175)) (node (lf 17114292407) (lf 963864884968865836) (lf 17114292407) (lf 17114292407)) (node (lf 15101304993) (lf 1144046255204073572) (lf 15101304993) (lf 15101304993)) (node (lf 3391829) (lf 7674566195271317061658) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 954848891969896476) (lf 7674755358550294872112) (lf 614411)) (node (lf 3288670245) (lf 8264979100320919928860) (lf 3288670245) (lf 3288670245)) (node (lf 15772278987) (lf 9371981916323250487348) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 7231871349203642138632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202705) (lf 837768490630152203) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 6863008542915004121128) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 8855301948771138011194) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007723) (lf 7231844329804901122060) (lf 1007723) (lf 1007723))) (node (node (lf 10537361555) (lf 1144016569262653498) (lf 10537361555) (lf 10537361555)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 120960373571738) (lf 9371900864724097204300) (lf 120960373571738) (lf 120960373571738)) (node (lf 3522861) (lf 7231916391796985692180) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453079196) (lf 139647305891940) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1441187618913386528) (lf 9371999926323713490988) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1603345245797105732) (lf 936836691678330912) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375457) (lf 7453223284083444187168) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 7453250305681208459296) (lf 286739)) (node (lf 2617548835) (lf 1080990363735162982) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 7822239241346715402292) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 1008892087766876188) (lf 8191291225207982391364) (lf 1155085)) (node (lf 97318121824421) (lf 9371783744745506291740) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921869) (lf 7527109351664846848054) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 8781397851398063046664) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 954862086109429812) (lf 10134659219) (lf 10134659219)) (node (lf 1433771) (lf 8264961092519480180776) (lf 1433771) (lf 1433771)) (node (lf 1080987069898670224) (lf 9371864826031473524794) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941725) (lf 7231862344203410636812) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 105562176782400) (lf 1286173) (lf 1286173)) (node (lf 12282290327) (lf 8855247897879028072492) (lf 12282290327) (lf 12282290327)) (node (lf 1810589) (lf 8855446073854818779212) (lf 1810589) (lf 1810589)) (node (lf 3375413) (lf 8191237155624174780436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3506539) (lf 8191102056431446442020) (lf 1597587)) (node (lf 29140078370853) (lf 8264898035527627112476) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778691653) (lf 8855274923874838855732) (lf 6778691653) (lf 6778691653)) (node (lf 1892521) (lf 6272559592575707807752) (lf 1892521) (lf 1892521))) (node (node (lf 7527046286980775231620) (lf 864783496492089384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204227498147) (lf 8855392004271011168284) (lf 129204227498147) (lf 129204227498147)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 8781532959386884407304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 1053941278180196404) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 7896071247040891846696) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531287650685304852) (lf 9371999934020294885434) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 1053954472319729740) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104750433446215706) (lf 8264979109117012951084) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101321431) (lf 1080980466318475348) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 7231862349700968775702) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 8855211860285916020764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 8633995059783214399540) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407411962059) (lf 7453160220494521352200) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 1144006672784883719) (lf 1695883) (lf 1695883)) (node (lf 33538393350181) (lf 8634112140179386712092) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448523) (lf 8265105215404137693238) (lf 14027448523) (lf 14027448523)) (node (lf 974965) (lf 6493920523659648335884) (lf 974965) (lf 974965))) (node (node (lf 5838725143) (lf 1008906381149601846) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827363070096) (lf 954855486690852904) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12618104419007622332438) (lf 9371900858127027437632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3391773) (lf 6125012668180596998164) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 1008923973604081750) (lf 10805829787) (lf 10805829787)) (node (lf 12953542839) (lf 8486421102795223040044) (lf 12953542839) (lf 12953542839)) (node (lf 1843297) (lf 1144037459110953056) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 8191246163922941165590) (lf 3244363) (lf 3244363)))) (node (node (node (lf 335881) (lf 3506559) (lf 7453376411968333201450) (lf 335881)) (node (lf 8486285992611741450374) (lf 7527091322972686172188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1008905279289163828) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8781370829800298774536) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 94567328940076) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 6862999535715749363752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 8855473083357955145782) (lf 62128917192781) (lf 62128917192781)) (node (lf 15168323762) (lf 6125012663782550487052) (lf 15168323762) (lf 15168323762))) (node (node (lf 270357) (lf 1008908580172857402) (lf 270357) (lf 270357)) (node (lf 1482805) (lf 1080956277062664232) (lf 1482805) (lf 1482805)) (node (lf 15034138836) (lf 8634112159970596012096) (lf 15034138836) (lf 15034138836)) (node (lf 3424553) (lf 7231862348601457147924) (lf 3424553) (lf 3424553))) (node (node (lf 6510092321) (lf 1144037459715145824) (lf 6510092321) (lf 6510092321)) (node (lf 864793395251757214) (lf 8486511174787770613804) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6913040483) (lf 882786899080019988) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7305676349792728727578) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 7674728328156437577760) (lf 1138821)) (node (lf 11476967587) (lf 1080992562758418538) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 8486322028001467220020) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 6051162634893771505672) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 1080949679992307723) (lf 8781587036667273412678) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 8265006121918684200988) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920104460) (lf 837769592960401462) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 7674611221371986198536) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 1958063) (lf 8855256902879259574312) (lf 1958063) (lf 1958063)) (node (lf 5839151171) (lf 963872581550260282) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884832141422) (lf 7231871351402665394188) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18143888187405) (lf 1035933474257109003) (lf 18143888187405) (lf 18143888187405)) (node (lf 450613) (lf 7527091331768779194412) (lf 450613) (lf 450613)) (node (lf 14832804045) (lf 1144026463994675276) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 8191291198819703324692) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3342703) (lf 7674611236765148987428) (lf 872488965)) (node (lf 55528357404677) (lf 9371702679952213475356) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681115943859833552900) (lf 7896071253637961613364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61030076604459) (lf 7453151213295266594824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 954855489308098600) (lf 385031) (lf 385031)) (node (lf 6862972516324592599178) (lf 8486466129995403804700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 918834386253217846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317723467824) (lf 7674755336560062316552) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108525670533) (lf 1144013269854748679) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833321) (lf 8633941009990616088616) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916741) (lf 8265060184905422045248) (lf 14295916741) (lf 14295916741)) (node (lf 3162383) (lf 7674755338759085572108) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 1008922873824018516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550758555) (lf 9371783753541599313964) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162959) (lf 9371981933915436531796) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522881) (lf 7231871356900223533078) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7674638259462424887334) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 7084360458003596869660) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035941177349128326) (lf 8265096207105371308084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458690250) (lf 5903651732698609958920) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433759) (lf 810742500255236140) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 6862963506918730334248) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 8855401025763917086774) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 1035927978913873974) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 9371900844932887904296) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 8634040102376557953088) (lf 14430134423) (lf 14430134423)) (node (lf 3522845) (lf 7453178241490100633620) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 1035945568885194763) (lf 10671579287) (lf 10671579287)) (node (lf 12953510063) (lf 7896161321232462676012) (lf 12953510063) (lf 12953510063)) (node (lf 1585320401457250336) (lf 9371999954911015813216) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391821) (lf 8781587010278994346006) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92368171745412) (lf 774704907143184412) (lf 8191264189316566958122) (lf 92368171745412)) (node (lf 1384489) (lf 819740900799725596) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 9371954894725486215220) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826572574823) (lf 7231862342004387381256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 1080958476085461003) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 7896017203845363302440) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 9372026953419035902006) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800679) (lf 7453178237092054122508) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437673631771) (lf 1035930175722176523) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557072917) (lf 9371999924124690235432) (lf 3557072917) (lf 3557072917)) (node (lf 14967005387) (lf 9371999937318829768768) (lf 14967005387) (lf 14967005387)) (node (lf 3244331) (lf 7453232284685629177876) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454623) (lf 126453166162020) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019870683611294) (lf 1035922479141126188) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15772475619) (lf 936831193717538838) (lf 15772475619) (lf 15772475619)) (node (lf 3490135) (lf 7453376403172240179226) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 8781541979780278698016) (lf 1138823)) (node (lf 12013854883) (lf 1144046256076603504) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 7084387492795500675124) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 7305541231908302716936) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 774711504212951080) (lf 112711552868493) (lf 112711552868493)) (node (lf 792726454291169416) (lf 8855301932278463594524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323595) (lf 7527136373262611120182) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 7305703361494888349704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 98962757812235) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 7822257249148155150376) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8855446063959214129210) (lf 14295916691) (lf 14295916691)) (node (lf 17114718431) (lf 7305676342096147333132) (lf 17114718431) (lf 17114718431))) (node (node (lf 10478020867438799962132) (lf 1144019866924613643) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362510377) (lf 819749696892747820) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701911) (lf 8634040113371674230868) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227961) (lf 7231844335302459260950) (lf 3227961) (lf 3227961)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 7453277329477995986980) (lf 4630618117)) (node (lf 88255274414894044227608580) (lf 7084324429206577840156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 954875284410613892) (lf 8633941016587685855284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355992207350703931434) (lf 5682272789415183171592) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 81605370723245044590002182) (lf 1008898684836642856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 8486511165991677591580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 9371864823832450269238) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 8781587002582412951560) (lf 16175194321) (lf 16175194321))) (node (node (lf 954848892909928580) (lf 837769595577647158) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751733905) (lf 7896125290236420390952) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295802005) (lf 8855355995265201438784) (lf 14295802005) (lf 14295802005)) (node (lf 3293455) (lf 5903633724897170210836) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489035404) (lf 1035944471588290644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124077) (lf 8265006130714777223212) (lf 4094124077) (lf 4094124077)) (node (lf 14967038159) (lf 9371954913417183887446) (lf 14967038159) (lf 14967038159)) (node (lf 3227975) (lf 7305676347593705472022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3473789) (lf 7453376409769309945894) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8264952078723155656732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436399685) (lf 8855392017465150701620) (lf 5436399685) (lf 5436399685)) (node (lf 1071985919098699946) (lf 6125039683181291503624) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 837764098019508268) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 7895981175048344272936) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8634085132875273601078) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 5903633720499123699724) (lf 1007667) (lf 1007667))) (node (node (lf 963870386419851398) (lf 1144014369970962486) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148170915) (lf 9371909852132142661672) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 8486511185782886891584) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260709) (lf 6272613642368306118676) (lf 3260709) (lf 3260709))) (node (node (lf 14966579351) (lf 1144031962157006934) (lf 14966579351) (lf 14966579351)) (node (lf 17114341535) (lf 8634031084182186917932) (lf 17114341535) (lf 17114341535)) (node (lf 15101321377) (lf 1144040757645852772) (lf 15101321377) (lf 15101321377)) (node (lf 3539277) (lf 7231844337501482516506) (lf 3539277) (lf 3539277)))) (node (node (node (lf 106507) (lf 837755301926486044) (lf 7453376415266868084784) (lf 106507)) (node (lf 3288670247) (lf 9371765730346996776988) (lf 3288670247) (lf 3288670247)) (node (lf 15772262603) (lf 1144013269855141940) (lf 15772262603) (lf 15772262603)) (node (lf 110620845065368920025317422) (lf 8191093033839028895752) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940553) (lf 819754097288069172) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 8633886966795087544360) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 864793389747929146) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 6051252709085342334988) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421711769747) (lf 1080966174479351866) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148162708) (lf 7084360466799689891884) (lf 12148162708) (lf 12148162708)) (node (lf 122060556353738) (lf 8486457149184428113996) (lf 122060556353738) (lf 122060556353738)) (node (lf 3440941) (lf 7453250299084138692628) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454609) (lf 131948912345099) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362575905) (lf 8634112148975479734316) (lf 4362575905) (lf 4362575905)) (node (lf 15772442787) (lf 936833393143447578) (lf 15772442787) (lf 15772442787)) (node (lf 3277151) (lf 6493992592248802672672) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 6494001601647080685604) (lf 1204363)) (node (lf 8338730055520019054755) (lf 6862945485923151052828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 5682263782215928414216) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 819747500218302504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 9371864809538799108124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 864791190724673590) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372026984762365821102) (lf 7305793433487435923464) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3557007381) (lf 1035926879670681652) (lf 3557007381) (lf 3557007381)) (node (lf 91882494649641645491159056) (lf 8855274917277769089064) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728707) (lf 1080966172667314234) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 112156897542155) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405158271735988264) (lf 9371765739143089799212) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 12913153249393488019486) (lf 8855446078252865290324) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440955) (lf 8191075027137100775446) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 7674737337554715590692) (lf 11074084997)) (node (lf 99517413531813) (lf 8264916049926136627228) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366468) (lf 7896125296833490157620) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407546245291) (lf 6272568599774962565128) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433745) (lf 1035920282332479528) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 1035913683048103964) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8486457137089800208438) (lf 7449731147) (lf 7449731147)) (node (lf 16175177905) (lf 5903624713299868942348) (lf 16175177905) (lf 16175177905))) (node (node (lf 954862087519248516) (lf 954863185621057590) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827497320616) (lf 8633995053186144632872) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 47834326425623) (lf 954868680830386240) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 7453160227091591118868) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 1080980468130512980) (lf 6375612447) (lf 6375612447)) (node (lf 4362575901) (lf 8855301941074556616748) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 1144031961552814166) (lf 17114587295) (lf 17114587295)) (node (lf 3424585) (lf 7305793441184017317910) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 3383707) (lf 7453277332776530870314) (lf 1630343)) (node (lf 100616656707747) (lf 8855247889082935050268) (lf 100616656707747) (lf 100616656707747)) (node (lf 180325276237892) (lf 8486466143189543338036) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175177933) (lf 7305631303900850290696) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 8633850937998068514856) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 1053942375477182518) (lf 5436465229) (lf 5436465229)) (node (lf 111830139851395718072385586) (lf 7231799293808627335180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214780937) (lf 954865381221548043) (lf 2214780937) (lf 2214780937)) (node (lf 12282388627) (lf 8855446054063609479208) (lf 12282388627) (lf 12282388627)) (node (lf 15101255893) (lf 1035933474257403968) (lf 15101255893) (lf 15101255893)) (node (lf 3227943) (lf 7674566191972782178324) (lf 3227943) (lf 3227943))) (node (node (lf 4362346525) (lf 1035951066443415563) (lf 4362346525) (lf 4362346525)) (node (lf 17114292399) (lf 8486466138791496826924) (lf 17114292399) (lf 17114292399)) (node (lf 123709890896033) (lf 9372026982006338224234) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424597) (lf 6272631660065350516762) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155211) (lf 954848888546885643) (lf 8191264192615101841456) (lf 1155211)) (node (lf 26940786647049) (lf 837755299309240348) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246211) (lf 8855491096656953032756) (lf 15772246211) (lf 15772246211)) (node (lf 132507192090831) (lf 7305658325498614562824) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 837768496066019380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 7084369471799921393704) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 9371810782835944980538) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007675) (lf 7305631306099873546252) (lf 1007675) (lf 1007675))) (node (node (lf 12550643867) (lf 918839886160166976) (lf 12550643867) (lf 12550643867)) (node (lf 3691307031) (lf 8264952087519248678956) (lf 3691307031) (lf 3691307031)) (node (lf 122059885199514) (lf 963882477154910284) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178801) (lf 7453277320681902964756) (lf 3178801) (lf 3178801))) (node (node (lf 8265006124671624773776) (lf 1053968763756265483) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953460897) (lf 9372026947921477763116) (lf 12953460897) (lf 12953460897)) (node (lf 1603345245797105700) (lf 792723702625468452) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408225) (lf 7674584212968361459744) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211642c87049087215c38246df908a1b7a41ec8430dbd1c7641e86de80171c7400551db860e19f41e682b6a273015489c51d981d600ec034518980ba4622388c6fb0e2143be04190eea1e3020c87850b380be42ca85dc0fb2175029e03f80a6814701fc051426580ba0992240c085090109b602e826c84d30174134426780ba099a135c05d04d50ade04182b6855f020c15742b181060ac2159c083056542a604190a8856b020c15a50ab810642aa227c05f089d054602d815082af016c0ab415980b60562038c05900e1028603f80a0813f01fc04f40a580fe02920aac05b02a9054e02d8152830b02040c2445180be1142229c05f08a5113602f844ca193104c86451d78082430284bc05d212d47560d391c4a3a7127c38451d1861e46023b5c76b0541473e0e4914780b6451a8e6c16b200d472e2fa802aa393196c384477990721de28e3c16b1fb54716076807f0142027c85281faa387016c0e48150a34f198c17347738ee6062c0c48ecc8ee73c040c68f5c8edb0a843b68773109a1fe43c0872d0636022c1f991a6a3830afc15d8f0aa2b345643b651bf807e43028dec5e10a0d46ee0e685d703f5115602f8454a37317143b8c5190af91d063b88740a36f09dc13d8e988f971e943e551b5804e004421d428f807e0a3a8d9c1c901a946c6106824aa35f010485a406d8c4a01b239ac03f216902de39a80b6a35b03f426580d4a3571b0c31551a980764302039c041052a01ca035c0d5001e01aa8d3c18703f11e163c280b6a2730bdc89c51a581fa46923e2c84d0f89469604182fd01a90cd619a80d4a34703e40fd51a1805e023a39cc739016d467e317846e8e5f1cbc05b513ba276096241fc853107e1b7a8cec6c306891e163c2825aa2970b7436183408e37002c05b914b0e35466e3fc8772a333016c0eb855302a5465e10782e88f771e943dd47318e6202da14fc07b053d46561da83bb19f51e76429879c8ee320ac3b851938ee61fe4396519181de0b7419e516b80fe03bc16e916aa31f462c62a918d824229728c5c11f02462a928c4c2ff04c91cde39b80b6a1bb1fbc40388668fbb214c3ee476b8ed6437418d47118de2165c388518783a20fc28c2c03b01d642fa899c34f07491e6e07691328e4b1c943cd5183807e01ba8c0c4cd01a945fe01e806ea2c703ac8b1517d90961daa871c03f21c50976105860704b91d7e423875ea2f7217c3cd517981f645de2f08200a2eb03441f8431d8eda456418e4729909a1ca28b9d135063942b636f8705215a20f28b8c71110bb1c14856885ca2df428440451458dbe4514404516da19e17fa42ac8550e0945ae022809ea2c301ec02a820b22c20a843ae9169909a1db23c2c7850ebd459e0fa8400a2cb01548b0516380fe00ec04f47338e6602da3dbc8470f6d1d8e3b187f90f7145861058258a28301648a0515f88121504222515d807a430285bc03f216d456e045831b0e5245664268780a2af00f40798072a2ab021426380d48f0b211c399471f8e3e1e128a9c675170544ce03f81a722651cee425873aa2a320ac3a0475b90961d6a034c05900d11cf6426873ca29f03b420047b590961ed28a6c0b70e7a452e4268730a2930ffc1f65147820e05428a2c85f1079450e072913684a3020c1285141807601aa89fc71f0ec544f6430882190a6208289dc763016e1c7c39b4251860e0aca124c2490026094289cc20b04ad44de18d9135816e1dfc425872ea267010c04f5131817e0fc2897c05d06160834132406f80b201ba896c05d06160834133483790ca1c8e35583eb8e4620da1f4c3eb019e0fa2895c21704321b9a87ac59321e944a627485caa24f07842e65125812a12ba3c4c8530f11448e23b84aa8e4b1c94427c84f0e094486314833ca23f21442e5511d8dea110c2a1511b8a92058c231511986a60dda88bc1d907da034c2e251158b9a21463ff87218e4221443825113a19600aa888c6f30e21443e1aa8376a19b1bec388478b8e0a43343c5510d8b0a1c22847c66f0886423a420c8410dbd442e27d86c4a2131d243efc8490fbd441e07c833ca20b150c881c7db0fcf217c3f35101a1f21b9a87fc8490f1543f619d832901a943ee3588708a1f3009401385f8a1ef164c04a81f3036543d60f88095036543ce37c81490a8943c618382aea1df0c1415850ed8cb6161423b84a48e1b1bec38686a90a13217442f883089ff13fc0608508a1d71bac2868524a1d3004401384368423084410783b0a1cf0ec4041820f060e0ac2872c55b0aae0462871c059052601ba870c58b039607ea86fc135004a093286ec84b0efd436e06080d103f5436622790d78c221b9a86ac35506e9434e06380cd005543463748603219f1c1440690cd90922152865c21104261b9a864c05f099e1132863c0f3039207e2862c4d901a9430e2c584aaa18303cc85fc05900d51fc642587f08407041c09b41fd840602f40fe50bd8cc61c2285dc5d92173132c283428f80b203d4147806ca16f0164149806c8bbf177c38450b580b203dc03550b389921132858c663215f164c38450ad90be213a855c63f06120aca854c215055d202e429880aa14f1c143bc883910ad429633190a38b161c22850c85f10b9427e1df83c5177d427654b83bd148d426e28a85170055426618b86aea12f0854182826ca12b138c849c44308bd) (ReplayFast.packedGroup 6 0x59c7708ecd03aa041c0a8815323320df42aa8f3122721d0479351e185c605bc8c2816b23c147a626a844ca3c306ec072807b05e6015413b816102ce391c71781d5020e05440a9919906fa155475891390e823aa28e2c7170ed9464e1619192a2e300bc06c9170a0930d341d1416f9fc605bc82451c18ab611328d0c4c90a0145f635e8708a03700a421c408b81163f6a420d0cb04951db618786a08e4f049c11d802a89df13bc15042e382de09dc045c16f05e20b8c070901320360b8c0b7876d01f6038410582f1011647a439382bf05420c748cd872d09ca2102393c05500f6058c77091cf020e0df48cc91391e621d7c8d0408b84160bc48e082bf011645f4150408b8e4e038415f802f1082022c18e818d09ca3e2a152c257054a0df41d083e68edb406c171816f238a072c070820b00aa0bc403d876d02c63b848e7810706fa054c8cc91390aaa3cc489f91e11e4d479e29b843aa3bf156442b51c582de082c17181cb0eda406c8e0476d81c20bc403d82bf005e1db28e0c1691d99436610091eb03f1406e17180e102de0bc486c901380f605a47ae805502c63e6c0ea810702a2054c8cc837d0aaa406c89c901303861d0689f902282e305c43a082a4a1b30b8c070816f041601ec0e580ed23ce05a486c515fa196093a86cc0ed039603848fd8f6b008a47140d590d9040217847c5870923be11747c150d9839601148e281ab01da0384105807b07e61dac38482b923be028c7c1849f08ba3e2a171c16f04160bc403d82e321b23c0415f80dd23ed436686c80d701ba386485b8f0b22be457476650d984160bc403d90d92382386286cc0f3216e43628f4c20b05e201ec79791c1857e47da86cc20b05e247a48e090d885c70b8c8c28e60a3f7082c17882bb09be4366150839309df43643b742e3839603b427780e923523abc84f8e2f22be39cc02291c503560b8c38451f987d2474e1f387d9861e1c62277c0ed039601fc0b791a9213e38bc8af8e73008a47140d591f90572028c0ae8e4723a6016c24181cb00aa0bc403d8eaf23fa0df489c8765227e1d6c3ec877f23fe3acc35384b9063e47ec27751ff861e035425884d90e6e070c75851fd90be05428fdc5c707e608028fcc20b05e201ec8fbc2a10ed61dbc3af839304ad0b8e17191f5893e028a8f9c0d7217d47c60ea9146a3df1ebc38251ed840247ae2c681b4a3d301ec26f876b057e3c2a8f3c79b034e0ae43b583f303f10c76178831d0541478e38b830f07dd47860e1902389821cda42fc02502220ddc127416f82de478413e90e3204505be0b7900310be05ac740485f82de400c07291851e22062c1fd82bf05e201ec42f80010ed5475632e82e8a32700d410491718116464c15044df80f60aec104876a82df0bc48b88f11057e03740b791e104de03cc8ab8f6f031a00cc045872722fa0a841049023054700fc034416f9e22478c811816f1ede46fc8ea416f9e22457474091e3204601240e5816f07e6137c07d905b02c63ec408382a302a5137e10081631f621784083815320b60a8e2aa845b20ad05be017805101ba0afc178807b0636217c3c0877f030e1ca48b4808f0546058c0b78fb10e5e041c101815309be157c82d91e581f607ea8f1c0dd057e0bc403d803504120a843b5876f0eaa0e6411851e185063a020ffc58b03fd1046208840f0dcd477e02282e30946028a8eec2e30e1147560b48e80a343070c25b8732a33f070c3975171a30a3a040e58169213e3dba8b0c51f0af9457e17882bb0072456e104836f054208c43aa876ea277217438a5133a1c640b2888c8050b95438607d8500a1bf1f5442250c7a18e42dc81650c781ba0bcc01a82070592095c3ae875b0e521dfc045831b030e0fcc86350d98ebe44e284fc04323a942760b590028ed70bc43b5485f80ee456a42dc05522751e1602a878490b31bec8b8485780be4362429c03d217d213603e919e84bb015c12e484b897a457a424c59321c1211e02490de80db0164036484180ee468241cc2f722c120be37f9132905b1bec88846398dfa18e231ac6fd0c6918de37e86368c671bf431946318dfa18c2300c6e90c0105c603c817084af015412b408f80ee023a150c07b054105ce03c817282eb01e40ba408b80ee022a235c07d08d5111602b844484b3015412c425b80aa096a0a5c053029511a603e846888db01f4236408d80ee0232415c4e709190dc637683708a571bac29545298dd614a2293c6eb0a4d0a9603d82a488df01f423743a38dfe0e8a1d4c6ff07510e9e37f83a6874b1bfc1d245258dd61492387c6fb0e1d1c5637d87148e271bec38942a380f60a8a40cd09f2139180e37486028bfb1ba42fe45ff8dd217fa406c8491081201e42488188fd721243f547bf90921efa3b3c8490ecd1f3e424880c8f63214c3e7474790a61d1a005c84700151e5e42387968eab211c3aa472f90961cba3d7c7b10f5d1e8e3d887a28f231ec43c8477d8f621df23b4c7b10ed11d3e3d8874e900b201c40247ef900e1fba3f1c8070fc51f5640387d48f87201c3e1474d900e1d32412c8391049206e41c881a8fa720e43e947c190721f02407c839101d1c7642f871c903f217c40f481590be20523d2c7a5105d1fee3d287fa8fb31e943ec47b38f4a1eca3fcc7f910591fde41587f68f3320ac3cc4753909a1d4a382c85b0e09)) (q (ReplayFast.packedGroup 6 0x72c10085e101b2035c045803303960ffc0fc81a722ba386406f8eae80673ec417b808b0072394c7a7828f006500e606c80d701161d0406c80d71f62022c0b880390392037c18083ff03f208042c6825d1c321c2417086bf068509760e480d707fe07e4100858d036a07241ff82010602431c17b820b00fe4764822826f2406466a0b8c0d902e2039c0b08fc882e3036406b817104ba214c730425d82e2036406b8fb105ee082c045830107fe072c0fc8201034e06a486385d704ba0dfc38c87090d6a13ba0b8c1711f3605747ae417181b202a406b8fb105ee082c045803901be0c041ff8839039605c486348399c8e3cfc770828f23b23ea41378fba82e308042eb81f9030e04140b883a107ce0e2438c86e50dc60d741af815d1c5e3b3402c91d700fe00ec06a802b09ae107212ecfc901be3b8206cc0d904ba471c12e80d910723ec2759c5f7239520e617b827b02d6404a3b9c773096e13048444773a12212d4845455f8c361b9a12ec0d91f62022c12e81691e9e03e417b820b07fe0c040e581f90402061c0d381a9218e3bbc8b887090572175c41c834284bb022c07c874104b913be1a18345057209bc277425d81163ec406c877301f20c041ff81cb03f208040d490c702c6097402d8107239e054c1c185b10e32153c2af8eb30276004c007801501aa1a4434a8f8d8bf21b9a759c3750e120b7c35a834284bb072c13d85d704ba3f2c0e182a490731ad438c477381f20c041ff81cb03f20804863858d036a1dcc180807f208a12c42da8839038605a47c64839860220e4152477382c605a479f425d9f9212dc7e540d99f620bdc105805500f6022c06c87731ca639840dd8f6b208603f40b083011c8e041c0ea919902a2054c758837d0aaa3aa426087310e6e45a489f82a12272097415c826f1d661aec1a050578b221c22821c1bb05ee015403d8eaf02c2391c08381d52332054c758853b096e17247fec0b71fb71fdc2cf4f6b9cc2059c7174773811603d47d888530ee63f6c0b38f4e8ee70a3c07a82f722821dcc78091931ed6059c7fe4f019d9a059c780474187fe072c8bb40d9811603e47d882f701b245740e583ff03f2061c0d381a91c32464c73983010e120b7c148833c81b3022c07c8fb121b2394c71781cb02ba391c02d904307fe1d048f640339fc209cc01980d91ddd410e07c91b6807303e417b8eaf1f160a3c821803904e6456c01982b91e5e475c8b1803b0356028c252830107fe197c1a14fb1a4323a047d8909ca0a7105c20a86e69f63022c07c92191d0205a47b781631f62041c0e481530aaa415c22d845920b6414c2f086c303f613fc0d4849d893a1c2290cc08b01ea214c90c521b81ea214a90ccf6f21b2059c80150d9811603d406c83ff0396436290bc4c9089d485609d8591036547ce01e91f2a3eb0b848fa52139e0200cc7fe5019a032036c0738f2ea0333c0406f9018a29709bc139914b1ce5480e1be85b522721c643ae868722d2480c1a152119eba036c766520f8d0e1c628cec4d7089d46461a983749fe303f48ce4fef9fe2181c7f7478b8f160dc2822c05b03aa035241cc27501de0bdc105807b00aa09bc8c8833d068a0ae436186b90542410c41c9044a41b075c0a8520b8cb619527bfc6910e3120e68b484b90e611d061ff830105ee01fc7bf80d51ce612c413982a503863ac43a084d51d663aa4303883922ca0ae43b283430f4a48263528676a40f19f43295205801e42fa8cdc1cb07ce470c08883b0854b0bdc105807b00aa1ccc39b875f23360a92901c2b90541480618186b9068146ce02d91b2a3ff1b0438451fd8bb208028fdc0d30a0147de0ec83e6a38b163c3844f7f87fe0c04077916b008a0b747bf51b787fe072c0fc50c787da0fbc1ad83b0a0ff0f2c06a5077860207648d6507383b21d0282fc137027e042c1ba504d8bde1952019c033218d408e33f80d49fdb14ec0a94fbb80760ffc18080f50072456c15c91631eff028c1a181ab02df197c38440d981ea4502045c08b209a3fb482f805505ee01e40b78e99236e05ac0b1816920123eec7bf81cb213e473c0838f1f06fa46640a980d9227241fc2aa913f0386408c83b416fa09a4714826816f01ae41cc804816710a63dfa839c0d720be0bdc8c2907282df413482f82f7230a3c7c0b790090316464c871903682df413417b816f218147ae0838158a3a3075402d91d0a38b09bc1399183206d41f6302844ea0e73c7c06f907d235e41cc01b915d217e3dfc01f9037218f0b0c8ad416f807a00fc7bf9037031a464a045c16f00aa0bcc0458fe900f209dc8638e8d01c205ac0b18169200e3ee47bb81cb239e041c1be838302a646642aa906f20ce070c2608737227e095c1038459205a418c8d4c0490a6e44ce208843aa18f09dc7f4807905e60154863900701ca06ec0b381611eee3ee408381d502a605448cc855506fa41bc83384c10e6e44fc12b82072265431e8d48f1901e609dc8e28fb9218e03cc1be91e1a386004485f51c582ba45747bb47258e4a0e8a862c4d923893cc6205844c8edf0e0c3734741861e4312171c6590ca9022e0b782f300f6082c04582bf01ba0a843b7875f04ee1dac1c99138811705bc1718eef04ee1d04045816b230a394a3a0c1cb01da427c7a781692282394a171c07b02de0bcc02a82e301ca06ec8f0827702c2) (q (ReplayFast.packedGroup 6 0x10fc4448565024226e23a3c7470ffd21a64d183a714121bec4f68869108927b603a90c690d31ba44f64075887e22244348075078a0f0c1dc88e9123a25bc1aa82a906ee0dd41d88049047a042401585f508fe19524d1c43f11120e9c50486fb13da1ba484889ff108a19741e288e8887f161c21f87088d130c1c1f7443f93da10fc50283a7141201f403d86890cba198c4ff89a3243e3f2e41387d522e11a26344858710d201d44748fcb07820edc48e896f024e04b40bf835521aa0ec410790e70c8a45840154fcb8dd20e9c50486fb214e23a421f8a050d1201e403b807b05a60b44110822d06220c5c48e898f06ea100486a8357034e067c8788ee8887f1a242c3843e8d13161c1d38a090df61a2450287090cc23f2c47489ed104a48c486cc6e910851a262c38709246e1a244ef904313da268c37490d88d1348dc03e80770aca26e437590d90d12268a91bc3a714121bec03e807b0f9a1f4c40f921f13fe27b432e86e9248223a221fc07d00ee1c243308fcb0cbe23a44f68829104e268c3a7877d0faa10fc91b52518cb21c22927c413089d49362fe924b8f9e208a21fc11b00f201dc03d924b03360b4c444822d087d492e1e283c1111210fe098891c886b10d400a843ea493210c923c3eb0d5d491607880a2a4871f8c42250d9874e282437d866321b223a44129241a462210a91fc7d3091d48f61aa83b0a4771f7440585fd24731b642925237937210ac24852358a2614e28c9c07700f6464a919c35506f148c61e083b7123a443c4b7522f8b0a02740bf81b4a45b1ec43ff522b909e207c31a5229a14e0b4a913c843104a18da912c35306f11dd640f8774a4470aa41d852218b2a15e290fc66b0c6948762c284770aed48662c39202a4271f742cb92118ffe172a901c17f0af1472e3ef8526a38f0ce4200519b860e0fb2845c23f23213f6e0f385d29de704bc29c4ed5903e213a4e7c4dd0ba51d2e28985768d133f6c2484335864a0cd21d3d08b0e96277c2d583a70e3219f434386890b0221a403a807900fa01dc03d851f0a32148422a89cf233615ec24084f70bc6072c7a78ef31dda15040a98ed4a337148438c86870d1215d40e8920301aa061427e83af0bc63d3c78c43a7a38e22243a589df0b56160403c807b0af205fc4b791cb23360e9a901c6890d0e03548e691f389fa178a8f6c68901a9471e3a589df0b0216ac84591cb238e1d2c4ef91e78b021c228e6c1f303da03528e5d08b0e96277c2d585810e1219844748579076e0f144b7817f1111471e03c807d00ee197c7e589a31052209c3a787d5091e066426e81db0bc546de0988378a3371d2c4ef858121161e844128fcb0e11464e18b82d0a30f1de43d0508b940a1d2c4ef858100fa01dc03d85ab2116268c8c9857b0e32199c8cd918713fd466e0e8830f0e96277c434807500fa01dc03d869101aa1c2431f8f1901e23d3c2f15193a116268c3a589df0b56464c8a58718a3331df41695193940a01f403b807b13fe1c6433391878c6a45de41387d522c5422e3a589df0b561c643a589df0b56422c2bb847708e2456e187869ca1171d2c4ef85ab0e320c3c845847708e21a72845c74b13be16ac38c830f0cce142c8ad89b900fa01ec8e489ff0d3a18d42668823104a1f7c292841f211612928b8c07d00ee458e272848ea2b71d2c4ef85ab0a2615dc38c830f09a61a748a5c63d0e11416e19984008e8b45ec3a247a3855219423a5d05b0e12452c3d1898f20321d2c3e9807d00ee16144d184e3091d1e8e3d183cd12dd1e8e3d183b92297161c444514186661b123d1c6ff00f201ec1d387a30e0a1bac2c189b8a1130d341d4505ba0b628147e586590cc2207c4f689ff0dd21bf4844884ea13b083c158505ba0b6427482189a321b3196c863c9ff212227b2821c07d00ee410a84ec9ed0fae1df43ea807700f61ba484889ff0cba23a484e884505a61bfc110822d12de435448e509d8cba422684488e8a12301f403d8fbaa0b701f403b8827104a1f5482d908b8cc6196c47489ff13da1bf4374884321130edc1de896f079a263a83bc13106f5416e4d1904389ce123a80cc07900ee0efc809c1e303313f6e21589ec9f9701f403d865913da27fc7ddc5e90c6d3ee632e87089f63134c34e4fa9860e0ebc8c34f6b8fa61d2a001c0550f721edc89f8733000609627aec07d097e1cba7a7c07f01da035279fc59321ea035403f81b29e6716142be4f018bde193a758c58d036d398679986071e4d38be01d80a09073133434e47618b6e1d0628c857689df073c0878184893b198c256431d818202fc3b685ef0d3d0976180816f068105c608a8355030901ce07a8072822f04240e3819f0309037e124824b06ae0dda06cc185022e15da045c2bb04120c72019c08b006602a474680d92399036e1a080d30a0503660548e8d02c605a47dc8f770392041c0a9855520ce03e422d845920da418c36185e109fe07ec2c9849c8157012c8f340a981ea00e614a807080670364032803301b202ac05480d71f62022c01c80df02e2398406d81e50602058470c914b1c8e01fc02d810703aa41dc0a881531d620df429d91391fb61d820b8d1f301b1037e17b8f6b051e035c03890bf04de00ec9088f0101b6484a01cc03301b2022c01c921b1cc2039c7574039a032035c8a08f6a8067036406b808b07fe) (ReplayFast.packedGroup 6 0x2584437496586221aaa4b0d2ad0c5524de3e7883491c321bc49b8395071e229447f888780fe020c195887b847e0b9243bc6fb0dfa25f4903897490df21bc49b92f9110e21dc43d8629072a229243dc87b12e2235c470897712d2031c05c807f0106141c274837f20963c4c15f82c3209e0a44812495d906a201c1bf860a91c325b44bb88d7018a02e40078021114a0d0412583150452095480f487b92d2235c06380c50172003c01086270c4622944bb83410a0e25b41258315045213a481c487790de221c4b492f9126e4a7c06380b90046003c47089650ac2258443b92ff12ba10dc280887a91c321bc49b86f911c24b744d692b912c126b628685450fd21f74966499b81024b7a470d2b910de221c94f887792c221dc06180b900fe007c007808103f604dc0908f34910f24dc94f808500fe007c0078081257a158c43b89650aca258409b888690df3d5c43748878a1a04840a491031e6a16542ee857a910b048447448818dee17b485647258dd60d3c392486fa5ea21ba43dc4e3084641541bf8fc290eb08a4301486f90ea4bf4442886f10f61bfc47089c7135a0edc375807f01024b8488a487b80fe02042c88561036a04c41c7890c90df4ae444286ff018e030c05c899b10de221c1db81fb10f6141c361840090f72204375911f010a01fc011800f09d2138c448887b0cbe10ec254499ba5fa21d497c929f00fe008c00792f511c226b4787899b0112108c21b8ede9e1f16149794edf9dbe0dfc7874885a5fa031c05c808500fe008c00780810b2a4ae497a857b25b623844e38885135a161421b85011336022421184e31e454c0627286a89dc74c0477184851dbd4c0624384891f854bf629d92fca5ff164c97952fda572159a97dc6b70a0d4be6062802104ca189c13652f789ce447a979c0c70172021403f8023001e10ec25384ad128b1af4283494186821002469c4e30b9521d637f80850102234c1db8f5712924ae44a086eb108a1f8c97a894525e623a42ca811b0af615fc2c386e510ea0ddc09288f8a5eb031406192a307e14bce37f83b70dd621143f1807f0102143488a81db0a4e046c0d781e110e94bc692188e8a5df058c7514f57818a030c2c08f5707e14b062c592c0a5db428438752cf810a01fc011800f0cb64b3a903c659240d4bae21585fca5d3088486846df8dbe4b9e3f18524a5cb1f8c36f52e38b2612aa970c1db25bf161c0d952dd8b2a4b6e2c392d9810a02042bd52d78caa195c32c86a0a5ab10e429c52d38cce1c3a968c5811ead4b0632f92c0a59f10ec256478d901e1e32956c07f01060ccc95652bd80fe020495e52cd80fe02042c381b50ee2046c4748964a597046c0da52c98ff21cda963cf5303163b02962c7050e9e066a961d2c3044e08b445e52c3913a08a448c52c1810a01fc27b84aaa57f17a42ff4f57810a02042d5857a9e93020c7a492bf031606347ab52bf9e9201fc0418ec503123bea95ec58d03ea06ca95dc29b0c694ae604280810b064ad2439c8730242047c484487390e6048c4404f359e6a3aec0c58f36a2071be40a481210a8a440c29352b78f221f9290ac07f003e003c0409215035d4ad6289857ca567183c37352b190864abe1f586a8a55b198417452ab85360ea431992a9904a1e82391c72310854a9e421880f0bf93f56114891c9e9301fc04180811dd23f540c78f48a54b217438747258dfe0edc39252a3810a020428c85b90afd481e0428083240d4a8614784008ee302140408770a53f007c06181509de3063c0c48ef0a53b472c42a529ba486149294cc67d0d894a5e40587210da617fa143c305042a099a106c2ff041a0a1c1335295808e028a949cb47084a2cd2948c6cd0db2150a947c6fb0cea4a36390886124f91c9614d87248437086c10e86e6a5171b9c10e83b0a5131ffc2e65287841a0a241335285897e10243038444a5071204940c585032949fe03e84bd0e5d0b6607782d9014549f6377870ea4f703e493cc1cb01a949de0e680d4a4eb135c229527385fa0b5c938c20f055d49be0e5830107fe0f9a936c02724a6426c09b526b8a32480a934c5e90c01499e0269132a4cb121c2428ec8a4c7179c2f68cdea4c3135c38c461b81f603b476744178aa2105c38c861b089d497e024813aa4bb02fc100525b86020f9a92cc083060e035292bc5870369141624f80a30cc21412723ce4d0c5e391a92ac04d0055494e2f886e6a49f030405f87170d3d45661988663012e0ba214fc2f10636456414f42a185e2082415d82a0a483034c0608267002601a291bc6a7063d48c62a8916189aa114a863c4cf249d28261d790f0940b0b841a3c0ef01450cfe1a380bf067d27fe2c9809d036d27b628185e293bf0c041f849a3a1421c524c7c3bb185125be61483c1175d254653d83bf19e524762f385fe91d314342934889902a202221fc50d087d21a62cb871110c717342c4c80510cd10fe38885270fbe218a1d3c5890e11065628c8578827f04240c24139827e004409c407580ee01e41d38a09087e22244348829104a1d3c43289a3077e0f141e183b9131e23a448e896f06aa43541bb811b032a076c20083c705be0ccc4a88075140a1bcc4ff89b98cd61c3a4d1c8691346209a434c869087e22241e289ed11d21974863486990d2268e3a68077087e222403c81990336268c0f089de9347)))) (q (q (ReplayFast.packedGroup 6 0x1f478847ad900a1eb20ffc0c90176164c0ff53439cba398c22b8e5ea683016c02c8e43267f115c724408f8592023a3f8c7f10b3d4cee3378608a66b1b942ae51658416216a3c0c2f722c91d4e3a98780a65f1984384529184e24c6a807c53725f5403675784891c353f6694886089f8f403422d900e9f5f00640068effa15e04da727cebf037a3aea726ce4d1fb2063477f4e4d831e062477646d18dba1b442a14e1f88ee193a705c663013a12ba4fac9f51c42381c0c58e1e93eb27d4706818d1c9d27d60c781891c15261611686029253032405d8201117d23de32f86590901095612a88f713ea18a44c28929072626da494c8f704aa27d4314898526620e6449484e9121d26de4db894694070dbc3004985930a13a44ca49f584aa27d49979331140527d612a89f4940724e444fc39d113d27d61c98395114d27362f385fc915b143488e425591ee017c02d80590032003412a9331115a04ec97d895302d2273422b815d1c89273602d805902ba390a4a9c05f12a626f622d845d1f01254e02f8059127738b422b8e2a917f016c02c93349173076c88a48ad84aa0f4c47b80cd019215842e28fc700b6016422d84571c963a940ae85371c65095647b805f00b60954456845b08ba05a40b18f3d0a6e3efa456c25511ee017c02e805b00b222b473f8e3d02ba389429b933a915b09542b088f7115a138c27488bf1172254c49d88c38cbe471245cc149117122fe4e986290c46273245cc56111ee0334064805f00b601647258e450b8a0e5446187171c9a181c45f8629140522b602f805b00b2251c4e28149072a391445a84430c4e277212ac05b00b200740068faf267e10ec12a8947135e4d044ec4255803a003447b843b04aa016c02c84e9137a18a444f88ad268222e24dec05b00b226f44a989f52683109c1bf8e429187189c31188c284ab09543118395136f13a44a9425584de0074006843b0c5626dc12a8395019202ec02d805909c6109c49d8e430cbe058485781fb1cb926de4db88aca67f23dc22e801d001a10ec0b1805f00b64cf622d8fbe9f5f23dc02e805b267a11740b192fb1f5d4cf602e805900be39fc97d933b88ae39f297dc01d001a10ea7e3c05f00b6016475681631f8d27ae091852a918713a44614255929609544f549b7936e095449f49cd9162250c12a89cc9f67196c34e48f791ee4bec7d953359e6e4cd40b3933982c2387299ac05b1e6e016498fce3902ba388279bc16b02d2058c79b52fba5f64c7a992c0cd017614044a2910ca63f033405d931f26414bee06680c90b8a158405d801d003200340fd85870e12251499a92fb02764cc4992533788b23f1299ac05b00b205a40ae8e48a5f7016c02c8e3102c63d02800c5350e113ece7d980cd0176400428091c5128b033405d8944a003016c02c93349f67016402d8fb3266a02ec06685070a0221248be4fb38ace016c02f855d00ba1b847d980cd01764c8497d85070d8618843148401200209ec02d80591c9605847324fb380ba016c02c8e8502c63eca99acfcd02c63ad2888d0cd2222219a999c00d0036198c127532b85ae0cf24e4c5870e1123de06680bb11ee272499585070a021af48e2532ba64e4c8406480bb003a00340fd859102621c241bd83770dca037c29c8663087127262b086270c52033405d85070192017c02d8059264208040fd83d313924cac7e281631d5527260ed805d00b227144e689c90ba20ffc3ff82971016088448e532b80b60164221894f02920e3c724891b02d204c47a05329826e0dea993d32f07a6226247bd32b019a02ec99493270a021b0c35e93352665226647b838f072a226247bc89f073623da99ac70910921002999c0cb01920064006932f26620f9c1aa917d06ee164c09b533180ba016c1a98388a0030074006843b00be017445a88ad117222fc453842703ce4044800860720194cbe99788a707322262997c39d07362402993c0c901764c9c1e9932d84024c82993c01d001a4c9621d9325003a003421d805d00b601649935329803a003421d80cd019202ec02e805b00b2141c994532b819a032405d805d00b6016400e800d0c52141c21d9329a64208041e99325264f39247418ea306fe24fc213894aa64b017c02d81631f8a11647e1532180b6016499093239c920584731532182d6058c7ce531f8a0e140435e910ca423413c90852fb819a02ec97d531d824623a298dc2f310b54c6637086e5043d4c5e2aa8152a62b161c0db5313840e096617d8258a6230104037530fa1a6113a0b9c0d101820802081c103031a05ca0e0d12b04c904160e0810502954c3602981c50e6d4c2e28d930988361b9a983c58508e21d82982d2ff0dcd4c0e0fb84f90bc54bfe26986470836120297ed1cd240d4be642188250c6121f643e811f02462a8243eca5902423142438d2f910e2048c43e52f98242047c48352f580b6054c00f80d4a5e70174133802101a94b8604483c512e11a0e3418718a5bf144437352dd884e4b362f485fca40f16342f151098a3215dc863855ca207072c92c504f884e48ea826c707209706cc0d8804301453d5e23b84ac9e6b179c2fe848d1e471f544084f138cd617a4787d24d0c613b7e2f48809103e18c24e3c6690bda18c24d6c16b0ba525f6331809d05d125c60ce91090a5125b602380a692d30214041904c92c3) (q (ReplayFast.packedGroup 6 0x66231fc2cf075218fc449895b0c6a01f403d85731c0221b41d789888ef718d43bb817f12be262482189e08c7f197431f8595076a0f0446a877b0f9a42841e388d1079a20b4479477b8c6a429c32e877700fa01dc248877b11b710ac46f4893859e1bb486f886d859e45c43bb477b8eee18d4821856513c118fe31a87770dda01f403b863f0ef6210c3e991628ef718d43bb863f11b625ec4c9865d10da2784383807900fa01dc37d895b0ae226ec248841f1be61dec3a685ab112627ec0cd842b023614e44e14df38df616ac9bc49bb8fae1f4c3be85ab270521b682187d70e9e1df480c919310d9264e4bd88db0c6a18fc3bb888b13261bec50885ab1ed5264e31a86ed0e0a1d3c80c899292f718d431f87770dda25ec32e897310861f4c4cbd043132726ec4f049738cba01e403b807b0dfe25cc0bf8df305b637824bdc8db0c6a18fc3bb86ed12f623ac8c9877b0efa1f5438290430df627842d58a1092f7236c31a863f0eee1bb403e807712f6464c853899310861f4c821849113c210ac2b288de93271bfc4ad817f12d525ee31a863f0eee1bb43bd877d0ef21f54382938120861bec4f0895b12bf16ac0bf897a92b701e403e807b1bea19146f948db8c6a18fc3bb86ed1326197446d877b0ef21f5482189e10b56265c43fc6fb108518fe1dd93770cba264a1d4c2cf10fe18fc9c283a907760ed44ad43a98c7e4e1431a807900f6257c4c9895b0cba0d3446d91870751257e31a87771312410c4f089bb0cba257a4c4c7d70fa61df49be495f8c6a1ddc82189e10aca43644af88df27021de48c9463f8eee01f403b9163270e197431a923f0dda01f403d87d70fa61df442193830e3218f431f8e0091b701dc03d88db22ee26229c3c6350eee222c4c989bb1ed727848218f6b203126ee31a87770aca26ea9c2c6350eee1c1c0bf899f0af215ec37283b10c8a26ee86c89baa6ef0eec1e088da90ff0b3c31a877710fe278482187cd0fae1f4c850877d26ee4df4383817f24d615e42bd86e5079a0ec432289d10e2228429c1c6ed10861bec9bc537da7024df432e8972a7031bb437f83b510854df69be937f876a0f0446a537d8dda210c37f896aa6ef18d4376923f10861bec37f937712d60f349bcc07700f623cc8bb89fa92d701dc03d896b22ee23529bbc6350cba28441e68972a47f0f0c1e0888b0cba21b290fc3c3078221b243fc87f059d45de11682d290ff18d43bb856510fe436603e807709ca108c24787d10fbe27aa853d0a711c921fe3bb870700f201f403b807b1376197446f89b3078208b4169877b0e9a1f5424784dd0bc6076c0fa819910fd429e32e89f093c31ddc03e807700f6278432e88e313b63f2e1e08905845a0b4c47e877a8c6b18d4482807d00f6424490f89fa920b3f2c3bb46358c6a0ed41dd877700fa01dc03d890522ee18da4d2c1f5240d267e0bf9364920b17a44b583cd131118d63bb86ed00fa01ec48290910c6a487c33389fb0e321bf442187d3208616ac4ed49058dfa23763768ed4919b48fc42147778eee1bb403b807b133e198c32f865b11ca27dc4f883c10dfa2334168831713123b5437e807900fa01ec90f863713f61b6c427917b07520f344b548cd8dfa429a414d091045a0f048cc88288eeb0b4c3ba90908eef1ddc466865d0cb62372466c7770dda241433188cd11d524ae357891783b60c4420049058dda2694466c6fd212217a441188250f9e210c1b585fe8eef1bb403b807b045a0f0416987770efa1f3c2ff86d30e090b3e16790d9119a24ac482865b122e249437486fd212217a4411881f26f124ae86c88cd26ee24ac1678917084a01f403b84e5091e1f443e787d50dd2180c2fe82c70da6211286cc07d00ee197433190d8a6f31f3c2ff82c7109d4dde03e807726ed0b3e03e8077059e24ac9bbc6590cbe43664928905122e240e848882711fb1f542128490859f0b3c4929379059e2494410883321b21aac333866b12661c642d5891126ee241433188cd077a0edc48183cd11f9436641282cf124a1bf486c8916859f196c4828917084a0b3a9bbc4e720861abc3ea883a859f01dc32d8905122e0b3c03e84910fa21f3c2fe85e70c4e01d2167c89b059e249432e865b26ee233448b89050eee08a43e784250c050b3e9bc88290efa4de441187cf059e23343318917120a17a49bdc4250bf90b3e44d807700f60b3a9bcd091122d4dde03b807b0cba2334167c91704520b3a9bac6e507114dce07880a4a6e316e40ca495192a20ecc1dc8a8aa6df10ac934536d87620b5c8734d91884a36429b5c60326d324dc3554e2f81d638ba9b3ca39148210ac51d53658a2615e29b1c1d3027d4d862f9802aa6bf101c2428468a6bb0ec41f8535b8c2a4672877c21521dd4d660798070a6af1c641f653558cb617d423a864e8d371a6c9aa8a31045629029aac2270452296234dca19145208b450d433d81f207e4100833d068a163499746998d32034c34d535385520b9a396c047013d1cae02090be811f0bcc10382c9011e1cac39687550e3e08c41cc831aa6a301c403780c1002a113212cc60704b13ece06680cb0cbe3eca9a7c593036d4d0602d934108b2116c7e1534d8b1e14e29a5c4571d694d2606680cb0d621a7a9a3c7ff0ba54a4610392908933007400684990871214642885d2a68b176c3844f1180ee) (ReplayFast.packedGroup 6 0x49ea426c4bf1099212e02b884a8f9b161c3e648cd8b06267a45dc4b326bd224e2c98e0a9117162c96748778392054a3ebc1d923c51dee2c3926a8eef03c48fa46358dfe21da282c30521510ea6050804711750b6e834906508b23a3a167c6610cb2197c04882cf0182239405242cf8cc2196432f80910902239400a80a68123225431f80a280db01b432c82db13ee0b3c3bb807700fa01ec32e8fcb11dd01b616d82cf075201b403b807d0a0a1dda036c09100f201dc03e806d1dde01ec78c86610c6a034c3eb4635812201b43bd870722fa18d23ebc3af05651dee330807900ee01f4777807b1e3200a4504463580ee01f479786351e4e1984167877b1e161f5c124477b8cc21dec3ebc625089d18d603b807b00fa3c6433090ef059e18d4785820f049e00fc22d8e188c6b1104788866100fa01dc3bd86351cc2189403a46358cc201e403b807d1dde01ec78c83af215501b616782db0eee120c4458665059e0b6c44580910eee120c383807700f601b40608895090210342098f151e2e45f4466406d859e0b6c31a888b01221ddc241870700ee01ec036889311ba131c2678f1b1e2e237c78287d708b6384246fc07700f63c6c03c8ee91e3a0dbc762819f1df6178c2e488e3045a276a46ec09100f601dc38382cf0eee120c31a82db111601b44498481081a104c78a8f1722fa01dc03d88cd88ae3c6a449c07900ee43bc3ba80d309a6133c15882b3043a05fc4494775890200a420c9203056901b616782db1116487c16782db07521bf43bb86ed00fa01dc036877509ba23323bac2cf012201dc03d877709063c6c3ba80150902133c78b845b1c2200fc01e8f0506de3b123bac09100ee01ec78d82cf05b6222c03c8ee90eee120c3ba84cf1e2e116c70887d71e0a0dbc7628829821204d23ebc29304911dd603b807b1e36120420684131e2a115c78b406d859e0b6c445877709061c1c31f917d00d918fe00980150b9f0ac4069848080db0b3c16d83a90c7e1bf403e807b00da01d446e85ce8c7f18fc16782db111602441d48777090601dc158824f01a6120420988df0eea1dee3eb89028c7f0b3c16d888b21de02443bb848300ee00a41078481099e18fc3bacf0d1e12116c707463f859e1f5c48186bf052d173e2f6863681230b3c16d863507521ddc241877b0b9e199447580f10e0e03b42f180eb01de02fc1d485cf0eee120c03e807700f623cc048863f20de41b480385c911c620a44ed463f817e0ea487782b10052083c31f877491e701f403d896d014e004c15890631d1a117483648eb8752173c3bb84830146010c01d80a500f201f403d88eb1fd23a347bb81a102ca401a475c4830146004c447c30705611f360bf857a8ef70b3c16d863507521ddc241870711d6030407884810052005420684190af21dec44a80a7034a14e416787770906029c472937f049e1f323bdc6ed0cc2024c44783c30ef523ae3bb84830e0e222c94a80a50146004c00a80451176120406984c7056223949bf87cc91cb1c1c46dc17f11ab15e437283b08f9b1ddc383807900f61f3446a8fdf206240bc0d085e31fea17244ed842b1361235646a84231365235611688da8faf08ac11388e48f9b01e403e807700f612447f287cd0fae05fc8bd877d11aa25aa445c5cf07531ddc03e807700f60ea41e0888a91ab01e403d90889177010c91a4895817e03041588029090118d616d82cf0eee01f403b807b0c7e18d41d4888b920a27c231ac2cf05b618fc376807700f61bf446a888b112a088438291990c69225603d807d205a01dc78c86ed0eee1dec24188bb014e010c44a48bb80fa01ec03c8fe900ee3c640d2889586de3dda445c8d5059e0b6c44586ed0c7e1dec8778895017e0ac40098029041e1afc3bac0c100fa01dc3ba8f111e163c7c13889030c4a1ac403a844f1cc11dd60608777090601e403e80eb014e1dd47f18fe111e6240c31286b100ea113c7f74775834a1dd244ac2cf0dda0b6c31f877b21de235444588951e221afc47588bb049123ae03b807d1e163c4478f8271120622ee03c807700fa3bbc0e986250d6201d4730805f09aa496244ad0ef0eee120c03c807d014a028c009803b008a010c15882fd0eea3f8c7f088f311be240a3bac07d00ee01ec0d088eb11e6237c45d889512061dd246fc6fd0dda01f403d862511be01d2481c8bb045a2252479c8f31ce609e481b48f384e209d474c48eb9ede400c0b28e8091ab0b3c16d86ed0eee18fc3bd848300f201dc03d84d1090200a400a840d0836104c2b988d51dd23f947f3924508ae3faa46fc5ed244d235603c807721de0ac405f83090146224e77a8eed1dce181c310807491171bb43bb863f0ef6120c332477b8dfa19844fb8ed5212118fe1e083a90c6b1ddc03e80770b9e240c47245cf8eee01f403b86610a0b240c4fb43a9941a198447542db859e1ddc383807900fa01ec31a83a90b2a18fc44987cd0fa64284401877b078248fc4c488eb02fe222c4f084e70b9e076c0d982db012602647f48feb09a21412445c5950b56169c50889d110ff1bc4866477b91261f4c3eb874f0c6a1bb446a888b0ef627842d5887f14211dee40185950c6a1ddc24186ed00f201dc27385cf10864e040ed86fb12e61dec6f0904d01e237da46ac07900ee047c0cd48d189ce172a449c635132e1dda436c7050e9e))) (q (ReplayFast.packedGroup 6 0x310c6228aad8cea437a31cc41b0bf115ae2638eee865f14840c1857883230a6488689c908ce0cbc1e681910ad618e438485810c4618a45568d791b3a240c6d54aad8dda267c7dd83c310462a8c51187cf0456247231cc56b065e0f340c88333053244344e484670e1216041e386230c7218a45568b3f15722b1c481c4e312052cfe21586ed0786049477a8ab10df61b5c7ab8370955b32cc1c68b3e8c731bb44cf8fbb0786208c41388250f9e1f5443291ef153e299c54d86f30cea1c3a2b5c32f079a06442b583c719be0e343148b648ad70cbc1e681910dda0a644e484670ad62a841e18aac8ad70cbc1e68191053244344e48467078e188c31c856b07860e3c53746399b1e32bc6c486f30c7115ae37e86ed08ce15aa31cc2990cea37d431c4191865e0a64886846712b6379c77d819118aa31647dd882510ca0f1c79a91998cea188c6294f35980e1bcc3874191a21a27248cc8c4708561c242c081910c4631e20c8cc4714ba119c8fa88611902472c1e5927d0322199c8a08f35244f131c24051f58f621f740c9519986660a642338fbb1046209c3e787d5233247be215936f0922088404382eca333119c14c8fbb104a219462591930c4631128c9c67524f93bee2338c771df6462e3118c709df731cc14c86750c722094432927c9bcf0ccc4f086eb1bce276c623842b1deb21143ea8491010e4ba41764de78dd6310c639856b92d6211433387d522821374211848c865f44342b5832e95631e3c3c887e30e0a1b54294456b8e121c641d5856b26090da66398fe118e10cbe14c910d1392119c77a86ed06d20cbc4f88ab113b635e46d986fb108a1f542b18d9d084a489a197cef5053244344e484671bce270c1dd83c315222a247dd842b1046209c3e787d526de1244110822b010e0bb41978a209bcf0da477a8299221a27242338efb13b61bb42b18435027207f48c591930856379c9015193953a34d46c2842723253bee1b48ef5053244344e484670dda158c21a813903fa21f46cb8efb1ac22b046e184232327078c7ac4efb8dfa3fd26cbc3991a610da677a86ed05322724233836913e23bec55889db154a36cc6cb86fb0dda1c242c091ef1b392ac63768da5155b3f8443fc6231b450da677a86ed053244344e4846710fe1c044e183bb078628ac5488a8d15121bc42f48fbb0a1a208c40687cf06d24dba43fcef5221a272423387090b021bb414c887f13b62ac40928aad1a9e35bc37d92f095632ac45648a9d0a1a1bec8fa4aad93b61bb40928aad085614ac3f087e3101e21146c0c6d30bf92ab66c08d85155a364a43fc87f1ac236ec6ed8dc315822ab628681e30b2e4664944487f8dda0a649158ab523262ab4562859710c221fa915c6fd0dda04947fa5203a48614aa77ac299221a2724233895b1dea1c242c09203138627dc7dd84271046209c3ef87d50a5604845288a57244f138c24652039dea1bac9018c6b14ba30dc62381e3243f138c42852038dd6267c4228c4310fa1f8c211852a9e23294452c842b1e2147d6215929a832714ac0c98490a3df078c8f1c5972229472e20984cf090146663ee86ed0a4e14940929193158210ac54e51938dfa1c828c3c66721bd45de17482eb065e09328b8c6fd0bd245b28b1c6250499437e37e85e925f143662638506a157078454849fb81a20fba4e1c9fb138542a600a840d10513bce2c784331de5429e41187cf259920a64148538a12313a42e95089876a33f2837cc1f076630c267fc3b519fd41b619582eca0d3146c0155065903e20c2831c13b0369410e0138a7b802a04ea4afca7b12bd40de139860aa06314a4816c7e31021406652d83bf1869401e07d85069feb2a0c7fa8854a007134c34f4ff58db2472a7f7c7e30a513fae2f392a69fd313a44284fe590423f8e41986a89fc317b45414fdf8dde19bc38a4fcb83f610027b5cf6b1b613dde07e83449edf0f0c1dd8a96872f0e5c54a4f6b8cde36aa515c3c307762a621cbc39714553d5e5b7822b1bb5372633586751b9136b633586751b593cd620c80270aba4c2c1ad81509e5f19ac33a8c7a9e4f14942a184570b953c7e01583631e3b14743734e998bd23a6496e4f118bd23a642fe4f0b8a3a05342ae4f09809a10ea782c1e322293bee6a1899f1a7d3bd64f889e09ddf134c36248818696220276ad1ef07f93a6692586369b5f19a46d74e7388861822730c5ed0dea0d3497246398bda19d431c4e0b884e43aa700c44d0c4137de52f83bf187137d641288650e1d06466358a5d18aa3204630843f032221a26f9ca61077e30ea6f0c80d10452a2e337927c94fb0ed41e18a7c95071bf49134a7b876a0f0c5414a1194be0ee46134a0da49617fa4fdc3c307762a524b6c96d182e0ee452749f798660efc52c49f193e20f0c1dd8a8a93e3294c1df8c2c93c3314462a89db8dd2267a4e8c4e90d5d270e52e83bf186d26ee0f181968e8f078c2e98747032d26ce10a8305056d26c61da83c314f5267e37e85e9244d265e1da83c3077629e24c9c6eb07860494962498986121a7a4bdcc21077229624b9c6ff0dfa30924b6c3bf076629324b5c6fd2455257e61283b914b9256e37d86fd19011c9e121872690bf041c42f476b80f61daa482c6ef2675240e2128f3491e70edc95548ef81d248da475c65d26a5238e0e1817491bf16147ab48dd8602) (q (ReplayFast.packedGroup 6 0x28e6375865f0cc22f1c5e68a390cea0f0c86f499f8dfa1bac3308bf514822fbc1e18a9c83270644330865f0596064c2338623133e17a4563842b1e1e298452d8f27a49a1892787c6fd1e1d2b1e375865f189629441e28ac6933f1bf43758c7718e2267c52c4f0f878a236a0c9c1910cc2197c2338b8116f210ac3118661170217a40c98f0e85971c1c16588e493ef27dc6b04f238bda19d47394aad97a62ab45ea4f1183ce2142660c8050fde1f8c378850d0b2e3c9a59fc6eb253527c637589f110890da6421882506d12a7e04a906294cf021c0ce49f18fc64c720c8d10d03211f4627b85e28adb43f420042c5824214aa0c9d153171106460c989c9079a06444f883dd0ada0b14660838b1a850b1637684670fa21bb416247d18dfa1a0c2338a9f1b4515b60c989c9079a06444f8846718aa314437482c4832306440c989c9079a0f742b687d114ce29cc1c58a9494cf119c1ee83cd13922cfc34183bb1e2227841c58a669e231bf43758a9f157d2cfe5488a3715120f044f047d18dd627241e68a511462297452c8a4f08560ef4541456d83260f341ee81910ada1f4459f4cb389223c8c3004b3f824a0f0c2338b3f1a6a2ef45588d60967f04941e1846713ee29141c58b9b156302245584a45871632ca4fbc38b19bd1f460c881930ada0f341ee84670dfa0f0c37588450faa0b143e88ff5172e0e2c5dc47d1995e0e2c698456d879a1a0c233856d188e2e146398c79085602242f38491148a1f422b6c4670b9e061c37586830ada278437e8c7113ee2a7e2f68843104a1c6433386308adb310c5bc83c5058b461c38c419383261e2c0c882c50ada2aa45298a3b15422a9437d86ed078221543e785e9045a17fa2b6c191058a15b45eb8d79011236cc62a84671b4a1bec37683c111fb23f4422499f878a2a722b6c2c5032215b2413c045014d15b623388270dda15b437683c308ce1bf442188250c4a267c560887e933f188c5ea482796f6316462883c50dd2466486f456d87862f6c5608da8858b064c3c581910ada0b144cf88269467211442a87e30f9e48e4300499f8322064c3c5856d058a267c1e086fd0dd6210c41284671466236c56283698c4a0da2519c6fd108620942338a9f0c4a188c54d499f8dd62904524936715060eec51b83c7133e28cc43086f30e1e19d43118a42933f202c96642c5946229745288a5913c2119c52e8a5114b210ac2f48f110bfa0b1459f48db88561bac4228855133e1f543e7849105864dba3c5c58711b515b60c8856d1f7604941e186eb08ce2f243c580891562376c37d8f5695631bac116842b156212441b887d30dae210a3c5cd8b0f160f1c1ad8f350902458e20c930897931bac5e48bf117fa10ac8bb4fbb8dd6119c4ad8c47170a0f140448f57908a1f547dd4a9d90862094312456d8ada064454e4f3581823cd254ec3c30dfa1bac23388450faa2a747ab8ff581123eee21184909eaf1bac37e8843104a119c564862515823bee3118d889593363c560c22d22e12a761e186eb0dfa210c4128467153a27845fa86250c462fba4f0c6eb13c12a7637e8843104a119c5e686250c462f1a4f0c42b150518962f686750c6115b60c9819108ce1c242b683b106b61bac54e85e90c4a10ac54183c517122dcc37989e10cea188c5c14a9d98ee2e041e2928f23152a0e2f486fd254d29163e785fc93c31c3c89e86308c4b1bf43758b79078a21543e792dc8b9f0f141df8b768597173c31f80911505064e0c885cf0c7e02440c982cb0c4a27847ab8aa493c30a6423389c914762a841e089da92d70eec1e08bb28c4b272452942cb8326064414c82cb0dda0f0c4b586ed0532119c31242cb88ce064414c8193059525ae5eb8db31af23bec6d246258dfa0f0c4ed8d7517a602247f08705108a368c3be87d505a61244312822725250b2e5bd83c513c1064e0c890ef0532472c233819313920b2c44aca5d104f2b245228a9d15821bec1e0822d08564342165c9c905961bac4138fbb13b6208c1e087cf26ce4b32413ca4107823f841b4c623157d0b2e3758a51146229642158fbb1046209c3e787d526de1244165896a832722540c885cf0c7e024414c8187027a064c1b4812507861bac2339163078e1e2c2158ab11fea45de37d92029feb2ff47fa8cec8f172f246c98cb3045a1bec1a5878a86d30a6423383689feb08b41a5837086d31bf409283c30dd63fd20c9c46712b63bbc375846706d2119c1e28b8116f23eec2158823104e1f7c3ea819286d3267c3118368a2c72fc46ed8d8b0df6022438288451da21d3c3ea8709033a123c2c085c91b853bbe5c283c51ddd22560c88894a243046c6f34f578b0e2a0e0bf906292d725ac541899f0cce17943108368912b225479a848100520ac417e83090d8a479c2804f3581a644842b54efb845a1bec04492289ddf1bac77745cf804a009c2e74eef970a31cc623842b011221143ea849090db2e14623808910d90c9602280a08323021488689c903221c242b683b106c20d6c77d8325241e120400e8015066a0b9c314824c864b0c9477783ee9df702f40688481002a02848bb4ef58f1a0dc236ec81110261e443f186dd06e10c9605f80d3064a1204174801501413bbe199856b05ce0ba424080450052028405f80f12282458c35146dd8dba14a26f3c7e30a552cfe7918490958f) (ReplayFast.packedGroup 6 0x48e63348dcaa46f19bc355522b862e0c5459448d5877a024639087ff02fe161c42885cb03b616540d988d5012215ea914c4d1090147d621190eaa3df16543bd51998b2a1f328c5c5950b95461e21184e30a4a12348bbc7d30fc1454e0d881b501da028a8a0c66b0d5144ee2dc877aa24b04ec76b413d827a076409e90f389a21712155c01b043e0aac06a50a981020084447508789a20b3a831cb7d077a30ba809c5ed0cd218ca7fac35502620dda7f0cc3b077a2e227abcb85077a30da79acae9077a2b2a76bcbef039606c26c9c0b90186080490a4d9182f6223a1b0c36106c600aa6c5c08100fe06d26c2c38f07362bfa659c20103652fbe0d881b501da08025e4c38f073232725e3c41d00550da61dd8368959310342404abf87760f045e04aaf891a48b42e54aab8b2e1bc489d4a9b89ae1132539c66b0c621b3438747798b0e06d40d8809108e23d3a169c6ed10aa210c87f877906e20b4c04392ca947b046c0ed81b093471f7c41a499f8b2e172a247c089091d21b637d81e123c520a618b81df1fed1d262cb91268e0b110c48244918fd643ca1cbc84f0dde19bc2cb89a285ab0bd489b419b82a215720cbd087211a116475a419387760f045de413d827a159409e85830a2615e40b688cd05aa119c6c58193265e0e5c1e3819714ba31ac5c28c7312b607841e28490832f065c1c78a72832f18941e186ed0b06144c0cb83c30336364a312c38f19ad0e5e09e8583265e144c6c581930af205b446682d508ce270c1cb8c3714ba31ac639895b03c61246374886c872f1bb44e185830a2615e40b68625092218a41cb44918dda12440cbc6fb108a1d3408f81e1032d12463768d6f17fa376c116811f0e0a26ea0cdc6ed17fa376c044822d0336046c29c841f092232cc3e986d31085066e376819b0e0b1d243a790ff0e0a1b5c1b846259b9e361455c8be90df62b2216ac13d0aca0b521d4c3c117750da61e08bb685ab04f42c182d502de064a16ac623027a144c2c185790302362c2b088cd2152120426380c103f61c2433083a908ce20a41e385130b0615e40c0832f02a605b4466862506d20b5451e899f14a2240c52d499f933e2e0c6228c0f18be02240f081491dad267e3748675133e437c2cb83c516f928f66348bef18b50da62f485130b0615e40c0832f02a6233437e836915562afc7ab8a3d15362abc2cb84e302923f3251ec6e90cea267c86f8597078228f255fc6e90dfa0f0c55f884f21be0d2c85086750e22332a555c6e915560f0c0c890df0cea2f9a555caab17de2ada1b4c6e906d20f0411688550f9e2fc4300834b1b2232dc4818cda8c4b3cd43768de70c4920a609e88cd0a26160c2bc8d8b105242a424080d303022f1c21c48298b06144c854848101a606044148bc7802618e455683ee957f17a437685830a261bf442a90df17e219d4116838f1731189637e88430e0a1f4c412874f178e18945e48abe978f2b146c78bc717e93cd663b8c6718e23cd462e4fbb845a08ac56c4f5794e229ac79ac597133d3c9e2f986e69e1f30d41de8b829df72dfc1de8c309ddf069429c488f911e0ec26f3c3c3078229026c5c8c302792fc687f87cf06e22b1c3004bef8de217a433a86250886208c4038608978f0f145e34bc99b122f1c5f74ac9908a02243a687d515912f1e0448ac98922066c563c41f023614e2560c5830e112ac62c18513009a012429c4aad86b61b9a524c6612281267e312913d0595264e2138971a5ba23f6973881091cb02244b848db845a08ac56845cf8b9e28c41de8a4e912b0eec1e183c1146d21fe2c991248eeb31cc6358c47120631e220cc4270a490da65f68bfb12062f3216acc6f18ee312c4818c7c859719d43778714833310ac91d419187822b0209ec1910e0e197c0c9813d0322197c330870708ce0b2c1b484191b6635e437d8aa517ae02246d2822d07821bb442188450ef21f4c3a682d305aa123c14c831109ba23540b6819903b6178c6ce90130802350a20cc3690322198432f82cb027a10645508661147608b41e0887e88330da40c8813d08ce10643ba822d078621fe2f486fd0dda45b23bac3c30dda19842338bdb0c462ab220cc3c30dfa1bb46d4884f103e189443f43698322198432f82cb027a2dec4ad8c3d14a60f140448c510dd2197c61e846711f904f60c8865f0e0e064c09e42d18e0e23943ba82cf89a61c620c9d20f0e32120497f84190af20eb4373413d8322197c3308467059604f444a865f0cc21c1c3758193059e04941e182d1045a0da46c986fb0db7210c42a880f21fe18fe1b886db0bfd0da61e1812515610b461e1812517910b3e4ad8eee83271bac6c58ddb18e62fc404486fb024a0f0c4c9884502da1f8c0ca88e91b7504f623386fd0326267c1e08a4911b60644330865f059604f45628193133e0f0437e86eb08ce0da209eca490326267c0c886610cbe0b2c167806d0e0e022409283c10dfa1bac1978467108621144c987790fa61d340b6848f033a15e446a81bb01ce106414c90ef0c7e12047f082d105a604f42588a9da5223b0a524c193133e064432f8a49153a08b41e086eb22e12a761e086fd0dd6119c42188250c4a3bea524c65f07821bac5644a399bce20424f0c22b15c5267e0c886610cbe0b2c0c986230cc2119c4cf85e9147210ac4f08a431e4e29224f0c3c313c1))))) (q (q (q (ReplayFast.packedGroup 6 0x4c40978c5b18160d840a48473081a104c3328c410c4631a421284431f7d06460bf81911a6a328a0c8c3dd0b0e05fc2f486fd0dd2024409e937917de316c0c88c0b24321be40a4850d0692165441f87e90a8904f665d83931a7902465d88bdf027a4de421f8bb1078e02440bf858719460b4c384850b0dc21b9433290a921ce0ec444790f5079643bc15584710f9a136426a86210ef2376c63b8ce31bae1bf4376888085a705fc65186e5111e144c2c38420827b05fc0488ca30dca0ec414c8bb10b0e0d4437d813d0dd210fc1e3872110c21c443818be1199a08b41a582d28e0705fc37486fb0e422184388884f103e0ec414c89db2326490c233866b0f9a165441687030c46332a216c34b0df220321a8c13d06ce10fc5d8809102fe161c65186e50a261484447835108431c049c2435182fe223c00d83b10796161c384866521ea496423887cd0b2a0d446ef89f71b650d4637486fd06ce22e49bf413d97620f1c1a89379248a1ba421f809102fe328c37283b1111e006c216813d084110b61e585870e1205fc374866521ea496423884218f9a165442c4351887e2ec41e3809126f2305463286f9190217a4499892f12b61ba40bf8ca30a161b9428983b1111e316414c8205167e276c42790ad08561084216881f06a2490c00584bf0f8e11a25fcc067271a21d25fbc7c310212fd63e78800887f2ec421f8bdfa6f205fc2c387710ef614642ca85b70b7615f4892825506c62e6e5cd90f5079203525cdd211090110fe048843f26f22e6c3bccbb1078e49a49bc809119461b94289852102fe223c00d801307920f2c1d8858726fe04ec0ed87790f9a16544314b9b97ea0f0463b486390c6433251ed16f257d27864f08b888e071c444168cce8e03164c0b7443f976202440bf858719464aac28586e10dca144c85483b1111e006c9c283cb21de0a640bf92ab0b0e1c0c38083c721ea05bc92c84710f9a165483984d50c422fec5fc843f07822f845cd8bdf17ee1bc41a588610bce20fa21fcc6118aa21a451e843e97f32ff433586751e5e0f045fc4bfda48644f43894bfb97fe2fec64083c117f92ffe64183c117fd2fee2f487030e024e6c1e08bfb173e1bdc334834b1bc2490a9cdcb8918fa19a415e906524854e6661983bd17014e5e2138d7ca72b01248d8538f89ce21429bbc39918a128361cc8c56857b17a435582bd058e2834921528b873231621fec31707f949a637886f3199149763748a82a48b1bc43798c089beb37d49214d8587323612921c5e90c652ee61dd83c1177135961cc8d6497bf1c445f18a8b17bd2ec6048817f0b0e2ec45f8877b0a3216dc2be912509020d541b19211802a454c2b0813a97e3328c372851317e12ec62c3817f01222ec43b8877b0a3216ec2ca8f3304aa11cc892835b06c2026c1f7925d03654496945888e976305fc0488bb11a6b1b94447801321ce1484289858721aa4492651c58702fe48642be81d921e52fc62c3817f21ce43540c84bef8a26490a5d8c17f1e6648642388aaf83b2171254fc58702fe0d5434481d9039615ec24d81b281230f340484a7b89d23c42522c9370d5d27de274921091ab109c827806709d24e423bac0f3036d1b2e274904f1fc50246048859302fe4e5428988cd25723ccc77985950b7e11cc12a8bef06c204c42c984912152223c1d8801300360094183821b07c203542898a9e892316f4238857a832349144474091879a0f749c78191012227dc6394091832229ec9c783dd0dfa12443768091077649349cc40918dda1bf45dc939707820242248c3dd0dfa31446218c33181a1644271870922764ddc62e85950b96235440086cb0921064653d938f07ba06445d8877503262fc452284e3084a05fc2c3870926ee16546518513155e15f2651c5870e12199421a917d1c092fc637483dd24d11dd662a817f0b0e144c384857d0cca119c311877497630f746a193a11a6a2ef46518bb10b22064c28988cd09c608b41a586d30b2a2fc440085caa4d349345224bb1986e34d45de8193084a08b486841918dd229ec9c783dd0dfa06449cd84e317620eec7884bb1884a138c37e86e91e22138c1de8b7b02fe161c289939d1199064637e86e927422ec442288550faa1f3c0c884e3084a12349348467045a2ecc95ac59102fe4ad25d8c96b078216449cf8bb0a45b48b424653a1985a30ac2c8939f8a2623340bf84e3084a4e762be8595155f119c557539b87320e4c6024a7ba71e29ea46acc431702138c46a5399871632ba53dc52314f54e5e2718d30a72b44ec2b35393a4764e463de8464a71f05fc2c3913b1dae04c42b3538d90221f0c232538b89c63f6a53dc17f0b0e490c9c292190afa223c2de85bf06c6120453d8bee832334c45d8819118554e263749170a70f40b43014971885625c29c2c013004a4a6a9c1c4e509194dfe0d881b3008604ea9bec0c10b894de60bf92aaa6ef161c0bf82d10af51eae1f587aaa6cf119c4e3535f81a214029a9c6670b2a1c6299dc11302a94c2693d85caa5f320d435552e78a361b9a967c467083e1292965c3170e454b1608d9118a5570d5487390d4a427484c875529b8276454a944c5971fbd49ee402883aa48705fc2c39242a4d716542ae524d89c63c42925c423167d1a2634483b0a48b004c0129124a4871b94290888f0026449291fc8151061) (ReplayFast.packedGroup 6 0x14f629e82550b2a37cc45a805f00ba016c02c8019001a403c41e89c50ac215744d7850b0dca05740b18e250a4e04ec3f083750c4e203c11089d9123a277241ec53d04aa017c02e80590a82058c73f453d84aa16546f988b500be017402d900f2486251c9988629121e0e244f286270dda1b941a4835b13ba27642ae89670bce271437f86f5088614f441e881b0c122414333871913cd490e1bf900f9be622d406680bb00be016c02c86290a0e490c7e28e4508ba05a47df900f1e79490e6f988b50c52033405d85070c4e277400e800d2682110c21d8561138937ce6f98395128d37ce998839b121d28ae921822105320b9a3d1c65d0f4526ee5158df291df0efc4dd489585ea23ba3b9c5950ee5127604e849c8923161424845cf912a173a46fc65b11bd4f562c093d49eaf161c7ab53d38df64f4a936c02924d912a63749114894f12a438384a68ec7181c942876304b550563748720a52f1ba494b541386620c8c06a53f78b024fdaa08c1212539503e02590e9026d4abe8fa92af0fc150362d58718a81708fc1ba54098b6a133438c540781fa100221bc04b086d50161ac8376a8070884301540183ee4fe21fec3bd07f947b637f83b90e411a1e34391eca7ff08fc86a53fd88e215da9fdc0d90af54fe61eb83d501a94fde2d585e2a7eb078c2e653f385da0bac19182b6a7e3033c068869e9967020403f8cb2a7df0204042857ca7db05341c453eba67a3c72075c0eb01454f9e2c393e6a7d3097c10f4eb183ea3ac29f3d0ad0afa1d840e980d4a7cb07c4200525f836e06cc084925ea7c7012c09d53e18176033428053df8a3610729eec597223d4f6e0cf93d983961a229e8c1b70366049c9e8525386a6494a166c29b05994f5e1d98b74a7ab169c0ca42478092091a9e9c6ff0dfa349a9e8c08100554f3e0408083076132ce05c80c319654efe04293bea79b132c2e253cb8b2a06527abc17d1ead4f2617e82b2a78f146437351b9a37215ea9e2c2fd055d4d7e05e935e839f073c0a953c3841e0ad29e0c1cf021e05429dfc40d00554ef61e083b5174d4eee1db83b517114ee619982ec8ee712f43b95049876a41229dbc307056d4ed63728376a7670e240ea8152a7630c2c13350f3a1e615f29d7c30f0d454eb626a844e82ef05dc0d881c902314a3e376928ea7570d4c3735079876e20ba83ace9b20ea116483c50d38b0e14840be90d3275348a42be50d38b0e42b42bc848102fa434a9d3c1790af14e9699e86e6a747102c9bc53a18a2642b29cfc389273b044c373539b817e02f41f653858caa1a04157537f824e00aa9bcc35706b200aa99ec35d26793f8e0658fe2a6df153c373536b817e030435153618a3242b299ec35f00554bb62658500a5cb0c3413352ab89c6174a94dc4e308c949a628e835f0dcd491604e92e2a473139484947798ef23272908c39915f5464e32e89c8a2e3161c89ec1790af944960a7855ca1df3614572839315d14376085810d0dcd12762c9849ca15b161c2bb50a9840206ba853c9670b2e258a83fc10903653f8e06483ec9fc3024c0d94f578a4215e277dc3c920fd3b5e28f84809ce719ac3864ca3803e328a6f0c4970e112a0e2138a829ba33f0c99e8e429b9308b45ce4637853218da6dbc58d0e11064e0c98f568c6f119c31b4d91817e02f41f741ed812215940f64d3588161142666c5e90c612fee37d86fd1b650d8e499837483db07b45fd835506c61b94048858d02fe48642be85a90902005494d4ca3801e04ec6c54bff8b5648625fec6691ce52fee048858d0e121b940bf92190afa126c2eb81b297e3202c7f142d1884e4daa0f6c1ed05a12a7e2128c3c85a305fc048858d21ce223c1ba938483db0b440f6443f858e1aba0f6c1ed07920f2c21f41ed8122163438481ed07b20f6c21fd0a9012205fc44790f70036035423885a90f9907b621f80910b1a05fc54f868903da4dfa5f7c42510e90af633482bc89f313e427880d485a30244854858d02fe16ac44783e10f9a1c241ef801b05a243dc24880d497c31b9c5efc5f126c12ec6793802a973710c429c4abf809a10e44f0c0290495276e86e8544926708ec121802a925f2afc7f0444b8896188245cc65f095d22062158a3926dd20fe33582bc8717146c92942c18b821c6215ec6e9057a1c8442791711066207c35582bb24850af615e88331016208495f82c124850b4e8539242832308b44f040918122064416983c719a605fc955838f18cd0b4e1c583dd05a518969768830871706440488cd31aaa4de41c58c66832320fc1e3809103224de43128c6a907f20fc169c2d317e120fe04881911ab20f741c98cd690474b94294480d9ab60e646364779872a2ca2381c3c110a910fe0128d9086d30da477d442d8732313a210c393181506460bf8587032244ec3b8877b0a3244942ca85b70b7646e41aa836304aa2e6c169c77b0a3205fc892836306b60d5489d85870b760fbc05f856104024dfa0c8c58702fe17a437e86e9012206441e383cd25561c241698ca30cca142c37086e521ea42a41d8888f07960f2414c90ef0036035423887cd0b2a136426a862105562ff49218cdb1b6e31bc2168822832306445f843518f9e2472155cdc9247237420c8c19107ba02445e441918b0e05fc04881910a26233495c857d194616542df83dd1dae09540ab8709224a)) (q (ReplayFast.packedGroup 6 0x121476654a1802a113aa4fc04100d152760e883b095472a8c0918a5aa7a3048c0908a60a6bb302c5ca822d19a54c7e371864926b94b1e96381e703c22882963cb2903be289a92bc115030946e657488db165544d656085669e6f3cdc89a931e91ff109c60648d7826246e2467c8d711fe0edc46751b98b22362a171c08501060b8a86fc6ff0dfa25d27a4c07f0102495a478c4e70ba5224603f8081035e22444788f4891af0ed41e088d6853f03a414f4ed587663b5200bd2b9002e01fc011801f001e008409b813b0b0e4f427e8c07f010647527a9c0c70186021404091b89e9b0b0c15f8f6492d319744b44f458dd2437a443ca0f110e21ba77cd2c71e893bde77b8fd1031a3d4a735c18d1df139367268f4c9c1f39aca4e8e0f0576384aa4ec2bf058639b29e7c0c70186152c2e252d7818a030c43783e6a40b02e4902523d8b8a16042be4e8986b64f3a723ce471c7d3a1e06380c5010a020c96b4e799cf218bc7434a0f8106020491e48f191e2283c14d89769cd7384473582c91d1110f6011800f257210f2a4dc5190afd52660b08e5ea92f009c28f8f3303a7074c2bb5495895e12ac20f84671e25524e23885a90aed524607780a0a91f0f14390548d8c424324327548b8b52178aa44c6fb21a14d1e8279346a90f13a46314a2f958a08ac517548595e2319c1148b7e9f773eec5f2822716b145161148b7a957b45142fe4a2b94562af2a41c26d052d52062e0920e912b03a444a4a3d947a26e2a3fc65d0bde1942a3ec2a9055a092aa3dc58f239148660e391a2938f19a490c89c6a8f30cb417649e78622279aa3bc62128de0e043735475861644bc132821706e951ce11492bea8e31544864546f86160702a36c3e502a551ae86e802aa5bf0e240ea939f25be054a9b1cf3326c615da166c3b7059951a610d82b0a037004c80d54678086029a9f5d3eb005551963458718948b2914301475380a21d4a820c0e101ca03a4731475380a6015c722431b8636410425c903e863712d4261904684ff0384178820900620aec13f831b0ea608c20f4c5c903d1518e38381b293b71bc44ed90cc81d71c1c174403b807603aa882d0eb0a1a4412a30c34f0745517e26c945a9faf042408685789dcf164429c4a738cde1bbc386485d831e062477346c986160992363c309056d18c637e86c7104a18c453986c910b91b1e43288430d8e1c3a77ec4c908a53bae775818d03123bf2775ceeb031e3f5a7a6cf4d1d953d1e7a38ec29eab3d2c0c58f589e9b3d6c0c58f4c9e8f3d1c0c58f54972f517c6068227172d517e115822916e5517606a802104c9516e187869ea8b3009409a545784360abaa2ac1d1075e0362a29c61704cd514615f82f10635513e10d90f0a89b02f406885029593131c564544b88b63cf2a24c185288b0044a225447804e004432d843883a7074c0c2533983ae055a89ac16703b63cdc99c4ee980f601e4774489585ea44d444a429f84120aec14f44df9d8e3b0426f8ec4a49f197c32d924ea88b009c21c43658052009c1b28410a88701ec17882bb226d510607b8070a87f19746db4ab7956e079c5494305842a0c1413241cf821e073aa1ec03d027550ee267841308a950e612491b1286f0d4c0248376800b0014004885aa86b165ca19c1e703c22a3254cd4331aba078454c543383ce077c55e5431898a12e42e5542fa30a0a5aa16c66105cd50ae23b8f32a85316042d58578a84f041c0aa5425861a09aaa11c1d502ad508618886aea83f0134127541d8b2a15daa0dc131223148a637085790afa106c91454198b721c62a0bc66b17e24afa9b2c4e5084a4c9635489370bf9490e0e580f303f5486624286a8a2ef1bec9524a2b9456289a8a4c81b10c928ae55a9149145545be35588312297428454551498c4e2adc807d00f214f2194545500f8cde179c407881b07d617f448284570d513f9619588ea9be711fc2bb4a2b8c522aea50aca8b22de24724f3c5e9101e209451585fe93cb3f9431849d98b724d824ebc6ff03c20ee442849c1905645dc87549af838e06124d5c1cb22912626041830501a9087615982af043a193a4bcc64b1311258e2c1936492af1f743de488391064c9c06680cb04aa189c31485950e32159c34e85830a2626ba464c38f073224e23d1c5ef0f45220e46488830a7a242c06680c90b8a0064006813502760e6c2c3853111624c942bc8629033e279c4e94929884e3e12441c8c91216033406485c51252048c08f89ab1106144c2c193a10a72126438449299192242c4eb80cd019217144948931871e250a494c255019202ec02e805b00b222fc494838903f627941e383ff0dca161c85389630af205b41d2879f21fe0dc41cd8221052e22c2464c53d119224c42cb825491930e3c46480cd0192171429e825512ae14f412a8597019202ec02e805b117e0e240fd86e50b0e15dc4bc87090f3e1f7c98e89d91381232606680c90b8a14f400c800d026a04ec2c8853104aa165c2bc8931033e0e6c4648629264a28544f3c4e9264125e602e805b07121b941ad857912f205b44e24963876a0f0c4b149e58a7a165c1a5834d12860f1c8534963910648644b149dd88ce193a4ecc4990a7127161a683b5074926be8a5857692af250c2cb895692cf14642dc855c928f0fac4b2490f80ba016c45ac6e3071120f637f834d0e39) (q (ReplayFast.packedGroup 6 0x86624085850af106e60dc8ed1098212f47658ecd2636086437341b985623b2c25a8ecf037212ec76641b9837213ec98242b18ab64c6a0dcc69d016b191c37340b18222043c01384c50972130c7688ecf1d9643948594031870e00c2057cecf098e132c2bf40ad8c3e1b9a018c11302220094018826c80d70e848d240318c261b9a005c02505de002c0578ed3015a09b40358ebb0222044c01840af85ea3b1c00582ef004a02bc056c0ad001501ae0b1806a815f0a2c13240ad870e3aec3958163299100c630e86e680170bbc01380110032007c01294c31d860bec17982f71da63b1c76281b91d9e002c46e872f1d7e381c0568361015e0ac419a869d0062157c8dd40af9d860bdc76280ad075e009c00f80190022002c17d8ed3004a19240578ed11e3e148492a40af9d860bdc76282fb1da6192c766862d015a0ebc75e83a105e63b1c00f800b0032237475f81b91d9e02d40588101004e172447187430f961fec237859f081214ec54d8eca815b3b0c1798ec72986007c177800b0e5e381c00c88dd1d7e035417b8ec505f63b4c01282b721e20cc41f3835f29b200c608994b880173b0c17b8ec505f63b4c177802529860b5c00583f1056e0d7c324939e80170bec76984d31d9a135c765840909b23b4400c81b91d9e0bdc76282f31d8e02d405780ad0202009c008801f07420d841d78ebd11c61cfc3a187cb08de18b49b68ec1040e002c01885a31c0d0b5e17d8ed309a63b3426b8ecb08121364768801903723b3c17b8ec505e63b1c05a80b1015e02b41778101004a1c2c34882b1056e0b5c1d083af1d823af410388e30e7e1d0c00587fb0062168470385c929a906e617d8ed3298613340dc54d98c921b9a10cc4d30c8e4a0a10bd4d9042e086476c54d980521142a6bc0f9153900e607e8038a3030c0c8c040e381c6039ca6454d5807e3afa035c06b1c0d530ea618e07007e3afc0b081d51d75534e2608ecb098a12f47698ecd08264d6aa68c6bb0a0d533e10d82b6a99b0adc1d08174a997034405e850681cb039407094c99d7e00fc70354c78c32099a150cebb24820a82a62c2a11d75530e0b58ebf039252b2a60c4c3098a12fc7658ed128e23b32798cf311d9152fe0348e06a637135c22a524180d63aea8f0c0f9236546ee22d8eca953b05ac75f48bb88ba3b223dcc4b3080e11aa035c03f02c23afa01fc06b007e3b2a035c0f30f723b0c1468a9d002a01a201fc03f1da622ec761806b099a46ec76748bb81e622ec1468068a2d352d476748bb851a004c18582670c32185c765803f1da51ee63dc806a8543058c703406b81e601640e582a11d9600fc769830f00d50a8602c80f322063b1485b8ec126b20a5476382f7040e09bc12981cb23c2095c3ae916905424c6c769862f1d9a189c86347b98f723b0c146861924811ee626784c900b203cc0e5931b1da622ec3dc8ec691770bec07990b71d82081c1298ecd1d9e09dc8eb8ec923c2095c3ae87c511754c6e187935b09ae008c06a51e186fa03cc761837f23c23aea948c5511da10a8e03d820b25224c6c760826f04f20a8c70354bda17e381aa5dc3871d7552e60af8ebaa73b04449ce545382a23aea0acc53b0a82056292ac1d90e2e192c91e51a58c5a0ada54ec6192482113a397c05901ea0352395c38709bf058475d421588b6175476741bd8c5a137a0dcc2f305ee3b1c8d28ec481d3104492a407380ae12cc03e80e708ae168c7648ed100e63b1c10a81b90e5e1cc43e280e8837306e40de81bb1d763af42a9810f02a503a6259807d0efe438c760872b1d9652d475f80e9262222ec764472ba462181430c8a9c81d30854137828d01d23b0c76983fb25220c7c30286a52189168e03e84571d9201cc7638215296a3afc07384b500ae06fc39785a301821caa10ac2ef05e20bcc17a8ec51d863b4c10a828d28a5168ea5a8ebf0b9206fc03e84571d9201cc763804101ce12d402b877f00de438c137828d01d23b047618ed3040e0fec179931b063e02dc30284430d4a1db43fb870b0b4546ee06084570e563b220acc1591d7500fe3dc803f1d8d42d61d083f08f730a549ac433d83960cf201fc0f3007e42d403480e91d9d00fe079872b1d9246ec01f8ec104e23b0c146807084e309c420286070f7244fc98954b781523b1a8ddc53b23763aec07981c902a6004485a80691d9e03a414a8ec6a37714ec07985411da2475c2eb91bb0ace164491a54b588b6115c70391d71d9103a607494b388b6381aa4fc407293e3b228b2c07b22c952c613882791d82381ca5887351d9d52c622d90e31c0d2b262498ac8a95f124c7644a098ae63b32102c2f300aa216c39b9173040a082c3fc82b91d8a19dc50490f10c5a0eac44754ad82c63aea074c2f50d4e09bc074828d05263b0c76086072626115c3af8ec90f06475c18f83fb1d7d52ae0ea855302ad52a614782731d811016303840509861112826c65f20991a1e06a8687241e132c36254a786ea446467fc049026d263e67f83b3131d33fe67f8c3a9f4b0eec1da8cf29ee7357c1cc8c709dbb52941db83bd182d0aee7b38f7305763df276cc54d0dcd0b0e76c82c305763b7276cced9057e3e9251dd4a71476048c51854a7823e04845bd53a78b0e4e9aa52c3bb07820ed45d054a382d6058c7cb5265a4ca3e127c5d4a31f16122476754a38916) (ReplayFast.packedGroup 6 0x115470341bb807e381c0dd8ec3042e3b2c237c6071da6115601c845b1d9d085e30282171d9e1b0c2648efd06c3158c2834217807e381c302845d1d92102c10b845081c700fc70380e329590c360de8ece8377181414581bb23563b3a0ddc605037609c676581bd807e52ca0ddc2ff037901ce895826680af03d4038403fa4820b5c29d803f1d9e1cd401c8ec11da615540549441235e3b2c763828d1d9209c4761403f85ae00fc75f8057037e06ec7688ebd0ab63b2c0398a0880af015ca5b42d78012530c0a9405780ae0ac676580e38012530c98b4057807e3afc0398ecd0012115c764805900824efc25a805701c6530c1fd90e32622054c760826f0a9e510c10d8ec484b30714a5d42178aaa52b20dec28b042e531a089c0fb0d6e13348de403980721374089861b01ee2a7470341138d6e133428385031d8e530c2ea85e11da23afca6981bf07f606f476182590c0a0ac4187869d02260352158c05900b653120decec701ca530c02e830d0c2e4bcc4c482890d3a09bc0de425981ca530c151816b1d8a381c041830900b2035201cc6b7099a03f401c8e070433141c2f08a9c8417198c1a041b98a06162c28341138aca222a087c00929863fb205ac30107fe441a058c65d05d902be0a98eba815b03f48c040318c961b1a002c6072962000e0018005088900260188e07007e3afc00484de80d74964762405586fe3b0a018c0092959002e056844e801300c4004830f1da50026018800906023b1a004c03100120c2c7614009806202fc008800904de09e4a5f400981ca01ac76884c5015e01540878ebd00f2002c39987b70e6e44fca6180b11d96181c12c878500120df4222853b02ad02c601880d302260444013885680d7009c03584b909863b3c1588eca80d7015407280af0062043c75e80790226044400580270e6e44fc06983071d8a082c12c806b1d9502be01880d3017e043c75e81130222009c0e181bb1da23afc01f8e0700d63b2c22d8459042a3b3c76492ed09263cca035c55b21ae1152018c10f1d7a009c057806b1d9600c40e191c11da100c600f8019298602bc06a80b11d7e186c05a8ed323c23b1c35384b905ae035c0188ec3021e3af403c8219040902c605a8ed3016206e2158c55b216506e60878ebd0376086405a8ed305ae007c00c94c3015e035406b80311d86015403c800b0202009405b873722a21fe40dc91650cf63b1431694cc843301ac76580af004e41f20dcc10f1d7a06ec057806b1d96009c385907d00623b0c02a810f1d7a01e4005801f0032530c05780d501ae02dc8a882d702021e141be81b880d701ac76680b51da60b5c00f8019298602bc06a80d700623b0c02a810f1d7a01e4089800b0202009c30384c30b463afc0dd80b70e6e167c3c291510ff208641be862d0cf61c2c0dcd0b502e901ae05a8ed305ae007c00c94c3015e035406b80311d8601540878ebd00f2002c0808025097e06e438582b11d96181c2d18ebf037602dc39b859f22ca45443fc8ed11d8a238c035867a856302bc013844d03721c2c05a8ed3097e007c00c94c3015e035406b80311d8601540878ebd00f20444005853b21ca3b440e180b70fee16920dcc0b51da612fc00f8019298602bc06a80d700623b0c02a810f1d7a01e4088800b020206e476582b1029a43941f88ed10742070c8a688e2856306e476580b51da612fc23382d7003e0064a6180af01aa035c0188ec3021e3af4089800b0202009c22a860508de48f476841b9816a3b4c0188ec30c0e187a05ac2d7003e0064a6180af01aa00c4761810f0226044401382b10e5602d4766855f03721b9c324931f1d8a0df40a691390eba1f141b0455f8222044c39580b51d9a0ac4302855f0c3e3b2a395c2b1015e044c088810f004e4ebc34f86050abe3b2c30f8ecd043223dc2b487088c3f0b5c00f8019298602bc06a80d700623b0c0878ebd0016040425d846f1da2167c0dd861d9d7e168ea5a861a8b3f01e43c2837d295511be02a807903861e1405b837d22a20fc41d088e285630b5c00f8019298602bc06a80d700623b0c02a810f1d7a01e408981110016040401380250e161c5c3738ed103860ac476684bd24fe02dc39b87390efe45443fb913f0f96238c2d283a10a760d8415b8ec522ca44e4302837d0d3a0f9c35283f321fa0c7c76343618c5a17bc237931b08123b2a16bc0af0226044401382d710ae3b2a16bc01f298602bc0188ec329623b1c39783608563191c10c40af80623b0c15880af0b3e3b2a057c2b104de00c476180af05ae3b1425880c100aa043c75e80790016135426784d71da23b3476981c30e721f2c426949f06c309ec70342b180623b0c05782d71d8a12c402a810f1d7a01e400583611d96135426784d71da23b3476981c30c5e1ce43e582b086c3168c767801106c1168e05782d71d8a12c406080311d86043c75e800b003e13248e884cb1d963b4c768860703864592057c10f0226038c057459fa9623b1c13d94a91c0d0b5e0878ebd05ae070c0dd8ed11d7e135426591691d950b5e00882d7099e131c7658ecf06c303041b042d7821e3af403c800b096200c47618055016e454406081010022009416b82b70742238c76884d509963b2c767836188b652f216bcecd096201e400580550e721f2c31682b18962009c008846f08da101c24184391d91)))) (q (q (ReplayFast.packedGroup 6 0x3a8239fc28104f64082395cee31f8119de33b872b16751ce60259043087500de04382c31f460b247da402f805e00d401b8e6e8e6f414c22647358026009409b4731861647da0afce6f1ff2057c7d3472b88464a4a342c12d024e2f7a340c04b226519ee16482bf205119de21392928c932a8c090811f18a518ce07680a4897b011c8994469897a11a230fc049008a06d230ec29b2025186e6c088548bb3043483445a58c664aa41d145a386a6494c5d8459f8cc22b02244c4891d5d166607680430141157e82984508ab7521c62d455989c648b495544df8b5a4e9a26bc65b1c3d131e01482af056a0c249aa44c58cc24132261c0250022092a25fc66f26d23f5225dc1470b321522249c65d05520baa237c4e70d51115632f90a288131a04811438588664d32186d43723210bce33182ec85af0c5c1fe87ab0d550ac6013801502690ab6090812314ad0a9615281210246297a152caa7023e315a151c08509a249da150c2a11e8205a472442a182ba058c718427984f23e7c0b18e6484f305ac0b08e4a84e3436c2e2425b8bce4c9212cc55109aa2aba12bc0fd2171086633486a8842b0a6c1a783b70745081620f9402837b0cac2004175876e307a0acc06108c9051601585f7055a043e23b920a81cb0914099837881c7077c18b9009201618bc80240b18cb6198c04840af81e2027a045c663248901ae1ba837b0216010c0d680a10b1e04da02ac30f24f100fe0778045014642bc8b540398a9e44aa005c6990d42134c32a40098a823e3a003c0b1136500161508005007e381ca6b82d700aa3b1c0038ec305ae14ec00485531da10026179803f1c0e09e400284c1001206fc30e4009800a035c01f8e0708de000a003c005007e381c0038ecb02d61872003d4c3001205441c282d7000a03042ac90530015001600494c3000a3b2c003803909aa3b440e28ebb00d6054a01cc06b00723b3c0028ecb007e381c22e8f3080d7001c0028ecb00d63aec0e2929080d7001402ac5551d95001e01c8ecf007e381c45d806b1d8a01540028ecb00be043c0458ec305e600fc70380e500a2530c20580070e6601f476684cf24b1001e0358ec5000a3b2c02f94c324b21d7c01c8ecf00aa0014765803f1c0e043c0458ec304f2039426b84cf1da63b34353807d000e11443028204800f00fc7038051021e039402a808b1d860bcc0028ecb099e3b3403e87310e7a09e426a8ed124fe1dfc01c8ecf09ae3b4c353831f07e6034c0358ec5298602bc38583ef23360df41d083af04ae3af40038174815f043c0458ec305e6039401f8e0700a201540028ecb099e3b3403e87390f4a09e401c8ecf09ae3b4c35391730572034c0358ec50cf218b42a6946880d700e47678055000a3b2c087808b1d860bcc01f8e0704f2039402894c300f64594302845d1d92102c863919d089e3b3476980d30c5e22541f982a4807300e40028ecb0992017c01f8e07021e022c7618279298601ac92c8ec5015e1f1c3af80e3227102be0028ecb09920514302844f08063bf40578ecd1da6530c02f806b24b23b14317805508d6120c28191a10d7a056476881bf0bbe3afa0acc55b0bb2393a0a2c0af1d9a3b4c0028ecb0992530c02f92591d8a18bc0458ec300aa043c179803f1c0e09e43c0875d0eca1f143d286770d4a140c241846c80d7001476584c900aa017c087808b1d860bcc01f8e0704f20394a61814522ca01aa0a2c10f01163b0c17980e5015e3b3403e803f1c0e014402a87390f963b4c7ae877f000a3b2c2648279298618142278efd0806155475d815f04b23afa057c0051d96104c264805500be043c0458ec301ca530c92c8ec52166431c30282a30aaa51c475d81c51da1015602a8ebb09620014765805f007e381ca6194c11da602bc76884b7097a3b3c7669155218e057c3428454815f530476980051d96154430a927480ab0ac4002c00929860154059800480ab0024a6180af06fa514c057808b00a9038e1be800929860514a2940af82b206f4767803f1c0e043c0458ec305e609e407180391da61164764825b0eca1e9405787631d9a131c56484930c5a4822057c009298614ec0a380ae82b30024a61800585423fb400240e38c0e0562002c0050976130476680e31da100160de8ecf021e022c76182f301ca00140acc0391da5038e0de8ecf099600fc7038459042a52bc280408b86160174087803f1c0e530c0718ecf22aa3b340ac8ecb0506022a0acc0e31d9e0174a6184c901aa008c30c92168117038c767805d021e530c23381591da2132c4c480d51d8a00e4769862f0116132c01f8e07042a141a045c0391d8a039435286bd0116194c7608289118105660718ecf021e0024a6180391da6086417a8409097601f4072803f1c0e014400494c30e661edc138884b088a3aec1c3815884e30bd4072807d007e381c02887390f963d743bf94c3153a096617a85e122f20fcc18f86a50cd213fc241846a843309640e2945281c7038c138410f9d8e038c01f8e07021e0c3436182188373140c0dc90bc8927124c2814455a37a3afa186c30d1d9506ee17e932a821f3b2c0dd80d3021e11547f8830c88ab00fc70383ff1539085e35f8708821f034c06680c7007e381ca61826f05220a2c7608ec3042e3b4c98987650f76116c76791ad098e3b44766884b250a043c75d4217807e) (q (ReplayFast.packedGroup 6 0x31fc29d8c81023a31ac274820b18f21a648b0908f1af742e426580bd0b89082e6408c7f023a31ac274853b0c4e2bdc1ca8c1104161ff48508710841704742c28c6b0ba2076c55783cf0e121004060820a9983392c08e8c6b1902150c32f8d7b19822b0462a4e4f83261ffa725c11d18d6311c46988051af509c60e682709af72044311862918e631e457b85e71faa4dec5c28c471a23198488645439902150c3118c7918e6179c3148af7219a2184433880b100a3f549bd8b85188e198408e8c6b224e42bc52e499b83ce30da2a1cc7318c2150c4adc56118a9249620f938c8f4f098c10f454398fe04744fb8c6a845f13a45394193a82a31ca08ec7a7032631fc4ad8af7124a159462a8067023a08bc111839d186d0476640856318c21bc408e85950a861fbc43390cc8a8732042b18c610de2159462a850d023a16542a1854508ae43342b18c610aca315428688610fba0574294470d8cde1c324adcebb023a35ec313811d0b2a064c63f8c790886266c63949258bae0472490c6eb25391ea67038e0a8f4f16ac08e471b89b21a7a339c45717e116763759410823b158c630856518aa0474727859d032631fc64086f1106a20c43df90a105ae1c3a117c8350f7e08ba2cec19318fe158c630856518aa04747278c810b3a1abc35487bd0cde1f7463c91f50c4e311c57b858b062a39922cec6a905af19bc63c862715ee019c117ce4b08c9088ea108400828f1ba4639411d823a34420a1c14702861c6a08ecebd188e3aec2c586eb1c9e256c286811d14ba048429387df1b0e399208ec50d1c9e320437884dd0b16178c0ed819318fe248449281f5186e138427690b1170a31cc21383fd05ae1ea43d3867310161f7485086030bfa14a4866822f044617ac08e859d0e353af60c984e518fd393e2c0819318fe248c49385650fb21c642b18c550cce318475e8e4f255e311c27c83e507ae30441c98c369c9f158c63087190cce159462a8e4f0bc63af42b18c610aca315428686eb0fb2248c493940125fa29744e18139024237ac94e4ebd8aca31542b18c610e32199c3ec819318fe248c49384dd09ca178c62381db1c9e500497e8c3714ba048447487e50f5e0ff4732d0bd1709393e3d28c790dea110c63985e7084e2fc444485fc9c97109c6394d81899a01520c9c1931a23159462a41939a22064c3418c7908aa311c211856318c247d422187e10f8218a457b806708c1064e4ad8e4b1c9e064c6c08455188e108c375895b1c96393c0c98db714ba270c090920283271154623866118e6064c212856518aa1d740f6918c9c9730947258c371c9f393c2b28a5d18aa04e40908e651d77158c6304e658a1a160422a8c4708462974688932f170a0224970800503b64dcc2f14e4f88aa311c68881f5134a471c26e8af70ac615940338c6118aa108c8fa87e10f821192725c95b08aa311c1d9862318f231cc70fc6e90bce433c9bd4e07a05a17f26c3c3c510a936061d38c54838f071c4b147d18b161f426bdc5ab190134462b1862318c2159462a850d0b2a31e488e87e90fba382c6394bf18bce18225e5cb85076e0f14612809114b92f1e2898ab110812ec621a843b008e430a5d7c22d12391e362ff878d111d2b2626694d0822b0d6c08a89ae8c1717b433a860a954f16f47bf4aa3a7ce11f406a8a9d8b764e9a25fc315097d2a6ea368388941311dc9b18521026e012c02188de9337179c7ef9149120926263358bf12599189631286a892cb19bc12d48e38a6e1ce2161c5e121c100de01b82c31db522ee07c8200912b012c29b90e90275223e1a683b506e121360bf888e90970e2441bc30b00e51fee14b826d861609b23fcc1d107dd1f2e0fe8f368f8f196c85747bb8b72146490e4789900e241231fc22d10161e2431f473f821e1b84a1547138b2206da35ac249049a19848cb44878966121c2364227861e076438b85870366089c3fc4509884e10946bd42278ff61eec0ec87170b0e06cc3e581b7021205b404084d90cce16541e385710ae614243e38709249e1ad4373834907060e041ae83530ada100419b80f501fa504c30a884b0e26092408d87391176089c57c8ae116ce19dc4264227844e0e6c5c34227844e312463a842504521cfc7834227844e0f041b88787214245ec38a83a50de23442389c24906220f1c3898739106e19dc5718afb16d22136116815e906f20dc4198964906f202c3ce884d1a0e34845f78bae8e2720dc38945098b0e43ec0ec87170b0e06cc3e581b702120f1c2d385730ae21fec3dd816d010213643338595218a517c18e861525664eac1a4835d1096046ca1e93e311be13fc07f83372826142444a88bb99060e6c5b848958e262184433880b0f12201444a88d318922f2c6c6822d07820dc244acd8716be37145f78bea8a132254389850912c922564b2883310761e74402884d1a0e234c68c484d874a27141db8b88909704bc29b8bc68ff71f2c05d85870e2e1c243e393490c4e197490084008ff305fc1f847cb861e076438b8587036605fc1f647c78e2e13648629251275d1ad65ef831d007a1acc35a80fe8f77266c83947b78a2611dc9b185388f57185ca1247a58b6a1e1634a87188f031bd43f388151fb11d963b28a37076628d23b2c3bd076e29e23b1c3c5077e2eda3afc05f27451d7637592028e7f1cfc3a1cea3090e) (ReplayFast.packedGroup 6 0x17dc10f4ec9881630942274ec38d163c02760ca97023e30e275fc1cb23a53aee03f82e49c9f4f44554811f18b104660a68118824b30a454381251a1937be11c824100553606850927c98d7495c880818498c331ac6304c8199022cc41cd8c3899030e741cc8af895730a2c4d982e486270c4c6ac81df157131fe97f857698f314ac95b888e98e7315488445a7a7aa169c4d785e298d70e741cc8af298c330cc1cd8b2a98ab154c2778194988f05b49104c378cfa5062542c6e5299d284650883b507862a12612c5c124c130461e183b9183929f6088815494af29f46088a5683a7074c2be4c1194fa0ee460f4bcb876a1c825cdc0fb1b01182e377860a83271f1c0c94b8588e6525a57bc0dd28a12b260e691fc8ce3009433847b9890a1ee254ac0fd15912976331910c93b70ae476e49c38b1e2e6a4e0c581292526ae38b945e93370ccca164979860226aa4adc4d312f1249e33093b89247162c981474b8b061d2a2ccc1a70b31234e03b8ee8919b008c93646df8dd61b7a047c0dd011d219e28c93e690bf0d7c9cf483f8cb24e12415c6fb107d1d1e1df87468ce3004486942bd8dfa0af20c8c3670321157e008885e8ab30d7479344158816105429c45438092444a01fc2dd007d14fe16185e1269a159a273c6e30abd0fe6185826a862707840f38a9483c71bfc76a4165900a17320a3c3130ce21aaa08ecbf72129024e0498147138604745e581651d7a31fa0b2c093186e051c1d98c25138604746358193188e139c0b28c550b2231cc21292b51056119c35783f90ab105960b2811d0126051c4e18c37076630940c98c47084631ac89d8c61138231cc233919913ed05960498c37028e0ecc61289c3023a31ac640816518aa13a42c3817f03c6311c9148423242631843bd85190b2a150c5568ec083c704740498c37028e0ecc61281931385059608e8c6b09d2051c6408165023a31ac2e587fd21421c444334165812630dc1d98c251386165446641418282174a0a3c11d18d6059462384e3028d05662cb9110828f0594623814718aa0564375811d18d6024c7888c3682b3108c08e8c6b012630dc36a8973230e149423387dd0ffe234c2e9859503c61f3452e414782ca311c08e8c6b012630dc0ac8c7f09ce13fc0a381e71bfa14fc0fe414782ca311c08e8c6b012630dc0a3924c90cf158463047d58cc2415a29fcc7309c61ba421288510ab225cc23392b482cb04740b2819312e631cc3748c6b012630dc29f8a7b18fd14fe0b2853f18aa197c82b453f98e6109c08e8165032625cc105c6e910862cfc40786d90bf9064e858809082cb056463f8093186e04746358a5d03c613a42e9880307d6161485e886682b3024c61b839d1d910506923880281ff421c34e409382ca31840498c81023a31ac2cb8ebb18fe03fc62384e70b961ffc40187fd10160fac850928918f2189c57b8c730d5e109413e860281ff0594630809319020474635859702b2276c0a0858502ca31840498c810de20474635859704163aec63f856709d21d2c23880ff02c2058c0ae901d1d6a45747c741598b0a0594630809319021bc408e8c6b0b2e082c75d8c7f0a1615dc2bc847108e6073c22684e901fe3f3429f908c81ff141c07b80fb04f1024e7658193188e0f4c608816518c20524a1183cd184a04746358ebb18fe139c04984ff14ba37bc4eb40938b0e04746358ebb18fe064c62384e71246249c27f87d518e61094415846f0d5e199c18887190b2a16f446993f91002024c0f887bf02b203fa415c425023a31ac273883310761ec48278805105631542e584670a2650723eacebb023a064c27f8c7f07a630446358c4709ce05946308b8517961f5441994230e4205246f747d59d7631fc49189270d5e1aa418a866715ee1c642de822327f1064e08e8c6b1d7631fc3ea859503261ffc89447d582ca04742c2899b07a60f346088c250faa1e74417816d12c6159a3eac7190cce04746358ebb18fe20cc76842d78e4213a43ff92b126a6172a111c33727c9059616b8a5d0446158462a81651d8631ca0b2c11d18d63aec63f84e90b261f543de87ff08ca174c0b28709133602c44b9875c8fab413c639422384461f54623811d18d63aec63f84e705ae297449189270b2a17042e5880307d61abc18893e527f11f56623811d18d63aec63f84e7044616542a185cb0d9a1ffc4058ebe8447311c08e8c6b1d7631fc27382d714ba4d84233856118aa108c41585590faa076c41d822285af256c16b8c811d96393a4adc2d71902061c1e6895e85af3aec63f8ecf023a31ac766880109d21efc16b895a9c9f393c7664ed189d21aa2767c11d18d63aec63f8ecd0ffe200c1f5846f188e1bec0c9c5851336064a766c11d18d6078475d909118fd3aee75d8c729d970f344b94ebb9d763b263148af69d773aec1ca83c718213aee3118c7912e63aec7638e1f188d3b1e32f910c9d8b138c7324ec3884e256a760c6f318213afe9bd8c729d7b19844e446c7841e1b1a75dc11d17963aec2cf8c548d6b198419986b527713aee639811d17961984213862318f2179c2fe88110fc614ac09089c914b939969bd84252719392e337862499831f04401499b823a42f45e54867a1322e122a1c11d18d632048668867100a173408e8c6b1336082e6608c7f0a8604746358c810416311c27391108417))) (q (ReplayFast.packedGroup 6 0x347594255801a0d8a0ffc00d047624cc2fa8ee2819b4f0488440cba4f611ba064c5d324f6426205dc5852391017e1ff833c80bb0034096937e80b739740b381611c56390c02cc10702a500769ce8152803717bc32e86570a0a188200cc7431c290036006805d00be03240ff801b00b20064998837b06ea43542b286e320be26dc2c681f513be007431386210e2e3cc42f1401d80b2006c0ff80190aca0dec97d800d20be07d4773801900360dec02c8565136e14fc35f90d52662033406580c90176175429e85028033016400c800d0aca04ec45f800d00b200642b2813b03fe00740fa85e110e210ec4a9405980b2006c1ba82550b2a43544c0837b0ace04c448d4059819a02ec00e8019001a016431485071106158409d843b1d3d016612a85951132220a00dc01b093201642b18943072a22c42b292fb1fc10166464801b0932016412a85950ace017c02d88fa8a7b3ecc31840598a7a032405d805b00b215844a28943072a3bdc45881fb0c5204c44e9890b89d20a8247dc5190ab9232600d84991192158c2b0800d003204ec97d80cd017624a42838e9e919324c44854499a662232424c894b121d1266998825511f6220a00dc9150036032405d8565128a1264887813103f63bda24cc01b0aca09542ca891512361644453870909324e8248dc2550b2a032400c8aac922b232400dc01b0a76159a00dc91b25f63f8406680bb001a006c12581b91dce24540ff8019001a07d409b815d12a53f860ff8291080226dc2f08e9f92a6057448a494b83fe00346db858d03ea459c92f93331409243e97d800d003204ec06680bb003621c44a98e9f1296243c0dc824e9fb3116482a4bfd8bda2ff27d7ca05036d3bde45f85371dcf3f6402f80592642245422b845d29313a7e06480bb0bc207ea4a2c945238a4f8272cc65b2145245602f805b00b24d046e889151f892ab60c28962936f07fc00c800d22ce04da47dc59511f526562138ef692a7017c02c89531f123e1422c8e30930f23449a9846e920b24141bc4983850209ec813498180be016c99a497fa4a202424a7c65d0ca1252e006801b049924fe22c9014927306a482d492984aa16544418629113323ec44c491b8c5207fc006801b04964cbc2ee905a85a70a6c169491588ba39123d4c4270bce1ea2487d1c703fd241e2c19234920b1b9429c490183ce1742179c09d05e523ee02f805d00b64dd42ae48a782624ed4773489f8dd64bc20ffc1ff113e4cc402d805d26ea243c5568fe307120d2445385630aca4c9c31388fb0732246a47dc3991216245447d89070a1a1bd437485e70dfe109c55e48d98bce110c2fe88891209227e44f86290c4e23644a789290ac615944a18443120124a606680c90176141c4db932c9203252c02f805b00b20074006843b127e109c74f81631f7d23661c981fe919315942b08882913f07fc1c9889e8a7f00640068db7026d07fe0ff89011192261c0ff8901019a017402d801d003200349ba88a70ac6159409d89810876048c45f89530a7e24a2453c05f00b6220c935825483ff07fc4539331072a24e243cc2771cd907fe4ca8faf12fe260c05d80cb047e0d0c46c8987019a017c02c801d001a02ac0ff8fd9084e26040988879013e3f847f881631cbe396c7068457057e4c8472c8507268a196c84e4ff180be016c02c8fed9c7211647cc4fe183c2159429e4fd980b601647e6d4a31323390c4acc1611cb907fe00e89951f5e02ac4bf8987047e236406480bb22f207e43cd81ff0262129c257898108ce196c4c881ed12b23a627d7c0cb0192443c88c83e6932b260c06580bb00ba016414b83431b12260c05d80cb068625fc3318fae92ff261c4c18995019a02ec02f805b00b20074006897f0a0610e421284e525de37427d7d1c51f5d256614d8958931b160492849839f9a158c4c1805f00b2007400685650c4618a44c0843b130e26344538067084e110c74f4fcd80be017402d82550b2a18a4453839512724cc49ba855d11053f260f88fe09f831ba47f54de79bce2e041e28a58948f291c1e18b869f77013406f4f5f8c9e195418494569e070c1c5424ef981a618c277bc6ff21a1341627184e91a0919b61a7834d1815138633684e10d51001e00382e4831f3eeca42418d831e3be20c4c189031a062c7af4189800a06247814ee598a2108c621418f9dee063c0c48ee49f6b03cc2004fa78efa0b327d1c3b517493c6604480048c631c641f842f98c6241ec17c905c8c630bc417a906a80fb030c50783ec80f719ac318407780f601dc03e8f189f3f4b9c9f54ee38dce3b86290851f00551cae771872b1dc2122c7e44f779eee034c7694f8fa4464db27bfcf7f07760f0c5444f7f98560efc5284f7b884a4e0a7bcc4fd0d893d7663a83991ac53d3615491d49b1308fc1bd42ab8556373203cc079233d0eb60e883ad24ad35de6bb84271b113cc636180fd240213340dc4f2799aa110c6634f0da05e3c3415f90388ec33bf422790c70ca61c1c3b04f1f80b200f4a354a35876a28d20c8c19115f62e26114822b17113ba676d8ee89dfb17d423f86569dd33dc47bd86a71ef13b7637086410af93b6e7a680049dab16042d4857a9da703f42834ed18dca145428b8933236d3b3e2158a3925d51cb6255872d09493b36875895708bd3b2e2f3937a8bef0a9c2fb93e8843f) (q (ReplayFast.packedGroup 6 0x47cc61383b7170d36c66d89089187136c61d983bb184d342e8dd8cf7076a30ca38dd3ff0121066e9f8871b03352dd605e904a842b36c45ec82151a152936916834785ba0d1a518cb7514620edc5264fd383c2174a7a3c4cb1cd713343184997a0320f0c1dd8a9286970d2c64945c38b861c624b6c99712d906060c0857c91e717b4479456da90215b242ecf4710ba39ac7e952ef8dfe1bf458e456d9dc602f40f8856ca5db2a742dc91d2a49f493c51083bd1431290e9768a43077a2a4a976c3bf078a2eea96bd2d707860f0450c52d794360f1456552b7875a074495ac13f06ed4abe1db8cf492df4eec4b752a7a54e0edc1da8b72a54f2e2c1e08c00a53b4a44121823b25094a4e0ea81d90ab94a461ba837b025a3d3a5d4cba918420edc5c052859e9e01741bb49dba94a276c9eb8b768b5b07bc2d647f986aa43543fc90e6a4ff0dd41bb8cff898633fa805c35720152dd61e283b916e949e637d86fd19d931fe2c08c7e864b0c94173520388461d728fed1fd240549de07682e8a29b16548a651c58cc64712936d26d077a0eec5c3526d977e0f0461c526b9e9e496688983768a2314442c185770afa45cc2dd9256a4ab05e42d591d2a4a74fc41f852138dfe1bf46924a47948e484c1e28a5ea49f0f141df8ad0a48f16040e95245878a0f04526524188463632392c7251a3d2ea61da83c117513ec62d5940d0b023b847d8857698ff1b842d58c7f281948f686e8136a46b0ed4589522d808a01240db4cfb8dfe1bf467d52298dc6212a910c74125fe506290bc5b10bc51d062dc8740a4270d9c1e08a46a4130cac8b3520397060edc1e28c230122296a8fec3c1076a0f0c5d580911485377e37d86fd1bbd47ce1e083b5148e02445d651e1819e02f41a051d18b0216b62d685e2a39b0a1c9728650a3831bfc6864ab783be2ada192c32505d113ce27d84f301a946f687c90dca3770ecc1dd8c20a36f1bfc59f51ad877a0ecc1dd8bab2116308a8d5c3bb1e1d46961a994a722ab43e493447658eca45541dc83c517414686014919f802a092a051c0110145442e37f910a89a3258c2689198a09707ac2c3817920952a7628c8a9c843b08743295187a30e0f041da8acea337241ca248962a333144c2c1919783a604242be518da8724592892c5190b7644928c3cae7076e2b2a8c0c0bd26f9011e02381b6a2e7144c3734ff99c863fe28b5c3b3183545a61f180d4974f0ef45d348cd802a23328b2c38906a6054c0838376a22704cc88944bd81aa16048f944ab894a12f42555155877e1d928a8d1bf238d3c161df8f04a29b119c3a54ab18a262ac289fc1d901a944c637d91e2a22704ac015459d8a1a16724e0c5a90aee27044d2847908fa489a888c6970d2a0352558cab122bd44361df83c31865442e37e8d1c90bf217c9d951039266464287ecc550ab9439628d8be0a1af07dc19b8400a1a70d541ba824321ce443c867c109026d42d60e5913103f5428e23f864e921f19ac487509b8d1a1a3c06a509984360ad2847c6e9254d42368298856920b16fc482507d8676442a4bfc7d50b2225fa83dc11f0f1941ce19b832701a924160e889628a7314e448285170a2a091411e802aa0d716e4639432d86420cb406a50698bc651348e9505d8c2e183c96f41c98392055a806ce0f02c600da70cc33d0cad121639581630033006480684850916386282ac3b5271d41361e992d71fc140be2e08784a05303f48b350279fc6459a811c34505c9408623b92b481ff1c643ec80ff0e95407638c87d9203a474a4a2c1d50ab9127e06180cf01a207440e589452012127ca31501d81a21a72805c73506f13b8ea408fe0814b03bc052400d801a3b8a770c00d1dc13e7e0068f9e8a8700342a14ed1801a3b426f7c00d1bdd2a8e0068aa2973700345cd42a3801a0a8a2ecc00d0bb1402600692fc97bf00345ef4be1801a2f82342c00d0d09168e00685a2881300342045005801a4552074c00d01d1015600680548d0f00343434ff9801a4e927f8c00d28b93f8e00694129fc300349fc4fb3801a5002433c00d10cd3e9e00693be9df7003477d4f4f801a4de227cc00d09f13cfe006933c8adb00342b64933801a24ca77bc00d2205233600688cc91bb003446e4335801a0cd2773c00d1e9d3b5e00691cc9dab003479f4727801a1c9a759c00d20e53a7e00691ac9cbb003487e40d5801a0352015c00d0055390e006909a9be73e047c385411e752ec62fa92e683db42f43e381ec955b16aca148ed70af5254e2dc895293cf472c2bf49d98cfa1c624e9c67d2819250e9688942936f11dc2bd4987845a1e324c0c29b0b49254e28c83d707a61c642c38f5713b21c240a8863d239615724a5d08727f502b600689a5015a459a4a2c00d01a2513497e4943801a16142d587d912460f5c9fc84f9210e3b544d280d8926310ac91d89298ffe20cc4c3491b801a248c4d284f127f123ee47d92be922b198c04e82ea921f0fac4f386aa91f73e9c40948c9801a0f5c9fc941327c922fe0ea91d2916317bc345865691330ecc7e04145886210cc0a248838b064942438cbb121d91e2e2c28477021e51542bd4743801a3b846f9802a8c8b16042d586e10aee191ca06453f8f9a2724322878a8a7b144c38c89630e96191c1d686e6828b003421c942b0306051224cc33d0dcd0d8e1cc8092867b) (ReplayFast.packedGroup 6 0x4f442ed81550c55407e141828104f6407a8c6c0db20b317842004ea99ce239d422b8e6e82ab055482c8ea89cff39fc7415059a1aa0dd48c885670dc61b949989051861e494a754c37b20be00548c8856706ea1b8c37290d50bb6270ea378e010f4a45d20aac5db1d52159c0aa840103ee270c753d18d24fe1b94371835506e641424e1c1550ace10042eb85dd1386443c1bb92b71d4d270e2b384010bae17741228fd7026d05562ed8ea920b20ffc4e184c3231a49fc0aa83731e6d270e1ff860f048a4dfc1b989c2a6ff48f41bb5059860241649bf919f868249fc06086e306ae467c70049c393863cda9bfc2df266f479c2b35059a25e184c88c90dd26493b7e76f92be9cff39f422b8e7e894312840754fd9818e3f62828d12f01be21bc00a8fd900aa38027ecd1750d2a1c6426a94769d53176c3154e81a75e159a70dc27b1c2f385c22e845b20a1385e7ec90589c2b385470d84571c2d39e674a84571d2d389e73c8e8088d30dec01e905e880f3aa4756840708d1176e2b3937f21a6389c2ed85e10baa100495b829106ea3a9e37285789c8f391c750c16106fe395a71fce8b1d4e18bc7504e278ace435c71388530ace389c39a86271c7e0c3402493370ff54fa60b18e0d1ba14cde9bf90d307fe4cdc33291e692b325646e853378b16178c0ec85ab13bd383622e93369c1338240b08e0c9c7f04dc1ac810d2201389e2b3937f21a60ddc1bd86e506b20a4420085dd0bae26bc2bc4af7a7d2389c0ae8e3f15ee39029fac16902c6512a9f8c04b009a0dea9f5c16902c6512c1504e279c4e2bdc71453e99c12057400244b588ae12d46e8930d1d493ade85a84009d5f3adc757862f1d1d4f9e274930881b703f406d53e1a65619929ebd0b7217e04cc1bd53d58cd61892995c53708624caa9e8d17f23060dea4a0c0d30182436c4a053bf8c2651da24bc51710f643548878243047604ac29a853725e61c24332849708e615dc2539181013d4e365078355221e17c49c6518da3220d4c1e8918ca777464411d9164a4b31b8c20e45f18dc617c492c53b9a2c249d438c53b583720d029d7c5dd0e114ea62728e64a74b019c4ab53a382424e82556c58115594e862138a3925b94e7e3788f22a2eb034c8ba4aaf83b22abc06983f0a6134c2435749ab935651da541c6e91505080e1ba83770092080a77cc3030d39044e85c850702263be29c3c427270e382a4abc4e512ad4e7602580ab004e04da9ccd0db200d45961a9830d2322092c1e8828922c935ee918841c892f125c6bd874aa71b14c43735317a62e0dea59fc6eb1086203c21385fd0db22cfa9c2c4e913ad4d4e365935313ed4dfe1958d8927fe08fc8a7905ea6e313949b8537d880247844ef537988463b329b9c5e71d9d255e211812108ca255c295537188464db62218ecca6d30f942c083dd0b5650349fd84d309022ab49b1c02703094b3e4058821259a4b3c66653278a264c9c206857c85fb0bcc48a82fd299d4d363a0937108e64d260be802aa46b48d457452eda2764bb29a0c08300fe02e4062834505d14ad6041807f05d54abe2c28740988f05c495a4ba7a55e0ecc5d348efa7ea311c477533d883e241a999c0b9018a0d0a998d3050dcd4cb63359300957b1bf42f48abca55f4abc5db532b870a0dda993c5132752258a990c0911a1128fe1de8a3ea5f71604997529ba5f60dda102c20520ed2aee0ef8aba8eeb01c48c2917f0ee949161d983bd159d3eee83b81311f76229a8dcc0672535236e46d91b904522dda8dec121147135e66d58ecb1af142ae8de813699e72ecc6a28d410c3a33ca84bc4e9043141f62748d828c6f107c31b417785ce0bb484b942e82af05540ab811102ed2aee54b81e7157519ce99081df21563552047c6690ce6086201ac035011d105e6128416870b1b941c245ad8b0216b2826c65f20f920f6376883c9d930f3482641ed8b2607b24a1c3cd128518fe7648d3483d30f0431f40e781ce07a2781c3b724893b4646b8ed09dbb1c1c76e4b858dfa024a564c585170929f607d8ac88ce3009c33843ab87563c0a4e1c38314f9145628a89c2828706a429a813880a7014c0a1461b8dd2186a504c58514114c7e187931ea64b0d4ca53408f84fa023a551c51915451ede2c287b683d306fc0f44bfd8dea2ff231bc9150c6e1272990ca9103ce2ad298dc55f07114c5e025905e9367509ca02815490f7362409993ff065626cc43d4ba5974a2ecc1db8cf2974b0ef41d98ba4a6271d8c5474bb5976a0f1454652fd8cc20e9a8d3c663012e51e28a7c043007a2ae414b487b8656362411f9077026621ec55c914f01412a1637192fd1e9d26ce11f91a7136621eea05823f052e461485f887b017e2a12801c6e30dca1074801862089a3466424080d1027e1342982c6e5075a50a234ac6951fc14c0e2138ca8a4b317cc92c4205840a229a10ac215198501f6062807ca5fb1124310426186a609841c4814d071624ca97dc6e513860e12979d11312660dea978c4e901910e161ab9113070a3d3a8f9c861137146ee2d58ebf27ed145e37285170a2a09528d5caf9076a2c7a844c3b70782309a79acf3507820eec568507f8b823f82825c1f50b1a41fc7584fa39f462dec1db8c1a9f470f047d14f0f87760ed467c43a9a3560ea4787496b92d62dec1de8c2c97732ee49cc50198122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e401788830a0514e69f88085081a49aa28bd44d1c31140e28193f10a7201e4017947b288a10f428b901b1f4e511429b8533221e074a281c539005e01e4313850323220dd486a837b110e1b943718357026614d493592731f724f144e185dba19233fa281c079005e51ec29c8627047e090c11d82910a0601ac7218401136649ac2fa856509fe436c373845306e60f249f5815d12760a8229cc02f00f214e41bd85db0a6a49422edc539005e01e41bd813306ea0d5c37186e521aa4644a3785370a6a3ee4384862b00d649ac2ed90c90c2a513c32b45db8dc61b9420e863d0c4114e603c802f110614e42ed8079005e18ac89785ef271a15948d089411c021a2c2f8d0b526f9176e03c802f0b331974560453980f200bc281d1190a6a14c48658fb922c911e623c80d4896b391c0b1816b1f363e543178fa0892f0dfc1e4cdd11c1a125a15ac6bf158108d60e181c51c6d01ae507886e805f00bc2b28078805f01ac03c83c923220dd486a837b06ae21bc099926b005e10348cc402f87920dd411a806b21aa0d5c15a802e84d31214580402f80f20dec09983751186029c1ab919121aa21bc93584030dc61b944d9852307e60d9c29a86290c461c248be82690d7e3a6c20e846703de00bc9f48e0f15a62b644818adc885f4d0c25a8958846b0f2403c837b00d614d438485030cc900be70b93e91d5238541398207005e08d43ab87590f321ecc1cf837f1ba23924245842e8a070f2403c90d506ea0d5c1bd813300d646444378ac924d512d60b08497a67e3912234c6bd092d0f261e4862908d1125e361935f0bbe1002234c06b178e01e21e4c3c9048608ec148807900d610040e581fb017249ac9dd8469079a2b04564866488d301e40e581fb0172125c85a43c9879218aa205c0b9018a0d021e4c06b00f2189c5e341ef9c2e09dc70d8e9720ea115c74a406b80f221ec0f7899b0c5601e40f7837b06ea01ac33183c9080216641d582e4879307bc1ba8357232201e443d918906620c8c1bd81330dc6266c29b83c9010a432493586210d2a400a1e4c1ef00f20dec86a91988673386c754406b86ea0d5c86a93f300d60eac173406b86f604cc198949100d642f20f7c07906724bf403c81ef10f618aa19cc1ef047a01e443d862b06130ccc330905b03964dfc86d81fb1dce03ec17486c523b64daa0f7c0790aca07bc03c823d048a0214935840d067201e411e8245010a49ac20683090802072c38384688673241c16f900083df091411e807903de0ce4956866120b6390c1d381cb0cc24dfc86d81fb1dce03ec17486c507564aca19cc1ef07920ce4331807910f6091411e843d1c8610e42058401039617c429b910f1356466a19cc079074e0ce21e4c1ef00f20f243838401039611a403c84010bae1d2a234c245047a07ec05c85f10a72390c1b986e6879301e41d381ef067308f4184c07908024dfc86d81cb1dce0ba49c693b683df01e416f8ac080f301e4234925300f1055677d90f10cae0154200407983de055403c86591d02471a03cc33903de01e48c8900b24e501e60f78155048608ec11f807901bb10d421d840d0cb64d5401385f50caa0c24a014079a842140c0f7823f277601e474d845106aa414a03cc339080207bc11f82431d0205542b38e59014e08ec2ee85d703964eec136888721ae176c13783f30ea6385c31d82ef060e0c3c1e48c4727d2234c70a8ea51c2603749fd8641247a2bdc150877f0e3e12dc03c930d096a3e4231dc63b0c8218f491e910f0c6118ee06a84db0c761a4491e9059a21e0fc2281c50306724162a10c62703dd41b632e906ca8070abc09b910e8a070ce49cc8400867307bc0aa8339066e0cac1939403232243542b38e590a063b2434883d70b6a18c2a01c29103dd140e8ba83f10a0616b2939c6270ff53a9e21a8fa72415386628184cd200a031c70c4cffa4ea195a4e1c47f083907be9e881ee83ef1944371927e83df33fc4e1900b03de055432c905b08020dd486a86b9278a07da4e1c9c319ff50b40f749c383de055432c905b08021ae467f910f06ee49cc0fbc6e30ca107be753919102aa0dd486a837b0ace1b94371905f001e0054315940303ee07bc84d89c2a8073a9c0aa862b06f6417c00a856706ea1b8c37290d52322100418089c31e621a2c2d683f0a69709cc7424ea79d4e05541aa910f009204dc084947d0761002e00586509d4b3a949a58eaca6074c0c657533786120aba8cfc6510ca6021419e4ea7a33e055431585670bba07dc7dc8ea6a33f100418085db02aa4cdca01937d225e18ac345919ea66f091431585ef247a3cda8a8d15d06f505568a881550ace17740f785d7284a0dd28f2cadb15be28649d18ad482ab055420086bf266d266e4cd83ab06e945460aa942122a2460a2efc5df23c95086a108155285b159c31485dd03de175c997927f284b1b940b88578a84350842ed8f36a84305548e3837320b649faa0ed0532165504e0248840a8230bdc17d8e929d374ee48ba84529cff0f543434e139d2a3a6c74b8e9d1c26122c3038d769c2f385c73f5403a2320c3439a824a93c3278421d5401809a10d421d90a513c14ffe0138015026d4fe682f837aa6ff02fc06781faa68b19a43554f21941e0d540064f159e2a3c843178f24a5434d1427c8664a4a746fc95045db93660d4c10141558bb6) (ReplayFast.packedGroup 6 0x1ac94890d5005e07dc17f862b150a11244a141f7816600bc0359291064e0cdc0fb842f8826219a1d6c425084e35ca0fbc0b306ea00bc03590d506f60cdc19386e503ee07ac8e780d50b6e15721bfcda70e4a3762169cce119d64e8466142ab9b8a0aac68b8beb05a637320fbd1f10aba076483f8322816702cc2b1802e82034fa421740b3805e1584059919122320c341a98100816702cc763802f0ac202cc0fb80bb0b0a297431590d320d6315488485bb216a0c8e4ef840083ef00bc0598a5d03ed0c761ca8c8c83ef189c2b0927f0dca1b8c1ac835506ae17c41eb90f102a207dc29c85510c2a1c620fbc65b0d1607da184c4fb01da129a134d2931cb9066e3cc8ed2816700bc059919122320c341a98561020348f410183890512184c89640b3861202cc080819b0c5600bc2a88611089218541aa8719216a0d54200937d13be09140618f4e83370c240598101005e15442aa856109fe0fcc1378627052208fc1218289086a431c200882721b64dfc0e5844f004e100c829813706aa0eb493886310d3a18b401982a1090a12cc23587c90e3e2bdc22e816902c63cea080c02f0aa215542b090d506f6417c00a935b0e3245d422786270c323adc1ff8100820b2454140827b20490406017856106f6417c021931709fe04040338915072a38244c8848b2605040627f86770936528c75140b3805e158418484ff033602cc89781010802436c9bf81cb03f621ec773810507e2443c024940f247a04dc18e8027098618ac3d184810297385c1e481ef06fe09a2082c02f0612066c05981010802072c43d912f0ac213fc21a8e17079207bc1bf8b0f160e2c249a98b02820300bc2b0810106aa443c024813702123e3c2614101a25e00bc2b0810106460cc412284350c561464082855d0b7216ec4ef41058a324f0494f855304062a142bf8f4f0d2a11fc8014101805e18ac8978561098649fc37286e30c42480494980f902a224ea059c19b005e158418484ff0a760fcc1b3826f052208fc1218289086a100441381cb10f6140c1aa910f21a648f409b862d020204241d8864d1c2e0f241bf839f0f2a1e4c3e2873b020a052c9f484851ca602cc2364503839621ec9bf802f0a760fcc1b39271256e385c1e493e906fe0e7c3c9873b0eb6041489c8e50833700bc18485c1033618aa181ce17079207bc281837f1599066e1ba86e30dca0dec86a9477033610048e787172169066e1bd856120be010c007837506b21b9486a830312860cc434a917503363f8c32e82eb0b76256c4a04943a4024a4c07c914712774df438bc7170ab917062b0837b20be005400783750dc61b9480590d50c4e49cc193833706560abc49d8fe107ae17048a3855c927745d406a893b090216ec4a0c55d278215fa49dc00b0e0e16ec87e49159cea09cc741490388b240fa234c0b901863f2a184c02f0ac2188c314830906a64c94101851d10950c2601786290c4615841848333067649fc03586e506b20d54771917508d200548d0932888d339742279292861300bc2b0843508d218a4311840121b64dfc0e58ee704d621ec481837b221e0ddc1f886e506ae2454227855123421c6433e8308922b157470b83c90e2e0dfc0f786c5149209a48d088f69207188c017862908024dfc0e590db1dce11a42b089150dc6240ca50923c922b1cd41ba927f00920c243308a4905d248f433e8fa9263d240e0e5887b005e1b941aa855d0b720fc2441cbdf0c411d7e9f8875e90f7473ca0281508b6716348ff85b313491ece29b940e85ff0bfc0e0479981a603041a045b38b6616bc72e407980f227d2308c6111db11dfe02689e08bc717bc3bb418b9c9a27d422c8eeb000a178c0c58f4a8eef3c74872802a8eb326f47c284591f111d5e26084b71d551af622e845b20e1190649d8e308c773e2c9328f828bc73d6422c8f5a8a7326ac2ae45039c1e140c22e845b20e2418413f903a8a07383c83a82db04fe3c3224dc49b09c613a45a0449b96be139459c42dda37e4542056d19121aa0fc2017c02f015a164c1a3856703ea459c16e9119221e14e40d842dd805e140c05683470ace04b424d91670602178c16e80ef05220d0224fc1d9093d178e0178503015a0d1c2b3812d0936459c2c9830106e64af40fa81b303a213e485285e3052244cca09856f094d126e8b38301257a07d42c991c923224a4486a837500524edc37286e3122a36dc29c90f703660d043bb84a30936189c6bd85e28a7307444a189de868f235c0aad32b114d02b60178155015a459c2c681f506f6293475840ad805e05548b392bd0a06049c09680ad23220d4c1a382910a722f7c31540ad805e04b4093815522ce163495e8503015a0dcc1a3870905be199419e8539a2ce0a448b3858d03ea06cc38486e705be46342b885e2815b459c95e81f521aa36dc502946303a2277ca0685ab0159055601785030ace506c46b85910262229c83b8ff506ee14bc80d86e30a721c2431d81f10e9619046c4829127c205545538aae8c8316440988377114e4fc446b875f0dc63eec3158fb9135518ee2c881310e12229c9f88faf0801140e281802f0c761c0421a463b8c5e235c83b932b0c524cbc55f462f8b22164c21a45038a0600bc4538567042f085c8b345038b0e00ba13ac8c3087101e60c6827510b900be03c802f27ae4f4419b8fb4805f)) (q (ReplayFast.packedGroup 6 0xf400a802f21aa0dd41ab86e3021607f412580bd018205445048627089e13fc080424b83fa282412584ff0c4e0984069844f020109861a19482849705449e0920d019e065415783430e0e0a5c00586170ca108461ba837b21aa0d5c1089112842b3a740b18fbc842311fc8cc41f78d220b020f5c5b928323b84a4d847f0c8e3d3c37341c38dc6037c7a741b5899e195a0b2c6e52525052e77e90c50e8505063778e4a82273a1c7cf40df88ea482a059d0f30af102b654e847910cd023637f8d2080c714344b84045a16e42fc01e837a80670b94176865d299d00be019802f051e0b742004033805e0dec8ae8401005e486c1bd402f805e02cc0228033079e0f448b392bd06a646446db85b305be02b494e90d725ce03542fa85af25422692019c0b3008a4464019806312724cba031c033008a44640178353061a4644314808c8067011488c811b2322088401780b328360d4c1868033211644cc03180850172031c24e81b90c5625a406f83530c22021403f81130c264eac9b7850b090a269c4cc89931341044e06380c5010a01fc041838903de386c1e9855307fe006475293430d3e26744d385c91d5d037e45588bd118222044574063808a0d4c01780b30066422c089838b0c5500ce0229119005e02cca0d8353061a46441be83f306ce44cc03180810042020c011807f010a02e4063824b0a0e09bc25382910512037c20081a90e12199431680331c2e0e7c3ca87930f8a1d6c89c82db0f723a2c22d906081bf0a248ef838880c701141868353005e44648c88063011b504c8d886e100cb4dbc1c44063808a0c341a9802f0166506c89983d3223246441be81870a764a74130840325ce414c98585f50e364f0c148828907a20f3c2008389213e07c40d4819f0e1246cc2a986650962120c34c826f07e60d9c1cf87950f261e5c3e287290f6a1d6c06f814100c6389c71f8405080d018e03b805100c601940468f1508b20be47958eed03861cca0a0c1411c4e44e4749414180c601940468f2d08b23c9206fc46b006501160178563008902b695e91670b660c042c681f5068203f407789a5242e3ac42a5941301590116059802f008a037c997833320b64ab40d481ab01d607ac183856d20b1037e02280b3005e158485884ff086a037c041807f010a02e406180c5018e221c5078961253e3fc40a080eb05ca052c6c583730c2105061ff804501be221c5078961005e02cc858929f00fe020c0408561086a13fc0d7946305d60dcc308810081bf02cc0178561008a42c421a811301be009c00a851b0c562f845ef844906aa51dc9ef84d3119205040f880548283100419183311d662512089d291047a091494240df81664a7411f832b005249ca035c4e9196901160fb8113005e01ac059856d080207ac0a083f1061607c48ba805510f6158438086290c4610d428086c502ca0dec06f91a1008a06d20b2c06b080202cc0f8802f0ada05048ba80550a021b143838561086a188c31481eb07e20c2c77b887b07e6067c0d3816506ea46840dac8f7089e052a0b2c36706e605942a8819482cb10d41814141a21e02440d49250822707dc03580b3005e05041bb8375024e04b40898091067a04b420086e7033e08442ec4113816605041bb812d0262049c1ba81f700d600bc200913303d607c40d481a702261c240b287270a8618ac897854d11061a5484d905082cb146c98586e7094e17d433241418afe0d5437183490dca07dc03580b3005e0594315840103b607ac0f8887b28ea044c7ec8ec900aa2a14a3b8015025a4fc42209291044201140a081b50c9a242c1348603101220448bd87c30fc608542304269884e2d341ca8cc2836b06d41bf8b5917ca370c6e38067062a19ac74e41b5863a0aac2538467036a09a42138603074a2024408881f0f86117c23086a7199a12ca134cd9d09f636820dacd9f1b9a2fac14d8e98828308843e385870c3e05b40a083ad036a09a419d87bd0f821e744019091091509a6485842e836b09a40da43ad85562d645f283151b890aae1d681b58c062fdc19d41658afe0d5c1aa83590dc60d2437281f700d602cc017929d002a49cc11083730c4e10040ed81eb03e221eca2781130826107c31784350ebe3a9c384855d0946165483f81b502da0aac1aa81650c060dfc27485d1198216ea0b2c16510210aae15587171b822f946e18d130cd223ca38bc6031012428440f871717da373c68c861d1b951c5e50a882d19a916ee9f5846488271b942dd84130aa242b2326c90b06fd17c640887c30b8305a423045bb802a1b8c37293df0aba15cc2c3847322a515fe2b0802e8a7313a42e845038d7e27220fbc1f7016600bc2818377025a0a4412585192195140e0fb837305220d5c125804501660ffc98a44fb8cd63b7a1d2c603101220448bd87c30fc6117c230821509d20e942598e991e260c7414d8bec863b0c7458c44b380ce2d7210ac21502d214aa1bfcbf306fe33821d2d32117a223ec6ce414182820cec3de87c310161e7441d8603074a2744245cbf319c241e468f43a59a262f941db83a48677117c230806709350506134833b085e13a40a0442fa482369a19dcd990846360a134c50912160eb20fbc06b016600bc86a837525221b940fb8329067610bc134446d884a109c5e142698ada45d413441f781660dd4372837b025a) (q (ReplayFast.packedGroup 6 0x2b24089c5191f1900ce2fa8090800300cc1aa940b21aa000411d884d00020eb4019407da73642fa019c07d000200bc089908b047e502c6c486e506ae00cc1d5826d052e0bac170832107ce49bc0e89462822701f40008629068501f6000802f038601f40e9804506a644648c8812d024e08ec089831d0679074e00081d3025a049c10483530a0108260e18001005e4bb20e9c00103860ddc1bd835706b2090c2c38f490b721d0a0e1c07d0386159a03ec001005e074c022835322324644096812700f907fe14493b283a7139c00041c3800241dc45388d71da2164411d823f0486511421c82110297513c0a5418389ca41f2000c00121aa0d54a05818321ce090c88781d3219d060e0e18183008a00040f5c23521a9070e00090d50476090c0e1910e8307000486a8243221e074c10490ab048608ec1aa8a0f03fe060c0f5420983a6000486a824304763c8463f856683a7000486a824304760d54a05910f038618a412541c386aa283c0958e43093103768cb86390dcd0006000804506a6074c06e81c30412090c85541d38002011411881d3046a077a0e9c0450a264ae40e9812b22050b0637886ef1b7109e6221830c84d301141a98203071109868c8823586a6080c14483888463000406e42098002077e8c8804481bb44640224001800200bc06e9481186e16e428c92b72936472c941841b0aba4eac45f40dd800203742b091a50002037401781de82cb00f40b241df8b7222fc134416584da042c92d829681bb03740008353176215840fb844f0b72082206ec001046207dc0b291f127fe113c01781df03fa10d427f8101007a03720b2c02f000216e48fc92b706ee0b040b2423189be0002104cf0b2649077e2b18000826715fc015402d8dc217d496a4001800200b41a993690266159c0e1c1c309a104ce88c802d800200bc0998629005a07f42b380170a2613442c191990052421c8b1826d06e61c243328033052e0cb477c85bf0e3104ce000802f0c5200b42b38583120e2414a249326805b16042d584ac800300b400093050acd016e2dd8f36805b00041ac83570dca0982000c70b005e09bc1b3940b0eca04cc1bb811b28ce1cd49ff84370c524ee42b385c718fe16042d592d1099e503491e86e71e3e15ec333802d0486142c8788467095a0f9442f80590516016c00084dd0bc209e40ef8d451ac635446b4842726d9077e0ef86090bce2eec6a68d331a8200dc2a084251d99077e69f82091a96357c69884230f7a48e202dc56707ca16042d5857b08ce171c3858367000213742f0823103be1424a51805a83bf36346d38ac3085e2fcc0ef88e484631aa441983eb04121ba43d8904f1ef6210c37f8d0084131f743d8852717a635d42478aa080034fa47078ea5046a3aa43ab85a10fea1d54000823108da082474544ad8b7641a2099c611025604cc25646118a26074c1bc8907048610e2304c6091a6634b43d48d2a8c134ea421294a28bc7147488042698b7214648e9855d03a209a22edceeb1eaa00122ddc5d71d7d16ce2df93a68b5f0a248c84211887251147d382108aff3b844e1456da33e020c19e90a3005515a62b48718892f1bec37f86d51a0e125c686455f902a213a256d2b9095901f603e81fe8a374a8c9a64511a5a23ec2280c58706ea00bc2738cb303fd13ee6798d4289cf16342d592d11eae4a7401480150e85037e01785931966037a26fc58320d5133e09f8117289a4fda259c5ab0c8a1e2a256c33d22e512769a18fc708ba24fa14fc29f0d55125e215903125d5122e9e081d50d11120e1de92ca88ff137c06a43efa93a0fba23cc537273911ae27385da82b700dc0ad8e0e88931bec59f44138d461b12203d0c7051e00a410843f18aca4e7207ad0d90959011607a835521aa08ec022940b109a0fc407a44059fda3e5a201d011202e116473343f1808a0eb6507929d02fe161c28f847f0af90e9606989fa86ff1ddc2b3430d8bce182444485fe846f0c346d68f6a84671b9492c40018466000411b43438cca272206fd29d0bea131c06f433b817e030435042118bea084218ec58719650bae17581ad0e110c366da8daf1b650c1e24b8e1686071ba417cc855271243443e784271af10b7632d920b266e193a134c55113cd098695c81d325e5042e06780bd04c1037614993f8813f157c0a8404581ea0d5488790d5048601142b281370212502c1d890e721ba190c8f34045805e07f404f80b9008a005c94f8f36813f042c06e809f21a603d204fc62901ba00bc07a90d5221e1fe411d8243222602fc069809f0a0e14dc1348473049509a6253824b8cca2b020e1d163233106062f382aa81bb0374085d40b06aa03d601783e8806701148c280f5017e00ca06ec1810216090c06e81c306ee04dc08681092855070e1aa8f4f098e070a06ec6290216090c0c0823b01ba159c12582691e9e00ac1bb85e3021200bc149856709fe07f408092310583431ca4d42ab8dd245b2147c44f233a431c069821c84d300bc1218027026e0a4c3e5424b8ace080c2aa86e31e9e11fc9ef42118cb220fc3274181821608ec121926b1c8608440e9910f004e17d4721858308fe06043a185c509aa136420e93550f65074e013858308fe074a108c10b0476090c93585f51c8608441aa86e6842349ac2fa847f0a21042e31482110ace084498b837b20be) (ReplayFast.packedGroup 6 0x3aea3afc02506ba097c9d9471f813a164c4ff871f03651d6e23b865b10e11d56a6591788e8f45ac61647438cb6144c81084771de650ac0be833d1ebd15a62c38f570ad11cee0fb8fe08e67144c396c5bd27f91ca654e930720e50b3e22690b309aa2692151c2a3059d1c9e2c984a31ddd1c962de87848e3f04249f1471b8456024a38bc5ab0afd18be0ee862e8e0b1bfc5e546bda3ba497a353c3b9143516b62e786670cde1e8c4cb41458a26051487644f789d23f4a238c4f70b5a4b042c5865f209a1b1439684711cb91a569898763147d1a4e48e8d8110110d2e1a6834a8d23406ca0f4689a21a0eec52c408d8df6023232bcc2f07862a32085c3e502161c642da91688c9f49747f58d668c9b294c1dc8c1a8c8f1bec42a46438bce1f3c4039037123918e65a48baf15a9060637f81808c5f0bd48a1400786560a5c1e380068c3f179c38240418082241a268c4d112f5125e36984968c2309cc33b46098ec211aa0bad3bd02e902b601180ac8be700049e843598be60d622e1c001225d16fe024914e897b020425e45af83a6457a2d3c5810b4d168e80c8a4680bf0c0402f457fa57a246a2b7c6ff113115a696c87428037006c780451b85122ae2288c6f102b1143e6258ecb18f914069b1922689cf0f0c1da8a1e89bf0f0c1da8a8688ff4af42c689c108fd13461e183b514fd133e21191b8898f19bc98044b597de12b62138c3c88274f1c28c8412891f35b414d8bbe88db1c6441c920680a7110c88e85490a1e014a21bd3012706199c4ee430d861a35c2215cf6f1bed104e1c1855c8807144c483811701650fb68448be2875b1b8491442438a26160c1219172870b024c1da8d2686f7320c1da8d2886ef28c478183c314690d661ae87a686af4dfc86d90e108250d461e393b683af075c4b1434798fa3194625909518dd0d0ea2681848643304c1da8c92863f024c1da8d24863b024c1da8b1c86272c74590932d16290c366b58d392472354a177cb79076e306212bc25718ad05d60ba8b7e85d720f43ed428f98222952136ca5323da306a134c3c3076a298a130c6ff1641095e9968c5884ab165488e4243a4ae02ca11fc51903a508ee03f80b9215107fe77085a2838717bc0e186e683d7020c03f80b9018a408a0efc021004617e20e9c0011081070ea32856f116105962f493a8829f0f8c27c41138bde5232044ca2915b6022459d410b8d261a4406a40e9923a348a072c0010faa3eea071c6592531037e32e868b1d8615a438440dd84520aaa065c42b1fd501f60728375047a49aa022c3d7030900f606588f08003189c00040338cba15b2000c02f000203742b1803d0b2632cc94e804506aa4b9ca058032808b037401e8561005e00042c9856319664a740228353223246440718681002a01f4314908b01be1a64263837d04de0d9c14482910712053c2aa939b07da080406982ef0a0e127470b824b01d241041cf87930f2e1d6c3c1816b22720c7c74786a71d25038e01e802f0002164c06e856319664a7400a80290a35011601e802f0002164c06e856319664a7400a80290a36011201ec03d01c60f740b290d481c700f406e80e30002044c022403d821600f40b2c0e3051209a2085c03d03bd038e2b080dc807b03742b080e3007a422c1a9810b04860a2498d81368217464401ec0dd0ac2038c39a8001007a0dcc0e140e984960fec24e403d81ba158407191f127fe11e4017856303fa000401e866302ee074c14a8a9526b6040201ec0dd0ac2038c39a8629005e00f40b290aa807b03742b080e30e6a09b48f893ff08f200bc2b181fd0c52000432d828f27f200f4085829723a6095c08040e3a23200bc06e856303fa18a41bd829301c640742a98f3681c703743dd800081bb03741aa90d5221e038c0ff80e901c607ac06e40e981c6037418e910e81c7037488790d5048608ec1aa940b141e0004017804504da0f7c31483e127720a4414991eb047e439c84e810904aa03a48b185110326161428f8f210aee17943eb85770b2a435411081fd01c6098465284b51ad9098613085ff102220148948d5905d619a46ab426183fa19cc6b08d5f0cd2100a071c1fd06aa443c2bb859521aa439c0b6811b0442038c2ff88111026202c3a688050f5e20cc130830d11de2acc53a8abb02921012186c1fd19b212d46e6426183fa0984189853906190c4e1898669156d0c3624e83fd09ba2fa410c8be684c3100c1fd86aa81c707f43398405093a13740718ce1029236f2071c0e30e8e4f9c18b8a4081c72ad46e180e317c9037606e826106a644648c881ff824e07fa130c00101ba164c01780450c524ee41a390af23924074130812d2846159c2dd85d524aa43dc0d990bf09460402130c02f008a000406e8593068e159c2dd92550361037606e830d063a09842b3431d86a604ac2d793b2861b446406e426181ba159413040dd81ba159c017823f008a18a42d5901c81bb08fc000858f25720c34298831d04760dcc06e431da57200041ba8ac907090c3694d800085d735246ab86f504f1092e83a86bd1cf108fe0008e5928f6159a11ac427272508c627c90c282271eec1aa8a0f0002178c089893326164aba089c3552466402c9ff81128423164c77084731e6642b489e81a5279a4b8a104c35110a9074e39a802f04da170c9fc83e7060200f414b41c38f76)))) (q (q (ReplayFast.packedGroup 6 0x1ba420982310df612b4119866b09d24ac2256c6fb0e4221845458970846308c42748399170a3c42209c959116226b2119cd671082353a118cd6f1aa60b5449d41d7839e075c3eb410f8b2e043a108c9070a26160c7798129005611cc108874b0afa45c439393cd094d043e3788e728197032c087817d8002189c2b085630c521eeca0c82250cce161c0be85e7046211d411989cd10221f0c3f18805133634f44f58c30846725841528ecf134d08c62f3839904624d9421986cb187908c64b082a50a1221c20bec17d113108962dc87bb0e8248848638412821f043c065823302160f942b284bb0c4e4ee4000940d07ba199c1128231095a30b43d48c2e895b179c2b79365095908c605f865b0966025423b82308adf15bc33c8c1c844b0e64112841f08ea237c04a84b2844b0e644e68679102224e469d410f8196000431382330aca0d1c213810b01ae12ec137940d07ba1914333810f18be308c28691b6821f109c91d88330c5a0e6409189eb19f231e43ed834d045a08948bd83a305321dac08786ad09ca24fa275c9cd10221f0c402899b09d619e6221899c846708cc06585670976189c9dc875f0c520004374890501e213fc33c841f084a241c4bd843300b207f427482d71be205846fe4679939a20443e18805133610cc91c84eb98b60e646a444339a5e0e6462042338976032c3138629000203c40bec94109d21ba427f893f05ae10943698e051cca238c0b48dea81e3159c289862727721d7c314800101e250ac47184330862073c1198f3f071205f414687ca8977032c3138629000222644d689ab0aca195c4b040f192f603c217dc4430dea179c4e6880910221f9c40a87c309762fc4306909305f612e433c84eb259126ae00086290196189c9dc88990ace26b422189ab084a51ec4d349ad98c60e646a849ab800226724d3cd37073231224cec6e91fd62734701881111c61f0c2e08de89333297c1cc8a9681e303c429e425b939a096c4088667100a462c38c40f1a1da237c07890b892f7241c0978129067a04ca065c6290196158c00086270ac225ec4cc8991884e26444e68809102242843e1880513362a2c496499b89d212624ccc89912b21bec37484271fd525ee3748347091a258437d897b073229ec627497b910e34f248dc91b139925865068d44861b1bec7e040cb8c52000418689610c4e2644065897b0dbd25de4bb8809102a187a255c12309551b7e36f87a918c91b7e1cc81231aa612ae213850d069340c44e640cb8bce25644cc8c630a1a110c21386ef0df6179c29180cb1892162c32d86df1d9a0d2426e8477095526661cc81231aa2109c2868e070a512646224893a92f7246c4bbc427139925864b0830c92e30e6442c8c5e92c3148c2b348999ad20e6463d430d8c52000418686270aca0d1c24689611a8a226469d49618732315c44c8c4c92b710b469e448da516351a186c6270c520c34246495999060e646b849458732316c44c8c6c925b31bc1cc8d5c8953079c254448d80021ba41a3848d0732351469d8d47072e34f2246cc4f18ae31344968c58868f35041cc8c52861b189c3148001128612344a28e1f1d96109437d88110f860d1c1cc830c928b25146978d371a7224b469649458dd20e646258c4110b230fa246c6e91276250449f86fb10861c843e987ff09c61094246846723161d2a4a1c513243a460485c8145222d25066ab839918d124fe62283991a6524ee63e83991ad524e63f189ea81971ba406549338dea4b744448f228abf157c5fe492d8dd20e5a32bc4270cad0476212811d1d9521ee4968a0713aa25dc2f386ff069a4ae44df842710f5246e8a58808922b14344c944df86d60ed41e184df142a2a02326c9b10c990146213805091fb179c3c6488789d2221a47bc6fb238123ce27485cb24f61aa2477c6ff05ad23965ec8db5045a1bec15548d78df64f72460c22d142922c637488588caf110c37a90eb220a1f842ca881b0cae1c62455c22d0555226630f881b214d0b5616a9096910f1ba4440c6fb0cde4ac243dc50d0dea1b7a12ac7190a1a095242cc6f10b2e2162300ca330da61b5447e860090e3179c37485fd1fd6204436a8fee90cf1b4c36a8e0708312136374875d06de28ca1cbc6fb072d1d1e23a8427084a0eec61e42d5a47e2ff2070cfa50e8d014627489f7209e1b2c3de87ff106650c423285d30d5e014407083f7037e0b52420c4e90b2e29ca41fc3dd13b520e681d903d08b63aa2416c82d0df610949cb482d8ff2179c28486e90e42210c1558861101e2a2c2878425045a2f323fcc4251aed1f5e2c187d68feb13a4a0b45f7847217da3ebc51301650b7637d87c8855f0abc77e40af88ee43b446f82dd002602ba3e4c22d0db513d607e80d509ea0d0236dc6e90db51ee659f8c588f67202c0f48ac71309041e1c4810727651b6640587dd0a4a14ac36c8a028f5f413c5d946578cce2fc228ecf2f012511ee1e882428233147408c444788f6111c9ef43bf884e2d32101c3bf0cad053e1f2814e821b0d4c9928203021a0e2430b8619277d1e9e12692b48f2f0f3c06a479586a60dd4101912d07110936010800f04991e169b5809d03f512664d6846488eb109c2128d2a8467390c015849908624d5423a927504651e0e33e80e30e3207642794763a712024a092c6fb0dfe04946f247618106) (q (ReplayFast.packedGroup 6 0x14c14e80910ac61d7c02985650c4e0f4c00086e904360cac0de83c721ae0f441e781db0bba175c2f080d51f721a641a893d309d61c84181886104420b940438e2f01420a5c00a83810bf2114437384db0a16119c03d8e4f054a2a2c324407b8dd221143a68439033a24842848aa900f62a9210dc09100a6159431383d300021ba410d8e4f054a192437d866f2519086e2b285630c4e0f4c000821b078e4f4c59f86e910aa201c27087c9043d086e2b283d3078e086c72c8257892e2cfa10dc3c70ac6159431383d300021ba447b821b0622396418688550e42201c419821f045a1ee462b923718a5086e1e98565078e23dc00081390ac61d7c31386e91cb20c3442a8807043e43c410d421f97b22f6c5ea861f179d086e21a8221045a2a7c15d40918c52024402983d30436087c0008627078e13ac9e982f9167e1ba442a8721061a1f3c419836f1af2095c61e42f9967e1ba411b88550e42213c21c87cf1066218440f87f90a1235e493e89c71af90246029862705f20f4c10d809127a6087c00086e909b221543e78b3f09c20dbc9c4891d1b5513860498c5718a60af45bd44d9a7a6000427042f98c52189c029821f043613ec17c83d3037a0f1c1e783d121b64f4c06a8ee701e6136400342f98c4e0f4c00086e9078e4f4c27682a51476192417c82bd045a024a27dc21f043613ec029451590921c2227dc0010c4e0f4c27583c709da0a9451d8649057a463a276d3d309c310e421384e089d70cac3318709037a083c04b884889c31ba4390883309c2024c6278c57212e314a270c6e90e4220cc36d85fb045a23945eb8bd5212e2f4221cc6e90eba49747f58daa843718a421c80530196086a26cc221061b434415585e70ff1086e21c851900a60f4c313821b078e0c3432e81bd079e0f4486d8ee70eda41b412082890ada12a61af93ec861b014c21c86270a3202ec10f843507a6000409c826f07a2513c41684a91c9e0c3432444a989b23d64254816102d628ac79d8e2b09de46142ed44d989fe3e1486d81fb0eda03cc3048e2b08b63e0225dc7590c8112a627f8f591f0a17247c381610aa63cea247c7591c55123690e86e10f1510e62b3821f80a6189c31485610ebe087c1e383d307a20d449e984390b06144c3eb8c6b1392199419584010806068420f92e905c911d677a891c88d7007487c81528873014c1e883d30ac2087c1e3875f0c4e163c289821118d61f5a219c87721f2007210fc053078e014c1e9947b043e014c2b083d1005b160c12187d7027e0614008802c84bf05ac0b38e328167160c0598242843f014c2b0875f0c4e0f4c2c887c704460f447dc83cf21e2035423580470802076c00086e90a26100c558847d083e475c10f874b0702165437385e50bfa20443e7880510aa173437d86ff1a31011e2c883d30ebe0ffc12f897b025e011a218c2b10a29083e17482ed041e0d42214c65901aa10242b5821c838f09c40e3436386ba17da1a4d16707a20cac19392a107fe522c83940b38dc222d40e780b28253432409485771eae054c9ba42118a260f447798211016610c49a44041825e01021a3c2a109d24fd42728e0f17890abe1168f0c853b158c8b38223064e0a2c119847e84bf0f1c2b48b7522c2171426c897b01a60abc21c421f87fe0a5a10dc35d04be432c10d821e8463179c4c3412989aa1712065c223079e2a8a029c0010dd218a406580530ac6189c1188561053a04a42138b3f15061b545c2841d02460d22094c1290dfa0b5c4ad429d92c2226421389cd10221f8c4f58a83012508c606580530c4e158c314800104620a74196c6e9132212345fd83471236220442a85e708ae1e2214ec9611bbe2cfa118c56100a5053e4308a8a828f2cfc213886682530d8c6a140538196000411883dd0c4e014c2b2829d0252051c2558d3b185e048c9d0414787322cfc62641298002032c118862700a615941ee829d0c52051c19693b90dd219e421484ab08ea19a45fe858b029e205c9678663025110a61cc855f01250cb659f8346828f26b44b08657113104a6405882125ba13ea029c2310c4e4ee406583dd00021ba40a3829d05ae2504275841f084a10cc2b3858f0002189c4a085e727720f743af86290a2603fc483859500a635646a48bfd0252205c8cb882126cd0a7667d839912e5051e0008629019608c41ee8627135a203444c811d134e110c909856707ca4ee43af93b701fe16542de84a919fa051c858832d03fa26647608ac903c217e47ad91730b7e3cfa0a3cc391562123c5df822d2055014e1cc809300a6156c62d890124f60862029c6690dea0b545fe84430f02307c4888817103a202441888210fde4b3410c814709c2404c21484ed053a014a20ec0930732359a094c4430dea0f9428980ff120e3bcc2ca8059025200ac239841d0afa22d40d28253094e183426e881d0f861fbc88d4231819618a400082310c4e1594047c6e90d5a1bec2568721102e20cc43084bb0c9e12ac2b786ef011d12ee1cc8a8b0126317c48a8346895b12ec1cc84ad01251ab649d86df091915be1a38d4d186a109c09192dd0a1a40c2255cd431ace353c2558092897726b44b08899126635b2256c9ad12c224cc44c4413a5ba22245fe42338dc21b9442f42318c4e18a406580010dd208c4496880d12821bec4a287211a92356440b8bfc8463) (ReplayFast.packedGroup 6 0xf1c0058249079e0f44878818502fa06543468615033a4dd4a1584ff086a04cc0dc91d926b2077c10a8a3b02ba00da10acf691eda115c7b341df886a1a6c2ed861110b906e621a8249009e3b9c79b419d8a9e1dba0cac5ef0c4219442a88707032905f62f7817b87024f1a074ca3b02d2383a070c08f0ace17bc1e3847a81630ac420a4099804a004401392691ff2159a047c00b0c55014e71181631e71002e0058023003e003c01080010c52014c744808f0ac6189c9878565010e038495e895f10e64e84326408f8016014c0008e89119e18a4047832b07a63f44074408f9b2625b2029c00b01324b44005800f013218a402980010042189c011801f261e15940438563011d021e00780230876007c09d80b9018a030c063856325ea42fc041888b0a2e021c0ae83c88133189c005801f0002003c06180b900a6080490a8135013218a406380c500461a7405880530c52002c00f8001001e030c05c8201242a04d404c80c7010a01fc011850702f610ec43984a70c760cb44d440b18e324ae485c93ad217e02c20bdd2b9001502660058053010a18a406380c5003e020c04c89690cba194c32a86a10dc605d40be8a9a82eb0a2414587608133189c005805300023a246c980010016007c00781350c52031c05c802300424c3c85f8507013202c621d887309750266314800b018e02e4283800f217e0084011801f261e0004127805326660314061807f01061584a3d92f5068e21ea029c6290016031c06280c30172008c00f800f00020f1c313844f217e014c95e85630aca04d497a843b10e6021c1e98099037212ea04cc0c5018e1a7404c80b1274208da058cf4302c638d204cca0111da25d41188092810f02e400790bf018a007c041888b0a2e12ea029c00b00fe020c1e98053065603ac7a940538016031431480c70c4e014c34e83d30172141c00780210002093c0438a1713d224d450588f5142613a4334822d208d021e005862700a6077c0008087242a0ffc005800f0002008412783d3017242fc14b83810dce4f3c96d40878016003c000862900a60f1c86f80b90186007c374813503f622440438311013219ac391409993c625d49c2888c810f11a4005405387a6002c31480c70c4e0204062808501061a847438edd0ca5002e314808700a6000400585630c4e159404c80e106b60f741ed86ad08d60e24145828d095a000407083dd0d5a1a640ba851d01620fd410a40b1816230b20bac00106d60eec50a856f095503860008db101c2413c41980b107760fd48d69345012502c6255891527420db461740998aca189c2b18001013202c41ee86ac816302642b28563016250fc7dc842b132e16b42c585e726ca3dfa058d26d075225ac50a87a906d6418a04cc9db287e25b2005c08700a6086c005809907ba014c043821b001602641ad8001016225640bd8627012610ac44c851d0dde05d46fa417b8002021c02980b112b2002c1b583bb1ada05ec313889882f719d434940b180a6021c10d800b02f6189c000809301320d6c05889bb127630ec33483f50d5620cc410901302eb0a640bf83b08163000428e80b1128230c41fa916e8163000404c851d0126096c1fb83f522de265c0ce80b102e9096e0508c3482f7014c31383bb06d600040bd8d5d142a25020bdc3bb06d600040bd8d6f1276425c49b891c82f7000450a87f508390266000896d1b62026431390b102f6024c837827f0bd213a433482d504b64d9461f85610e8d05ee1da83bb232a3c3c67885e90cd24d9204cc0011b62263c04c906f0142189c13f409986d60ed41dd91950fea33d2005c21b010e014c000865d051e0d6c91182a907ba0f64313800b013210ac4dd89970b5a05ec545822110ca251c475417b85521974000800b013226ec50a8996813317d40bd833d1bde0264249428f843619740438053000227244b6427f800246b461a421b810e014c00089db24da0f7410d8001125e02841b4421b8c4e0ea2043c053010e086c1e980010c4e158c2b283c7043e28444af864d09be2454147421f8b1a0d2210dc001053a0f1c1bb8091837a17747dc408780a60f4c043809101d10676274890f1006174a074c32b07e600043138699037a0f1c27581db09fe03a404985e902ea0dec6368c4918f6147437784e31cca1a4c840827f1be905d60ba8c6f18d23104272814082eb13a42e987ff1006202c1f5850f0a3a1aa2074c36b076a03a4408880502ea345c68285d282eb03a44058833102220140ba8d1511e2340a0baca15070a425c68c40e9a57e03a2048c0870cba014c0008fb9037a050c4e481db07a20f3c32e83c70002284452b85df21b607ec2748ee701e6174c150906d0ffe0e0c1c382211016413c2ff864d0bca4b7a043c05307a60004313819d010e0f1c1b6817506ee25bc3e382ef09c6109428880910ac23e8c82787bd0ffe12620cec05307a6189c00083c723fa168c0ba896f01431bbc33784e90c49021e02983d307e60004137837d0c4e0f1c0ba837712de088c1e887c7079e03542588087073e0bbc3c984e3084a1ed428880910ac23e8c8278ecf0f7a17ac2f3844508bd02461f6896518bd021e1e083b5174634145d68bab084a2592029c62900a501ee32e807b111e088417682e7010e0a640ce8745209101ee3c3878f22f61d34824819d0532021c8ea40538122))) (q (ReplayFast.packedGroup 6 0x1fd42cb8b2f25ee250c59142e785ce0e741cd8c3085cf2bc41cc8b2885770e741cd8a4e8567174c2e594351531063e1109191031d0a96213887084c31bec130428f86a6159c103c0f5025614c489593b2831f081c001800b11b60e641ce8f35054a063c2b08aed150630dc049418f840e000c00588db0732188c1ce8af5051e063a152c003040e002c46d8399073a188c79a818f006e0642147c56704672bbc118c11d11862baa01bc6e90df6216401b856115dd081e11080032322002c46d818f19020e640f3839d25e22b2a0cec73501eb4ec408340e781ea13fa027c4270c0100de3748843167e203c31c8aec800700bc0278003006e014e2818400806f000c311804f07a600dc005824926b2014c2b080e7033a455410380b50016057c1e7826700260a3c09d827e840f002c1248503037f0e1c0af419d971208a4139822b1706024c5bd860b209e205a073c0530ac2002c31183c727a6461c07387010605039e11987010cee4972029c00b26b2188c1e883c70492159c029905708661afc1d6806d8462057a029c56726b2188c12480e720ae10cc35f8251051e01b43cd805280db40340368ad881cf159c2c8935903e209240c781d71392230c28984030d7e426494a806d8c4640343808ad715ba04745694003809e0f4c01b800b04920fcc0ce82a5080202a43cc83cf0d3e0d0407e80030ace01b40dc853b030e154c2aa8387063605f4082821b01ce06fc2e487f10ea101b60c78b89045208ac5c38b7b0576024a001c40100160f3c1a080ef01fa035c3cc869f015209242b3862b000606e42aa931511c601b40b58ea880db3ffc72a845b1ff5000e20080a90016000c79b88e31f9a109c576822d15a9000e005818f0c0a14ec20080a9078e4f242a98555262a0e1c47189c90006127470b816b037e081ca08875700da216a001c49d02d607747488eb51d723ab474282f70972000a0dcc1b91caa058c7c942a5809e00dc15982a4857719ac36542b383e20f444e48665260e1e5a152c19d0acd0a3e0b4815d1c7508ce049822d15bd071e0af826302290676005804f006e06720a6d3c9029906761e3862b0ac20924128814d86b204562c883d313920844332404f806e0f1c0058377022a02a405a804f0d86067411981c7029900e62a9803902fa04142e4821a807300e413342338ace04e412482331e6e13bc2a98555250210d433b8838833b1afc054819d20023cda0cec5610c460754235404f8016045405480b5009e06740e38037078e0ddc0a641c78272063c34d82290502078451d8e20833b013c0058037078e0ddc2b083d327a6071c0a6c39b0ec5013e0058115016a00dc1e3828f001604e4977879901520ddc124862b0ace3cdc0a6855507a60f3ca2d8387033a411444185e501de013c20f908e851f002c8f083c70ac218ac1e9815a822b04542004233a3ca1a6c1168aed2746024a10ac00b027209240af83871e6d071e0c7869b03c2071a0adc0b30c26090a08ac037078e002c124937f26b2436c15981150c460a3c2b38139057608cc0af82a52762004c01480390876113c1e881fb01f608540ad8a3a84674dfc86d81150c4600dc15d823307a61a8a15dc3d11dcd08ce0058037022a0a3c8f283c726fe0acc86d9359049203a4154865f04661b12154c4350cee40cc33d8f0681d304e407480051db60b247b8428f8c460f1c005856107a60f44070c46b075a038213fcf650506388a08ac03704fe0a3c1e9800b26b2436c9bf856707a23b9c12483c70566057c8f28e0f0272401c315869f05520aec2c28c55116a0e2431081150aa24a0215dc4350cee05a47b342a982720924074822d1dd22be2147c27f051d0a9609c822904fa0a0451d8e28851f002c31586170c2618642b3851928ed09fe1e3856104fe0f4c1e880b284ff0f1c2b0800b0c56184c1e980e0838f1ba40c78b89045208ac8f18b7c81c3071c1214037806e19644e480e084b709cc70b424f87a210040f883cf0851038601b8659078e038419486b9043a0f4423e8e5c81c3038420042379caa0a0c7fb41b5a0660a0c73740e1801602d40059359049206d40af80370cb2188c1e3840701c24dfc86d823300164d642b081390492449428c8ee728ae02ec21a867701d2123a119c2c301f614520dac00b01c200dc3118519106d065613e82811c5105f64c18e7681c300dc32c91348033057c33380e100324bfc00e900d15b22b5c5558ae2803318ec0b48018825f0d040779315025e14c42ac856882bf04cc0ca40378016092401b87c709fe023c2f781b50ac205f411980a9016a067411b815f0372086a0afc4350cee057a11bc4350492063c7e686770a1213a408242338bde0f4420081f1079e426c22580d482fb06d40be808e836b023c01b83d307a20f1c2b3823704661564a2783cf036a07c48c0840101de4c540978568836b17bc84d80d5036a188211bc08f0bde159c118c38122e5086e7f9827b1ca906e60b0816b1c75016602c9314832b407c43c8e68826709f413982811cf5038659c8099968644c459b403787a6023c2f7803701c2086c04785ef013200dc070856102720f1c00591e1030a02a43cc93c502fa06543478615033a4dd4a158435037204ca070c5ef001647841e382430acd00de04785ef01c200dc10dc35d04c6019201bc0e10ac204e404785ef0132) (q (ReplayFast.packedGroup 6 0x492442887ff286218ba087c5610dd2043c5788b5116321bc49c087050fa60fac8f98b5d0cba51ec2f78b39084a10da087c5610dd2160c7dc812b06d60c7457784e9021d060637891f282571bec2748fe9122e492204cc39915e901961cd8c3480bb109c592404f86a600dc0ce8379098644b49d9403786a6464488c812d024e46c49d94003831e000c00580370386188c027806501320e742b38d3d1aae0174213891d237a2a3a04cc04f00160e742b086231aae3524033891d088620443e18461083e0a3a032c037001602642b3835324fe01761a9919122324684096805d2362084c03240998006063c01b81c3009e0e740e18561006e506c001818f009e188c005806702560f743b2809903c229e40c08a928133506c1ee87650c46230c94b87ff25560264699412b8dd204ac5218d6b152621b46a6412b84a6109420f891d101220443f3880505660b3454c9433286a0584377812a859b07f44e7828485672a2469c87491a590a1632f858f117212948ec943b0939094e30188110f8620142308253088635ac3a48a9284a7354c5da94888257110c2a440998c4615849dc941b03fa230c69684431ff6460c72f404f8c46002c0278b5b0bce24744048811102a1f8c04c8b45084e4b1429540998c462d6c1a9856116a21bd4221860d04a64ecc09584c306f1013e311800b01320a1416681e7252e1ffc2e6859527121ba415987190cfa013c5a542cd8c46493c1de91190e022b5456e811b26e62b4a159c6e9252e4e243ff85d309ba0acc30090d10df62d3a159c41f084e19dc8768b4a85571ba430088f721a10a165928b2d084e0bbc48e40998016506c0fe924f258e0d4c00580990ac2188c94b87ff0b9a165438c83e50cfa11ac1d691728133158431186a500160264142428f851e241a04cc425083e1ba494b80990ffe197c2c785d309ba115c22e88b9094a4764a1d8e5e850b180c40786e910864e2437d88c711962d5c17d8b6a838700dc0c780030016070c15582b3073a2edc6ad8d3d2456019c21386031022204c3e187690efa1184142844104a60b4433386071aae18842f78d59059a19ac67a83dd1ab90ace1ce835300160bb41ee85670c560acc6a284270c0620443f184190a164acca0c42b389d2019c159831517f21abc2138833174a4a5a176c2ed1a8a109c30182ef9022448488c42ed89d2019c159831517f21abc2138833106a20c46a3880b0ece1efc85084bf0bfe0a142318d410bca1b34129844125a61882159cbb30f5e109c9c842ab8386063c001800b05560f741598b45174e265458c42b38dd208dc92281e705660efc3008b4c8557002c1768b4515b22d841558b2885db08dc37482ed15c20efc5a683bd0c010bb60f382b389d20324274934715a90aae37d83bd167d08de5928b3103c7109c82787bd0ffe266a0e1c03706a6063c001800b2836078c15583dd0c5608dc1ce8bb71ab633d491588fb1ab2070c2f7850525bd08de1ce83dd03fa002c19f83530dd2019c15982ef152e07845e3922522fe08da159cbbf146e4e145d042ab8016000c0c7803703c6506c159839d0d2a0d4c5db8d5b1aba2a3c91580670df61ba46c382ab0ece0bb2159c00b03c60e74a0d83530dd2019c15982ef10322a5c6b881e10df6478c2b08d5085df13a418a86af106620d440587670bfe0bb614285e504a64b7a159c353177e2f0450a87f517762ef42f7917283c7506c1a986e9258e0acc1ee862b20ba1c642ca82ed16be2b645948b19062e078a176c2ed05de0c345168b1f0dfe3c12186c3fd0f5a14e2177cae114324e1456742ed966228849c28b128567506c963924f03fa0cfc37482ed05662d7c5138ad916c20c5c41486fb2306396c924845d21a10acea0d8561249e1ba417692c70dd24a5c9c487ff27160acc2e6809909d216542468b6c85db4b1c5948b3316621bec7f44037831e000c005824905ce0bb431180370ace0bbc17b839d061a0f8c1f2948101aa0e6c0338c2d186a109c48e8bf91022137427187e3185614ac20c865f0242142c15d913b283221fc04a94570d724c44707430d85ee0e6c6168c3b084e1bec59f8bf90b9e138c3808c2a85df3cd41778f3515d22c945968123084e1b7448e40378c46002c1738561006e0be61ce839b185e30d408e88c318550bde1ce839b16ed00de2b0862300160b9c01b93b905ee0f8c311800b0492079c1cc8aef15ea1bd408e827908862bac3338ffb0cbe1c648838a7d0d890bde2b08b27165a04744618b22806f002c79a85610c460b9c17b862300160e6401b8afa85ef3cd45998ae9164e2cb43788597123a110c40488130fce1e442a486d102ba0dc2176c00b0006063c37482ed05ee3cd4177804f16490bde1ce82f685df1ba41cc804f15d90bb6005800319020b9c19f8249031e1ba417684e9107e0be417783191bfe4922177c2ef19010be617680030016320417384e9067e09240c782f903ce0e64565831720721d547fb42f980163204274862b067e09245688ae9120a1c9428985830ab21ecc3ff88330d52199c38c83dd07c643c42ca80d5224e23442e88a21164605ac779809500de383a176c003031e1584176839d05da002c17bcc8105ce0bbe12484e919020cfc1cd806716ee0c5481c94411cd90bb60058f350016320417382ed252e1ffc0f3909085db1ba45998b270df6) (ReplayFast.packedGroup 6 0x23c213818f02420ae4295407b959201ea0c7caed16922c5c56a8a230bce08b483d4059800615942b1800b0c5601641a98125831e4464118812d23221a1411e800c81eb183c30b885e811f286450d8a25084e048c2869031130901ee24685d50eb50166001800b0c5616042b2805901ea32040188427209e20cc03d828f281a0f7434581c325de082a03dcfb9217a01ec996808e81eb0164001800b0b0215942b183c707a63ee485e8677086a03d41e881f522ce19c405481531f9903d633b80f5247620cc09292ef167e0c4c27386a6824b2d5448a8b6c81eb2bb458b8b4b076a497202cc003001618ac2b2805900623cd407a940d07ba1a2c9778b3e81eb3cd4224828e80b3002c12485650ac60f1c1e9918701ea064409283d103ea459c1e780a9068203bc02c81b8824b461c0c882490272049459f41918892064207ad18715da2b5447b822d0f924e24155811f169619dc3e38a22809f0d4c027911901ea08f48c842b98fc2203c4e68af5130a2b72153c39b0125063e1a9818e821f0e6c08742858736315a11bc22b228908c62b2810c831f00dc93f408f81260e64597407b96460e64575403180f62bb2014c4271c0d000e0058003005200c41188003006200a42b3808f232208f412291190bb2002c0c742318cc2188c109c9c90f29063e08686852755026604c8b2c80a31bbc3378231142900c601880510c46000c014856700160b9c10986610736063c2f3810f073a019c7628c2b050a4e8c4e482ba8427002c1098aed15d208dc7638aea846f06643ff938a8427188c005807b04260f741f183e52902070c19a8a830732048c5968b2f0bce1e0c7678b22842701ec147842708920db41b58a390c0501f637d820a80f70e645924031800600a4028862300160ccc82d83d3078e4d6403d8031086a01f41cd8213189d01f621a839b066601f4109c42700ce3a5413e8277036a44b473e403187a20f3c199866109e629240188785041d00c62798a490cfe102477391590d6a249c1538031009a0c2203ecc5300ce179c7628d11187901ee311807b15e22d145ad81230bce4e847678b5d01762ce203dc6230cc201ec57d8ae715ea1bec4e4932f143616141dc8e1f15d501ee82d81db0666159c31186610426109c36c87ff10c2174c2e692ab09ba1654524866702464e8403e8b2116862dbc1da8c790f8e01ec517407da4fa01f459e4213969e2c5c47b8b49076a1bbc70f8863166a165403ec585139231ca028c02900060ae4005807d05ce3204028839b11aa043e1ce8c2c80a33204173823707322bb444d842700a2219c105407d8052000c00583d3078e043c03e82130736313c6378427209e1bec03387bd167e119452b84dd09ca310433187c7013a164ca4a809280fb002c1e3810f073601f462c88d5190501f61e386fb00fa315c59f8a11209e1ef426790b1189101f603e83c7001618ac27488d50c9a019c1668425216230f2166c98908ca024c3de87c30cba17bc3e387b1107610dc61e42858176024a087c10f15e22d145b08b190246109c37d83b50eb9043e15c810f15da2bec57c889b0df6014459f410f821e2d3c59084270dfe0ed4426410f8df6043c5a683bf23562132087c2b900fa0ed458b88a300a101f6374812a8053000c005810f06a6446403e8029050a0d4c2b0862301e90a16087941b00060d4c03e91190016233431542318c8609f497c418f873a01920b2c18f15dd043e001800b021e15841e982e707ba05941f1862305f2158431182e7050a2bbc1188af4850b1f5496385610c464ee40fe82e7031e0e645968a210886047408f8b231eb6238c48284f3050905963748c81059a0e6c2c1839d00ce305c9c282bb21623ee4615816501250b360e182d70dfe2c4c1cc8ae6821f000c2cf810e85670e74617418f87322c9a087c0030016043c0c7828f851e0e6c1ce8c3a851f4844599418f8006043c047800b05ce32040c7856100163204173839d073613a461786f10b2e39cc2e588f327ce024c3ff866704fa17bc40584d70c061094615418f80161584374818f051e094c577428f87762c9c129c4e90a21063e37d884f031e42843888aee838748d41d983bb15cd063e37d8845100a0e6459384e9133d043e047800b078e043c0c7821303860e6c6414213873631b20e1c18f0016023c2b083c7021e1ba41cd8c6300ce216450885911f720c7c2f48ec5217a31220c7c00b011e0f1c087818f03860e6c63741c38dd2070c1cd8c2909d24e1453085911f72024c95f881110162014419892b0ba5070e115827d27ce13a42ca86af0e9620cc23391c50f623dec625418f8016023c2b083c7021e1bec0c782130386295c2c88fb90736316c04986f11479070e9c490d10736024c21281c2842715843748221045609f41408c5b0de2084c52b85911f72024c2f491f32752202c4108c410c6e4b32109c56118b61bc437d8721249247cc2728093038751ec620418f878e002c047810f031e0e6c3fa85990125063e115827d1582197404984e90bd219ac4f2914d2611043e2b086e9021e2dc45af8b5523562162087c6e9021e063c57d8b61164213a437f83b510a2059c36d418f8df6063c5788b19076a4e248688b5d084a51ec59c418f8dd22b0432e812b0fea0c72087c3f305721ba40878afb16c2232c4638b2109d20dac37f87052562))))) (q (q (q (ReplayFast.packedGroup 6 0x9240ed80b500a6057c02fc61302f5014e7f48b66806f000c002803900b2188c1e3862700d200dc1cd8a5918ea4e146104039800a189c01c805322fe47649ac871280a7000c00286270c4601a41e38ba9011a158401c804d0492014c0a685610c46071a029c03907a2158400286230c4e014c3cc80b50b8a0f3c09740538ac200142f786230006189c03483c717520234026824900d901365b48af316ce2d4c37684e90b2e1bc497b8e73167602ec5b24039800a0f1c2b083d102b500de5798b1b16ce28a43769384800b001401b8629049100de0028249000a0a44200800507a60f3c1e880370446035455880b30acd00de1e38003011a076c5d490e30442436c8038ab10ace04e402c887d0a3216bc01b8015009a113c42a803121fe2144682848f111e3b9201bc08d0b0a315488485950e4244544308098800b001401b8053006e000c1e983c7175218a400293590072159c02f824f00ca057c0df8381075a4f1a01cc62926b2076c00183c7011a2ea403483cf00be230c289807302be2bcc59d86ed243d006623e821c800b00dc3148003078e01a41e783d1003204e42b3887d019610d400284010d8602a40528f37070e13bc2aa81df0072023a002c003016a4d6486d8ee700f6022400240cb9d8e00da00cc03700320ad42004019800600dc31488c30ac20f441e783c707a602d49ac90db1dce038486d82c303b602346f392510cb214b40a185330d8a513c41b815f0032018e3768af2808f086c13982811cad00de315804700c60cdc19380370e5227245518664806f0f1c03183d3008e25e41e89073052a1584001808d175204e443e93070b6e13fc21a80311e6e00dc2aa849d0b9205ac7184063808e15841e983c708020f3c1e8806304460354059c0cb13924c1c33240999b8e37145458dc080c7076c0018059011a2ea409c887d03f60cec07680fb01e60a5c282838700c63ba47f48be4808f0f4c3af856701320a2c1e880b30b2204541088129008d02ce1e88567078e02ca04cc5670ebe0f1c1e9800308020f4487880990b22075c3eb84030422045c0d08d3523ae13fc1a3806281331d7c13885830a262b0412187d7080615dc20d85f9288e26ba047c18b1451021e0be8983269501ee0ca827e80d3319c1cd8b5880cb2da45798b65251e2d8a031d00d17e5016637586ed18a100de12f8f60806336649018d828043464488c8127025a00dc11e81fe802f0f0416e400b83b6299a001c003018a030c03f801f001e0204005802106a6283c01792b9223204dc00b85630b1a4ecc02781b30c2e175c9ab4017a23200bc06180b90402005a010c0030016003c0618023003e00c402c856302a6159421d80650042109c03492c10c460eb4171806280d3093405c800f00d203140f5834505ee4b0c0da4021800601642b180c3003e054c06280850042002c1e392bd00f6188c1339375248d01ee00180590aca4af41e38563018e008c2268031010e0f4c03d40598062002c001824d0172003c03480c300fe007c04080590276023c100823b0576063414089f4811f000c00780590062002c12680b900d2031c06280850046020c01083c70876023c95686350c46233c133844f02be1afc35c86c30ca6096c042800f004610ec03f84a70605023e04780590062000c05c800b001e01a406187710b0e1c1c0fd87a708160852047c0590acd01961cd890880b34ae40014031800602e4005800f00d2031c061807f0046007c040889d073222a4018856302a64af42b288b310d604e4439844d087622bc0c584270bae37ca018c003001622741cc88a9078e229445b92b9115e048c21386d918f21ef43ff92c31336225c95688c48007002c00185630aca00c41a98125009d00c6001858100b24cbc01880030aca023c087842700b2188c2b182f710ea20443e1839d0736019c03282b308861182047c00300b2188c01885810aca158c997808f031e002c2c0932f0492115421a839b0272109c033904f0f7a1184232844109ba026432481210886295204ccf670c8209f40548f7c811f160411b82170736314c5bd8c4d1faa019c22186f504f2204433387c308e22a7c23040598062000c2b28563001618ac02c810f084e026404790b1287e018e1ce839b0566024c0318c2a811f000c018800b0c5601642b2810f084e02642c085630576023c03e828f281a4c1407a408f8786080c7dc808e8133002c640824905ee0cfc114831510ea40cc40593111066057c7368619206a116c3574059800600c42c085650ac60f1c1e980590e123ee485e807b07a207d48b38671079e0cc405482e102a611fc0db850b0236026421385290fc2203c30192cd0e35026621a839b153e3f3203dc07b0736024c9d1891514a9023e48a809280f70a14374839b189a3164136818101250166001800b0c560f4c1e380310b0215942b180591b6e0f440fa9167079e0d0427a80ef134a518c0db82270ae6410c39c82cf094e006c332405980b2002c03d869b07364e1c52a407b80b20e6c0908377011e01ec9d08092811f048412b4059850a0e6c47b823706ee1ba45bd8c591056210c8688093101e01ec25a40318006160402c932f0016000c2b1856500b2188c027808f0062026421389cd10221f0c3f181650a1a110c2e08528811f158c2b28623009e0f1c047818f9b6e1afc8b3408f831e) (q (ReplayFast.packedGroup 6 0xb5c1ee8d0a806300dc2ca877b1a16028200cc00300be07f433980191bfa37ec9c74025800e001400d85610cc6000c012809d0b2600c40b99007095e022c20680330a3211dc78482fc80670d6c340922e8063164c04e86630e3e497c44991a701cd009602f80590ce6014c04c8019a21a1a245484007804a001419583d300360f1c3138561079e0f442008435000e088c3cb801922aa146405685870b6e533c2bc81a11bde0b9200cc3631f7206ac0d1814320da0064120802b067a111a003c32b0802076c001856100b20f441e3808d0c4e21f426881fb01e603b419d80070472090414484a9030a00cc9db80eb00624f2c88a4025800a198c195806d013a0092036c32b08020f4433181fb012e02ec107401b8c52006a016c597016500963e3820e8037006c00180251eba023c2b28627022a3dcc0169371007100b600290a50035009600d800507a60cac8b38003078e134404684010aca189c02c85dd1f7213ac08782c1004a038463a40258e424a948f9866f1ba5006e002801b000600b4012805f1eba023c2b386270b223dcc7dc82d500f1009600183d30656189c2b384010b22076c7dc80251b8a371c0368dc0804b00946df8dbd1b7201b60c18140804b00946eb8ddb05aa3772012c597004900b600290b10037006c01681fd00063d74047867300da189c27f8f732772060c221901480f30224049406d8006023c043805f0b2e3d742e687fd21424a243138f72805b159c00d83d30c4e0f1c1e885130fae00b463540258582433443188651b8a37046c183eb098d006e2b391c5000900661af8118800b00142b1801900da01040028003078e159431183d31752023403c80250b1a07d48b380db079e272490383410cca03bc75881b3044e410c2b982cf003500960658025073631d462193a514b101e631180050aca01e40fa916707a21f1c3cc83cf25420d0476a9009012a15cc7588739094d01e6002858b0006159406583d3078e02345d4824910fa04e4012807b080202a412e80ef1e6e0e6c0e7838700f2296203dc3c726b225e403d402596a61674514401980da0104036862b01e200141248003078e02d400c86590d7e459c1e8840108d64d643198251201900664e480050aca04e49d7801907a21004054846b1e6d00661e883c7004a0ca472e86b9003100960028565000621f409c93af016a0f1c12483cf08523de4012818502a60eb479b806f23b2004c76d91cd21e2077c7b140258492009400892e521e201bc053815f01d20aa2078c06d0c56115400240cb968e0e6c62840b595b60e6c5c0406d800a158c06580f1016a000c02c86290c4e3d74047811501ea021c1ee800500062ee40858c33170231c40368c2082170e64085406d8dfe01b2085c50d0006357c67b812311d21bd422186ff069a1f843ed871d0f821f9c2f688ad0a8e35842ca816302161f6423180c109ba402207ac0031eba2ee437d872101ea053c63840f18c52032c05a800300b22ee43138f5d011e21f409c80f1010e4ee408a850d1242000c37f8de908860f7468d4115a6ee34fa078c6fb109e227c8508a8b1b45032e00285630c52001400180cb053a379a065c005016a0f4c00180cb18ba31dc628829d0df621f444f40cb816a03c406540f58df627c2065c00507a6000c31383c7011a032c087829d00b221f407a410f9b7e37746d48d8f26e2375a07ac2c101ea210c1f5810f113e1d742118d7e821f368c2638d7481eb36f46d38ac31baa10bc6c6850d263a110c97087db02c21f9c2a340f1800a03c43e3821e81e3000c05a8059000a21f41e980030c4e0f1c72c808d019603c46df8da9158a34846eb8ddb0a1a398444240f185820384421881b104a03c444f8db91a1e18746dd40f19b2a368c5fe8da481c336f46d38dd51a3e376498e850d0bda0baa065cbdd13e22f4a05ac565000902ce37882cb014b452479140a189d22202036c6eb0906211433387ef04a900de2e585891fbd001601b80050083000c6304037806e001403680030c4e2ee402f8f5d0082158402c82d700a644ec2c382252215014e0fe8673027221f46f14041800600140368f5d00be189c0478041011231c416a8092808300dc2b3800500062ee403680530b220f7431393b90ebe3d7402f84e90a2624144bd874311c613fca22815305420a340208a9b02963cfa029c6272772000c0368f5d00be13a40fe867300a63fa46fe80f109fd00de001800518c2189c01b40999fd23d7201bc003000a01b47ae808700be2ee401b8059014a026405083990b9222046af40a580b21bec42288051eba424402f40378ac200da050c6ed0df61c8443083991fbe357a047cc5d0732352a01bc003000a01b47ae808700be2ee401b808f0133079c619408f8dda079c6af83971a9502261cc8d5f1a960b546b0403780060014043806d177200da043cd6518ed00e66cb8c42806f000c37d805f006e1bb401c406d800618a4630405f98ce0e646aa40538dda37e4638844318b900e61cc8fe91ac500de63b8c75014231c2002c3d3000a189c01b8039008f45fc8ec9359262900e600180050c4e188c03483c7175200e402c803700ca0f442b3824900a610043cc819b079e0354077805f008e04142e4808704b2089c2a988b50c4101965b4812b16cd014e0028623000600e402c8567078e02345d4862700d2) (ReplayFast.packedGroup 6 0x2e5c5728acd045a2c22095c39d21dd04a60af90ee824f1bec378850d1045029633580a4824b0edc14d834f0bda19a42d241218c3a419484b4119a84e4cec0ab4115951645245fe4113961e0004609410f800632641ce8b02821b202c494410b8dfe0ed416b4107805e03d2035c4e300d503d60018ca707320e7460a8001162103c60018c9707320e746028001160103ae6048001160903a637d889e81cf2dcc60288271e3103860018acd07362dca067c121023e301a066c15d1c59032e0a881110bc5010e0218109034a04d2063ca750cde29c2010c1bb0041026e13a8f0880a3000c09e8cbb01362d140008c4f018e34f431486271b3201441e9838f1975031e5a280010859026e017838d189d01466cd8da11b3e026c0288bd081371ba437d84bf168a000462783c1045a0822028cd9b013601445a2409b8cde0fcc37486ef0df609bc000832b189e28549528221076a342405288eb1b3902569e09339267615e2041ced701030c3ca06400d8b261c24331865b01061c5c0c9802f0492094437286e1018e02040bc85710aea0f4c38c80951fc2444426683f9094e4c6404d800c812b07c404a9407094d031e04190f5092200bc289859319463f82041c02f0cc6196c06380cb21ea05b40f88095269e046c2c993ef017e033c07080cd07a616cc8c380e70aee1c642338667010603a456f8adb159e333495489c481d303a458e8f45163503a64e2879f0f4243fc412888f045a4aec5b24083a30e2bcc0498acb15ce17a4041898081cf15cc2538e9f08010386124922d03a5033e1e981c0819b032c05f90f5012a164c9f785b30e5a033407e872f094e11cc2b9871926b600e2066d3e50197164c9f7872d1fc1031e5ff8192818b10041808340818704e409b804921a9012e0258efe8173153484640b5a3ee1c62059c315045223ea056c7bb260e16e402940a785e61b1c4be40a5937221941f58df5147a0a7c9ea409d8dda1c1204cc00315f60e3c588403d89d211bc01e883502d61efc232408f9d8a05a4767408d811a023c1c98395005e2c9a04bc8e3086a128c758402186aa0082047c395071e2bba046c003160a000c1cd839d181200bc64d408b899644fa044c585019a4a0202cc6e900b1021e297843a810b004ca2c4083869a0d3c572407f8cc605da03dcefb02fe3f2203cc65d28fe0c1408940739c223c5c22d8f1a80db2cac0f38b5880571eac01540698c7605743954065a95622fa02fc55710ad0176286924a809f02fc05e83e6808f034405e80cf0d864ed2020c4951bc100c606780bd068900ae398871880470004182830b07dd008618083ee803322ec0678018803f0004023401b80ba2caa00cc0f90689003e05f91fa800b0a24836851a8007001400180191316003c00d802f1231006e1cd8627117900661cc839d1232000445e400f805e000c00280c70172021403f8023003e003c48c839b117a18a400c85630ac2141c4da813b0876129c091863b13410066002800f0172000c1cd88bd217e18a44fc89ef018e031406189cb25ea1bd400c88b507a63a1c4fe89f3014a2a2a00cc07f010605d4144828b201a239a002c021000a0d4c018838b003600640248041047a00ac3bb86130951010600280210032006c024823e806300c40108005000200642b08041009e1984109404f804200141a983890a9e12a4000801b2342150a020c005004200c400080190ac20a1c0208661265e1e548c881ad041a0ba2020c00500024e5400d4031800a0096000862a80430094002800100420014000802500320434012800506a6041c13188cd222500960038004803746440024019a2320012003c3530002013c1039118800b00642b180250032001c00280030aca188c02080cb0036017c1e983c70a1a02348f3803122ce07d41e8831105c23f8c2d49315134a046c26e852713461aba018c87d09a2227a012c019000e001497d862a8033001c0018c6100620064003800507a6000c0348561004a0f1c06580590df60194311805f14ba13fc0c1806d00e616549b085870a3215e47dc816d2396157403c81db08021af41c38311015204149248af3076a2c6a03cc8f1007a1ffc335879d1a3a271404940738df601642e592f726121ffc18887dd0802076c43186cf0a4a149c1b68ee480db2cec1cd8c4280cb3af43154031800e000c63085670032164400283d30062001c00186231f7201a400d80250de2165c52e805f030639cc1538b6480bf2d9c1cd8c748063001c001803107a63182018c0070006318400380050c56416c0ed803080a7456c38c404d8bb6393422b81891fba06247788f50806f00dc0cb403387fe00ca01cc25b067100de752845b08ba4212019d27706490066003800318c20064003800507a600cc28c856107a20f3c199905b0cc2000c3118a5d00e604e443e90db0bbe4d6421a83571dce292435a82e90c96005431d844f03de2cea019c019000a0f4c82d81db000e00c60018069003621a40124019800e000c6308019000e000c1e980690ac2000c02c83c7004a1344018812b18e900c61cd8064804b2da41cd8c7680372d4c1cd8c5c8033001c0018c61000e0f4c00183c7011a1344034804d073631d462e825318ed001e314801b0ac6001c012801b09fe000c7ae805f0072060c00c856100b210d408a86271ee600c404384231c0a))) (q (ReplayFast.packedGroup 6 0x12c99a80408257000c00093112956040c21a91b50cbe012c150410380024c4429b82a0806f189c3148cd519b2179c48e880922f6040c5ca832b142a336c1e680370f1a412408f829914da25f4656812982d24ea2081c62719aa18a466c891d10221f0c404881f0bce252450a8cdb079a00dc30e878d19ae047c53682230f8e3f8465681f7084a48e466340f987e6335c1158b070c4e18a466a8cd90dde029207bc3b7079a308a079cc7101db505449440df871e000c03540c5835a069438482e1098a031206cc5e71155035e311800681a7000c587802f07262cc2068c6e9157902fe00190ee810f103c043407781a201da05bc003179102562c287328107000c6c2406180c24fa203bc0d31e8d01ce0b18ea080ab0154598839300e5015602a807380062c3a02ac38f005e2be2019c03300ee31b2019c0550106024c0198c6901be02dc637807318161bcc02a8083012600cc634809510ca4b4c3d140b798de01cc60586f3006631a404180930bde025443287a100aa197401b870f0cce253c14c80b728c101ce63786fb00e601540418093012a19741e38c670dd2210c05bc9c914ad00ce35286050c5602dc605807300aa020c049809510ca1e8432e832b08022a2c63783cd006e19b405f8a57074620bc14c816d0e7e00ca05fc0550106464c04940b7812a219403983d3151631ba04ac05514ba319c62080550106024c32e83eb0fa6203c9bd84250bca10da041c00318ce302c35285e90106316c04a80b71882508c0a484e509fe10947328fc300c2238c15040b7a38a015204acc5b122a0142041c5e901063104272842526f620443e1856100a24e840b484648107297402ac05500e730c4001842080ab000c03b8c6d00aa31a40418c670bce01cc2b08051084e17f440887e30a560ab43e38c4109ca254c4b28c6e80e7319c02a8c690bce302c62d85670886052403993b92846025420f88e30bfa17c479e409581063efc2128043188101ce02a8c6918b6319c2f3807718da020c4898c6f0cde236409d9365083e1374620814500e501563138054810702545bf807718da020c578831501261aac419880b28e6319a04ac08315e201dc636809316fe19ac6378c67016600dc1e682e68107189c633807718da2dfc04982bd18d1020659f805080ef18a402ac00300a901ce289890711be1edc0d2942a80ab2bc41ca8c0a806f00dc0138c1e80a7014421389ea806f000458c802f000600da020d26706f100de67a83911919009e001838f191900267c480091e81007600180370f4a4b442b1801d01064c1439b940d0d2e010406a80f31736014c2b2802700e646ec88786170c4e4acc28f80551e1204a202ac1ef21dd007696880370f4a503434b804101aa16042b185650b5651949fb84f901ee31fc556801d00aa036419780c31e6d015601b940d00824b4434b93f709f21e942d59465155a009c0bf800324a9014e07c80fd27ed010601b85ab0b0207442bd81cb23a21a0c020944c806f4b442d5803727ee5024a0687d900a61acc35d84fd0d0e074402a4053806e16ac3ec93f725a21604a048053012a01dc2b1808101aa03dc00e8f36812b07444db944c810300dc9fb94090c8a020203bc5ab006e4fdc2c08fd700ee02544ec84b3016e02fc0128138817f0d0c4b140b780ee16042d58fd7016e144c06140b7812a191403b9330812b00dc9fb85ab012a1f44278808181021a74a064095806e4fdca0684cd155a00dc2d58081281a074425e869c80ef16ac013807703a205fc00191d280ef00dc9fb940d099a02042d5802700aa11b429f80770006013a03bc5810b5615eca06803701024fdc266805508da11dc4f640558b56274c3e88aac806f4b442d58581006e01540f9819f0af60204151808280ab00dc02a80738b0216ac7eb80270aca072c06191d280ab4c142c085ab006e3f5c1f283dd027e17842d38963027200040ce40378006160401b90fb281900de05f80270b561c2c2c085c70396015406080d703e603ec07980ed009e4c1419781510aca158ca0693b900a61d4c31684b30c8a3d3421a86e704960f2401b910f00e60ebc325857a80e7071403b857511a602540398757096e1d6479482db057e28ea039c8d30b421fcc3fb873d016e0bc47f3807302063dd204ac1c5098215047fe82f105b6115c22d8e8a80ef01dc3b985a10fe61fdc3e280b705e201cc16d848720ce116c74640558396009c96885ab281a015418784d3012a0f9a05fd2d101f249bc46e940d0396009c2d584d3012b1f340fc40459b0a43bc09583951805009e96880451f6616ac38c814327ee01141e685ab0b02009c05e8923012a519406c8aac812b16ac0a18581079a009c05e93fb017e01149fb84fd0d3a18f4835802f01ee0f4c04a83a702723cda013c045004e3b220a1d3f7008a009c8148ec8808b16ac1e983cd01a603440228e6b27ed011606885ab079a16040fa894a804f16ac1e685810286052c0228577210e16040a592d1214a3ee4013414b828616ac1e983cd25a226940bc83d51e8e409a013c5810b560f340a180450aee12040138185017a3f82022c5210089050e2d58581285215ec38c851f214a134c7dc8480827b1354930413b8cde187c91f86a8826f382c8168eca826b51ec049404391be144c48380432855036628080d8825f38cc2a08e1c825b) (q (ReplayFast.packedGroup 6 0xe6c02280030392302405f80850c460ccc1fc8c0f08a6017c22180cc81cf292c2b185650bae07246048c07016a221409787e10f8223fc230400b80ce0e54001839b149603841e2801901f6158c2b285d70bc207246048c07016a2214712812f0fca09cc716874f1c46432400580e70efe129a07dc0670032000c1ca90db017e158405a8e2504e6092471140bf80ce0e541cd8003039230240428623181e04b4124844308a639c2042c39b00660e5400190071216304a00cc003010a04e429b8535017e15842b280fb26fe436c12382650032057c01c86c303350116001804481f704e429a856500064dfc86d808504ca211c99790bd09fe158400c853722ae00e409c85610a6a159486d80190a6e455c00191cf217a4cbc24d84ff108e038c0308ea3020603ea05fc0bf22fe158400194270aca14c429a8537056242f499784ff020247a48648576817f1584001942722fe021412381b9017e000c1ca812c817f1584001942722fe159429a8537056202fc3848401020a1b043118451020104160cd879900320402081d1a3243207344b140fb810a1b2405f82210ac2509c8bf85350a6e0ac42b281031f7210040e5937f21b607ec773801901f6249c85e8e15060e126c58084810911040e05f85610aca509c29a853722fe10040e590db0f3607ec00c80fb060e092c70a82c901c1038e41c8ea908ba240a06ec5e701b90366921840081af0f0406c40cf8dea1be4585407b8b0e1dec2db807a8187301465788fd190d02d60678a690246292a058c0ad12a5028e9e0914702a2028c0d740a9805e320a012c629004a2b3400b8b10813733246718cd3005a337a012c629160a2c440128b0680db29ac4208a6c80c7246c027ccc91082334a018c7a9198900ae4608b92804b165c82d81db10c50066058844c801f1ba40314007803a000c01285f3005e003c027800700020194274801900564e3401888a916562c4c37489d7144204c40aa804b89fe0a82018c4e900020e4c4508b0915fa1ba437f89d707662874926815501e100ae274802b0062266c23287ff02d21f742958b0307262c92018c4e90f7a1f044018fdb164a413c595402b80360e4c58184271611006602780250002001c001802f00ca13a401585f300320c447bb833f0062041416f823d048a4d0498485950e32474c3078355271a0dfa00cc007000600bc00785f30056013c000806509d20064099804b00ce0e541ce816102ba321464f86e913ae299404d813100da09dc712409ba68e043a036c04f09d24cf4522404b80060094017800f06aa4e342b3804b12cd006602f800101523ddc00c8e4902d63e72032c055072a0e74652405f80be09dc13d8e4080bf38f41418fac80b7042408b819f0185013e001804e8057000401585c321a9013e0278001005e1de2027c39d009d00960038024809f00041c98003160d012e1c5902f0c2a017c38c40078be6000c003400f80ca47c48874007809600bc976804b01ca159c025870101ca10d400784dd0c46158c2c68007277243ec08c813f0e31012e311802f0002013c04d804b01ae0fe402d804f013600bc05a806d0a6e0512036c00f09ba038c027809b083e01b4017800112a2053c0af8b4724ba2d2a025c04f013600bc2b18561086a197c025404f8c46050c1aa804f27723094081404f82860f7c31190d5250e0f741f0910f00da003c26e802f009e47ac183812b000215940874143801e1374017814b0006050a027c5630ac2013a0a5c623005e4ee46128555089e158c2b0814a80db188c017852300da4ee46128555089e158c0a5d3ff0f9501b6291802f00da026c0a6814b0ac6016ea1183f100b5053e00784dd005e026c0a680b501c610d4000877f24ce4cbc1d584a0829b0d4c34092672449012e8da804b0869052e291806d086a197c8da809b005e012e001804b028b01943e540b58d720c0405a406d80da0004311800f09ba000c1fc8523009e158ca118307073a00045848b0b0cae2c120a1c065020216ec0fe406d8002188c00784dd00060fe4291802f009e000c2b19423060e327c65086571935013e0008623001e137400183f9005e07f42b3849d258e07bc35c941880834c0c21284231979003e02086b70e3217540ec8623005e00048bc944100da52ac027809b016a003c38084791e6d01b60008353000e152c2a9884a809f01040009441005e1adc38c81d922f21754311923107f252ac0278fcd072a01b4039840480db00bc000806d258e109c21280e50e022cd2027c0410d6e1c64a558001288200bc0ec91791e6e013c7e68427021e14d48be404f993e0e7458440418c4600bc0008041009e48c400183f92956050c2d885610be60c1c0308101021e3a8c0fe84230e024c0a0a1c5f30082188c0279231000652ac017812b027f175c080412b8ace03940fe8100809f000c38c86b1241e0104311802f009e0d5488783e10e12040c8a385f3020206a42ee81fc820702e49dc404f8002188c020802f009e474c0e581d502561584081412b805e188c020871900020fe402791d303960754095920f00e2159c080841726b602e400a82a11f9a48f41b98701020a19da095c0010ac6040e03893b902010106017812b0136000c8e981cb03aa01042b287d10869026e1aa90d527e2104404d404182561c6435886230c7e040c21a91b50ace) (ReplayFast.packedGroup 6 0x51c66240318df600c40408cd28063028405d82d2802300641e68567000a0f0c376800b00062c1c04c81e10df6004402a8ec71612387c58040118df61814117938f0b2a022458040058032001400880310006002c0228a1d03262c041e68099160e013c2b38b0512fe210402a404f8016011400188a1079a026437d80190dda15845818123084614ac3ef807b0e060382018c605000618a401883cd0082064c5378a6d14ea29dc063806d0d96158453440418c52000c020856100be33840278ce280bf000c02b805f19b632b4663842511b1017e001805700d6017c65b813b1955017e0018425023a018c668405799b2333c08e8cb48083000c0208cd919c2330c65a85e7011d0106001804119a6338c65e8caf0cde00f6211803c80831bb42f380410dde19bc50a836b22ed01060018cdb198a023c65b40318c520e6400180b714ca329464f84e90062326c0208ca70326158464b89311931010637791ef0e1900c608e819301e1004600280190732000c2b180110c5200c45328ca5193e326c0f68c97006b10947658bf7247100c600886290ac600140018565079a00c45378a7514ee29ac4bb8a68806315942b1800322ce07d495e8db7064e0a541e59423012e3cdc7e69043059e040427c80408023181400580030061001630280190016000c00280110063011450e91670b1a1c2435f862a8023000c0088031003a338a018c5630006159400e803119a1004e2b1800319c233bc66785650cae330a008c6290ac60e6437680030e1600442f3900f0696333c2b28cc30246109c09340118006327c53781f50b1a0c8c24f8708800b000c00280110c52004c66d8cd9201e334a009c0110c52001400c83990006004c6428ca5193e329c1da8886802718a40018013254e1bb400180350df60284023cb9d01ae3382015c003108200ac027403599c632545cf86ff01ad004e3148003037a076c85a90b10026338c65b8c950dfe0ed470f40138df601ac2e987fd21422a2c65a8ce10642387a008c0050032002c0018a1d04c2004458480d71d7a0382008c01900160264377800315fa0ed4376803f00a9001600c86ed0016000c00280451142287457e8b070dfe0ed400890b111922c04060801300aa1c84494401387ae0ccc3308e7e8023006437f800b0006038406b8b08800b006437680030c520014531826914da23bc53a40058c5200641cc86ed0006001405b8c8502163292002c6290032000c008832b037a42c41ea81db09fe00d4002829321824614172801320da0ada01ac6ed11c23f444a4893d21be41544aa40058c0a42c401d83d7037a088c00188c9027a001425d815d0792072439d80ca800b06f430290b1007604f4023832b0496421c001811b23e2069c24280051c2a030c01a8e16808f000c0b48061239e12ea01dc1bd0656000ca2291d706ca00ec21e8dee8023088c3028019000621bc7f083d7210e04f403b80110b261c240238401052a015c1b280ab094606da02bc0030202451c02f4047800621bc1118fe100ee011c3cd88e3094d011e001886f04463f8403b813d07ae011c253918500bd011e001886f07fe088c7f091d706ca00ec04a8f088077000c14b87fb0026021c8954011800621bc1118fe100ee04f484383d70c52181400c804707fe015c00886912036475c3fd40118006017c14990c10076004c00890f1238601a46578b8f195a037c157405f800612ec1b7815d01c6027c1e440578032000c08d879b112a214c8f88485195e2e3c11680c2808f088c001840101460a540808f370a6e10d201fc66f22ed00e636d86d708e90066005800315ca189c6078003003200cc2b18c0d0aca30243d48c068033000c00c8a4b00162b943148113181a13dc27485e70ffe200c405904f07d64dec6038219026a301200cc00b00062b9431486270226303c6068039003200cc2b185651812195c60340198032000c601800b15ca18a40898627181e30340f384e9007e301485880c916e500fe9c58bf51d950066005800315ca18a43138113181e303400c8223000600fc8589209180a00cc0868eca807f000c47c83cd18023f845b9803f180a3b2c4058929003a00ca01fc7c70126048401985b50afd00e60018019a01e3052005c26f008a002c9ac80570801002e1cd826f008a002c00c81f500660e5400180670072159c2c8803f008e30146068e65084a17a45fc80931f720382023c26f008a002c00c81f5072a0e6c0018193180230341cd826f0f8e024c1ca80030e0242c460980b301c100e6033839b04de0114005801903ea00cc1ca80030ac2301c606803f04690066022800b072a000c1cd88f9080200e479b94230ac2006201cc0450016100401c805f1e6203f4022800b08020e54023830100060e6c47c808b0c6240143e6405f80ce000c8f8839507364c8c01f80330ac615944d2904b208647a49f18100807f13a42718c130e02301201cc0ef0189006618080031e6e4f040ea854f0aaa06c40d7815105fe1c1c2c9803f01de004408890e90072035416c83b100ed002e1ca839b0006292c00c800b1e6e019ca1185610ac602d401981e11c41002e00c83950736000c03380e721b600cc02f8561016a002c8038c1309d238c2005c003072a011400c839b00ce039c86d805f0ac202d49bf862304d6002c712833304ee38a202fc067072a)))) (q (q (ReplayFast.packedGroup 6 0x23c00940198c462bd408e80138e022baa008c005071e002c008801315e600141c7800b0c462bd400485e70b0a2bac08e808f011a15845764013801600141c78af3001600141c78a1b0012015427b880307d613a400880450b8e000c0f186af15da0c442b0858f0a6a0364a11804a8023002c002838f1436011400480130126006402a84e909ee200c1f5800f22824e140084019800a0e3c0058af3000a0e3c005862315ea004c0498a1b00124e8c57685610465005e14d8fb68027002c002838f14363ee456592510016015400484f70ffe0114002838f0016003ca4793850df6004657383cd15f50026002838f001600cc2b18009008a2bbc0a486f90aca2bb4286801115ea188c579842700261fa42a28595002e1f8440792dd0bfa024c36985811f72006450d92d70b3900668b389a50f8e036a00bc005071e002400580330aca2bb457985631c162bba009c005071e002c0048af300661594576856315de202c3ee819925ba221457580930f8e286a008c005071e00cc2b1800b00122bbc2b28aed0a1a1be40a484430a8e1fa43f687dd103622148fa8a1b15d616343e3809302de2ff402a4009800a0e3c0198563072600240088c33185e15943d48c2c802300440098005071e39640194013800a0e3c0198565001218a42b1801318ea317462893711885004e002838f0066159400486290ac6179c0098017189a30fc0949372802f1ea401a8c3c8027315c631813718910046002838f0066159400486290ac60074049801118ee31d408a8c5c802300440548c571266318a008d00f18ca104c62c4009800a0e3c31486270066158c1c9800b186a317c63d8c710df200241d083cd18fa1bec00880a5012500462b28c530ac6317c0488e5917063114272819900ba4e1c419843e801300141c7862718460e4c61a80330ac6317c37c8c710c52159462984270a1a0d3c068809301222e0c1db8c7b123e000c86b8e59188a10d4272819926f201f43de844118fa1194a118fe100ee0182002c0190732001400980110016000c0048b071616188c02a8b0903c62c0c2b08b05002e2bf41e682530131005e001800b001200640028b0b0c4601540088b071612078c5818561160a13a437686ff076a0b5c46b80988013006400280110dda000c314862719ce337466a84e903c632fc2b08ccb0012324437f83b505ae235c67440098c4e0014001862919ce33740088cd503c632fc00c83990026005c2128cb10b1e13a44a6807500160f3485e947b19d247f40044017802e1ef43df880b0c060dac30d401789d2000c4cd84650ffe05a440581e9013a180c9668b99192208847f28ce48023001400c83990026002c00185630aca004400b86271996337448a938719ca08b40488b98802f002c00280190006159400881230ac61bb45858b050a1a23a458489930fbe4e1c586836b025a01e4323868b1621004e00180830c4e3282008cb030c4e32fa004c6fb07321bb4428911f256249240f281dd02ce166c17a8017226d001600c83990012159400880050dda000c0128629002602dc64293851949004e00980190012159400880050786047c00185610052009c645811d0072321c1168a5d171500a600c80090ac2009431480130aca004400283c3023e181437680030dfe0d3401484ff00ae017c23a82d727724d747938cad007613942129082805300940098019001215943028003005200dc110935d065601fa014c0090b1e00640128629002600141e1811f0006078485e85e70dfe1bb47f48dc90f19009600985e7003200242b28011000a047c005800315fa2c1c2b08b05023a2c0452e812d0f19004e00c80090aca004400286ed0016000c584862919c2334c9c28c8e8013004400281870c0a00640058003027200a42b1800915fa2c0c58280cf110a14343ed883d0bce2c22004c563023e1bb4001862900120d2c66780131986338421385e7024d00261cc8187004a158c0018009191e332465e86f50886221428687e10fb61f043f3883d0a8e17949318163012211844ab841f015e32ba004c399004a158c08f86050006179c0158cb919121e34110822d17220cac0de94231d3605dc2f085d70012198c2728ca88057109c70382c4805300140c381390022006400180290c5200ac0288cd30bce109c70380528057159c1e1811f0dda0784015806b09fe37ac428402b8c0a297405680890b2a00c401588f701ae2e42018cce1045e338a015c42713ee324c5ce822d18f100a6002800b00062c0c5838b090bce4e8c0478b0d01762c02008c019073200442b28563000a18140058003004a0f340148099160a2c0c44287e110364e7c586898d0c5500a62b285630786047c00186290052338c66480e9197900a608f80030bce00ac6678cc300522212015c3c3000600ac1528cb880570f0c37686f500061ea401f8cc4804b15942b18003193632643d48c9e8023006400283c3023e061c1cc86ed0006004404180b703fa18a40f08ca5193e13a427b80390ffe2144116904f1bfa2e3464c91c509fd004600c8005023e002c00183cd002215840158b0701322c14377884100aa0094584402b8ac20f341d080030c520104a3d91c524f2026c018802b01f200da015c0030056011a018ccef19a2336c16a8cec802300641e680050786047c3768003002218a4020803119c6) (q (ReplayFast.packedGroup 5 0x3461c80090ac230b40f18c32801f00141c7800d072630ac00580090c4e30cc08e8c34801b00141c7800b0c4e00240068c7518f6179c0078c49023a023c631856118ad003e0058005071e003c00683cd184e189c63d80090b8e000c0088093015a318c9dc94230ace0524221858f217a2e1c1288016802300141c7800d001e002c3138011015a318a008c009000a0e3c00687c714be078432d800f0016189c63d85c7000614ec0a484432772508c2b38f990b1e436c9bf81cb200e3b9c891400f801200141c7800b0c4e003463d80a9001e318c2cb81490dee31d408e8443005a31242a480930fd61f1c400874914bd003e002838f0016189c0068c7b000602a40048c750bce1bdc2b08c57011e31242c2800f23921472007c0890b2a1c548278860801b00141c7800b0c4e0024001800d18e2003c63b866f002231742b08c51045e1654044803d188500464208008801f00141c7800b0c4e0034638800900060f34610800f2772508c62e8149088600446f6938514b1003e002838f001a0f3461086ff001600242b08059001e134416b400f8c4e02c2006c009000a0e3c00586270dd200341e681e3001e158460d93850162294a007c009001600141c7800d09d20f3431385c70006159c9dc9423001e088c2c88013121a317c60e8fe10dee179c03b801d0126006484b866912b9007637f87c71f7230fc5be83b71c3d00662f38c1d012619a409293651f9e2df461f832b014d004e0058005071e0f34313800902920044611800b000a0e3c1118627123e3f8400486ff002616f407f40138b22189c3e38fb9188a2e0c07b80f2802313a42e3844305aa3f1404987c709fd003e002838f001a000ca11800b0c4e4ee400485c70ace13a41e686e9001e05240088a5b023a110c16a8a511f8a024c21880430a7a02ac8d790bb1e6d00460028149001213a42e3838f03c24e1461184431f8a4e647cc400f801200141c78a55270a3072006c009000a0e3c005862709d2078c0078561002231f4632800d023a024ca3d8c4a8023189c379814102b2317a007cc5302823162006cc7d05aa3192005c0090b8e00141c7800b00060044009805509d200642b38aef0b22052437c8119001e003457d86fb0b2e39cc04991c91f722bac27f8acb04924bdc7d582c727cd0036002838f0016004c02a8009003201142e38567002216443ba80030232415c00e8af515e622741e680250e4a23247f0866503e2003479b83650155009657386ff23923ee4575918701d90076302862a8033002c004801300aa00141c7856115da078c579401380160044002838f0012188c57a8af30bce0064046856115da) (ReplayFast.packedGroup 4 0x42007c02f0006002472b8355000e00041b38e63001e397c00a8b0b0c0e110c73380eb0d6e0cec2668360802b000c0008623161200542139417084a2c0c586947b1601005e22e845902c63e640078f9c801b00040064009800e002200ac00101a5004e0178355221e016c9ec401181721132005c3950015003600383e91b220082005c005001609bc00990d5001a1594a00400d8022004c8878355000647c4006802f00161c2c137839d0aca043c00b93db0029005e86a910f00920d5400191f1005e433c9ec8015993e109c7e640118016158c017826f000647640389359240a4c44037917f23064d44a2080bd002a007c008804d073a2992009c00d005e000c38583e8801b0034002400b800a002c006c007020d002e002800b0df6005c137800300ca004c1ce826f001a043c31180031942327c2f3808f1d8e325a006c6230006160c072932f073a328464f8a65001a2e3200bc00b0d4a09bc00180130c5613a4002839d00ce327c37488d5021e4e34642938514ca081449288a68027000c1ce8c9c80230de49488170801f132405c941c801b0f1406e400b805e0012004c355004500160028629001500160078009000a0e3c1c9800d1872002c61981e3185a15843138c2f186a0b5409a400f800a0e3c1c9800d001e30bc002838f0726))) (q (ReplayFast.packedGroup 2 0xc0038001091617cc1c980131f9a003c004856500350026005816b005e000c00485f300e60d54003848b06ea00049638ff50021004e0178003000e004c7fa856503f90046005802f0006000471c800d1c820fec00d400f80160d541ba8221005e000c0048007002e38e403980f5001e115c72f9053074a) (q (ReplayFast.packedGroup 1 0xdd40178003000e46a424585f300263f3401780010006002c0048aff06aa0dd42f98013001e05ac0b083fb001a3902004c35506ea443c8d4800b005e) (ReplayFast.packedGroup 0 0x28003005e001c1f4910f06aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37785 : (runProg 6 (evenMask 217) (s37785,get4 s37785 0) p37785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h95 h100 h109 h114 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s37785 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7415,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z4696,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5313,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2585 u54 54),Z6471,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,Z7726,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),Z4974,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1920,Z5414,Z1920,Z1920⟩,⟨Z2855,Z6812,Z2855,Z2855⟩⟩,⟨⟨Z387,Z4262,Z387,Z387⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5091,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2078 u100 100),Z5532,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 Z3183 62),Z6940,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u109 Z641 109),Z4430,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u95 Z1378 95),(R Z5202 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5721,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3546,Z7145,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7493,(R u65 Z29 65)⟩,⟨Z864,Z4908,Z864,Z864⟩,⟨Z1720,(R Z5334 u114 114),Z1720,Z1720⟩,⟨(R Z2665 u123 123),Z6733,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z295,Z4132,Z295,Z295⟩,⟨Z1046,(R Z5015 u114 114),Z1046,Z1046⟩,⟨Z1968,Z5438,Z1968,Z1968⟩,⟨Z2876,Z6857,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z453 12),Z4297,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1209,Z5114,Z1209,Z1209⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5576 u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3331,Z7010,Z3331,Z3331⟩⟩,⟨⟨Z680,(R Z4532 u114 114),Z680,Z680⟩,⟨Z1447,Z5222,Z1447,Z1447⟩,⟨(R Z2425 u45 45),Z5773,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3594,Z7201,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,Z7551,(R u65 Z65 65)⟩,⟨Z902,(R Z4931 u114 114),Z902,Z902⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨Z2751,Z6753,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z322 71),Z4176,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1081,(R Z5043 u114 114),Z1081,Z1081⟩,⟨(R u7 Z1995 7),Z5469,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,Z6887,Z2920,Z2920⟩⟩,⟨⟨Z493,Z4332,Z493,Z493⟩,⟨Z1231,Z5145,Z1231,Z1231⟩,⟨Z2207,Z5612,Z2207,Z2207⟩,⟨Z3446,Z7048,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4586,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1518 62),Z5246,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2444,(R Z5838 u114 114),Z2444,Z2444⟩,⟨Z3656,Z7266,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7660,Z141⟩,⟨Z952,Z4951,Z952,Z952⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5386,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u126 Z2813 126),Z6787,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4220,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,Z5070,Z1118,Z1118⟩,⟨(R u36 Z2036 36),(R Z5496 u114 114),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2961 121),Z6911,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4384,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1279 121),Z5177,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5639 u114 114),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3503,Z7079,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z771 12),Z4659,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u95 Z1595 95),Z5281,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u108 Z2498 108),Z6039,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3712,Z7314,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z7438,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4707,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z6714,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z267,Z4103,Z7818,Z267⟩,⟨(R u116 Z1000 116),Z4980,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1931,Z5421,Z1931,Z1931⟩,⟨Z2860,Z6818,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z418 65),Z4276,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5096 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),Z5544,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6952,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z653,(R Z4447 u114 114),Z653,Z653⟩,⟨(R (R Z1391 u92 92) u123 123),Z5207,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u126 Z2386 126),(R Z5738 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3564,Z7153,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,Z7504,(R u65 Z33 65)⟩,⟨Z877,(R Z4915 u114 114),Z877,Z877⟩,⟨(R u36 Z1728 36),Z5339,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6737,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u7 Z304 7),Z4140,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5020,Z1058,Z1058⟩,⟨Z1973,Z5454,Z1973,Z1973⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6863,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z473,Z4302,Z473,Z473⟩,⟨Z1217,Z5120,Z1217,Z1217⟩,⟨(R Z2161 u46 46),Z5585,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩,⟨⟨Z691,Z4544,Z691,Z691⟩,⟨Z1472,(R Z5229 u114 114),Z1472,Z1472⟩,⟨(R u109 Z2429 109),(R Z5778 u114 114),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3615,Z7209,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7572,(R u65 Z69 65)⟩,⟨(R Z912 u114 114),Z4936,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1805,Z5370,Z1805,Z1805⟩,⟨Z2758,Z6759,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),Z4186,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5053,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5475 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2935 57),Z6893,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4344,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1235,Z5152,Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z5618,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3454,Z7056,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),(R Z4598 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1581 95),Z5264,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2463,Z5844,Z2463,Z2463⟩,⟨Z3668,Z7278,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3955,Z7668,(R Z188 u76 76)⟩,⟨Z967,Z4956,Z967,Z967⟩,⟨(R Z1893 u45 45),Z5398,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2826,Z6793,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),Z4235,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),Z5075,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2047 36),Z5502,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6920,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4396,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1293,(R Z5182 u114 114),Z1293,Z1293⟩,⟨(R u109 Z2323 109),Z5644,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3515,Z7088,Z3515,Z3515⟩⟩,⟨⟨Z782,Z4672,Z782,Z782⟩,⟨(R u95 Z1601 95),Z5294,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u57 Z2512 57),Z6143,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,Z7337,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,Z7467,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5323,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),Z6719,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z284,Z4112,Z7834,Z284⟩,⟨(R u116 Z1009 116),(R Z4985 u114 114),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5426,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2865,Z6826,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),Z4287,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5101,Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5556,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6965,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z664,Z4454,Z664,Z664⟩,⟨(R u28 Z1399 28),Z5212,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2393 126),Z5746,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z7181,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7509,(R u1 Z38 1)⟩,⟨Z885,Z4921,Z885,Z885⟩,⟨Z1743,Z5345,Z1743,Z1743⟩,⟨(R Z2740 u54 54),Z6743,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z314 7),Z4154,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,Z5025,Z1072,Z1072⟩,⟨Z1977,Z5459,Z1977,Z1977⟩,⟨(R u116 Z2905 116),Z6871,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z485,Z4310,Z485,Z485⟩,⟨Z1222,Z5124,Z1222,Z1222⟩,⟨(R u108 Z2166 108),(R Z5602 u114 114),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3384,Z7024,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u94 94),Z4563,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5236,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2433,Z5783,Z2433,Z2433⟩,⟨Z3620,Z7221,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,Z7605,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z916 u114 114),Z4941,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1815 u100 100),(R Z5376 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2767 u125 125),Z6767,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4195,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1100 u54 54),Z5060,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2018 71),Z5480,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6898,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4351,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1251 57),Z5158,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2220 108),Z5622,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3469,Z7063,Z3469,Z3469⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4607,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1585 95),Z5270,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5851,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3674,Z7293,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4058,Z7705,(R (R Z192 u76 76) u100 100)⟩,⟨Z971,Z4961,Z971,Z971⟩,⟨(R u109 Z1899 109),(R Z5403 u114 114),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2832,Z6799,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z364 71),Z4244,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5081,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z5510,Z2058,Z2058⟩,⟨(R u57 Z3030 57),Z6927,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,Z4404,Z620,Z620⟩,⟨Z1313,Z5191,Z1313,Z1313⟩,⟨(R u109 Z2334 109),Z5651,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3522,Z7107,Z3522,Z3522⟩⟩,⟨⟨Z798,(R Z4679 u114 114),Z798,Z798⟩,⟨(R u95 Z1605 95),(R Z5299 u114 114),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u121 Z2547 121),Z6215,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3750,Z7387,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,Z7474,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4904,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z5329,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),Z6725,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,⟨Z1023,Z4990,Z1023,Z1023⟩,⟨Z1956,Z5433,Z1956,Z1956⟩,⟨Z2872,Z6833,Z2872,Z2872⟩⟩,⟨⟨Z436,(R Z4292 u114 114),Z436,Z436⟩,⟨Z1200,Z5108,Z1200,Z1200⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5571,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z6976,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4516,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5217,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2408,(R Z5768 u114 114),Z2408,Z2408⟩,⟨Z3585,Z7195,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7517,(R u1 Z43 1)⟩,⟨Z891,Z4926,Z891,Z891⟩,⟨(R (R Z1761 u100 100) u114 114),Z5349,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2745,Z6749,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z318 71),(R Z4166 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5038,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5464,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),Z6882,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z489 u76 76),Z4318,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1226,Z5141,Z1226,Z1226⟩,⟨(R Z2187 u122 122),Z5607,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3390,Z7039,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4571,Z705,Z705⟩,⟨(R u62 Z1510 62),(R Z5241 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2439 109),(R Z5802 u114 114),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3649,Z7232,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,Z7613,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z4946 u114 114),Z940,Z940⟩,⟨(R u36 Z1822 36),Z5381,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2800 126),Z6781,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4202,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5066,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5491,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z545,Z4370,Z545,Z545⟩,⟨(R u121 Z1271 121),(R Z5172 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z5634,Z2230,Z2230⟩,⟨Z3496,Z7074,Z3496,Z3496⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4650 u114 114),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 Z1590 95),Z5274,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2489,(R Z5857 u114 114),Z2489,Z2489⟩,⟨Z3696,Z7300,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4070,Z7713,(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4966,Z976,Z976⟩,⟨(R u109 Z1908 109),Z5408,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2849,Z6806,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z368 71),Z4256,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5085,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z5516,Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6933,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u109 Z629 109),Z4418,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5197,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5713,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3531,Z7113,Z3531,Z3531⟩⟩,⟨⟨(R Z805 u76 76),(R Z4684 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1620,Z5304,Z1620,Z1620⟩,⟨(R Z2556 u114 114),Z6321,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3756,Z7403,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3761,Z7417,(R u1 Z13 1)⟩,⟨(R Z810 u76 76),Z4698,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1659,Z5314,Z1659,Z1659⟩,⟨(R (R Z2586 u52 52) u54 54),Z6603,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4086,Z7798,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),Z4975,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1924,Z5416,Z1924,Z1924⟩,⟨Z2856,Z6813,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z392 1),Z4263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5092,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),Z5537,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 Z3190 62),Z6941,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u109 Z644 109),Z4434,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u95 Z1379 95),Z5203,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5732 u114 114),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,Z7495,(R u65 Z30 65)⟩,⟨Z871,Z4911,Z871,Z871⟩,⟨(R u36 Z1723 36),Z5335,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6734,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨Z296,Z4135,Z296,Z296⟩,⟨Z1047,Z5016,Z1047,Z1047⟩,⟨Z1969,Z5439,Z1969,Z1969⟩,⟨Z2877,Z6858,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z456 12),Z4298,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1210,Z5116,Z1210,Z1210⟩,⟨Z2136,Z5577,Z2136,Z2136⟩,⟨Z3335,Z7011,Z3335,Z3335⟩⟩,⟨⟨Z682,Z4535,Z682,Z682⟩,⟨(R Z1469 u31 31),Z5224,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2426,(R Z5774 u114 114),Z2426,Z2426⟩,⟨Z3596,Z7203,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,Z7552,(R u65 Z66 65)⟩,⟨Z904,Z4932,Z904,Z904⟩,⟨(R u36 Z1773 36),(R Z5367 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2752,Z6756,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z324 71),Z4178,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5044 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5470,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2923 116),Z6888,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u12 Z497 12),Z4334,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1232,Z5147,Z1232,Z1232⟩,⟨(R Z2210 u44 44),Z5613,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3449,Z7052,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),Z4587,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1519 62),Z5258,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2446,(R Z5839 u114 114),Z2446,Z2446⟩,⟨Z3658,Z7267,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3883,Z7661,(R u36 (R u12 Z156 12) 36)⟩,⟨Z958,Z4952,Z958,Z958⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5387,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u126 Z2818 126),Z6788,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4227,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5072,Z1121,Z1121⟩,⟨(R u36 Z2041 36),(R Z5498 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2962 121),Z6912,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4386,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1280 121),(R Z5178 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5640 u114 114),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3505,Z7083,Z3505,Z3505⟩⟩,⟨⟨Z774,Z4660,Z774,Z774⟩,⟨(R u95 Z1597 95),Z5282,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R Z2504 u128 128),Z6111,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3713,Z7326,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z7443,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4708,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5320,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z6715,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z4107,Z7820,Z268⟩,⟨(R u116 Z1003 116),Z4981,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1937,Z5422,Z1937,Z1937⟩,⟨Z2862,Z6821,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z421 65),Z4278,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5097,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2083,Z5548,Z2083,Z2083⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨Z654,(R Z4448 u114 114),Z654,Z654⟩,⟨(R u28 Z1395 28),Z5208,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2388 126),(R Z5739 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7505,(R u65 Z34 65)⟩,⟨Z879,Z4917,Z879,Z879⟩,⟨Z1729,Z5341,Z1729,Z1729⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z6740,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4148,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,Z5022,Z1060,Z1060⟩,⟨Z1974,Z5455,Z1974,Z1974⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6864,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z476,Z4303,Z476,Z476⟩,⟨Z1219,(R Z5121 u114 114),Z1219,Z1219⟩,⟨(R (R Z2162 u44 44) u46 46),Z5598,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3375,Z7019,Z3375,Z3375⟩⟩,⟨⟨Z693,Z4554,Z693,Z693⟩,⟨(R u95 Z1484 95),Z5230,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u109 Z2430 109),Z5779,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3617,Z7210,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7573,(R u65 Z70 65)⟩,⟨(R Z913 u114 114),Z4937,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,Z5372,Z1808,Z1808⟩,⟨Z2761,Z6761,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),Z4187,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1093,Z5057,Z1093,Z1093⟩,⟨(R u71 Z2012 71),Z5476,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),Z6894,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z519,(R Z4346 u114 114),Z519,Z519⟩,⟨(R u57 Z1239 57),Z5153,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2216 108),(R Z5619 u114 114),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3455,Z7060,Z3455,Z3455⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4600 u114 114),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1582 95),Z5265,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5846,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3670,Z7280,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4052,Z7672,(R (R Z189 u76 76) u100 100)⟩,⟨Z968,Z4957,Z968,Z968⟩,⟨Z1894,Z5399,Z1894,Z1894⟩,⟨Z2827,Z6794,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z361 71),Z4239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),Z5077,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2048 36),Z5503,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6924,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4399 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1299 28),Z5186,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u109 Z2326 109),Z5646,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3517,Z7089,Z3517,Z3517⟩⟩,⟨⟨Z787,(R Z4674 u114 114),Z787,Z787⟩,⟨(R u95 Z1602 95),Z5295,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u57 Z2515 57),Z6151,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,Z7338,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z7468,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4720,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2643 116),Z6720,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z287,Z4119,Z287,Z287⟩,⟨(R u116 Z1012 116),Z4986,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1951,Z5428,Z1951,Z1951⟩,⟨Z2866,Z6828,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z428 65),Z4288,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z5102,Z1191,Z1191⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5566 u114 114),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6966,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z669,Z4455,Z669,Z669⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5213,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u126 Z2394 126),Z5749,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z7188,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,Z7514,(R u1 Z40 1)⟩,⟨Z886,Z4922,Z886,Z886⟩,⟨Z1756,(R Z5346 u114 114),Z1756,Z1756⟩,⟨(R Z2741 u54 54),Z6745,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),Z4156,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,Z5026,Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z5460,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2907,Z6873,Z2907,Z2907⟩⟩,⟨⟨Z486,Z4311,Z486,Z486⟩,⟨Z1223,Z5126,Z1223,Z1223⟩,⟨(R u108 Z2173 108),Z5603,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3385,Z7026,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u94 94),(R Z4567 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1504 62),Z5237,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2434,Z5785,Z2434,Z2434⟩,⟨Z3641,Z7224,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7606,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4942,Z917,Z917⟩,⟨(R Z1816 u100 100),Z5377,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2769 u125 125),Z6773,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4196,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1101 u54 54),Z5062,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2019 71),(R Z5488 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6900,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4358,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1265 121),(R Z5159 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2222 108),Z5624,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3489,Z7068,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),Z4610,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1586 95),(R Z5271 u114 114),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5853 u114 114),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3675,Z7294,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4060,Z7706,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z972 28),Z4962,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u109 Z1902 109),(R Z5404 u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2834,Z6800,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z365 71),Z4251,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5082 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,Z5511,Z2059,Z2059⟩,⟨(R u57 Z3031 57),Z6929,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4407,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1322,Z5193,Z1322,Z1322⟩,⟨(R u109 Z2336 109),Z5710,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3524,Z7110,Z3524,Z3524⟩⟩,⟨⟨Z799,(R Z4680 u114 114),Z799,Z799⟩,⟨Z1606,(R Z5300 u114 114),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6247,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,Z7398,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,Z7476,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4905,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5330,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6726,Z2651,Z2651⟩⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,⟨Z1032,Z5007,Z1032,Z1032⟩,⟨Z1960,Z5434,Z1960,Z1960⟩,⟨Z2873,Z6834,Z2873,Z2873⟩⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨Z1203,(R Z5109 u114 114),Z1203,Z1203⟩,⟨(R u121 Z2123 121),(R Z5572 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z6977,Z3319,Z3319⟩⟩,⟨⟨(R Z677 u46 46),Z4520,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5218,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2409,Z5769,Z2409,Z2409⟩,⟨Z3589,Z7196,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,Z7539,(R u65 Z62 65)⟩,⟨Z892,Z4927,Z892,Z892⟩,⟨(R (R Z1762 u100 100) u114 114),Z5351,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2746,Z6750,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z319 71),(R Z4167 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5039,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z6884,Z2914,Z2914⟩⟩,⟨⟨(R Z490 u76 76),Z4326,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1228,(R Z5142 u114 114),Z1228,Z1228⟩,⟨Z2189,Z5608,Z2189,Z2189⟩,⟨Z3422,Z7045,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4575,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1513 62),Z5242,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u109 Z2440 109),(R Z5803 u114 114),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,Z7618,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4947,Z942,Z942⟩,⟨(R u36 Z1825 36),Z5383,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2806 126),Z6782,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4203,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R Z5067 u114 114),Z1112,Z1112⟩,⟨Z2024,Z5493,Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4371,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1274 121),Z5173,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z5635,Z2233,Z2233⟩,⟨Z3498,Z7075,Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z4651 u114 114),Z758,Z758⟩,⟨(R u95 Z1591 95),Z5276,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u108 Z2491 108),(R Z5859 u114 114),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3707,Z7301,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4080,Z7717,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z4969,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1909,Z5409,Z1909,Z1909⟩,⟨Z2851,Z6807,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),Z4258,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5087,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z5517,Z2072,Z2072⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6934,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z631,Z4419,Z631,Z631⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5198,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5714,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3533,Z7117,Z3533,Z3533⟩⟩,⟨⟨(R Z806 u76 76),(R Z4691 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u28 Z1623 28),Z5306,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2570,Z6329,Z2570,Z2570⟩,⟨Z3757,Z7404,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z7423,(R u1 Z14 1)⟩,⟨Z811,Z4699,Z811,Z811⟩,⟨(R u1 Z1663 1),Z5316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6611,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4088,Z7800,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z993 u52 52),Z4976,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1925,Z5418,Z1925,Z1925⟩,⟨Z2858,Z6815,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),Z4271,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5093,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z5539,Z2080,Z2080⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6947,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z646,Z4442,Z646,Z646⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5734,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3550,Z7147,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7496,(R u65 Z31 65)⟩,⟨Z873,Z4912,Z873,Z873⟩,⟨(R u36 Z1724 36),Z5336,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2699 116),Z6735,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z297,Z4136,Z297,Z297⟩,⟨Z1049,Z5017,Z1049,Z1049⟩,⟨Z1971,Z5440,Z1971,Z1971⟩,⟨Z2878,Z6860,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4299,Z459,Z459⟩,⟨Z1212,Z5117,Z1212,Z1212⟩,⟨(R (R Z2157 u44 44) u46 46),Z5581,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3341,Z7015,Z3341,Z3341⟩⟩,⟨⟨Z683,Z4539,Z683,Z683⟩,⟨(R Z1470 u31 31),Z5225,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2427 u45 45),(R Z5775 u114 114),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,Z7556,(R u65 Z67 65)⟩,⟨Z907,Z4933,Z907,Z907⟩,⟨Z1791,Z5368,Z1791,Z1791⟩,⟨Z2755,Z6757,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),Z4180,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1084,(R Z5046 u114 114),Z1084,Z1084⟩,⟨(R u7 Z1997 7),Z5472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u128 128),Z6889,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z499 12),Z4336,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1233,Z5150,Z1233,Z1233⟩,⟨(R Z2212 u44 44),Z5614,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3451,Z7054,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z723 7),Z4594,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1520 62),Z5261,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2452,(R Z5840 u114 114),Z2452,Z2452⟩,⟨Z3663,Z7273,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3884,Z7662,(R u36 (R u12 Z159 12) 36)⟩,⟨Z964,Z4953,Z964,Z964⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5389,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R Z2821 u114 114),Z6790,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4231 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z5073,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),Z5499,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4388,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1282,(R Z5179 u114 114),Z1282,Z1282⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5642 u114 114),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z776 12),Z4662,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u95 Z1598 95),(R Z5292 u114 114),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2507,Z6115,Z2507,Z2507⟩,⟨Z3715,Z7335,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,Z7461,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4711,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5321 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z6716,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z269,Z4108,Z7824,Z269⟩,⟨(R u116 Z1006 116),Z4982,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5424,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2863,Z6823,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),Z4280,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5098,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5550,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3232 u64 64),Z6954,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z657,Z4450,Z657,Z657⟩,⟨(R u28 Z1396 28),Z5209,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2390 126),(R Z5740 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3568,Z7160,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z7506,Z35⟩,⟨Z882,Z4918,Z882,Z882⟩,⟨Z1732,Z5342,Z1732,Z1732⟩,⟨Z2719,Z6741,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z4150,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,(R Z5023 u114 114),Z1067,Z1067⟩,⟨Z1975,Z5457,Z1975,Z1975⟩,⟨(R (R Z2903 u52 52) u64 64),Z6866,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z483,Z4304,Z483,Z483⟩,⟨Z1220,Z5122,Z1220,Z1220⟩,⟨(R u108 Z2163 108),Z5599,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3378,Z7021,Z3378,Z3378⟩⟩,⟨⟨Z696,Z4556,Z696,Z696⟩,⟨(R u95 Z1485 95),Z5232,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u109 Z2431 109),Z5780,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3618,Z7216,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7582,(R u65 Z71 65)⟩,⟨(R Z914 u114 114),Z4938,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u100 100),Z5373,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,Z6763,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),Z4191,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1098 u54 54),Z5058,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2013 71),Z5477,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4349,Z535,Z535⟩,⟨(R u57 Z1242 57),Z5154,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2217 108),Z5620,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3456,Z7061,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),Z4602,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1583 95),Z5267,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5847,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3671,Z7284,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4055,Z7673,(R Z190 u100 100)⟩,⟨Z969,Z4959,Z969,Z969⟩,⟨(R Z1895 u45 45),Z5400,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2828,Z6795,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z362 71),Z4240,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z5078,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2049 36),Z5505,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6925,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,(R Z4400 u114 114),Z599,Z599⟩,⟨(R u28 Z1300 28),Z5187,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u109 Z2330 109),Z5647,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3519,Z7090,Z3519,Z3519⟩⟩,⟨⟨Z788,(R Z4675 u114 114),Z788,Z788⟩,⟨(R u95 Z1603 95),Z5297,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u57 Z2518 57),Z6205,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3721,Z7347,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,Z7469,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5326,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),Z6723,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z288,Z4123,Z288,Z288⟩,⟨(R u116 Z1015 116),Z4987,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1952,Z5430,Z1952,Z1952⟩,⟨Z2868,Z6831,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z430 65),(R Z4290 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1195,Z5104,Z1195,Z1195⟩,⟨(R u121 Z2117 121),Z5567,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3237 u31 31),Z6974,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z674 u46 46),Z4458,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5215,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2401,(R Z5755 u114 114),Z2401,Z2401⟩,⟨Z3582,Z7190,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,Z7515,(R u1 Z41 1)⟩,⟨Z888,Z4923,Z888,Z888⟩,⟨(R (R Z1759 u100 100) u114 114),Z5347,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2743 u54 54),Z6747,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4162,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,(R Z5036 u114 114),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z5461,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,Z6875,Z2908,Z2908⟩⟩,⟨⟨(R Z487 u76 76),Z4312,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1224,Z5138,Z1224,Z1224⟩,⟨(R u108 Z2175 108),Z5604,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3386,Z7037,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u94 94),(R Z4568 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1507 62),Z5238,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2435,Z5787,Z2435,Z2435⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7607,(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4943,Z926,Z926⟩,⟨Z1817,Z5378,Z1817,Z1817⟩,⟨(R Z2770 u125 125),Z6779,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4199,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1102 u54 54),Z5063,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2021 71),Z5489,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6901,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4360,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1268 121),Z5162,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2224 108),(R Z5632 u114 114),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3491,Z7069,Z3491,Z3491⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4612,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1588 95),Z5272,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u108 Z2485 108),(R Z5854 u114 114),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3677,Z7295,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,Z4064,Z7707,Z194⟩,⟨Z973,Z4963,Z973,Z973⟩,⟨Z1903,(R Z5405 u114 114),Z1903,Z1903⟩,⟨Z2836,Z6801,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),Z4252,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5083,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,Z5514,Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z6931,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4408,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5194,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2339 109),(R Z5711 u114 114),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3527,Z7111,Z3527,Z3527⟩⟩,⟨⟨Z800,(R Z4682 u114 114),Z800,Z800⟩,⟨(R u28 Z1617 28),(R Z5302 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 Z2550 121),Z6271,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3753,Z7399,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,Z7480,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4906,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z5331,Z1706,Z1706⟩,⟨Z2652,Z6731,Z2652,Z2652⟩⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,⟨Z1041,Z5008,Z1041,Z1041⟩,⟨Z1962,Z5436,Z1962,Z1962⟩,⟨Z2874,Z6838,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z444 12),Z4295,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1205,Z5111,Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R Z5573 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨(R Z678 u46 46),Z4528,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5219,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2420,Z5770,Z2420,Z2420⟩,⟨Z3591,Z7197,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,Z7541,(R u65 Z63 65)⟩,⟨Z895,Z4928,Z895,Z895⟩,⟨(R Z1763 u114 114),Z5363,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2748,Z6751,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z320 71),(R Z4168 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1078,Z5041,Z1078,Z1078⟩,⟨(R u7 Z1992 7),(R Z5467 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2916 116),Z6885,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z491,Z4328,Z491,Z491⟩,⟨Z1229,Z5143,Z1229,Z1229⟩,⟨Z2202,Z5610,Z2202,Z2202⟩,⟨Z3443,Z7046,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z4578,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1515 62),Z5243,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u109 Z2441 109),(R Z5804 u114 114),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3653,Z7247,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,Z7636,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4948,Z943,Z943⟩,⟨(R u36 Z1831 36),(R Z5384 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2807 126),Z6785,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z2030,(R Z5494 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4380,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1276 121),Z5174,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u123 123),Z5637,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3500,Z7076,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z765 12),Z4654,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u95 Z1592 95),(R Z5279 u114 114),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u108 Z2493 108),(R Z5861 u114 114),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3708,Z7302,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,Z7718,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z981 28),Z4972,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u109 Z1911 109),Z5411,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2853,Z6810,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z370 71),Z4259,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5088,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z5518,Z2076,Z2076⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6938,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u109 Z632 109),Z4420,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨(R (R u109 Z2346 109) u125 125),Z5716,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3534,Z7120,Z3534,Z3534⟩⟩,⟨⟨(R Z807 u76 76),(R Z4692 u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5309,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6331,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3758,Z7405,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7428,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4700,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5317,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6713,Z2632,Z2632⟩⟩,⟨⟨Z247,Z4096,Z7809,Z247⟩,⟨Z997,Z4978,Z997,Z997⟩,⟨Z1928,Z5420,Z1928,Z1928⟩,⟨Z2859,Z6817,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4274,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5095,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2081 u100 100),Z5541,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3207 126),Z6951,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4446 u114 114),Z652,Z652⟩,⟨(R u95 Z1384 95),Z5205,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5735,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3563,Z7149,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,Z7498,(R u65 Z32 65)⟩,⟨Z875,Z4914,Z875,Z875⟩,⟨(R u36 Z1726 36),Z5337,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6736,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨Z298,Z4138,Z298,Z298⟩,⟨Z1056,Z5018,Z1056,Z1056⟩,⟨Z1972,Z5442,Z1972,Z1972⟩,⟨Z2888,Z6862,Z2888,Z2888⟩⟩,⟨⟨Z472,Z4300,Z472,Z472⟩,⟨Z1213,Z5118,Z1213,Z1213⟩,⟨(R (R Z2159 u44 44) u46 46),Z5583,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨Z689,Z4540,Z689,Z689⟩,⟨(R Z1471 u31 31),Z5228,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u109 Z2428 109),(R Z5776 u114 114),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3614,Z7207,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7560,(R u65 Z68 65)⟩,⟨Z911,Z4934,Z911,Z911⟩,⟨Z1802,Z5369,Z1802,Z1802⟩,⟨Z2757,Z6758,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),Z4185,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1087,Z5047,Z1087,Z1087⟩,⟨(R u71 Z2007 71),Z5474,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2933 57),Z6890,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4342,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1234,(R Z5151 u114 114),Z1234,Z1234⟩,⟨(R Z2213 u44 44),Z5616,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),Z4596,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1580 95),Z5263,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2454,(R Z5842 u114 114),Z2454,Z2454⟩,⟨Z3665,Z7275,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3885,Z7667,(R u36 (R u12 Z161 12) 36)⟩,⟨Z966,Z4955,Z966,Z966⟩,⟨Z1871,(R Z5397 u114 114),Z1871,Z1871⟩,⟨Z2825,Z6792,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4232 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z5074,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z5500,Z2044,Z2044⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6919,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4394,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1288,(R Z5180 u114 114),Z1288,Z1288⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5643,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3510,Z7087,Z3510,Z3510⟩⟩,⟨⟨(R u12 Z777 12),Z4670,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u95 Z1600 95),Z5293,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u57 Z2509 57),Z6139,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7336,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7463,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4712,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),Z6717,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z4111,Z7826,Z270⟩,⟨Z1008,Z4984,Z1008,Z1008⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5425 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2864,Z6824,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5099,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2097 57),(R Z5553 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6963,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z663,Z4451,Z663,Z663⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5211,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u126 Z2391 126),(R Z5742 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,Z7164,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7507,(R u1 Z36 1)⟩,⟨Z883,Z4920,Z883,Z883⟩,⟨Z1737,Z5343,Z1737,Z1737⟩,⟨Z2735,Z6742,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),Z4152,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1070,Z5024,Z1070,Z1070⟩,⟨Z1976,(R Z5458 u114 114),Z1976,Z1976⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6869,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z484,Z4309,Z484,Z484⟩,⟨Z1221,Z5123,Z1221,Z1221⟩,⟨(R u108 Z2164 108),Z5601,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3382,Z7022,Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),Z4562,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1487 95),Z5234,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2432,Z5782,Z2432,Z2432⟩,⟨Z3619,Z7219,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3873,Z7583,Z87⟩,⟨(R Z915 u114 114),Z4939,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1814 u100 100),Z5375,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2766 u125 125),Z6764,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4192,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1099 u54 54),Z5059,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2016 71),Z5478,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,Z4350,Z538,Z538⟩,⟨(R u57 Z1248 57),Z5156,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),Z5621,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3458,Z7062,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),Z4603,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1584 95),Z5268,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5849,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3672,Z7286,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4056,Z7675,(R (R Z191 u76 76) u100 100)⟩,⟨Z970,(R Z4960 u114 114),Z970,Z970⟩,⟨(R Z1897 u45 45),Z5402,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2830,Z6798,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),Z4243,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5079,Z1129,Z1129⟩,⟨Z2054,Z5507,Z2054,Z2054⟩,⟨(R u57 Z3029 57),Z6926,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z602,Z4403,Z602,Z602⟩,⟨(R u28 Z1302 28),Z5189,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2332 109),Z5649,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩,⟨⟨Z794,(R Z4676 u114 114),Z794,Z794⟩,⟨(R u95 Z1604 95),(R Z5298 u114 114),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u121 Z2544 121),Z6213,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3722,Z7377,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,Z7473,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4728,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z5327,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),Z6724,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z289,Z4124,Z289,Z289⟩,⟨(R Z1017 u92 92),Z4988,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1953,Z5432,Z1953,Z1953⟩,⟨Z2869,Z6832,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),(R Z4291 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,Z5105,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5569,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u95 Z3257 95),Z6975,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z675 u46 46),Z4467,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1405 28),(R Z5216 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2407,Z5757,Z2407,Z2407⟩,⟨Z3583,Z7194,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7516,(R u1 Z42 1)⟩,⟨Z890,Z4924,Z890,Z890⟩,⟨(R Z1760 u100 100),Z5348,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2744 u54 54),Z6748,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4164,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z5037,Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z5463,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2910 116),Z6877,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z488 u76 76),Z4316,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1225,Z5139,Z1225,Z1225⟩,⟨(R u108 Z2177 108),Z5605,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3388,Z7038,Z3388,Z3388⟩⟩,⟨⟨(R Z704 u94 94),Z4570,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1509 62),Z5240,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2438 109),Z5801,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3645,Z7231,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7612,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z4945,Z938,Z938⟩,⟨(R u36 Z1819 36),Z5379,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2771 u125 125),Z6780,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨Z1103,Z5064,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5490,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6902,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4366,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1270 121),Z5164,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z5633,Z2226,Z2226⟩,⟨Z3493,Z7070,Z3493,Z3493⟩⟩,⟨⟨(R u71 Z749 71),Z4618,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1589 95),Z5273,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u108 Z2487 108),(R Z5856 u114 114),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3679,Z7299,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4068,Z7712,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),Z4965,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u109 Z1905 109),(R Z5407 u114 114),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2848,Z6803,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z367 71),Z4254,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z5084,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,(R Z5515 u114 114),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6932,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z626,Z4412,Z626,Z626⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5195,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5712,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3530,Z7112,Z3530,Z3530⟩⟩,⟨⟨Z804,(R Z4683 u114 114),Z804,Z804⟩,⟨(R u28 Z1618 28),Z5303,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2551 121),Z6275,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3754,Z7400,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,Z7490,(R u65 Z28 65)⟩,⟨Z859,Z4907,Z859,Z859⟩,⟨Z1712,Z5333,Z1712,Z1712⟩,⟨Z2655,Z6732,Z2655,Z2655⟩⟩,⟨⟨Z294,Z4130,Z294,Z294⟩,⟨Z1044,Z5011,Z1044,Z1044⟩,⟨Z1966,(R Z5437 u114 114),Z1966,Z1966⟩,⟨Z2875,Z6856,Z2875,Z2875⟩⟩,⟨⟨(R u12 Z452 12),Z4296,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1207,Z5112,Z1207,Z1207⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5574 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨Z679,(R Z4531 u114 114),Z679,Z679⟩,⟨(R (R u28 Z1416 28) u60 60),Z5221,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨(R Z2423 u45 45),Z5771,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3593,Z7199,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,Z7547,(R u65 Z64 65)⟩,⟨Z901,Z4930,Z901,Z901⟩,⟨(R (R Z1764 u100 100) u114 114),Z5364,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2749,Z6752,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z321 71),Z4170,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5042 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2917 116),Z6886,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z492 u76 76),Z4330,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1230,Z5144,Z1230,Z1230⟩,⟨Z2204,(R Z5611 u114 114),Z2204,Z2204⟩,⟨Z3445,Z7047,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),Z4580,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1516 62),Z5244,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u109 Z2443 109),(R Z5806 u114 114),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3654,Z7265,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7637,(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4949,Z945,Z945⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5385,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u126 Z2812 126),Z6786,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4215,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1115,Z5069,Z1115,Z1115⟩,⟨(R u36 Z2031 36),(R Z5495 u114 114),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2948 57),Z6909,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4383,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1277 121),Z5175,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2269 108),(R Z5638 u114 114),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3501,Z7077,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z770 12),Z4655,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u95 Z1594 95),Z5280,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2495,Z5870,Z2495,Z2495⟩,⟨Z3710,Z7308,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,Z7720,(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z4973 u114 114),Z982,Z982⟩,⟨(R u109 Z1914 109),Z5412,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2854,Z6811,Z2854,Z2854⟩⟩,⟨⟨Z386,Z4260,Z386,Z386⟩,⟨(R u71 Z1161 71),Z5089,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),Z5520,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6939,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4426,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1349 28),Z5201,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5719 u114 114),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3545,Z7122,Z3545,Z3545⟩⟩,⟨⟨Z808,Z4695,Z808,Z808⟩,⟨(R u95 Z1640 95),Z5311,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6359,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3759,Z7406,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37785 ok37785)
