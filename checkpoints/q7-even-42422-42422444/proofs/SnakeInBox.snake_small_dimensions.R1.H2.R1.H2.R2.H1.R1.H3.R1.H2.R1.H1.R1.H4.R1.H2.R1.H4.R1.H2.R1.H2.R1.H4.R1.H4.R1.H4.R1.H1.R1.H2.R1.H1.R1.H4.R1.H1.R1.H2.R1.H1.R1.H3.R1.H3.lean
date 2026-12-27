import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24620 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126459138850916) (lf 90117) (lf 90117)) (node (lf 6863008549520194945170) (lf 1044957170749915178) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128108474425541) (lf 131951596797976)) (node (node (lf 99516339626131) (lf 9150639020528540401750) (lf 99516339626131) (lf 99516339626131)) (lf 5704884293) (lf 202317723713584) (lf 8412670146501176623132)) (node (node (lf 88521223348365) (lf 7674755336560062316552) (lf 88521223348365) (lf 88521223348365)) (lf 15034097868) (lf 3162391) (lf 8043744281021662281772)) (node (node (lf 97318121824393) (lf 972881983451938842) (lf 97318121824393) (lf 97318121824393)) (lf 6376087627) (lf 3424627) (lf 8265060179407863906358))) (node (node (node (lf 1122313) (lf 8855392030659290234956) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 7674737351848366751806) (lf 105015642742935) (lf 105015642742935)) (lf 128108608413863) (lf 9150638986443679940632)) (node (node (lf 100615582834835) (lf 9150639026026098540640) (lf 100615582834835) (lf 100615582834835)) (lf 15436669122) (lf 2023651) (lf 8855464061865049227292)) (node (node (lf 53328528777241) (lf 8781343810401557757964) (lf 53328528777241) (lf 53328528777241)) (lf 8043744303020015894674) (lf 3522869) (lf 116560312827956)) (node (node (lf 129205167038635) (lf 1071975469308297248) (lf 129205167038635) (lf 129205167038635)) (lf 630813) (lf 3473791) (lf 123157785346106))) (node (node (node (lf 11544002701) (lf 8412679184486756958292) (lf 11544002701) (lf 11544002701)) (node (lf 8120606761) (lf 972891881875308612) (lf 8120606761) (lf 8120606761)) (lf 136905372803241) (lf 100066027552796)) (node (node (lf 1677893641) (lf 972859992011096072) (lf 1677893641) (lf 1677893641)) (lf 119860459299010) (lf 16712130775) (lf 119858042454056)) (node (node (lf 12013887651) (lf 8781587004781436207116) (lf 12013887651) (lf 12013887651)) (lf 12618104422856248672326) (lf 3359063) (lf 8486457135990288580660)) (node (node (lf 96768634470540) (lf 999903577189629988) (lf 96768634470540) (lf 96768634470540)) (lf 123710025179345) (lf 15033171979) (lf 123158993305676))) (node (node (node (lf 10403111059) (lf 8486529211176512684116) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 999917878491463760) (lf 1564735) (lf 1564735)) (lf 130857655943338) (lf 119857237147676)) (node (node (lf 1269787) (lf 1044926382142177288) (lf 1269787) (lf 1269787)) (lf 936861435992506508) (lf 2040049) (lf 116559775957036)) (node (node (lf 127005875298467) (lf 972868789043773462) (lf 127005875298467) (lf 127005875298467)) (lf 136903762043093) (lf 3408231) (lf 9150666023434607001652)) (node (node (lf 16107577516) (lf 972886382303821862) (lf 16107577516) (lf 16107577516)) (lf 15504023779) (lf 100065759117336) (lf 125358687682646)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128658296356966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557072917) (lf 972885283463266352) (lf 3557072917) (lf 3557072917)) (lf 15571132612) (lf 8412634115505134338072)) (node (node (lf 117108525703317) (lf 8855446081551400173658) (lf 117108525703317) (lf 117108525703317)) (lf 117111747289283) (lf 16175194321) (lf 9150539909450900865052)) (node (node (lf 87971467526284) (lf 8781587002582412951560) (lf 87971467526284) (lf 87971467526284)) (lf 5839167571) (lf 3162407) (lf 8486511174787770613804)) (node (node (lf 96768366002312) (lf 8781650062872800903194) (lf 96768366002312) (lf 96768366002312)) (lf 122060489244826) (lf 3375481) (lf 8265096208204882935862))) (node (node (node (lf 1245321) (lf 9150548943038434689100) (lf 1245321) (lf 1245321)) (node (lf 1107989974220161190) (lf 1044946176975650878) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8781695141208057757862) (lf 7822176177757792567324)) (node (node (lf 118209782161559) (lf 8855491123045232099428) (lf 118209782161559) (lf 118209782161559)) (lf 5436399685) (lf 1859763) (lf 9150666010240467468316)) (node (node (lf 10805813401) (lf 7305676342096147333132) (lf 10805813401) (lf 10805813401)) (lf 1531270608053633044) (lf 3359035) (lf 125356405981236)) (node (node (lf 128655344107691) (lf 118758396182564) (lf 128655344107691) (lf 128655344107691)) (lf 6510338135) (lf 10469212171) (lf 136351925076026))) (node (node (node (lf 1140957193) (lf 9150548947436481200212) (lf 1140957193) (lf 1140957193)) (node (lf 11511308763640348606488) (lf 1071975471724216388) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 1117024664621465768) (lf 8043600157037493141532)) (node (node (lf 119307817394327) (lf 7305631303900850290696) (lf 119307817394327) (lf 119307817394327)) (lf 1679437) (lf 16577650871) (lf 128654135607336)) (node (node (lf 55528357437477) (lf 999880487445233684) (lf 55528357437477) (lf 55528357437477)) (lf 119311441748119) (lf 3490135) (lf 8043744285419708792884)) (node (node (lf 3288719399) (lf 1071965570347876388) (lf 3288719399) (lf 3288719399)) (lf 15101321377) (lf 16643981319) (lf 131955086458956))) (node (node (node (lf 7748434236364146507923) (lf 8855473099850629562452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819316918) (lf 127558248759390) (lf 12819316918) (lf 12819316918)) (lf 7584211051) (lf 128653330300956)) (node (node (lf 14698127515) (lf 7231979435594699227144) (lf 14698127515) (lf 14698127515)) (lf 5436465227) (lf 3293443) (lf 125355869110316)) (node (node (lf 126456052383911) (lf 7453367393773962166294) (lf 126456052383911) (lf 126456052383911)) (lf 136904298930389) (lf 3391851) (lf 116560447045686)) (node (node (lf 3691421747) (lf 127557845696550) (lf 3691421747) (lf 3691421747)) (lf 15772475619) (lf 8412535036313332006936) (lf 136353804124246)))) (node (node (node (node (lf 13020446866) (lf 136355146301546) (lf 13020446866) (lf 13020446866)) (node (lf 12148162708) (lf 1071975470382039088) (lf 12148162708) (lf 12148162708)) (lf 13208400242012121219110) (lf 8412670144302153367576)) (node (node (lf 954848893111279762) (lf 9150639022727563657306) (lf 954848893111279762) (lf 954848893111279762)) (lf 116561924366530) (lf 16175145137) (lf 8412697168098940895260)) (node (node (lf 1826977) (lf 6272568601973985820684) (lf 1826977) (lf 1826977)) (lf 14698586323) (lf 3195179) (lf 9150620983040286703660)) (node (node (lf 1044931881915957384) (lf 972881983854592032) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 745557) (lf 3473785) (lf 9150548930943806783542))) (node (node (node (lf 221195) (lf 8412724216084984234060) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 8781587032269226901566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132506789404901) (lf 7822194192156302082076)) (node (node (lf 1253401) (lf 7231754255613330292744) (lf 1253401) (lf 1253401)) (lf 180325276237892) (lf 8121147495) (lf 8633850937998068514856)) (node (node (lf 123156108116120) (lf 7231979437793722482700) (lf 123156108116120) (lf 123156108116120)) (lf 118761551708356) (lf 3244351) (lf 136351522422836)) (node (node (lf 26941055131685) (lf 1071950177184858148) (lf 26941055131685) (lf 26941055131685)) (lf 123710025195735) (lf 12214255627) (lf 9150539925943575281722))) (node (node (node (lf 3288604689) (lf 8634058127770183745620) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 1044949476047454278) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545429098538) (lf 9150404801462079504412)) (node (node (lf 119307280490633) (lf 747672307484622856) (lf 119307280490633) (lf 119307280490633)) (lf 5436448837) (lf 16712130777) (lf 8043735271623384268840)) (node (node (lf 88253503491431971867082756) (lf 999917874464931860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122609976533143) (lf 3514795) (lf 9150566944242804670516)) (node (node (lf 7449468967) (lf 15571025956) (lf 7449468967) (lf 7449468967)) (lf 15101206689) (lf 8043483061248158040088) (lf 123159530176596))) (node (node (node (lf 46731190542357) (lf 9150666041026793046100) (lf 46731190542357) (lf 46731190542357)) (lf 15235326147) (lf 132507192090855) (lf 8043699236229295472668)) (node (node (lf 14698111123) (lf 8191210127429340741640) (lf 14698111123) (lf 14698111123)) (lf 7583965263) (lf 3227913) (lf 136350985551916)) (node (node (lf 2751782949) (lf 972891878788300822) (lf 2751782949) (lf 2751782949)) (lf 1117015867454570708) (lf 3285391) (lf 125356540198966)) (node (node (lf 12550840499) (lf 8191210146121038413866) (lf 12550840499) (lf 12550840499)) (lf 15772442787) (lf 112160387203096) (lf 128657491050586)))) (node (node (node (node (lf 4630814725) (lf 8265096220299510841420) (lf 4630814725) (lf 4630814725)) (node (lf 4228309031) (lf 972885284402790462) (lf 4228309031) (lf 4228309031)) (lf 128108608643271) (lf 8265123213309972791320)) (node (node (lf 1237015) (lf 8634112177562782056544) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 974947) (lf 8855446047466539712540)) (node (node (lf 1564823) (lf 6272586616372495335436) (lf 1564823) (lf 1564823)) (lf 14430134467) (lf 3211569) (lf 7822257255745224917044)) (node (node (lf 58827831877675) (lf 8781541979780278698016) (lf 58827831877675) (lf 58827831877675)) (lf 794701) (lf 3359103) (lf 9150666024534118629430))) (node (node (node (lf 80999653353768227677749252) (lf 9150593979034708475980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691323417) (lf 1071984267414585406) (lf 3691323417) (lf 3691323417)) (lf 136904835915945) (lf 7822230220953321111580)) (node (node (lf 2214797335) (lf 7010438362724686807048) (lf 2214797335) (lf 2214797335)) (lf 120410282221763) (lf 974935) (lf 102265856147496)) (node (node (lf 2886000675) (lf 1044942875085275148) (lf 2886000675) (lf 2886000675)) (lf 118761551593620) (lf 3375445) (lf 8486421107193269551156)) (node (node (lf 1351104630041640972) (lf 127555160375332) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 123160269373654) (lf 14227767307) (lf 9150666026733141884986))) (node (node (node (lf 10134659219) (lf 8486511196778003169364) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 1044957172628963398) (lf 104466155454634) (lf 104466155454634)) (lf 131407411765419) (lf 9150422815860589019164)) (node (node (lf 972865490711134356) (lf 127552475922440) (lf 972865490711134356) (lf 972865490711134356)) (lf 114912724082829) (lf 210014640652382) (lf 9150593959243499175976)) (node (node (lf 88859811084653856798556166) (lf 6272586621870053474326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076770979996205891734) (lf 3457381) (lf 9150611980239078457396)) (node (node (lf 11215841098488869093392) (lf 1044931881713664038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7181475939) (lf 94568200896536) (lf 131955623329876))) (node (node (node (lf 83418980840616371656237060) (lf 8486511197877514797142) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 14161633475) (lf 16040935654) (lf 9150503880653881835548)) (node (node (lf 1286173) (lf 972885280778911752) (lf 1286173) (lf 1286173)) (lf 7584096337) (lf 3162383) (lf 8043735273822407524396)) (node (node (lf 3288670245) (lf 972870988335497242) (lf 3288670245) (lf 3288670245)) (lf 1117015867454570648) (lf 3457393) (lf 136351656640566)) (node (node (lf 12282388643) (lf 1044943976610185258) (lf 12282388643) (lf 12282388643)) (lf 195719848542276) (lf 123155503644696) (lf 126458870415456))))) (node (node (node (node (node (lf 155653) (lf 128658162139236) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 1071984266072408106) (lf 1482805) (lf 1482805)) (lf 127558718603460) (lf 136349643374616)) (node (node (lf 117108525670547) (lf 9150666042126304673878) (lf 117108525670547) (lf 117108525670547)) (lf 6778626117) (lf 202317723467824) (lf 8486457122796149047324)) (node (node (lf 87971467575444) (lf 1044946173351772168) (lf 87971467575444) (lf 87971467575444)) (lf 16107839692) (lf 3293463) (lf 8634040091381441675308)) (node (node (lf 128104984289447) (lf 8191210137324945391642) (lf 128104984289447) (lf 128104984289447)) (lf 6376087579) (lf 3473779) (lf 8412634131997808754742))) (node (node (node (lf 2751668233) (lf 9150539935839179931724) (lf 2751668233) (lf 2751668233)) (node (lf 135802505322647) (lf 972886383914434622) (lf 135802505322647) (lf 135802505322647)) (lf 131407143297191) (lf 9150666008041444212760)) (node (node (lf 118207768879251) (lf 9150666047623862812768) (lf 118207768879251) (lf 118207768879251)) (lf 126458200121538) (lf 2023635) (lf 9150611967044938924060)) (node (node (lf 1297054836503805968) (lf 7453205258689818394636) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1744981) (lf 3178809) (lf 117659824472116)) (node (node (lf 129205167022243) (lf 1071984265401319456) (lf 129205167022243) (lf 129205167022243)) (lf 1826911) (lf 3506559) (lf 125356808634426))) (node (node (node (lf 13691486349) (lf 8486466160781729382484) (lf 13691486349) (lf 13691486349)) (node (lf 8120606745) (lf 1044949475913236548) (lf 8120606745) (lf 8120606745)) (lf 1117024664621465828) (lf 7527091322972686172188)) (node (node (lf 2214797321) (lf 1044917586049024008) (lf 2214797321) (lf 2214797321)) (lf 128656552321218) (lf 16712130743) (lf 123156577386536)) (node (node (lf 15235113123) (lf 127557845483532) (lf 15235113123) (lf 15235113123)) (lf 12618104422856248672278) (lf 3408215) (lf 8634031088580233429044)) (node (node (lf 11611226252) (lf 1071961172301299748) (lf 11611226252) (lf 11611226252)) (lf 15101321433) (lf 15435874315) (lf 125358016593996))) (node (node (node (lf 14161207443) (lf 8855464092651374805076) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 127557846040656) (lf 4228341815) (lf 4228341815)) (lf 129207784521898) (lf 123155772080156)) (node (node (lf 50031738724379) (lf 1044928581165465608) (lf 50031738724379) (lf 50031738724379)) (lf 114362968260748) (lf 2040033) (lf 117659287601196)) (node (node (lf 100066833784994) (lf 972881983183503382) (lf 100066833784994) (lf 100066833784994)) (lf 119311441764505) (lf 3424615) (lf 102266795671606)) (node (node (lf 16107577512) (lf 972891879862042662) (lf 16107577512) (lf 16107577512)) (lf 15772459235) (lf 7896026202248525037592) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (node (lf 1387137825643986964) (lf 972886382974910512) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1892455) (lf 8633995044390051610648)) (node (node (lf 117110136316053) (lf 9150593986731289870426) (lf 117110136316053) (lf 117110136316053)) (lf 125907840311491) (lf 16175194289) (lf 8412679153700431380508)) (node (node (lf 1319067) (lf 999917873659625480) (lf 1319067) (lf 1319067)) (lf 6107603027) (lf 3211559) (lf 8855446056262632734764)) (node (node (lf 127555161366694) (lf 7010528447911373914144) (lf 127555161366694) (lf 127555161366694)) (lf 122060489179290) (lf 3408249) (lf 8412670160794827784246))) (node (node (node (lf 1376393) (lf 8265123241897275113548) (lf 1376393) (lf 1376393)) (node (lf 1107989974220161174) (lf 972891881472655422) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9076843046387410583718) (lf 8043537106642709839900)) (node (node (lf 118209782145171) (lf 9150639029324633423974) (lf 118209782145171) (lf 118209782145171)) (lf 4765294601) (lf 1728691) (lf 94569274638376)) (node (node (lf 15100813469) (lf 8191120057635816423436) (lf 15100813469) (lf 15100813469)) (lf 119311307530437) (lf 3391803) (lf 126455917625396)) (node (node (lf 1053944578930204834) (lf 999890383049900068) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6510338127) (lf 11274616843) (lf 9150503897146556252218))) (node (node (node (lf 3288473613) (lf 8265123246295321624660) (lf 3288473613) (lf 3288473613)) (node (lf 1405189058061467672) (lf 1071984267817238596) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 1117024664621449384) (lf 8264961085922410414108)) (node (node (lf 119307280507017) (lf 7674566185375712411656) (lf 119307280507017) (lf 119307280507017)) (lf 44535388921925) (lf 1117028512710705334) (lf 131952670539816)) (node (node (lf 55528894308389) (lf 7010528441314304147476) (lf 55528894308389) (lf 55528894308389)) (lf 119311441649815) (lf 3277151) (lf 8265105214304626065460)) (node (node (lf 4228259887) (lf 936859778536783908) (lf 4228259887) (lf 4228259887)) (lf 15101272273) (lf 16643981323) (lf 136353133035596))) (node (node (node (lf 1220629) (lf 9150621005030519259220) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 130857454731374) (lf 13356277955) (lf 13356277955)) (lf 7584211047) (lf 131951865233436)) (node (node (lf 102814874558611) (lf 7305766411889671651336) (lf 102814874558611) (lf 102814874558611)) (lf 6376005711) (lf 3318163) (lf 126455380754476)) (node (node (lf 126456052375714) (lf 7674728322658879438870) (lf 126456052375714) (lf 126456052375714)) (lf 123709622493337) (lf 3441003) (lf 117659958689846)) (node (node (lf 3959857203) (lf 1044957170481479718) (lf 3959857203) (lf 3959857203)) (lf 15504007363) (lf 9150404799263056248856) (lf 123159932829786)))) (node (node (node (node (lf 872488965) (lf 136355548954736) (lf 872488965) (lf 872488965)) (node (lf 1482900) (lf 1071984266475061296) (lf 1482900) (lf 1482900)) (lf 13208400238163494748198) (lf 9150539907251877609496)) (node (node (lf 954862087250813074) (lf 9150666044325327929434) (lf 954862087250813074) (lf 954862087250813074)) (lf 125358017388738) (lf 132506789224625) (lf 9150566931048665137180)) (node (node (lf 1269911) (lf 7231799293808627335180) (lf 1269911) (lf 1269911)) (lf 14295916739) (lf 3391789) (lf 100067638165556)) (node (node (lf 127555161366664) (lf 8191210140623480274976) (lf 127555161366664) (lf 127555161366664)) (lf 745549) (lf 3187075) (lf 8265123229802647207990))) (node (node (node (lf 352267) (lf 8486511192379956658252) (lf 352267) (lf 352267)) (node (lf 3691421737) (lf 999917877283504190) (lf 3691421737) (lf 3691421737)) (lf 136904835916005) (lf 9150359765465805717532)) (node (node (lf 18143619768341) (lf 7453115184498247565320) (lf 18143619768341) (lf 18143619768341)) (lf 180324605132808) (lf 8121147479) (lf 9150359772062875484200)) (node (node (lf 1335331) (lf 7674701295563557027852) (lf 1335331) (lf 1335331)) (lf 118761551708308) (lf 3547567) (lf 7822338320538517733428)) (node (node (lf 24741897609229) (lf 936845484885409828) (lf 24741897609229) (lf 24741897609229)) (lf 15101321435) (lf 12482723851) (lf 9150548933142830039098))) (node (node (node (lf 5436088337) (lf 8855419056655101018196) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 999917877820375110) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1630363545428901930) (lf 102265050841116)) (node (node (lf 119307817394313) (lf 792708304429416456) (lf 119307817394313) (lf 119307817394313)) (lf 44535388872717) (lf 16712016089) (lf 8265096200508301541416)) (node (node (lf 1368103) (lf 1071975468502990868) (lf 1368103) (lf 1368103)) (lf 9076798002144061571270) (lf 3375461) (lf 8486511179185817124916)) (node (node (lf 1450033) (lf 130856380121124) (lf 1450033) (lf 1450033)) (lf 1013431976446263456) (lf 9150287705672744402968) (lf 125358553464916))) (node (node (node (lf 46732801155093) (lf 8412697199984778100822) (lf 46732801155093) (lf 46732801155093)) (lf 13624729795) (lf 131957436268774) (lf 8265060165114212745244)) (node (node (lf 14698373275) (lf 8781505937789120135176) (lf 14698373275) (lf 14698373275)) (lf 6510223437) (lf 3293449) (lf 7822338316140471222316)) (node (node (lf 22542605918217) (lf 127557845565462) (lf 22542605918217) (lf 22542605918217)) (lf 1008925627905638552) (lf 3375473) (lf 126456051843126)) (node (node (lf 12148170915) (lf 1044939578563608618) (lf 12148170915) (lf 12148170915)) (lf 8634112179769926238370) (lf 116558433779736) (lf 131956025983066)))) (node (node (node (node (lf 73735) (lf 8412670172889455689804) (lf 73735) (lf 73735)) (node (lf 4228309015) (lf 8191237178713918963774) (lf 4228309015) (lf 4228309015)) (lf 131407277777095) (lf 9150566928849641881624)) (node (node (lf 47832447000599) (lf 8855473106447699329120) (lf 47832447000599) (lf 47832447000599)) (lf 6912925767) (lf 811091) (lf 9150593952646429409308)) (node (node (lf 1826967) (lf 7010456379322219577356) (lf 1826967) (lf 1826967)) (lf 14430134419) (lf 3244337) (lf 8264979113515059462196)) (node (node (lf 90067113590792198824411146) (lf 972891879459389472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 794653) (lf 3383707) (lf 112162668904506))) (node (node (node (lf 81000833945388945089052676) (lf 9150666036628746534988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120623145) (lf 972886384317087812) (lf 8120623145) (lf 8120623145)) (lf 136905372803301) (lf 8043591149838238384156)) (node (node (lf 1677910025) (lf 7231799291609604079624) (lf 1677910025) (lf 1677910025)) (lf 129206375243971) (lf 974903) (lf 112161460944936)) (node (node (lf 11476983971) (lf 7674755338759085572108) (lf 11476983971) (lf 11476983971)) (lf 1761367) (lf 3391829) (lf 8043735278220454035508)) (node (node (lf 97318390292621) (lf 882809985133166628) (lf 97318390292621) (lf 97318390292621)) (lf 1843297) (lf 14362001419) (lf 116561923440716))) (node (node (node (lf 10403094675) (lf 8634085149367948017748) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 1071984267951456326) (lf 104466155454618) (lf 104466155454618)) (lf 129207851638955) (lf 112160655638556)) (node (node (lf 972861642219094152) (lf 6494001586253917896712) (lf 972861642219094152) (lf 972861642219094152)) (lf 112713566560397) (lf 210014640652350) (lf 98967589650476)) (node (node (lf 100616656707747) (lf 7010483406417541988374) (lf 100616656707747) (lf 100616656707747)) (lf 9076798002144061472918) (lf 3506533) (lf 8855473082258443518004)) (node (node (lf 11216124826914795094032) (lf 972881984257245222) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6778806339) (lf 9150359763266782461976) (lf 136353669906516))) (node (node (node (lf 86321931657363) (lf 8855446079352376918102) (lf 86321931657363) (lf 86321931657363)) (lf 15235375299) (lf 1974385) (lf 7896161312436369653788)) (node (node (lf 18143888236557) (lf 1044942874816839688) (lf 18143888236557) (lf 18143888236557)) (lf 7583965201) (lf 3260687) (lf 8265096202707324796972)) (node (node (lf 26940786647049) (lf 1044928582373425178) (lf 26940786647049) (lf 26940786647049)) (lf 1117015867454554264) (lf 3482023) (lf 7822338321638029361206)) (node (node (lf 12282388627) (lf 972891880130478122) (lf 12282388627) (lf 12282388627)) (lf 195719848542244) (lf 125354526933016) (lf 128657893703776))))) (node (node (node (node (node (lf 286725) (lf 131956697071716) (lf 286725) (lf 286725)) (node (lf 3557187621) (lf 7674701315354766327856) (lf 3557187621) (lf 3557187621)) (lf 15571132642) (lf 7822338305145354944536)) (node (node (lf 117110136283283) (lf 8412724223781565628506) (lf 117110136283283) (lf 117110136283283)) (lf 6778691653) (lf 16175194345) (lf 8634031075386093895708)) (node (node (lf 87971467575436) (lf 972891877848776712) (lf 87971467575436) (lf 87971467575436)) (lf 16107962577) (lf 3244321) (lf 9150548925446248644652)) (node (node (lf 128104447402121) (lf 8191291202118238208026) (lf 128104447402121) (lf 128104447402121)) (lf 122610245001371) (lf 3506547) (lf 9150503894947532996662))) (node (node (node (lf 79790579942186610048679940) (lf 8265105227498765598796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 135801968320663) (lf 8781541996272953114686) (lf 135801968320663) (lf 135801968320663)) (lf 9076870068535266394310) (lf 6346436651858344083484)) (node (node (lf 12282175639) (lf 8634112179761805312100) (lf 12282175639) (lf 12282175639)) (lf 15436792007) (lf 2023603) (lf 8855491083462813499420)) (node (node (lf 10625756950164750401552) (lf 8781370831999322030092) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 5704933445) (lf 3227961) (lf 119858847760436)) (node (node (lf 102266125508770) (lf 792724797103849508) (lf 102266125508770) (lf 102266125508770)) (lf 53332690034775) (lf 3539327) (lf 126456320278586))) (node (node (node (lf 13691617421) (lf 8634040113371674230868) (lf 13691617421) (lf 13691617421)) (node (lf 8120508441) (lf 8781587035567761784900) (lf 8120508441) (lf 8120508441)) (lf 1080992019110461608) (lf 7822239228152575868956)) (node (node (lf 84122774184073) (lf 7010483398720960593928) (lf 84122774184073) (lf 84122774184073)) (lf 128657491853515) (lf 16577781975) (lf 125355600674856)) (node (node (lf 1017911383730471075) (lf 7010438369321756573716) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 12618104419007622332438) (lf 3424599) (lf 8855392017465150701620)) (node (node (lf 11812577420) (lf 118760543928356) (lf 11812577420) (lf 11812577420)) (lf 123710025179297) (lf 16107044871) (lf 126457528238156))) (node (node (node (lf 12013756563) (lf 9150611997831264501844) (lf 12013756563) (lf 12013756563)) (node (lf 1432179320012849198) (lf 1071975472529522768) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1957999) (lf 125354795368476)) (node (node (lf 10537361555) (lf 972874285662470152) (lf 10537361555) (lf 10537361555)) (lf 112713499443340) (lf 1974497) (lf 119858310889516)) (node (node (lf 126455112851618) (lf 8191210135125922136086) (lf 126455112851618) (lf 126455112851618)) (lf 123709622509721) (lf 3457383) (lf 9150422830154240180278)) (node (node (lf 131953275011240) (lf 1044949473899970598) (lf 131953275011240) (lf 131953275011240)) (lf 15369789635) (lf 8043600154838469885976) (lf 128657222615126)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (node (lf 1482930) (lf 972891880533131312) (lf 1482930) (lf 1482930)) (lf 61029808136231) (lf 8855355973274968883224)) (node (node (lf 117110136348821) (lf 8486529214475047567450) (lf 117110136348821) (lf 117110136348821)) (lf 125908377182403) (lf 132507191877809) (lf 9150548916650155622428)) (node (node (lf 1319063) (lf 127557845450760) (lf 1319063) (lf 1319063)) (lf 6107619411) (lf 3227943) (lf 9150593961442522431532)) (node (node (lf 1044931881915957384) (lf 972874287273082912) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 120410617757850) (lf 3424633) (lf 8265105215404137693238))) (node (node (node (lf 11275534473) (lf 8855419052257054507084) (lf 11275534473) (lf 11275534473)) (node (lf 1107986125593821334) (lf 8191291221909447508030) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9076870068535266164902) (lf 8264898035527627112476)) (node (node (lf 14429905047) (lf 9150666050922397696102) (lf 14429905047) (lf 14429905047)) (lf 5436399625) (lf 135255098540210) (lf 7822194198753371848744)) (node (node (lf 15100813465) (lf 972874285930905612) (lf 15100813465) (lf 15100813465)) (lf 119311307530389) (lf 3473723) (lf 128654940913716)) (node (node (lf 128655344099490) (lf 127554489204772) (lf 128655344099490) (lf 128655344099490)) (lf 6376087639) (lf 12080021515) (lf 8043735281518988918842))) (node (node (node (lf 2214731785) (lf 8412697198885266473044) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 1044946177512521798) (lf 34638576050203) (lf 34638576050203)) (lf 61030076604459) (lf 8486322014807327686684)) (node (node (lf 88520954912905) (lf 972865489569316872) (lf 88520954912905) (lf 88520954912905)) (lf 44535388921869) (lf 2039929) (lf 136350717116456)) (node (node (lf 55528894341157) (lf 972891878654083092) (lf 55528894341157) (lf 55528894341157)) (lf 122609976631447) (lf 3318163) (lf 9150548929844295155764)) (node (node (lf 3154468903) (lf 118761215098916) (lf 3154468903) (lf 3154468903)) (lf 123709622460577) (lf 1080981565829988363) (lf 117661971955796))) (node (node (node (lf 46732801122323) (lf 8855491114249139077204) (lf 46732801122323) (lf 46732801122323)) (node (lf 13624713411) (lf 1071984269562069086) (lf 13624713411) (lf 13624713411)) (lf 7584211023) (lf 136349911810076)) (node (node (lf 120407060603027) (lf 7674701293364533772296) (lf 120407060603027) (lf 120407060603027)) (lf 7449747535) (lf 3482023) (lf 128654404042796)) (node (node (lf 1384489) (lf 7674737329858134196246) (lf 1384489) (lf 1384489)) (lf 136903762026649) (lf 3457387) (lf 119858981978166)) (node (node (lf 3959873587) (lf 7231979454286396899370) (lf 3959873587) (lf 3959873587)) (lf 15504007331) (lf 102264782405656) (lf 125358956118106)))) (node (node (node (node (lf 2483101701) (lf 7896161338824648720460) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 7305793463174249873470) (lf 1499191) (lf 1499191)) (lf 13208400242012120989734) (lf 8043744270026546003992)) (node (node (lf 954862087519248530) (lf 8634103170363527299168) (lf 954862087519248530) (lf 954862087519248530)) (lf 125358554259650) (lf 16174948529) (lf 8412724189696705167388)) (node (node (lf 1564827) (lf 7453160222693544607756) (lf 1564827) (lf 1564827)) (lf 14295916691) (lf 3522861) (lf 7896026217641687826484)) (node (node (lf 1400875) (lf 8781505950983259668512) (lf 1400875) (lf 1400875)) (lf 745501) (lf 3219847) (lf 8412724203990356328502))) (node (node (node (lf 614411) (lf 8634085144969901506636) (lf 614411) (lf 614411)) (node (lf 3691421721) (lf 127557845893182) (lf 3691421721) (lf 3691421721)) (lf 128108608659625) (lf 6715425576528734748700)) (node (node (lf 1677910037) (lf 7674476113383164837896) (lf 1677910037) (lf 1677910037)) (lf 1663051) (lf 8121147447) (lf 98967321215016)) (node (node (lf 2617548835) (lf 972881982512414732) (lf 2617548835) (lf 2617548835)) (lf 972894631594852500) (lf 3424585) (lf 8043699249423435006004)) (node (node (lf 26941055082509) (lf 118759067353124) (lf 26941055082509) (lf 26941055082509)) (lf 15101321431) (lf 13690830859) (lf 8265123232001670463546))) (node (node (node (lf 5436219409) (lf 9150566961834990714964) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 127557845958726) (lf 105015911276715) (lf 105015911276715)) (lf 1630361895557480490) (lf 7822257242551085383708)) (node (node (lf 720660063086346376) (lf 936823494652755976) (lf 720660063086346376) (lf 720660063086346376)) (lf 5167947789) (lf 136905708339416) (lf 8855392010868080934952)) (node (node (lf 56628540153895) (lf 1044957169273520148) (lf 56628540153895) (lf 56628540153895)) (lf 8191327264458147414166) (lf 3391845) (lf 8855446060660679245876)) (node (node (lf 62125695672361) (lf 127558247759908) (lf 62125695672361) (lf 62125695672361)) (lf 1859683) (lf 6715371531134182948888) (lf 126458065109076))) (node (node (node (lf 46732801187861) (lf 9150566962934502342742) (lf 46732801187861) (lf 46732801187861)) (lf 14161600707) (lf 16108085482) (lf 8412634117704157593628)) (node (node (lf 120409073868947) (lf 7453367386077380771848) (lf 120409073868947) (lf 120409073868947)) (lf 7583965261) (lf 3244301) (lf 8265060173910305767468)) (node (node (lf 3288670247) (lf 1044957169407737878) (lf 3288670247) (lf 3288670247)) (lf 9150593986187843240088) (lf 3408241) (lf 128655075131446)) (node (node (lf 12148170899) (lf 8781505956480817807402) (lf 12148170899) (lf 12148170899)) (lf 1876069) (lf 117657945423896) (lf 136354072559706)))) (node (node (node (node (lf 188423) (lf 8486457149184428113996) (lf 188423) (lf 188423)) (node (lf 3691307031) (lf 1044942878440718398) (lf 3691307031) (lf 3691307031)) (lf 131407277777063) (lf 8855446045267516456984)) (node (node (lf 10256632912558071889926) (lf 9150621011627589025888) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 127008023044291) (lf 811059) (lf 8486529180390187106332)) (node (node (lf 1827007) (lf 7453178237092054122508) (lf 1827007) (lf 1827007)) (lf 14698569923) (lf 3391797) (lf 9150422829054728552500)) (node (node (lf 102815948431523) (lf 1044949473497317408) (lf 102815948431523) (lf 102815948431523)) (lf 696397) (lf 3408255) (lf 116560715481146))) (node (node (node (lf 81000834017446539126980612) (lf 8043744303011894837332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120623129) (lf 1044943978355015748) (lf 8120623129) (lf 8120623129)) (lf 132506789388457) (lf 8264952078723155656732)) (node (node (lf 18143619751945) (lf 7305586267904576503816) (lf 18143619751945) (lf 18143619751945)) (lf 129207314784459) (lf 7986798679) (lf 116559507521576)) (node (node (lf 12013854883) (lf 8191264172823892541452) (lf 12013854883) (lf 12013854883)) (lf 47834326425623) (lf 3424597) (lf 8265096207105371308084)) (node (node (lf 96768634470540) (lf 936853181466918948) (lf 96768634470540) (lf 96768634470540)) (lf 53332689952801) (lf 14630469643) (lf 117661435084876))) (node (node (node (lf 12013707411) (lf 8855446078252865290324) (lf 12013707411) (lf 12013707411)) (node (lf 104466155389082) (lf 8191291228506517274698) (lf 104466155389082) (lf 104466155389082)) (lf 130857656139978) (lf 116558702215196)) (node (node (lf 972865490711134344) (lf 7674593206973476683784) (lf 972865490711134344) (lf 972865490711134344)) (lf 114912724033677) (lf 210014640521278) (lf 100067101294636)) (node (node (lf 127004935774371) (lf 972865490508840982) (lf 127004935774371) (lf 127004935774371)) (lf 9076798001593970114710) (lf 3539301) (lf 9150620987438333214772)) (node (node (lf 132503030833321) (lf 8781505954281794551846) (lf 132503030833321) (lf 132503030833321)) (lf 6778806307) (lf 98966247473176) (lf 119861129461846))) (node (node (node (lf 99516071190675) (lf 9150593984532266614870) (lf 99516071190675) (lf 99516071190675)) (lf 8338874188302428700867) (lf 62129856716849) (lf 8043735265026314502172)) (node (node (lf 88521223397517) (lf 972886380290555912) (lf 88521223397517) (lf 88521223397517)) (lf 132506252353741) (lf 3293455) (lf 8634031084182186917932)) (node (node (lf 2751766537) (lf 8191147086930162090010) (lf 2751766537) (lf 2751766537)) (lf 1794139) (lf 3359091) (lf 7896125297933001785398)) (node (node (lf 12550824099) (lf 999917875941326890) (lf 12550824099) (lf 12550824099)) (lf 1603336999258325028) (lf 126454038577176) (lf 131956428636256))))) (node (node (node (node (node (lf 286739) (lf 136354743648356) (lf 286739) (lf 286739)) (node (lf 3557187605) (lf 972881984928333872) (lf 3557187605) (lf 3557187605)) (lf 15369781444) (lf 8265060162915189489688)) (node (node (lf 99516339658901) (lf 8634085152666482901082) (lf 99516339658901) (lf 99516339658901)) (lf 55531042086981) (lf 132507192074449) (lf 8855392004271011168284)) (node (node (lf 86321998758028) (lf 1044949471886704648) (lf 86321998758028) (lf 86321998758028)) (lf 1728595) (lf 3195173) (lf 8265123224305089069100)) (node (node (lf 128104984289417) (lf 127557845598234) (lf 128104984289417) (lf 128104984289417)) (lf 122060489244874) (lf 3252619) (lf 8043735279319965663286))) (node (node (node (lf 11275534473) (lf 8412679180088710447180) (lf 11275534473) (lf 11275534473)) (node (lf 855784546461073558) (lf 972888582937722942) (lf 855784546461073558) (lf 855784546461073558)) (lf 9076870068535266394278) (lf 92369446043676)) (node (node (lf 14429659287) (lf 8855473108646722584676) (lf 14429659287) (lf 14429659287)) (lf 126458200121538) (lf 1859795) (lf 9150638988642703196188)) (node (node (lf 1297089471455658008) (lf 7010528436916257636364) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 5704818709) (lf 3309881) (lf 123157382692916)) (node (node (lf 128654404575394) (lf 936839987327189028) (lf 128654404575394) (lf 128654404575394)) (lf 6510338139) (lf 10200743947) (lf 128655343566906))) (node (node (node (lf 9961593105863934033926) (lf 8855401042256591503444) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1405152774043533336) (lf 127557845942340) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 1117020816129425576) (lf 7896026204447548293148)) (node (node (lf 119307280507029) (lf 7231844327605877866504) (lf 119307280507029) (lf 119307280507029)) (lf 128657491845314) (lf 16577781943) (lf 126455112319016)) (node (node (lf 29140078370853) (lf 972865490374623252) (lf 29140078370853) (lf 29140078370853)) (lf 12618104422856248573974) (lf 3473751) (lf 9150539922645040398388)) (node (node (lf 3288719403) (lf 127556636950564) (lf 3288719403) (lf 3288719403)) (lf 15101321425) (lf 16107044875) (lf 128656551526476))) (node (node (node (lf 14161240211) (lf 8634112170965712289876) (lf 14161240211) (lf 14161240211)) (node (lf 12819325111) (lf 1071984268622544976) (lf 12819325111) (lf 12819325111)) (lf 62129856929895) (lf 126454307012636)) (node (node (lf 12550643867) (lf 1044931879700398088) (lf 12550643867) (lf 12550643867)) (lf 114362968211596) (lf 16644964576) (lf 123156845821996)) (node (node (lf 1035927981128999074) (lf 7305793441184017317910) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 136903762043033) (lf 3359083) (lf 112162400469046)) (node (node (lf 1466419) (lf 999917875672891430) (lf 1466419) (lf 1466419)) (lf 15369789603) (lf 8264961083723387158552) (lf 131955757547606)))) (node (node (node (node (lf 1597603) (lf 131957099724906) (lf 1597603) (lf 1597603)) (node (lf 12148162708) (lf 8781587024572645507120) (lf 12148162708) (lf 12148162708)) (lf 13208400242012121219142) (lf 9150503878454858579992)) (node (node (lf 810733705035423890) (lf 9150612001129799385178) (lf 810733705035423890) (lf 810733705035423890)) (lf 125908377247941) (lf 16175145169) (lf 8265123215508996046876)) (node (node (lf 1564833) (lf 1071984263790706696) (lf 1564833) (lf 1564833)) (lf 14430150867) (lf 3309863) (lf 8634112148975479734316)) (node (node (lf 127554691580040) (lf 1044931881311010848) (lf 127554691580040) (lf 127554691580040)) (lf 794715) (lf 3449251) (lf 8486466144289054965814))) (node (node (node (lf 106507) (lf 9150566957436944203852) (lf 106507) (lf 106507)) (node (lf 1107989974220062870) (lf 1044949475510583358) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9076870067985174806694) (lf 94568469331996)) (node (node (lf 963870386017198226) (lf 9150666053121420951658) (lf 963870386017198226) (lf 963870386017198226)) (lf 5436383241) (lf 991351) (lf 8264916056523206393896)) (node (node (lf 123705863938201) (lf 1044931879968833548) (lf 123705863938201) (lf 123705863938201)) (lf 119311307415701) (lf 3522875) (lf 131953475846196)) (node (node (lf 1417261) (lf 936842186350477348) (lf 1417261) (lf 1417261)) (lf 12913153249393756520526) (lf 12214255623) (lf 8265096210403906191418))) (node (node (node (lf 3288473609) (lf 8486484175180238897236) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 972891882009526342) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545429098570) (lf 8855256896282189807644)) (node (node (lf 119307817394325) (lf 1044923083607244808) (lf 119307817394325) (lf 119307817394325)) (lf 42336231399437) (lf 25233924214) (lf 9150503887250951602216)) (node (node (lf 55528357404677) (lf 8781587009179482718228) (lf 55528357404677) (lf 55528357404677)) (lf 135804653068487) (lf 3490145) (lf 8265123228703135580212)) (node (node (lf 4228243495) (lf 122060286967844) (lf 4228243495) (lf 4228243495)) (lf 15101272225) (lf 85772107743256) (lf 119860995244116))) (node (node (node (lf 29139004497941) (lf 9150639019429028773972) (lf 29139004497941) (lf 29139004497941)) (lf 14161584323) (lf 7449960551) (lf 7822338307344378200092)) (node (node (lf 120409073885339) (lf 972881982243979272) (lf 120409073885339) (lf 120409073885339)) (lf 1712209) (lf 3178761) (lf 131952938975276)) (node (node (lf 26940786663461) (lf 7674755344256643710998) (lf 26940786663461) (lf 26940786663461)) (lf 136904298930329) (lf 3539307) (lf 123157516910646)) (node (node (lf 12282405043) (lf 972881984525680682) (lf 12282405043) (lf 12282405043)) (lf 15772442819) (lf 9150422813661565763608) (lf 126458467762266)))) (node (node (node (node (lf 1409392645) (lf 8043735291414593568844) (lf 1409392645) (lf 1409392645)) (node (lf 3691405335) (lf 7674728344649111994430) (lf 3691405335) (lf 3691405335)) (lf 108203214782563297027211302) (lf 8265105198911463276568)) (node (node (lf 954862087519273109) (lf 9150612004428334268512) (lf 954862087519273109) (lf 954862087519273109)) (lf 125358554316997) (lf 1085498367650955440) (lf 8486511165991677591580)) (node (node (lf 1826971) (lf 7674521151578461880332) (lf 1826971) (lf 1826971)) (lf 14698602707) (lf 3178801) (lf 102266661453876)) (node (node (lf 58827026571307) (lf 972886381901168672) (lf 58827026571307) (lf 58827026571307)) (lf 794709) (lf 3416479) (lf 9150639002936354357302))) (node (node (node (lf 1155085) (lf 8855446073854818779212) (lf 1155085) (lf 1155085)) (node (lf 8120623157) (lf 1071975471321563198) (lf 8120623157) (lf 8120623157)) (lf 132506789404841) (lf 98966515908636)) (node (node (lf 18143619768329) (lf 7010429355525432049672) (lf 18143619768329) (lf 18143619768329)) (lf 58829979623499) (lf 974951) (lf 100066832859176)) (node (node (lf 2885984291) (lf 8191210129628363997196) (lf 2885984291) (lf 2885984291)) (lf 117112082825364) (lf 3457353) (lf 8265060178308352278580)) (node (node (lf 1351106279510458404) (lf 999895880608120868) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14967070935) (lf 14227767303) (lf 9150620990736868098106))) (node (node (node (lf 1543675923) (lf 8412724220483030745172) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 1071975471858434118) (lf 105015911211163) (lf 105015911211163)) (lf 131407411962027) (lf 8043618171436002656284)) (node (node (lf 7969714099905612644488) (lf 118756382900232) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 114912724082885) (lf 7449862207) (lf 8855446054063609479208)) (node (node (lf 88858040197222780681601030) (lf 1071984264596013076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9076798002144061571222) (lf 3424613) (lf 9150593965840568942644)) (node (node (lf 62125695672337) (lf 130857453862948) (lf 62125695672337) (lf 62125695672337)) (lf 6913040483) (lf 92369177608216) (lf 128657088397396))) (node (node (node (lf 46732801122309) (lf 8412724221582542372950) (lf 46732801122309) (lf 46732801122309)) (lf 15235342531) (lf 16108085478) (lf 8855355975473992138780)) (node (node (lf 981886983818403986) (lf 7674728314962298044424) (lf 981886983818403986) (lf 981886983818403986)) (lf 62128917192781) (lf 3293453) (lf 9150503889449974857772)) (node (node (lf 2751782921) (lf 1071984264730230806) (lf 2751782921) (lf 2751782921)) (lf 1117012018962530456) (lf 3441009) (lf 131953610063926)) (node (node (lf 12550856883) (lf 1044942877098541098) (lf 12550856883) (lf 12550856883)) (lf 55531981545509) (lf 119856968712216) (lf 125359358771296)))) (node (node (node (node (lf 319495) (lf 8634031101774372962380) (lf 319495) (lf 319495)) (node (lf 105015642841255) (lf 8781532989073698357310) (lf 105015642841255) (lf 105015642841255)) (lf 135805324288199) (lf 9150611964845915668504)) (node (node (lf 10268893331) (lf 8855491120846208843872) (lf 10268893331) (lf 10268893331)) (lf 14362927298) (lf 1666396739890462770) (lf 8634103132980131954716)) (node (node (lf 999903581619568790) (lf 8191048000041778364428) (lf 999903581619568790) (lf 999903581619568790)) (lf 14698569875) (lf 3473717) (lf 112162266251316)) (node (node (lf 129204227498147) (lf 127557845647392) (lf 129204227498147) (lf 129204227498147)) (lf 696349) (lf 3441023) (lf 117660227125306))) (node (node (node (lf 112711552966797) (lf 8265105231896812109908) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557105689) (lf 1044946177378304068) (lf 3557105689) (lf 3557105689)) (lf 136904835899561) (lf 9150395794262824747036)) (node (node (lf 2214797333) (lf 7674521149379438624776) (lf 2214797333) (lf 2214797333)) (lf 129207314768067) (lf 16712130791) (lf 117659019165736)) (node (node (lf 15235080355) (lf 8191291194421656813580) (lf 15235080355) (lf 15235080355)) (lf 52232641372183) (lf 3490133) (lf 8412670159695316156468)) (node (node (lf 11812577450) (lf 118760006991908) (lf 11812577450) (lf 11812577450)) (lf 1585320401457250336) (lf 15033171975) (lf 119860458373196))) (node (node (node (lf 14161191059) (lf 9150593983432754987092) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 1044957172897398858) (lf 102816283967642) (lf 102816283967642)) (lf 130857656139946) (lf 117658213859356)) (node (node (lf 972865490711117960) (lf 972868788104249352) (lf 972865490711117960) (lf 972865490711117960)) (lf 114362968260804) (lf 210014103650366) (lf 102266124582956)) (node (node (lf 127005875314855) (lf 1044923084546768918) (lf 127005875314855) (lf 127005875314855)) (lf 123709622509781) (lf 3359079) (lf 9150639001836842729524)) (node (node (lf 11879678120) (lf 972885282792177702) (lf 11879678120) (lf 11879678120)) (lf 7181492323) (lf 9150395792063801491480) (lf 123159664394326))) (node (node (node (lf 117108257235091) (lf 9150621006130030886998) (lf 117108257235091) (lf 117108257235091)) (lf 1613893) (lf 202317723713616) (lf 8265096193911231774748)) (node (node (lf 86322065875085) (lf 1044943974328483848) (lf 86322065875085) (lf 86322065875085)) (lf 131956429430988) (lf 3293461) (lf 9150539918246993887276)) (node (node (lf 3288670217) (lf 7674701303260138422298) (lf 3288670217) (lf 3288670217)) (lf 6376087635) (lf 3391859) (lf 8043699250522946633782)) (node (node (lf 12550824083) (lf 127557845729322) (lf 12550824083) (lf 12550824083)) (lf 195719848296484) (lf 128653061865496) (lf 136354475212896))))))
set_option maxRecDepth 524288 in
private def p24620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ac52c840d14d92e6e077810297332c3c106449f897a127c55b4b9788b2116c2124159839205625cac1f704b52e4e1988092866b003c53a833497230b6c5c7c26d05812e3618c8b8b84f612b25c4c26d00212e1e13d82c2970b038415a838a97070c3c5c0c4c909592dfe189829296fb0a145bdc3d907f12de605484c916ef0c5c1c38b1906b92dd614183f896e7113c2b484d896e30af41724b6f89920d4a5b6c469162f0f6458b844e96d707d4042821096d3119c1ef844e96cf00fc0e04b6586d62c325b1c06b04252d860e9848096bf14cc2bb4b5d8a820d0a5adc14907fd245e17a847e92272d6c48b82cb12252d6e16682cf12d50026293800896b329dc26d4b578116084a5aac293066d2d4e25784ce96a312a4106451f8ab2147a5a7c35f15f92d361ec83fa96970c441c64b4980260092129c19904a61144296c5670a5926064c0899101f624d25a3c13b02c92d1624c849b06812d0e054830f06622a1c1ac4b418282050c2564b3f895a050c12f4b3d896e136a473cb3d11ce05dc4ec4b3d82ea05fc47045998b32162259dca6b13d2103452a434f86320d3c13b84ac96730c5c5754aaf86be0c3c55743fd87b20ff259bc481166b13b42c84423884605aa01cc4f5007114361f584c70959066e0e381d90a1a066a599c451166309840ca8258965f066423489f494f329e426e4b2d807e0422595c4e30e4d2ca6252820c92c3086c4b04b2787ae0fea592c411164715342a94ac787ae2b1a2bec57d09012c86043820e963f0c5c1c44b1d88d2136a58dc31106612c6613982a0962f0fe458ac5330ad52c4e01f81c496230b6c1368290961f12a42034b0d86220cca585c2bd0b252c26188833695ff12bc1f182bd070e2bfc22e4b0788ca1362582c4c906b92c0e264822a96030c3c19a4aff88ca0e8c26c4afd861e0cca57dc2bd07192be6147840695ef1324054822a95eb11a42294af387c61172578c2bd070d2bbe1f3840295db1324054836306ad2bae077838895d30f9c0084ae787ce0f940084ae586220e1a571c0350066114a570c08d04212b7e1f1840495a7068412c4ad183e20962567c1eb04a52b2e04682128b1b16342b5470187b21152298c5650a61166e1628ad1058d165e1f4845c8b2b0c5c1c34593862e0ec41c3451987e214622c7c27704ea12b22c3c30f066116160c3802a8b0707bc106458187a20c022bfc091012e0174106457d89da14c2092cad3024915ee0f5824e8a93003c149449f8a92127a2b8c26b052515b616e80448ac709ac14a422f84e209bc2564227844e12941174159803e05621aac35506ad076e0e581da807b00bc01e4025803600920abc01f02ad00e60178038807700bc01d45578b1e16022a8c58f0ac515162c785448a6b163c29a45338b1e155a289c5970a2514962c3852489d7164c275452f8a6614ba290c5330a41145629985148a9f15442a745498aa2152229fc5510a7d159e2bd856c8acb15ec2b245378af614da2acc57b0ab113a62cd84e88abf166c2b3454d8b36157a293c54d0a4d152e2b8854a8a0f1654283449f8b0a127a298c583093d13a62be849e801313a40044123809a006c09141cd803e073228dc273053d048e09180248a330fbc0084511825e139a287c3e308c5143628c85108a070c5c1c64003843a000a27dc50d0b0e14c202bc3a90e01007602b801c89f30284034404789f6011a27bc365005113ce0628026878b0f141ac41cd839a2b2a01ec013007913ae27c804682b313ac0ac44f18b2e15fc24f449389ee143a0b9c49303c5001e00d8173002a0092002c4f10a35000e00d80030a9a143c0ab8007000a2b3a001c01b09e6140c001412395a6048a27ac4f109e9066e019819a95bb1674295c5970a5513de2a684f68b1b163c2c645a38a9215442d1453b8b2e14ea56dc15f04512b6608c822c95af12e41d484dc95ab07b413182508b33166c2cc8aba95a71414278c58709e114a62cd852895a309b41734acd94ee154a563c3fb013b127c566855280070094001809c8a33165428c45018202010200ec01d041202d4123809d0a46164c28044ef804a011c56384ee8a13164c2844acf813a0094280859309dd2b362cd857c8ad3167427ec5970ad113ae287804709d613f2565c13902ad2b260ec80470a2e2b1e2c984f88af3168424084ed89da15e2562c4af09b62b0e53c84ce95830bbc16f413f827a04fc2564abf815208b255ec4b1099d2aee25784dc8a3b165c28e4ab9810e2ad255bc4bd05360d0255ac1ef041d2ace1878361155d2ac625d84dc955b021c5564aaf811a0cca556c1f1041d2aae044810295530c3c1b18aa781120cca552c29b14ad16062c0849e8a7b163c29e45418b361502551c25b04ba07f40d34aa1851e0b7a54fc2bd05bd2a7626c847f0b32166c2b94a9b801a0a4254cc27305812a5e13982c6952b01640474a938542131414f441f819a00a220cc419083e12b2548c1f104190d5626282a106a92a3e02f8320951b12fc26a4a8b81a600a21adc35b09460d52544c35706aa13145434a8584da2a12543c26b05412a1616b82c0950712ac1064a818276069253fc58b0aab165c2aa4a7d8956128c0af822c94f7108c539406780be019c0814a798b1229de2cd859894eb0c4c18a801094e704ec0b54a7185e60ac2537c2f505f220e2158c29b0561) (q (ReplayFast.packedGroup 6 0x335666a867907321a6a66ac3a1073620e20acc05102b119d666a8399073619d266cccd70f820e843314cd787320e6c32d4cd590620e8434a448b891606fa663c46f07fa15a459e4cbb83ee130c25646f9998e069a33fc6f9071e1bea33ec67d071e0e5433f467d90960e6c33e42d599760b542728cd38f9e0e3c3e84cd183ba07125f9cbf307f9333e1fe8569196933360a6814b0d5533061cf8cc0842f085c1a14ccb846e1dfa664c425085e10dc0b14cc5998a1fc2663c3e7080d33161c787fa910f0e441cb8886998701ac1054cc187220e5c3474cbb89ca32ea65ac46f096e1362653c15f194d155e1308cb50aad32fe1cb87ea997b00fc0e14cbb85aa32e61cb8cb787221faa65ac1e704b132ce3ff8cb1871e1fd2657c391072e1d3a656c391073a0e5c4154cab8752136264dc2370db92ff61cb864a8e8716442b2840e85ab0b543a18c9b17fa325c32e4bfd89ca0ad43a18c9b0fae19740778b3917aa0e240ca84ab0fa61f443e6870104b6159c1308bfc9937139464d4ca987be11bc6034c9b8e860e6c3e84ae995d210123a1c4e505aa1d0c64b8c99873e2f2a64bc0ef0712129c255825b080e0b6c087810498e307dc5f8c4c704592f7610d83428e8713943a184e117170e5c3ff47438e8613941cb87fa8e8713943a1839f18e20ad45c58bcb01de2f541c481950956096c0878105006e1c042b78515072e2f3c3734bcb872e198a5c5c3970fed1d0e1cf82b5099a18dc5ee8bd48e7f132405483568de7138440346858a662df2337cbb517950b5616a866f17aa326a337cbd5192d18c613c8b8a87fb0f7c237844e85ab31c415a819519461d0c379873f17b21a14318866f0d020534380856b0ade14cc28a83fd05aa06e2379c0f907423264379873310360f64380814d17e11d0e6388bd9192d1cfe6518195056a1ccc3a1873f07b21c042b5853316e9329e2638bca994b04bc0494ca3986e0b0a638cc7117a603bc649c4e51926328665087d099270e5c1cf8c9299430e6c32e4c7198e2067415c8c790021327e64f8ca10cde0e6433f4ca187360e8440c4c9f873a0e5c1cf867298e331c464ecc9719371eec1d0865c9933207c1d08684992f0e741cf865a992b1f6c626cc4d0e41324e2728662992309043614bef97de1cb2647c46f0e5532361fc8c8b94fe2d4a644c1dd037d321e02181c2990b09ec1f94c8384761ad2640cb0516de02a41bd4c7f8086071263ec2410d7531ee1f08431080931e618f80f5071131de262842498eb07dc2864c7384e60b0a638c0ef12430e2413c82c283830b6424a81c09237246c49084d7123d31be16b833106260c441634c6d821a0d6a635c22701960622634c2430bf1319e270837898cb29d4198833304da318e0418010968700fc0ce8a75152e039c5a1810498c309b4197801101d6041a5f0cbe11589317e5f98b6898bb01fc27c4c5b875221ca62cc56b0a662dea62bc00d0125315626684e698a709043604c5189c21cc2627c2430be5313611b87689897090c3004c49848617da623c2370ed9311612185fe98870c640084c4180d62cb261fc55f0ae5302601f8c09080630f613d82c6987713041a94c3982e2104261bc27b186b09b4203414382861012619c1ad1863003c1634c2f86ca0d4a616c4a709420d4a5fcc56704c22fe2615c46b158930a621983e11839309e21f8408976310cc5d84c2589fa308e2ba847e98430be423f4c1b896e11ac26c486d983621b260fc2670455307625f8424983711ac4334c198d9608cc3bb4c1788d211bc44d4c1588d211bc4344be188d22f82609c01103fe304618d84ac97bb06545ee4c0f863602ac5824c0d80ea01cc2e74b43821e04345a1825a9817100c604c48f05cd301e14d840e980b11a45614c03853e10ba600c09906852ffe2348ac497fb168456b4bfb8ace2fe62d084da97ef11ac59e4bf583a607125f9c58d15792fc658a83fa97df20445f6c2410d912fae248840497d3162c2674be7900e2f9611b877097c704ec0d6494d928e25341de895097c311bc3ad4bdf846e1dd25eec7310e5a1ca45a983d90b1a115205bc04d016d000e0bb8002975f12dc5d7416f86c605ba51ec2ef147924064808a5483b701440ed403d809200f25edc43705412f6616282c3001e09e457581aa97af03bc1c54bd581de2f4e1c484ab04bd2f460188033159d2f3e0a681b8979b03bc5de4bcb83ee08a25e4c14b07f52f1e02c800d15fa0a525e2c4a908552f0e255822c978307c412d4135826a05c40ab4a3d855a28f245ac90d116a295249cc4c906a208b201cc93911f6004e0098038977f0ffc5af8480977b0c441c44bbb895a08bc5dcc3ed00212b0e2578ac309b12ede135829e976b04ec0d34039809200e40124b9387de0aec22e4b8d84da2e340f78b92964b0f5c593846b1649056609a8158947b28f41578a509767100c465c4a7066d23261bd8379061e0cda45fc8c711960aa44644125855222fa05bc0b7024a00925d8c3e108052ebe235840e975b12ac5a1c4a506b924061558a46916b0ab4531416f89922d0a0acc16f02b10b3e48082cf11692eae0778b94800f04940034ba989d216225d3c3e108092e9625384a106b12e8e225844907c2101a216c3d707f110a621684a108512e8625784d8973f0af422e4b9d807e0b9a52cc14d07fd08c6130823093d7) (ReplayFast.packedGroup 6 0x7942398a10966719bc3e84b318aea15cc27e8a7709b2137c24c8b3295eb15d42b984fd14ee2bd45988d108e670e641cb87328df311a425d84d88447088c3378d6f01de1be42558ca307191be637c825e99af03bc66b838a9aef0c5c68a4cad9a322cd455e4817995a205a6bac38f0e491be60d3800f05221be26b9c045020d212e0078290902f212c1cc838f102d212e40c8393109535c61c787ce9adf088c656866f0f9e35b61c987ba9ad70a2c2034d69886a1012641cc830e252ea625883df17522af26b3c1fd04b1088e07382231acb1014587c4a907ce069a111c223195e2c3a6b1c3970722222a657c3b716712c3e273843d044619bc58784c9195d2c3e273843d04462c3c20080e7051619bc6b184ab0636097c6b08bb5157e32be6ae8caf0e41358e69f84ac9ac3024c6a54d5f894210126aecd591ab71de411986cc9ab3090411b86b69aa709042eb4b0f81ce1be4587825e8447088c6a98c97992e2f5a2ccc59916a5355e12086bc9a8b242c52982ad14c130f669f82588e6b040c190c11301b1088e111866f09ce1cd4145832089970a2c57443219a7e351400583e7064212b463d84ca8447088c337873505163514005809303ee039c6a54223877219bc27382d50e6a0dc41458c3d151e0a2c03d8ae903ee0a2c247843d08020b8c256802b0a0203fc11180dc987b07dc1458d4500160f9c19084ad07ce1014247843d05c600ac06f80db01fa088e1118d468e6b0ee4273866f05aa30f416f466f9a9e3534337831101de34bc1c6466f8cde353414787350e4d35561ef846708a11c5625a84b30e292a161988a85066d354e0778aa29aa311d42124d4f83e22b823a4c3a9074e1d226a6cccb080d352e12d8d49821e040a633cc67066d1cd61cc838f0e69351e69f825a9a8b34fc0088d4381d6069a6a0c3bd141934fe0fe81ff002134f669e8235047e1ada69ec5e10466175a69dc7770eea2da43b94d39896a12cc3b54d359a0634d43bc4d3787320e3c3bf4d35846a180a699c76f046a17e2337c66f1a6303bc5518bcc9a5f0a3c696c26d058529762348ba0856f0adc52e4b3d87be11bc5998b3c9a5710cc26a4d29894e2be252ec2f314b9349e263815f07c210d42134d2588d62a72691c3a90fb92b6e2638ada9997129c1f383e51543318c19b466f999619bc5508cee9a43130c1b684d495430c145504d1f88d2162c2c484fd14ee2bd41c08ba09a3b0eb45d04d1b861e0d841984d1988d611fa665c66f199633ba68bc7ff046e1dba68ac29f0855332e1478aa1187b123c204466f8cde045c551c11d154519be1018bcd0cde0b141478c3d080631be2698bf998ce0cc2337c1c118762fe43378bcd07320e3c6378ccb17e530a61d48ac28cdf2f34273866f04c211d41c78a9718520ad466387ee97f330ec0e08bf88f271e4c1c9878097f32f3454b82b509ce2fe43f58cef0fbe0a3c1d68bb1199e1fe2689c28f18c30db46304d1188d2113c24c84da994f09846534d0f86ce2a3621c8a8c99bb33743fd4d0d897e03bc59c8bd505720e245da8475094e300a684c43f09a930ee3fd8c3b19bb0e5c3eb4cd797aa325c5ec466f83ee130c3374851872e0e3c4284cc5802207f45dd4cb385362eba63bc2f9096e11ac1d48a9c987730ec6624559964e15642c88abc97f30c3c5fc4c6f987a2be2633c4a7080d070627281c119ba3312630c0890671316e66b87fa98772f343fd839b0cd1070627081c0986f0e9c62d4c31805603725fcc3611875070627281c08ea31d441c7875697e72fcc1c9838f10712fce4458399105d2d0e24e820a950b02241bc41c183823374659466f8cde096243ec4c707da12b23a7c3ad074e21f21bfc37f11160e5434d437f871e0e6c34941c199ba0b1466e8c3105aa3374272837f14ea1d3c01f8c6518c20b9c19b81c101122d0c633437f85aa0dfc66e84e50e9e30dc6848a850e5229d415a8bf3095e0f645fc4a85952e0ad45428c6f091e1224163827904f60cdc0448c7718cd2fe63958bf905b631825fcca97056a0b9c19b808301fe004413d8d0d08ca113c5fc8aa29a1b069c2528cc898ef2fcc63b872a9a1307dc68481a701d629d4008826d05ce03fc19b41a7834e097a684ca8518de0b1c13c827b066e2e0c0448c66986f30dc163474f86fe33742728d090c7a0e543a74d09871e0e6c31d4d03846e090c2f0437f89ca33741bf8cef99161f041c987ea99170e3c1cc87be86ff0dfc16a8cdd1a0634242728c8b007e09041218d0d071e1b0467785f69a1b00fc36185f919df07740448b67033a29d46308336991713941ec8cef071e322c3724d0b8ab216442674d0989ca30221bfc4e51a0633741bf455781122eca1bfc2d506fe30242ab8d078fda0e3c3fb4c098cc20e3c3314557851e30221bfc2b506fe0e3c3f68c7b17e61fba1bfc2b50fee1fac1478c7b0df212bc3fc83df07fa333c663856b06fe155a682c1f7170531866308c649a0733742728cfc9a030eb443b4cff8952096267ec39507361faa673c31119cd33ee66f87fe99f310f42044cf789ca336267ac3e7080933ce1f08431080533c61ec8c8a99df0f643738c8b829a322c1fd4ced848617ea675c4c5095933a60ae83ed0289339e1988ce584da0a4a671c23d0e25338613f806b066d337e1cd866c99bb0b5418880f30711336e31b839b0e4d))) (q (ReplayFast.packedGroup 6 0x3bc12d826104be06545e7803703722d4c2c585890a7629dc55d83a315d60c1c095810300d62bd2610c4c7084d06e639087d703721b82603c8530726208212cc7f10fe611a45628b5304c2162c671825886170c2c18487dc966f11a459b8b528a8f1f3c3ec8547095e11a45a9856f090206c468f453d8a7a210c3ed8c4716612f962338c0696730ec459c4bdd8aaa308a5ebcb310fb52f3e5e78217020a3294083453d908614f2551c0e7154514f640887db0a7a2cc61c887f48a7b1f6c10b80ef04be06541d9812b15d62f5c0818307056a01ac380856b0a7a2bd614283288f2312e425d87909087138c10b454788d22cc41c08af48a8b11a425c83ad09b22cc42ce8c21090213f442145438aca151a16ac2d507220e4c41142d590aa0e744174223850a2d6a10bc223042e1fdc16a82170446150c10b82230a8a0e3c5ee8217044632bc426471599da1ca22a2c2d5042e088c38a838f0a8a2f7669887ec8a8b0e5c10b8223109a21040778d81095e0ea412d825f060e128c1308bb509ba167c2a28343013208b238ac223042e0b5454883ae8a8707dc0f883af97ca1ca216ac217075e088c40342178a86085c16a81f7075e345a2a1c21705aa07c4393421785aa085c2a18d6103ee2f7a2a1c2d5042e07c43964217842e358416a81f7075e150c5548d3503ee07c43898aa903e208f42ee454385aa35840fb85431936150c6788d608a870b5462381f11afd085e6c882d503e207dc6b08c590e921c541ec81e716b21c8c389830d09e2085c2a18bdd156136466b082d503ee33c464d4d8f808a04126b0c3af071e1fd462ccc4705ab0b543fd82d50dce31646788d609b1b129c1898d1498b30b5462c4d83898a12b45dcc3eb177135f6073825a9af70fb40ae842a8463150453b830d075a0d0c26e80990461358610682d50e4d350e14483368b47168c1a14ce3832a13f46014cc5829215ba5e6cce30bb92b2604c822685ab0e3c16a40558396015456442178b3a167c2788545042d0b566628d310dca0b540a68cc51a622f34257856f0fe1331616a8bcd1af612bc0a683970ade1f5a5aecb5d0b110b5616a8a910e4a03bc64bc26704b50b565e68a91192e2f345488b59075e03bc551838b05aa139a64bcd3116b12f6669a8730979b0e3c1d78c9717b20ebc5518bcd0fe9325e07787f497b32f6462cc3af0ffd2f661cb8bd8988f12ac6c04abf89922afa2b4c4690df215a42284bd9875e1f6a5accc470e49210e0d88c028e973164601456f899e29fc5a643af9086088c1d787f68a972d642b943af875e210c3fd43af8e9615bc6774047808e152c1d7474b908613843fe84e10e9613042b783d91086325c18783611a360ccc13f8289010635f407f8cc5182e2dec2a985550abe15d4227847f056a0bbc1714aad84721b0a3a5c8430e9615bc2708aac979f002c6a14aad8dce1fac3ef87270ffa053425c83ad08d2308426c474b83e22b842b78843192d15e61b984d48adf32bc0778d810956097c5da819504b60984270874b040615e418e84a70946210c0948aa317b204141c58037056a1c042b78515179e331c384474b81de210c6c084ab09c2096c12f8261032a3584556874b0eaa12e42348bfa9a1b0d8457e4c21959a2d32599c4e10fe5210e686884309c2360c6c68843071e1fc42348b331a3609fc6108b5f16f535f6260830f1a3635f459f4d8d9b1a34361118d0c9b1b210c6c6838f0dc9363642184e11a46360c1cb838f0f9e1fc46c6859d0aaa353c392814d169936363ee87f1097211a426c4d8b872e19fa02bc3a700ad36260448d8786da0cca686c8431a1918561d383a90c29360e1c787f29a470e9c6914d0d871e1fb25fdcbfb180530ee23786ea98070f642284bd988ea300a0dcc14d0372360c5a64843908603bc6c084ab04be2a8c5ec484381de210c2608317071a0ae469f8b3f967e069a421c0ef154603bc6c084ab06223584556825b04c2097c0ca822307160ad416a8d0d1876361c07788430715361e1cb8cc710c1210e1cb82b50fae1c042b385a115ae331c4214d6181de3604255831f06222a446b04bd981de2f641c54d85829a29640dc8d838a2a15722bcc3110af136060778aa315d521361cb838f109935fe1cb838f0e7535f61448d3e9af70e5c3704b4b96be120a3c5c14d164d18460778b4a8b1f1e2c308809b10810a9e2c782a69af30ad45b44d71847617826b7c1d50d792b46130819515a12b0615a8ac09acb07543604d1183aa120266bc31909592cf659e87ee996f0ad413f82de8cdf15cc23f422384462a443938a91044619bc651c3970e41325e65b87d08447080c1114c198752306a2bcc0ef0af12cce1cb87ce8447088c0778aa319ad2c3e0878c308447088c33783971ae115e6255831f1ac1137e2a685728447137c68882230ff613842bc8d6490f313843fe46f5873a20da2bcc66f044610fc2198473182e21e440b8cd707460e7437a883710662c3c2bc8cb490f30bfc0f286fb1032217458782f5141d137e1118d110ff62ccc65b8c970746359465b887909c2137c21f8c1919462c3c3734ca389c2328a587c1d50d8521e62708c170866359226fcb0f03ee130c65d825f04b635941838317032a2ed41308433045a305c04c84df0b3a167c27e854508a212641ef834310f134460778cb71665328e21f843309a6) (q (ReplayFast.packedGroup 6 0x101a245caf5130e03246798407094e12a41f381ab13fa32bc2458490995f059455f49fd9b2233c42ee82450d69122e648802b0915124664883710772348c24889fd0de236e4408448b86e2122c6c88cf109220ea4391448b891632bc1c44db983321ea26dbc0e5020604340344db587ca101a5f6c2b905bd000e05d8002930f13944c383e307ce2fb401f8d9f8022205c64dc31f01da326a1dbc3b7192f03a41c44bed87ca261e064840689232d4c5618589191e29dc5f68241196a1b1a064cc7b192e0a3c0228c970192353c24880c912ce325c14784e5080a12a4180898701ce097a4c3c1bb130d352e0418d4a8923032464b828d092206fc0ce8d9d1b6a0cbc0088d4b81d6352a64bc0c909ca325c10b8b111b3e2bca6dac1f715e9325e064803f052209bc58884e5192e205a6d8c0e704ce04a4052811e819331ec0644dad898e2d464f384ac83bf2e2c3ed40c9819206bc0ef80c9035e2d4424884e5019206bc6d681411622100410685830426365425581f304d203fc1bd838d1b621c7465c8d7e9b6709ac1a64dad89ca36b23a4c7490d6d36c650881aa9b5b03240d78dab051e01126d5cc911aae0e5c3ed4d57872e1d7a697c72304821afa3afcd570e411c7650389bf036227ba031c22d00c612b21a4c71d03321d7a064c0c903be0d225f5c4c918210d261a480c916a315b4376849694f32d4420246ed8dda1012508c1a508c5274e20284a907ca0f9c386c21101020042376c3e308f10d2606483490d670b6c022434981920d242c18d951b021b7411e85d8869b07cc0fa801082830a340a0434997d610040648d2f15f20a2c272848519222bd44f3856d00560d341a482a306e235141d486e28693279c2ca84c90dca12b41d38349015a0a841ad434986921c3458184af16a6098453c434d95ea0e8c1a683710dda2b0c4e98a1102f21aca1a6c4c9095a0d346b0c11d1605279e0fc89e69a5f03240224caf825230ee08d80dc8ddb30ec376470d9b161c325f5c48515e5279e0fd8010930f11e424b474984c61ae2126c9ff146a09344c3448b81fa03fc06f40c9891603246978b10819313940644141811a369a064cdad0192050414687491b3a0f9c5f54749865e0de46b084c9092210142548daa8283122c0df81410287050c0d64141891636b414680c9080206fc5a381ad028208346c88af5192233c45c18ad905460de4251833301fe0e341dc87490e5632bc529840d13cd36be3d482630ef136b6245803f05220f942028491007e0a440078da9835a06fa43ac3a910e9032606481bf1b5202242488405095212846d5c3e702ca2b646b04da9819206fc01f829107ca2faa6d2c3990f9503266d28089005636a41998b471ac2032405280d48193032408782269b530224195812901bd369e5b5821103e600426d2c48b007e0a4400781ac991f323c3964c9199221c9a245c48b07c62bcc22f819f16222e441888c6501d20cbc6a983889b4703a409481028917367c24581ad090a050a6cfc3e31b3d3686264831b03f612b255bc30d075a2ada6cfc4850809367653a801101060cca6cdc0a90e7e0d6c18c82a09b3300fc1714d978152089a6cac0870425364e5b784c90c3312ac1144617825e0f4a158c2f50561185630a8619075a185a6c8c7310d9a08fc3014d818ef21b3411c86029aff1e7413187689afb03a41c64b05815a2c126b0c21315e9356e69e86b49ab3017402f84ac8f2312bc3c84d538222040a698c7cb1a3f0e743ed4d038222045c0824ad995b208a2678c2431aa533b612086ca992332443ff428185e60a02657cc351585320e18f8388986b347c3924bd38e26098c38b4af591762bd24b3c1a112ce25ae0778bd3023a09724b3c96b12cd0a061408a4095eb356c398496b834232f24b3c3e30342118c61a82c091773564641484388d22a72387c4e30fb5166e2cd82e28a8f1314213425992d622ec1568966806f00dc4218259095607dc2a38333011233b2381c35902360d4a2a3c037042e0dac12c81f71086151c681821703ee32ba358c7750bfe026c3f24259842e1394421803704b2358457a8d3119e22bf41998339094609fc5a9858b0b1215545bd83f907fe296438187f107ae052c38786b102be08c2678c03710862bd4678803701122bd4622884299e302241218cf10bb1358657a8259108600dc10b8d0319c702240978ce30226040a57ac2591086151c01b872d07b22bd4187833104fe323212cc037042e0dac1af88431ac209646224d61806e085c1af88430a8e1cb457acd310e4a2bd468fc3ad0e4533b62a385459a062f3212ccd310486096430085f50a8a1762657c36b179931660ca8c58992f03bc1c64bdf825e2f7a623c15b03152f7e07381029087210c07381f7192d210e01b8547188e210c6578bdf02262f64671c08901b12f7e5ef8102995f085c0978bd8994b186c1c9860e90ff12dc43f4c9b85860e32623c037042e0da42a3836b188e07dc5ec4c59856a1152623cd7d04ce00dc10b83690a8e0dac5ec4c23829a052c3594bdf81122f625e7c26b05452aee1ec844e8a8f353c01b4231897208c229ec391073a1dfa01bc547006e07dc0f8853d188e2aea57acc050e5d2aee1c88b588a8f14f401b81f103ee31320dccbdf0e5900de01b84e5042d00de01b853d04b20e443eb85470dc100de10b853d041a) (ReplayFast.packedGroup 6 0x2d82743c07b16593a161bc83329d0736e45754e818342118a73fcb71051239f600883f1034639ee15e84628d031a041cf839b10bd39e60088a751a8539de02082e49ceb12a425082289ce7178413185ec9ce304fc0b24e6f84ee1172110c459035901860fd80610442096a246c48d060939b65a081ac89d70fa422c84268397072c2754d2d85ae34b21e2c3c506b923e673688f9055a2902736c2a905562412735c5f10e3e090c3e5495d8ee2098c3d146df8dba098c36f48cd919a02ec4ae4e698ede098c3d04e6787ae104a581c9e71605399605684c906ad398e0798bc09bef11c46fb4e61825a0f4a72fc397073618a272ec6b5199a1b1247dc2ad055223ea72dc00f052933ae1878cea9cb313840f04e57894a12a42124e55898613525e2c4a51789394e0af842b095208a2728c00f001a0802727c15f03ba10dc0c548cb851e232c57c4e4d89661a6a685c31d1c652f2631b8bc90c4d1a6e6858b7a8d031a241cb869a8caf0e6c1cb86808cab195c1ca83910ca9195e32b839f0f5933f617382e304fe0ad45b64c0999fa3022724ce49033a30f2725c31105120cc41e58bec9c93004407a8d469c8f06846434e45885e146c22e44f5830a035201ec4f50079390e1d18af09c830b64181409d813a0fe271fc2dd008538f60b581888c7f1a24039863e9c770fa422f4cd183a6334271cc163027a083271bc1e7041938d61888e33871a38c608b83869697067412f417b851e0cc2051c0a3002100965a583fe800b00940bd800498bb0c440fb80f518b938be18785a3899202a41ac44dd8972168c26e4e2d86d60ce2576c30f15d938ae6858b7c9c53098c0f6824e9c4f02a406d4e2585b20112711c46b096e2a7217ec2fd05bd388623885969c3f0ae413e4619894618624bdc033006225ea4ecc7a504c61dca4d6c9ad02e205e44ec49ad937205d44d64e1d82be062a012c0150049386e05c80c3118138665a081a483b309c41494005800a0762012c17b0049385e15a83869c2b07b4128419b806600c448c4137826e06c40cd4e13801a0a4a117c00f001a08041174e1184661c9a707c3e10866101209dc13b02c5383608681029ad30f846b4446d805206221d5c46d07561362705c059015d38263b382370e3d381e05480dc9c07380c4f38abe9c0b12a42024e0387d60a742154e0199ea1024202821104e201f40084dff896211bc26c4b87894e2e1c1c64dfd88d22f745a64dfb85ea0a0c5afc47f16be0fe26fccd0b07fd14c6298840e9bef0fa4213405585d6015262fc5650b412b065608c5e9beb0bd468c4df3857e0e1a6f8ca73031533462b38cd0984b3094227434186120d026efc2ab148534d653b8c1a99e312a4250822c99a3300c0ca81be964b12dc5924cc1807e0b9233eccc10cf92e3622c8c32809b09e45c64007809a001a5f5c1dd0325024654d8090962307d41074aa186d60cca064c45f150210ba04fc0c9087a29e404f4a69807e334204fc4e5019234d421e8cf5013e0a3c6ed8403094e2a8204fc09f19f20322480c9011219027e04f80c91a6a10f467a828b0022377c25383e114d22e04076838d162204446784a698942129c008837b1be20ee45f58a689be337ac6f7c0ab1bdb0a841ac4deb82d6373a6f3c4c702be02ac1164beb8c2a1d3c1218c348aaf090c39540a393ce2faa04fcd35019210f404f828f0aad027e064843d19ea379c20184a709520f9404f80c9087a379c20183e50952129c67a801100f6039403480a101460ee41b88d171a4629a26f3c0c91a6a10f467a828b1bbe129c2548de7013f004403d80ed013e01a26f3cddf0952129c69a828b019210f4574807b1bce01a40508c4c9bcf128425480611bc2379c0ef4de984120d226f3cd171bcb0e3c5ac4de3814208b26f0c1150455377e0648dd7887a101239fc0a90e7e12ac5814c4d83be31341cb8d169b970a3c2014d3589ca032421e8d351bb633d46eb8dcb19dd3776263815f1a29376e1f2828d0805376654581089baf03246eac43d15bd35b66b687bf073a1f3a69ac0c9087a2f6268bcd170e4d2f66204840507ca0a425e6cbd91a6a2f326e9c4a9094208aa6e8c15b0289373e014818e9b4b36943ff487f895e21fa6e6c4c70855222e69f888a9a97043c08a81049117352c008487588e206b23a7c74f10ea222a6e5cc9b00213726435846f10dd371e00880eb1a8d36ae18c827c99af07dc55f4c0b8992335a4c3c07b09f103266d581411b5603246e3828f130e0a3c2538c0a9b8f13946e38da51921371e6e284e5192137161cc8c7c9b5736ac27281de9b5736ac2c18dab1b8736546b8cd710d6e370611e85d69ae309146b84dab89ca36aa63ecc7d0e3d314e62987249b7f355c6484dbd87622c7a6b6c3911ad9319e0448b64828302340a08c669b770a3418983369ac703bc0824c11898a304241ccd630fb5208e41c885f0732208a41cc397073a20e26dcc1171b3f047412d498d93ce26326bbc6e1072e1b9a6a0c3e50516100a678cae901da0412641c4a31aed10a621485470a352e060768c82931b0c5c5c0448b9a822632064c0c9091633c46c8c08d066e33ce255820e99e3122c0648407094e261e19b808913f9122e24584e50192261c01f8967080e0f941f38d9e930f1394248821689171394245487f897221fa245c0c917320324245849187c6)))) (q (q (ReplayFast.packedGroup 6 0x3d4e1af85869e3b0ec478e4f51807e041270ac26314ee14a455883a31c2a03845de4f4f96163b1a5b2c08b16c93d360d88eac9e972f947a54cd188d2334255ac12f0e69035e09781030056044c06b40b7802a02da459cb4103550b4e1bc8b0c859f022c55a42cd861a0e0c1a142cb922602ec16682cf05960b4c4594c8d991a041a7a5c3331e932dfc19c4611857a1842771cee3173908be11782929e8f339c5724f4583c606fa706ce0d06ba0de2706c1131c193d0e08a8d489e83044c115451f829a147a064c3e9019133462768cd109013cfe01f81069e7b03cc57d4eb195f603d415e82571d6133fe0d08cff1d013cee14a8a9e9be725bc6f980109cfb0a4c57d80f51cf93ce628c84ac9e6f2c7c0898b7695d72f54575819d12dd3236085810898430a241984be5807e2cb40858106966b058461048b1899e2cd448b42cd859a22c24afc3df17c9230e46180c312bd233e05d80b9119d2b861eb8c8c947b023451e8ae09e6305fc7984f3583321d2a53fca7f08592fee2378bfa9e670f5c14d83f916462eba798c17511b93cbe0ba88d2918f02e44634f2d973e129c5784f2b8346097a6efc1a508bd241e47d89071bbe294270cc8ab147128f6255833291ff386423148fb947a23ec47f4bb3851e2eca684c29b14b528a61b384c11a1127ce51c8a29089a27ca0b3ccf502cd2c5658a8aba9e53135c5154f27948e29541548a62874b1fcc3fe83a50fcd2476017803512393c9634983ad0d192e962648359174a3c8e2558c0a9e43293c23e8a0a9d3f29d419b4c0b9816028a74ac76b0fd208ec35f4bcb895a25be18f831d002125a63b8880704761b12429c39510a524563138641047619b2489c91312d22454169896e8cc711a451b414b89c6198c0a583970cb9052e271814b062230220a5c36d09c219ac5e5865f09c6198c198827f0296199c60c846b0b3a16842aa84ed1d3e196c147842d0cc9052e1b684c30666022c31b807f0662138433584d509c6198c5468433177236b4313866505120be40a582ff13992f2e5e5865d19433c4c187887d02dd2f2e2718bca985b204c4a2c60104861cba45bc3f1033e117a05ac0bb016a22da060c945018222e244fc4a71d2a30b241bcc17113d19de6508677073620da78fc31f00d1292e1f783f11de9163655e858d1aa928fe0e08ae493ef292c4fb844d147d3c7618b83569e373bfc685834c925300cc01789289e3312ac5704b7587ae2dd26e8c19f07e23742694c19f0289165e15e859682f734a40bd449f861a0e9424f44f983f613e278bc19f07e2051278ac2330ed13c4e1878e8d06c638bc77a826b0661399677f811515ed2d264f3801107e22e0a582c2a116091d1e62487248c7f0ed4732461385422e9203ac0750ca5177e54d809480eb098c320404980922d22038c30f15120cc2037c0750c7e01c4037874680eb184c2e980750bbd32861cc83a10d3118f61cb863c993332646504f118c6e173c121866c9e1f1b2c397823f0c013c3644e8cb511413c2e1f1843f08093c261d88354837b060c5f181bc9e0f38243e54355862e2c7c08983549e0b1ca42fd823f0d892a4e38a880686b70d6c1ab827315253c0e25284ab1cd93c0608b810b07a53bfe03280f69dfb098c56b4efb84c62ac277cc2f905ea20aa77bc4af0d353bd603f80109da712dc7694cab897232aa685c2b91a15399e2588e669907129c6414e9b898a3a6a779c18103c53bc60628a949c5f0d8c717419b805e066a777c43f14f10136264804c80c707ec0314c83863a320a6c5c3bb1b1521f60fc887c9ddb09ac13a833697872d643fa42db84da0b6c1494385870a0b1a5afc4a3178523e647c8b5f14750a9e25084a9054d3bae0418bb89dd3022c7464ee781420352693c4651a4d3b961888a849dc7074c17784829b270a640a98d929d2b31cc1c34c01860e300474a4ee186223a0a76fc4c109a93b760b0814496bb2d742674edb86d62a9a76cc51b05bd3b5e1518a549ca7131c7294b5f96be293a28fc3fb0a3e3af2457c72f0eee08dc40948ab915622b423788ae915711a423588aa9dab13141ac4ed387be11bc2084ed187d20fb40d646ed98f61bb2767c3d71836317c5d74bdd88d22f745bd4ecd88ee11722a5c54b08fd3b2e2358af29d930cbc62b4ec786220d7c1d8859304da34b41aa8ec5821a0f4a761c46b17ee317c2084ec18346051275fc32f1536024a75ec1eb041539c6738822c9d7709fc68d4eb984c20e8c39f4eb783da13c25a1c14d0aaa14745a183fa9d6b39ec2538afa959f06645674eb384fe3932758c51908c501ce03780730cb938c61888b45857a38ca47bc4bd168a104a47ace3101ed0b3647b82cd11e925a6489896898af315c14a4ae98016003c5748294810302045dc4eaf8df22b365668b7a9d5b11a46014c438332355202fc05f18851d0e14d874315793aae0458ea999e60cca753c4510a5a093a752cae7080d2e462318b9103853a8e1d98c969d43003c0d24e9f85ee11fa60fc0a503ee307a74ec34d04213a6e1f5829d08493a661af83309d2f00340474e95894612ac1154e1b853610525afc8f9055e23f2579c3d716bd076657981d908b9233670d88cc9d270c4425783371d2309fc34d4e01887a3802747c30f02f53a361b18afc9d17119c23f4e8383ee3a0a744c1991c5138ee71d81bf08ca) (q (ReplayFast.packedGroup 6 0x6f423681d31f5e1e042418b3705ea182a0dec437037a10840c2827d1c8223e209bc081159604da302ca41141211f452441ef858638d20c6c1ef01020634107c213041a3c0c65e857e831b02046b4858303de0634109820f041a07cc304870d1f6d083e14b84cd06ee382c52389730f02083c14282830c09182623a8e9a83df02040c684cd03de08342558f03069a373c0df82891de60cc43048379053a3a6c24689068c130d7c1e582df0a36241a0f7c08103de0204304818d991207745f1818c8c1335a42a4820d1b4e1294254826b1aa107be6c88137841a3c0c64340819ad207bc09b84e501010dd619387d681030dd40408d9519310dd6040808b06ea163e6798d431d390dd60408d9519b1083e2c7839d0f06209c04d86088103020427281368103083c04082171f6d02061078137086e133464c808106ea12bc13484cf146a162c4ae85551afe0e5c3524081886e13341bd8081053a3ef2352cb7d0ff502062628d7b03563efc4ff87ad062e0202107ca91041e04dc21b84cd04d221dc0988c0906220de451a899f066639cc05c8e0b12e5083e09b8437099a1a9418784c5041e02347de8eed1d363834232888787462b0a107c4c519b23024685834d1ee20fb410746a5861e13144438afc826f1a9409b8b630fb20e7c6014b639d562d8c601cd950cd52d8e1cd87fc8d4b160c5b146878d0e38ac3524b63826e3eba568c7fd112b0e5c3ec4877811a3c64742413783de04da3d3c29d085d07be0f782cd898e075e0af8ad8826f22541668a9102da04dc0eb8eab095e21dc3eb82851b2a3f320ebc4af099e162453b81d6859b225454882cc8d631dd45688770859b05b41668137095e133c2c5853b0aaa21dc3eb828507f2126c5b18328859b05b409b8775095e1e9c26785890a82162c2958ad51c2a1f9435882cd0fe1075e3ba87fb0fca3bf43d3413796a6162c27e84af17fe11a459b895d0dbe300c0eb856f033204da44acc55112a2a445a9858b0aaa360c3b8877516fa1da26c1cb530b1614ac43b8d830fae0e443f88dbd01c22b543d3487796a6162453b84af10ed360e295855516fa397a44ac4c506be0c3c5a788878662021438187879b66360a040c4ad01020842348c38f07361a42322c645073e0e4432446458f0e0e54322469f8d3e2252428cfbd051236423dac29d1f7d1e563c183990f291ebe11e85fe8f5b19fc3d6888703321ed23d6c85103321eb41c787ae9fa308f42f9485190a2216a7e7cfcf0f993f3634d8fcc9f9f0e7c32f4fcd8cd23d5e1cf87d690ef25747ab468b90ee0e6c345469f87361a7a7e5c753072e1d0239cc739073a1d02416c39110593f260458b4e8d2f02bc705831506651a0e3418397073e1a5a341c85907361a0a7e3c38f0ce51a6634c86870736217234cc397073e1a627e2c0df00b20372680c2690262047a61bcc371a013f0e0798fc3071612ac6dc4fc381e60e327e0c1c107153dd63fb881b872e1f4a3c7c4b10f1d1e2640d8f7510611cde3b982370e551cce399873d073a1cda3c0c23d0ed20e743b3477b8ef61e041ce87888ef70e641cb877a9f7f12ac3814fbd869a0832386c34d0e193eee2fc8fb9872e17ca325c64b07360e843c04fb79f6a08f42e7839f0be53ed63208f55873e1da25fecbfd0f120e6c3224e89847a190272fc6e10f3a3a243eb4857874218da325c6430732192a369c7c30742199232bc6571eaa215a316c62d1cbe1b4a3c7c4b3096a1e3a7d9c23d0bf935260758d491b8d3ec65898bd89be307746f88c889f5f1ddc11e86009f5b084c7d5c20d1f530a340f98f589f4f0d8c1878c211dea3a323bfc3a1072a1dfa107cf59041d3d8e7b1829d0e053e9625784da9f470e8c17786169f431e1c1c9877a8c5b0e7c1cb862c9f3f08dc31b4bfd873e2ff27cec23d0bf53e6e1cf86649f332a447cbcc891e0608327cac2370e513e4e5dc84269f231c9c6c5c3990e3d1c1e02281088cff362c33f83910e0d18f631e863907361cf2738c4a91ce13e2e18d8dee970b0a347c54acf9db62a12229c199159e2e142294f8f8c320e1a419ccb51c2e0ff2410c96f070d207640e8833073a216237ac6f510ba0e6441046f5872e1bd27c4ca751f11385e1d18e16905b0e744164f8d818a2d7a7c1c3e507ce3d6236bc403094212a42538e7102323e0a36ac6d7072e1b52051c28b01453e2e1f08f6e989f313c3904da79eb2369a7c4cef515413e1e187835f0c7d36861f18da09f0b05941134f8387ce059473a4def899237ba7c0c4a909423e02265c4cb0811348e69187f89f0308b467a81649767376c1478bb308063dfe1f38ef49efb0d8c7474f7b87ca184a2abc5570bf9213e1c78397109d20761cb839910393de61368ef49eef044c1134d019a0222127bac39d10ad0ede18b83b69ee7374c2124f71862212b27b7ca751b593db60ce81be9ed729d47b4c33306620a2477a4f6587da3d927b3c11707193bae2538eeb06653d9625383eb1dea0cca7a0c1f71e82096a3dac391072e1ed27b1c2930b0d0636014818c9ec3046406e4f5f856a2b927aec1dd03153d6e0448e788c7b0e7c31e4f59810a004226ec3ad061a08a41168261013213726f1c1fb1bc53c7e0768f1e90370e641cb881a9eaf2c744014f558cae0e7c34a43198632360a568c58914ee162c27e8ead15a22c72755c36b1d55) (ReplayFast.packedGroup 6 0x4dc0e38aa91a851be61b288af0df2133a2c3c3630b0d334666887d29bb706340e381371c023df46ed4de59bca350a700c4e51a8604dc0e38de586c60c3c198827f096a1a6c7ca4ddb89ca350e2668c4c913f08ec35d418d913e376c0c68136913f376c64e8de51bb6071c09b8d4306ca35b42c983b10c2e227c69684068df3162453b859109da11a437c8fa308fd37962668f07096a3e54141869a9bb7350c0e38f53026e2aa47e484cd1d8e3c1c6e0c3a1072619826bdcd7b0f760e643e84d838f760e443df4d7b872e0e743e04d75813e139a6a1ccd917f633366ca813697f7133468b83991c11221610684a903ea07cc38dc4070516004234ac885072a1a522c6c1950b191c6638c83970e35257e13f8b088bcf0e7c35e41c78bce2fec4af81c7199a326a69cc3910cc1326e1068b99069a0a2c64e41c7993622ea0d8c469122d00160e381b10009326e4af8d431ad212d42668237115e1cdc391846717d30f7c3a14ba99bb63e224afc4cd193634e44af87e112d21f4c1848081100238dc5d4495f847634e464d85e7096a350c6ba8be912be0c247e74d7587b21f343ec86bd01021f5423387429a8713945fd495f87b2257a668ccd10fb134e664d8bfb199b3aac09b4c9b896a133464d8f95196738ac64a4c9b9f2a08dc39185e70c6e2fec09b836b18b3393413f8b1b072a2d62617c3d901392fee2f38bfb1931303670084a91bad2fee5fd8b57026d300e1088dbb06992fee2f384cd046e345c1cd86368ce307747b645e7826e365411b81370ce212d42668af517f63e5427284cf0b2215942f34bfb899a38ac64a808906d63a4419c4a71825e2cb476d836b1e911cd6097808906d61cd2338c1370ce2300c5388bfa980704dc2668d951a2d2fee266839704263252538c087046e328a338c1370112133433882131a2d19c611b8137096a0224267858b0b2214dc338814111963e42338c555026e022433884ef17f629c46c88de497f713bc5848a7184fe2dec74e8f948ce308dc09b80890ce209fc5848d911ae919c62668b7b0fc23e544b487c3010229c440045e79ad219c211ec28b17d904de11e81370bc1091617c85e6826f08f409b82450d6d08f609b823c967b2e8c204487783c62c4a3d7c28d069901ce60680730be51d8e4658af901062b9a358cb9d1712366211ec23b1b8105266668e5d02921b6a09bc23d026e1dd2327cd6910ed15167718b12826f08f409b86b10a8a2d843278fb48d6308f459e87af0a8a02043bb87630ee612c43588abc96c319041d08766967b08f43d7854501021dcc3bb8abd08ce16342c8819509da2d840df47af89ca08f409b876f0b5f0e6c3204137847a04dc2a280810f5e2fec2d78b530b16162427e8a77167a1d8e36e87770ee617b43b145af97f608f40b681af16a616442c484ed14ee16bc2d880550eed2cf65578b3d0ed12fee27287af847a1ebc5b1c76f10b70e5c3b447af847a15146c8827f02823bdc3b8405588d22cdc5ff8a5d00aa11fa11ec23d0f5d207e40f839910b508f611e8b631f6d08f611e8545104f3eb44134b63847a04dc5b18544967b07c459c839116792dae37087d90faa310c3ce4b63828213345b18b991f7a0a2c13685931ad92d8e0a0837b17323ef4106826b094a3efa59ac2f91d15214e2ec82430db517b60cc858c847b08f45b18852847b3e7459a8545010212d401b823d1f6617642f68e7303322fea59ac853166a2d8e1918fb6966b1514429823d041a2a440f98609073a17c2429cfd10a8a12d409b823d1f3a2cd44298b631d223d4a5b1c39b0bf12cd67488d9094131314187835f1ec520c617c8830826f04dc3ba81370f5d267e21e8df092e7077443b491d84fe093209bcd39026e133c2c58d390a8a020448e87690ed61dcc18483df12bf38dc278491d9f6608f41ef85f30bea0c2475b8a910bd904de09b8acb0a8921de0df8a7308d904de09b878f099e16442b2885310ee1dcc3ba876b0caa0e6c7d784e50edd21de3c7823d1f6617fc2fa83df08de1d0a429ce890b9d19c6391872b0caa1cba327caf91f06232a326cfc70ce1191e32786470caa1932413cb6b1d491eb61eb8cb28f4f0a8c13a83308f1b0f847bd407186be01c23bec3ed16691c360068c9a8d0f00c448e425584aa3c0a277c3131a85072e2648e028037006c277404d801a0132028c0510395001602780048cab12f44af46458efa0e643c6424d997a316466041378a8a020609b8fbd041a12942558b571b2a020414e8c99076a30ba040c13716ae365464c80810b0604dc5488d691b2a1c347de8d0b16ae195432284af1f3209a4267859109da1eb40ca824d100a1a1c1cf8852849b06fc0e98d9515223ef46858b570caa083478d84a9094a35a43d3824d0306120c24082ef08ca10bc2b18ed88f5b133c2c5852b1c511e9e10682131522365478d8783818e033c0de470d826e2d5c0c6cd95193904de5488081026e063410746a5898a12a43d3834c8c1706b40e14609835a32f20c6c137031a1334304830f086e08341a682891d32139a304cb6b0b0602bc09b818d099a10dc2c18269041a2b2c255834d1e360a242738331079e06f61e1811e826f06f46b48137052e08342c184a909563edc7de829d04fa0edc16241bd826e13340c68377010235a414b820d095212ac21b8583095e133c2c88fbd09da))) (q (q (ReplayFast.packedGroup 6 0x12943da45d18afe084c10681f31eb207c401485d104d207d4098832f09ce0d8405788c5024a09cc71a83b9118618547398a2d14360abc47848c389ce0d84106813103ea02bc46148c580521744182482b873620aa2bfc2130afe23144c1809101020834255834d09c2308466a4983918a024401484e104260cbc4c1804101020b9c66a4983891e12540c9495b89563ea419848c580522312352c6a5030a3a6a462c20d03e607840c4816b032603ee21c84e68123024410980290ba203ec2bf48b9918a030c05c88b8918b256c05d88c48ba325cc21b8bea81f708340f884ab03e6369c07184a5005209a40fa84a9026203ec4c180af0ba1260e3818273053a3b3207dc20d03ea07c425581f31b4e038c07b84e706c202bc07d496589c20dea49bc1f112270d347508912824b09a445e81251ce517a630f8f9d0bd117464668e730ba1024610980910afd17461dc8615146502de0f08e3c812308341098a9103e63d644ac84a9094a12ac05b88ff0576024207dc3b91a01024610684ab0952129454888ff153208340f984a91522084c0148301012212146ef40b7841a084c02e8a9103e63d644ac80f704d204c40b680290082269c7398a151c160ee430a8983126e23c44e08965132603ec05b838f0ba1285610684a50956139c1b087031b66346a4d3c213041a07cc7ac89a70052084c0988e0b119a0de4461c4d31185269e10684a9094a12ac54889a704e623fa4d3c20d094a3efc1b084e692b30afc71a4913895223741a648ed9a160042475c46b11310b2e0d28a4c81c70afc719409b81c60b2c04d882891bb0aec231488f972e09f21e2c283050a206212cc10d0789049612c81248d471a8c1ca888e91ab064c2108188917f22fc0be8177134d0d4e1a9835c8123241c04888b4918f0a5c48348bf91aa05c446e4353818e0d4a048c32f012122f645e861d8c3a0aac1578a20917b285c47482ad14290c666088319002122465c78ecc905b0fa467547ab811a20b23c2ca4714c60abc48640c988e2032230ec8eb055223b2306c41d0311181e306861d05ea181a170c2e10f0a0b2c2f546f78d4e0e5444840e3922619e43d586f7105e06640718958824b22fc46380b9024a22f2306c2f305f218322f2c2bb1f79178e2f183ad0bc9297e537883b10e20a044514a4d88ee117a4fcc51908bd27de46b89cd055a27124b0c961043a08644b1496192c2276a467c2a504f9230e46788c2934b0a9c5e7840291c7238c4fb82ab13f125b60bf817d02ee2692481cb151699096605d890304b1231e463825892070abc155896c91c7240c471844d121d28065368a01089a297a4fcca5b149a11344fc483588d2152a416c2891d39207e17f88f88f8f12a413e46ff83321bfa3dfc39f07221a4a3cac2f310751e4e142830901391e3e5cc832f18051dfe2bf82128e7713241b280a91e391be64168c068d1f2b9c4f38b828cb70e641c983a10d1d18ee7638f528c7337043df83950cb518ae315863b072218e2315c39f072a1cea314c62b072218a232ec65d072a1f3a339c55509fa2dec65b8aba8c9302245384647872a0e4c339458f9a16279a286c50d0a5b2ee46d644b59cda32f2108c4b109661f8a0c6ceeb1a0904de2598be8810306343ba818d0c923ed409b8d950422020425a818d0a5a19242668af5192a0e442578b59099e164c2c582b51ad213f469d452d89ca0842040c18d099a1be43c7877f0a5a163c1cf8915099e02042c885650c8d163e324858e8f1f1be432484b5031a04dc2668c0d013e3d5448a477f999a1be625a8211031a133457a876b0966133c2c884e50aca22bc32a8d690e6d192610881371d5604dc10884b50e6a0dac0c684cd02f619041d08f068c871dfc32183930c9112d609b818d042212d47558fb5199a12d61d78211031a04dc26683d9096a0d9437c8c9507220e7c5ac86410762164c2728617056a22bc1778469184914f629e8fa08df32aa47a9864107420e547048f4f16b112d6108818d026e13343b584b319660dac25a8c590c8119162578e2a896b0dac55480890ed63acc19c4211831a04dc2668211096a17b45fe8d95189917b64658af900fe2b9a25ac18d096a163c1cb876e896b17b410884b5026d17b60c68137099a313468b83af07360e3c3208b59155202243b58eb31611163e0c6876884230634108877b0c9605045fd452d8966133474a80810f1d08460c681370ef6192c55480890c8a12cc1088b0904fe1a6c3ca42119a6e1e4a0e3c81f073a0e5c41a41b984c62fda0c6c18d042206e40e381370cd23d5c25ac08b0b1d08460e3818d0cd20e843e341c7826e36540dcc1b9031b071c09b84cd0df23ba40c68211096a2dac11d852d0bda0e7c48a45ed838e1be409b8ee9031a084425a8b6b047614b4040839f0cd618bc32985ed0ccd2dae1088137038e1be47748c928a5b1af40408e5f0a5a2daa25aca910df1084666686f8831b04dc0c686f9096a01f6108807d1d4a0a2c7de421184223a742548d6a896b04dc0e386f91b2a3ba46f284e5096a3e6c09b86f9038e3ba46f284e51a8612d2668c39f1a7112d625a87d919a2168458e8a911afd379609b81c70df236547748c989a8712d471546f9831a071c09b86f91a8608dc31b839f072a1c845ac8ddb9e9e3d4a6a1cde51efa326237ccddb038e12d409b84cd0df2) (ReplayFast.packedGroup 6 0x6944fc42e9886e1742170c4411b5e02045c983ef0bb6117213dc285143909de1eb840f16460fea07dc1bd072e20dc60b88ea816f21bc37f87b08137056404d809101f62e4c00786091b2a00a400780b6837b305443640fb82b203ec74d809b01222e4c0408269037a36bc13a826b1b220dc451a42759cae08320dec3eb090e06f4211409b84ea026c048800f0c1909d613d827704d602446c881bd02b209a414e82ff08ba02042a4837105c1026e048815904f606f41358d910bca39bc23c8eef04ea0a6404d86f5103a071c1ef8baf18be2fda04dc95d13b2026c2a98a770abe0ba22f2c27704d609a414e843905fe0dc422e808105c336bc17042e9838e20cc40b427b84d202442f2808102b209ec13886430cfa05047778d951b5e22ac174467d81220da413d4643890e139a13dc27b041a186e25587c688f302041348daf088622ac0a08d9505d30dec51b427b82b209ec23c84870122003c174860d9b2a37aa174c2ff012209b43068d9505d118362698479812209b413d85e502b202046d7826905fe11e44558a2514620aa450f45e582b20fbc22e80910bb709b46c882bf102d174e6ca8028890f10e460e447988f22ca4212447985fe3644594842f1b2a06141bd88f8884709ac18282de82b33ef40488159037a003c13582771b22108c2e984e1010236bc13a8269090e0a7423c45d39c4228442e8cd9512e5108e0ac8091084611d413b81bd1d9a15261358d91053a2a346ca8372884702440ac826b1b2209d40de8269084602042398daf053a121e7198642884705641358491012236542438159001e108c6e7448782b2106c22141bd84e63ef20acc09102b206f424384e1090a122416f87ab1b2a15222c0c865072e225a2a4c02906f622d2243c09102b206f4273848708e610e425f84731f7a0fac6a844879dde121c3d58295001e00341388a110d621234589448799821522200c3ef04433a8446e41bd82b206f427080911b2a02440ac8fbd057602041368d911b5e06f4134837b1432288c1548485091228ba0decfbd05760ae423984e7087212fc2e84159837a3bbc0ac8091041a08841b4cacb052d088625584a9044106f60488d95037909f602280d30211088613e8fbc837b06f410681f309ce322443a8972837b024411081bd06d228f404f8297005224021b4ca3d090e10f414b82e8837b06f411082ff005222d20dec091044228f417f802904d223e4197829715361004148884b04de36bc040820d094a06f2110c09115960dea0acc0911b2a05647de800f0442322423b81591f7a003c1108c8905fe00a41b4826d0872241a1b4c15901223ef40078221191209b46c8837b0052207a0accfbd02b209b418082e9805223e20acc0911f7a09b46c8896508ee07840148158825b1dac131879e81232a440484121821e3d82048c09116ae326c0488b57025a138c2ed8121025a138c10681f305d2230a157c8f3143e0abc51842e9812204846438213041a12ac25284a916ae04b47de82e909c20a5c17f836909aa11dc22e827311f2010c0c381c486d308340f9821301a21602174c439151a343c0688297031e223c28d8a7b08b906ee4558473088628e2096c09116ae0da409680810ba504b630d820d06d2139425485e51d9a02440908b570c3608341b48fbd00ea2e4c25488dd0bca3c6c09641598c1a064a096c269042608343c1812d1f7a12a4255867d018a047c1e382e3037628d42058269083a26fc5158a271322276c50382e9006a056233ec12d016205b406e811b1cc219f40dd82dd11aa09f233ec1af04d224d44c0801311dd186e0488b570bb6186a32ec4431c31190e1b883b90e9e28ca30dc12109ce077463f407580ea0e7c6bf41218242138c04883690a9202040908eab0ba7174c307c7bf10aa0e5434445ef99a219721b4c09102423aac64e412182420da42edc67d0ba7342c7de45d187d62a5c6a8458189a605ac0c7454992260832092c4a902490da60908c9e85c3297c51541bd89222e2447f41258bca23fa090cb57012103de31085ef0c462cbc2ed40e382421ffa048c029152202443bf409b87ae0fe45ba82850f75024604d820d042612ac25281f31eb2038c4ad8331184236cc3da87030d2e024402181c50b0222d40c1826912c2190a048c09109ca038c109820d095612941988db30e061a5c46681f31eb23084739826906060cba071c091079e13941b4821306be382c3c7820d03e63d6413480e3010236bc45c86210c3e174c31183d908d20e546fd861b1a16183a071c21306be382c10681f31eb207d4255826901c603dc0de409b81363aa404d809115060cc40928fab05261ed42a4827104da0b8408681a508c6138c0408269194a36bc2bfc963017623ba197ca2b065b23bc1568a2285c3024404d8a83066204947d5829304da09c42a487b505c21a5c46684e31422020465242e18136024413484e31ea6049450482e1119a39cc272844314690b8608d83d3041f1394181412585123ef204dc21301220f3c048836906be382c197832d010a08341a6820f013638d413983cb0249026e10684a5116603dc1e580810dee382c092827300820b8c170809b1949083e1a6832d126e038c31c40918afe174410681f10122083c64f45d18afe083425581f103e6084c0488f590ba23084461c0430c151ed66738e348c2b)) (q (ReplayFast.packedGroup 6 0x13d62668c8b192110262b484cd0f5e1ec43ce8629099a027c2738b3d080e1284204812f1d4a01ec05084f51bc51ec626687b110962a6c6b683b30f7f2e2441047b18f3a027c62a47af989e1eae1ce8e6a8c4704bc1b586231555019e0fb80eb00f6028403380688c470c0c08b86228f1f1e3c391479d8f3a15a4266879f9e220e84735479d899a33dc2738c9d06d61e740f786388d8f1b1c120872a8f3b33dc24883e311223274248828d1f1218a456f84cd19ee11240ad831105d21e6e05282268f3312b47bf83328d1f12446d0868e8da30d8c368469782de1a5a3cbc15b1a511e3e397871f05621caa3c1c7e70fc637d43de478199da1cba3bfc0c71ba51cde12086da8dff129c73840df812a037a37bc30f051a37bc347c28d0d1d07be71a8b1b04da07ba368c30f1c5e0a84357c28d06611a8614686a08d23112434846ad833a3dba353c4351c391a960fc8edc8d43020c3474695861e1a5457e4697969e0c3c1af86959d2e37bc047427d81a209f2349ca870b451a467c084048d1302a41b2878c8cfb02a406c467982362ef2331c2f51959193e0d1888a809306845c8403d807a0122287c19f0582143a314c4cd0ad22bd404085691baa35a4314464381022b7c2b484cd0c8610d457a464381022b7c321843d0ad222ea321c08107c615a4321864f0cc619ce15e8ecc8cc715a4314465d90d20a6c423464f899a32541c88bc28c8715a404083e315f218a62668b530b2213b439b88af1bea38222b4c5830ad118965a38f448c4704ac1e945698ad2001c6e145118a220422310c1610c3f02945f845698b0613342b4461d84762d82064c51b019115a61068569000e24541cf86148ad315a404046158d7a08ec3b4460d833e2e42304c6af072e1ab22e9c5d30d9917ae2598b5c8bd30d8c58045e587d239122f1cd711b01174e2e988128027243400989428bb7001c2248a788ba7075437845d18ba21a4c1c986788ba30e841ca882e8b0318941cd86ae8ad31ebc24845498c520e541cf86d08a7b1a4434a44f78d4e0e6c450448f88d21a8223cc96f057235f2211c2f51061107e1618e328837046c1c443cd90920a6c43542cb82b60b2a1e1c4a707de2d521e0c19f190d0da614d8e6686bb12145c9434f822a089a110c51904420042174c115023a0e22003c583000d0b865608e8a855f0f5c20842ab88fe09d6177867284e71e841cb879c84df11945c94259832a038475a41f5862e390a0d5cb1915ca0a841a782a481c7180c071866c82bb151413f842c82b30e8c2328f2c82830f642b4412590520e7442440f787d2057469440c186662bf42518d8c816f1d9c131879a81370ad458b4007813613945488006816b02dc4d140079f7a026c2718006812302d40604007801e04940ac847301220204134809b077636bc455865d02823654109820d1bd612ac252800704d202046d780f706ee28da003c9c30426365407c864f0052182c0c188f3020227744ca80c3000d03de0408daf04d2003c0d580f7146e07d44ca8259083e0f3413582ae83eb030c01488f282b3056410641f3876237ca0acc0911b2a026c2718158836727b44dd81b31261056609284a91f7a0564248826d1d99056609281f31bd6110c092ca91041a02446ca821302b2024404681f5024a026c271812b015e0ddc1378029119909be1348e73146905660488d951f7a10e40fa84a9094a09a40928091015e05641358421083636441bb89611c8a09a40408daf0f2e198c3cc4159842607d409280af087210d425484a504d20244046837704de10bc0c28159010236bc51188ef0afe0ab415586210bd22f74311415997260562137c439024a0244046837703ea02bc134841d12c209bc0408daf0bd600a42bf426f883a024421c84ab024a026c0958ea304d207d4057808d06ee258413789370576366401483c7119a39cc2f18a3284df09a41bb89610a790496548820d1f7a024404d83b7024a3a6c30a847504e62b7c1374273926e0aec1e58d9884df185414e8aaf079613dc4634125813602441378fbd024a026c271843501222abc0f984a9095609a4262829d0c2a1a9412c8273172618240408daf04ea0d7445c83a3078217ac31086230c3e18747574275972602046d782690226041413a8dab05ba1524170846910210b864388391112509d61368e25117909ce2718159852e0c0c1348158824b10d404d809108360494137c08706ca2ad2092c4ab098a2abc381826f024a0f0c1ae41258956044c086810508ea00fc092426f852e138c13483cb0052056645e8daf0f0239ca04dca91013502e6077831d057e0e3205bc0b912ed026e7de826f013605641398f970122026c270815904de09cc0408daf001e09a40d580b704da09ac13a8acb147237244f98397114109ee0228dd8816f003c0d5808104d2364420484e11b5e160423c80b71d3609ec6e440b786e2286405b89ee84e70fbc211845d041a37c41398e5684df026c0ac82690122110421b843d05c20ba4211808106d2174413f87ab04da09ac1378581091e174c2a48dc90bb610b42a98a7710720e5c1c383a31e19176e1cb889c8ba3026c1b4809105d205642118081088236442478bed107111e650f89f5016f0a1405b43698122026c1748159084610f4220836908f115265128a31055a23ca23cc0811b22208a211c00d001e) (ReplayFast.packedGroup 6 0x313a137c1ad0992307c13781ad18aa07740df8be302b612c426682e715ee302c08e84a707de2f6c64042e798aa09bc17381dd037e2f8c1ae89e684df06b41738c5503ba06fc6cb8abf04c2279c12a826f158912c617381ad000e151462a843703ba155c5a983d7096216442b280290312054c0ad8ed308261044347829908ca2e4c00889e70156358460745458b0e38bc576816f051210844f3893885cf35ec0f781ad000e13345548653073239aa0d6c1ad05ce22c440f88bb0a890b9e45884e5000e06b426685451162207c5a9859109da162c01f83f508862514263815f05561a3c2f2846508fe04ac17782e7113d22c62a2881f099a24d240fc1ad000e13347358007035a0a0c40f843715c2155a40fc007099a06b414183f508862514263815f05ea12bc5ee88b1103e1a3a23cc479002106b60d6854514d20fd426681ad0a8a00fc221815f122924d653484e6922b02946a58226921b02245f241ad8a8a06b421b815f121a1be61fa864916a6164427680a50606089c5af8f43023a0ba430b80d10312074c37c848305ea360a489c28505061eea486c4cd035a10dc273490782be240604480a51e86089a0d6c4cd07ea110c27281ac91e70294781822c835b35ec2a283f5099a110c0ee84e501120f0c274815b037e06b453a8e83077236c2274c0890422121434d827f03121bb419c80cb16bd12165a984e90b110f0e1e18485116e11746728e9e8a8b001c2a288f3086e057c4a281ef16a6162c2c884ed0556240434742ab88d20aaa480c4c7099a3c442f28ad908ca12ac56183a315e230d41ca8c4891e713341fa844309ca001c2a288eb899a3c441cd86528a8b1514475815f11e302941138b5f05d217ba475c4cd07ea110c2728c990a8b151421b81ef18aa23761b58743119f02940af89e717e114b61888d0b0a59151626683f5088613942a2474596360344584454583de0fd426684431812151406ac15b030a0c4468588ed1dea028406a454586220844267858903ba06242a284e90d3609fc58d80d1066d089653a861b094208943a280111dea035627c810b01a91d1614482bb119d186e53a861b03f6028403f8de109f1186e53a80111e720a2415d82a50c3515162a281f91e2d151653a8f6901a2032c27782270022045427c44e98a8229dc10887fb0fca202456b83a905360984564834682bb0844267858b0b221554276815d1f961d14216839704fe15143aa415d8b1615542c4815d072e1fe43ef83d7164e0c2410284e882bb1644276858b0aaa1f540ae87d88e8b1d140ae87408ab315643ea48d583f211c60ad8ad881d70fa4238812901d5231e14482bb05bd231628c8b9e91870fc422f48bd857a0c446be48bb800e22860958857807e2cb442b8104913f1d0c6ce889d833e32f2173c2e71d92042244bc3b30c5502e605c84009127129c28c80ed15f51b7628c84770db921d606880d3165903ae07586dc90df2e046f948358e86367213ac469163a20d413a859c81d703ac03d810290af016c04946dd9726117c0d180108c6b0af47e1462b857a03a41c5454990ae371a03ac4cd00ea152400389150c5608ec1ca86c08c5701d443a454980ea2d642a48237072a18da2a4c07510de2d6207ac62b0482152203ac1ef00ea020436e86350622215457d80f5008239fa36eca91117518d600384cd192a020403a81ef10aa2d4c2c5839f1f3e18d436e417582ea2c9203ac1ef010238c404081ef00ea056231ac555073e18d452c888f864e2d0a0accac502b2166243ac76d10df0e54320486d89de0c4473e8b0890cb06843c18d3f15a5140e15e83170a06045c5784857834630f242ac2bd1d0233fc2538eb09097227c3b3484983fa1f1a3cbc15b157d18e6003858312d118761ce87d283df035c369861d193a18e426681ef1cd633641b580d70f6907be0f78cd88ca731a439341ef83de18762c1861c8a3f1a6c5f741ef993a147c31c84cd07423c441b581ee8a3f133428f8e47193a0e84788836b0c722c6c13f84af0c6e18bc0a68df88a3f327430e84cd0c720e8418889591e22194c31b8aa11dea09040358a4b10fa07e431386670f2e0f5c28f862e90630fa46d6461d8c3a20c435d8831099a0e8448a4831906208dc5b04831899a001c42b8f06905f1c8c11b876a904334641548bae8a670f5c299855118722c9a40fc4650bc9205e23584f48f8f0fc4760464d8cb619323d8c00d1f151bb655486ec8d4b0fb43524647871e191a3c1c3ef11b91d0e1898c208017002c6a446d7851e1b5a376cd89159d1a9e63e87ca8c5310f437644f589661d0a204c27f1d3d035e2b484091ad231f426689fd0c521a9c3c184f501ae18e23cece2f08422afa3c1c629081215a46b48c7d1ada1a9e2b48d6907c2101c353828d0f051a9e1ce875e81af02241b580d6836315a431484090d4e14dc63e8c7b099a27f43ce8bef099a27f45a9859107260e642768c9103620dac3c787f28f3b12441468b8513ce18823c7c311163621f45c24783862236b2353c629081214dc2b486238ebe0e7463e453798f6078435344098ad213343ce8409013e188c7358557128a353425885370f05188e266879d081235d404f86228f0722c4233868f988a1cb229bc569081209fc26686290f3a027c3478b530b2213b429b8557099a39ac3c787830562312a3d7cdc51921))))) (q (q (q (ReplayFast.packedGroup 6 0x4c06084cd07ea03ac1b58f6b02b62374223c443048f07840c5413583f2187a075c0eb0422133c2c5851d0aaa04d41fd8247164e1274035820b0e5504d600980c9026a053466d41358c5e0e6c37340eb81920304263815f1bc614b460440c98182004c26683f5011213bc28681351a5e12cc0a4856f17de0324363844705460a6c4e340c9898e03ac0648e20826b030428684e5011202c4009821502da0fb410884cf0b16155409a8247964e0ffc3fc827f161207461c787ee826b084426785910aca162c2aa849f0e561c8c12383d7053613d4291841303a2142409a449f829a1bac1eb842d12be127a1f6c08909de131c0af84371bba378c1f68f5a82930fd40a4449f829a081437586e30dce127c372450d8e6a3152242c08909de233a204c0a50459030624280c1193a0304009850d12260844267858b0aaa14ec204842d07f21ce4274c49b09d1143606086230026057c022891489d3053410483290dc1121655c81ee8183030400981ef04fb04bc044870681830b3c24280c10422004c0f78089099e13a413f8b0919dd030600981ef0c7a022421b815f031e09f406044e98b16155421683ff0f8a0e64384814d0ea51216266848503de241c3d74485899a004c1fa844303de1ebc044845704fa3d24553445783c2064a212c6b109122e4a009c58300250fde0cf886e868300ac703403d82fa00f219cc743098e0ce2069c347019f054c5644013819e133400989fd03b2034c266801313fa033c0ec8013099a155c3298abd0b1615545ba8e6b0b2213b44fe8341007e0fdc534894487ef0be45fa84828683004c475429987363c420ecc15f1b9d034e27280130aae0f5c4a28abd0b1616442aa856509da20842164013819e0fd400980d303b202a414c836503961d7c1428a47052a003c14e8ba481b700ac06d41cb83960584789429981a61334648801303b2355c2668c91061e21f41cc8fa70d4d07660ec84e501a6133400980cf1a5e12cc2638c910752133c56185990b16162423282610aaa15043be8c0105321d7c31e863f1ed62fbc5bd827f066e01fc77a877f0a1a31d42128f030b1e146c1dc8a00853312cc26785890a82131c18483410bd60a6404c8f7283b3034c69784b30026033c62a84cf0b1614ec0ec83690ebe0a141848329073e37e410488770c6d0da6263836b0e860ce67b28d1502c23daa0ecc4cd07ea1a9c1ce875f0c9207ba0c0c19d1acd03c61cc86a681a7004c067815f1eba004c0af80cf0396004c263815f1bc6033c1fa8c5501a619240788bb91b9a146c2b18cc081e3004c62a80d302be1be2069cc550026057c47888dd03dd004e069801306ca00e61da8d9a8027034c272821101a60fd407880130d8e19243af84cf050a29fa009c0d301e204bc07c80b1019e06bc1fa816d0c920da401f8b2d020a01ec5a9858b0b2215542b284ed03b22c4c19c801310ea00e45748295171209c476680e70c15004e0b680f90162004c0c0891486d3034c07883f50c92244c5a9858b0aaa10b41b440f18422034c06780f11a5e133c2c5855503de1b1c1eb829b1792087c1cf875e843f0dac3a18ed681e307bc10880f116a6162c2c885550aca13b40ec821f06730fdc14287d510421f6210fc69b07f210b41ea85ef0ce620220ecc559023f0a141ff40f1819e034c1b5874305463e244f3815b1ba2062c0c7847303a603c413f811f1c9a2cec404411f8fca2dec2aa85750fce11a424040f186623e3419c40d3899a03c40698aa91b7e034c62a8a6901e2034c5548d7a81a703c4069816f0a89034e07884c9183e033c07881ef18aa07740548193031606fc0ad8be303b2119422b80d3043e2bdc2c78e65110e047a10fc21f1815034e087811101a61cfa0ecc8b717262c0c008831b02bb047458240f181e2161c0ec84cd01e232446978211099e16242a08a7715ae0ea41308c010dda18f413f815d0a3d076607884cd192234bc10884cf03de162453b815d17de32ac23786c682bb32ac56b846504c222dc5c9801101423e12078c1d902ba077458980f1019e13341fa8371052e244c5234409964e0da63e2839d0fa905760ec80f102ba35ea0eccc9901e30844078808918aa0774267858b0aaa07641b484e916f6056c20441d981e202240ec8129165907660788c550112368c10884cf0b1229dc2c8856503ba033c1fa818b02a6056c74f8e131712076423282af1a461362078c0cf18aa07745a9858b0aaa03c41b48b7b04fe064c3a28c0886d32d4c2c88565090a1f940a98369101103c60f78c0906222bec15e885501e223d20d6c39d0d4d033e0d680cf07ea1394266844a819f160c067424d814a2c3a067c1ad099a27f40d684cd07ea033c2c38e2f088e1e7414e89e6819f06b42c381ad099a18b4263863d1a5e324425984cf07522b0c2c585890b32119427e854104c2300431f8bef07b2393413f83370662031c067822b049a07dc2c78eff0772047a31fc3e9116e2e4c7b7463d899a1a9c1cc8c908c5b0fd426681ad088d161e2668dbe8a8b18b4120863c84df098430c41ad84de13941fa84cd0886057c13781ad000e12c44a28545095e161c6278e2b0d1e2c2c45d85ee8b0f12bc264835f0e86279c41682290d1e09d613082748a8b001c26684b11cd60e747c38c4e89630d940548a7d0c7d09be00384b104de0d7632982e7872e) (q (ReplayFast.packedGroup 6 0x56c77a82891c3d03461fa8157088607cc2c781ab00fe0c447b88f39048e11cc27b815b176a3bd47b58c850512034447141f3961a0db42734157898e057c6f1852d06fe05161b68a8c81d70fd400b814506da1ed432d80ea828b005c0098cd480f30c3c1b186930bd1005e00b890d00f104ce044836d1e9501e61fa821f002e0224554816d00260fd410a807907721d3c27381dd0266311c0c98a75154e032c00ec9d512aa00744ba413383ba06fc04483c31b622f8c48040798112368a00bc1f3002e004c12486f0802f07cc0098079002d02660528a7c802f022427789e7002e00dc445815b0f8d005e00b804b14e9005e554822907da09243a7800701120cdc00b827f01320b3c2ce8cb11e19012e0ad803b814a2d7a00bcaa904520fb4124874f000e0ee404484ef059203e40b68215066e09fc4f382d309420b9c099815b028a06543a8814d14b236144d589490aba005c28a81b70096072401d849302ad0b9e04484ef13ce39e4072898685a70b4c256422984922aa40038485045109261b68f6b02b62402114c3b907ea1d3c22189d5029a1d843ab875d02a30be4711407983e60fd40a88079029f022427789e7049239e40ad8aa907da0c440a784a1045206a40a2424981423c7a04cc72d0eba0d2404c422981d22bea0a7c089062213bc45e84ad07e6056c174822880f307cc0a88089161a0db418880f9064602c40b6801307ea0854242844305ce128433984731156275c4ab814d029e01e4124852709fd0b9e04484ef13ce2aa400384ad05a622cc23988ab1406275c6f4895685a70fc430d429985f23b2a0f9c01307ea07cc10fcc6116fe36220f9cbf301122c341b68da48273057c5f840eb8c9a191c415409988de1d2a009c583002500662668f1113fa0e841cf8e6b189e0d7c5a786970e86023c4f38de68027006426680991e2204e400983a1073e0e547358c4f0e8e12bc42984cf0b1613f4718868f0ade13944a28f4d166d026600c80eb189e026409c84cd073a0e447358747161619143474135969e0d7c31d8593009a2d22075c019099a04e404c84af1ea609fc5a7808306be004c429821f1692003c3a181f31cd60e4c3a340998272006404c8c4f07221d1c266839d1cd6004c42984af16a6162c075829909fa004c4298717026a1a3c10f83d9033209fc22a8ead056a0bf44a241358a761554266801313fa0af409a81d7898e0fa446a8a1081d7223c0754099802600644298139099a27f45a9858b0b1229dc1738e6b03ae026401b84e50c22251461a8c1b0b32329c2ab40998032004c4298b530b16075c39184cd0b12150453b84af13fa0b4c3a38c35061a34742cc834308ca098404c8dd3044e057c540845f191d0da61888ea283af155426689fd029a0b3c59384a30956075c2ab42e7872600643a382d386223a8c09c42cf8aaa2d0c6708a58853300dc5d5826102b1094627289448273006447580190ca60b9c09c80190026133432983991cd60e3c3a382990d1e0f64187885313fa05445a9858b0b1213f453b82430e2e3a4c41981990106155c7568451128a11941284299861e2bec05c80ed1691090e2aa8b4314b201ac13f88c915f904e600c8653099a0a6400c865305ce2d4c2c5858914ee006432984cd07320e3c73587470032194c00984cd06220b4c0a8806b010604e41218b430bb104e626689fd0e4632ac2328139128a09444628c8e84a3131c0af84371f2504e61d48c1914ba155c3478bb9080236b200cc5830272094400c873b01821d7c1c88c5284a3006406081390b0d088e39b86aa8273006409c803986ca12c401c41398032030409c41a59972334a09cc0131aee03240548b530b1616242aa852b0a7629dc09a815f1b2e335c55f8cf104c2069413981e70b323e94128824f07461194070838303322c7c22f87f0819307e43cb40c1818205bc7d381f902c22afa060caa903dd00660608019019212bc55c8007023e133c2c58555002617bc09c839f044618ba09cc4cf0b16155400986e1198a2d6c3eb827f00822dc208fc6bd073e189a064c2cf0033032400c8d2f00261d7c25984cf0b1615540a4811e81d7133c2c585550a7603aa00cc0c90026006410884cf0b16155429d8135826a0fec395413582720a14075401980320324060815f00262d4c2c5853b095e0da43918721061238ac1428391073e1cb419487250c6e0fa4035812f02690da60098b530b1614ec2aa80eb050a12bc5a9858914ee131c00986e10f9a05342b787d70bca119468e8ba11f4a1f3c1d18261057a3e3a075c0eb07fd04d615e8b9b026a284200cc0c900320da21fdc721050a10b21b4c0130422133c2c5836906eb328c39343698aaa04e41428a591aed054631a803682731f543c586e0803313341b8816d098e057c62a843713d237dc5a9858b0aaa13341b88013042a326401b81a913fe04e40e6850b0a0e00642578d7704e6087c5a1819906e90066396871903322d345bd801902a1087e267858b0aaa1a6c52c872c81d713a41fc40c9843e13940758d2f0966133c00980c90d8e162c2aa8149164d032606480c11812131c188852d03f60284174822a81d7087c27280ea843f127c69784b30192030400984cd07ea112c1fd8369043e0a6c36343fb899e162c28e8555099a32440a48df907f609fc604839b093a2c246618636893f) (ReplayFast.packedGroup 6 0xa2404ec2bb198102660af84c715b212ac1d982e91eee0e22033c01303be004c033880d000e002400987ff073239ac04c839b1e220e3c3fa8311096e140c408846f0e6202742b0859d1da6136c65a815304c20e8c73a83870572263204ec3d70aaa13f412183f9123a1bc204cc009000e004c3ff838f0fea0c441cd8f11073239ac542827f085a154c5a28a770abe20cc408406d8ffe0e6c1c78f111dc21fd2033c4e7001210dc0ec401783f6016409c400981a2138c0048067002e004c3ed8bd7073e0e7433687cb025e00fc6b1406781a21394036800901a2005c00984e30fb60e741cf87cb0cda04bc01b80670db901b62638c1f0013034427280090132004c06884e3000e01b439d8b3080db1fa41428309097201b43988077013a15843d687b6813b07ac04e83d7101901b63b087b900da22b204cc0d109c6005c075400981a2139400980d109c6001c3988013002e0344004870f050a138c2588099073e081c441812511020d3c3464207850a0c2425c87a903d630bc40840998026005c06880090e1e057c06884b109c6005c009839f01320494114868c81330e741c880d10962131c0af85e508ca0a142718013061201dc2ce84b909b6136413083a30c321fd457887ca80ef155429d83ff04120ca2036c3d703d60272004c0d109c6001c0098731002603442718017016205b410a806d0fb600e43d4887f0fd20c240f58285013a0f6c1ee83d700121c42036c01301a2138c25887e90026005c06884e30fb602c40b682150f5201b40f584b906120a1404e839f07b60f74004863280db07ac00980d109c60c2425c80b102da0854142809d07220f6c1ee80090dca02647514009861229642a9855b0a5214fc5e8832900ee01b412585c90011034606884e1040e004c5c54207802e034427080eb80261f6a068c0eb01a2005c1128207048e0e0c142836704fe001c13b8283037a11cc1d58859077e0bbc15482df1632295a1d5c36707860eaa13bc3fb0e7a216437d814d096e11ac1df82a904ed0fee3ea83c385f20efe23584b71c463ae42a54247844a03ac0688017048e0e0c14287d104fe0eac1eb838f07360be463b867b107a00fc6608b71056a21140de8c2487571a0c42782f9007e33045b882b510ce06f41ec8c24870703ac14280170fb1091e0758285002e03ac1128247000e0e0c39e88590df620fc14d814d097a11ac13b4383848e0bf63ea8c770f9907ce0f98b3485cf0c1454f42e587523b3a123c2850fb1081e11280eb002e004c1038247050a004c42f886b05f2388c1d18b791071091e10383f508860a141b8885f05f20c14531422581a2131c0af8de309ce343c21c8246840f0a1443841018986057c17240eb802e139c06880eb05ce0bf4103828302020e5c1c1842d0aa629dc11243838d0622641a7c03f17ba0bbc67e410181921a6401f81010c15081e06884e701d60b9c10383970ff20cde79987de840f034427380eb05ce001c1cb887b11361d5418484bd07ae10b4103809c85fb001c17e8367069e0e5c19b855314ee1fe4112cc1b044a06921a7c39707221c2c44d8755111229645bc8317096e154c1d1829914ee03ec26c42fd800e0bf41cb83370aa615341cb834307ae2ebc1a4c29b0fbd0d0e1cb87f8866f10b41ff8fcb029a1c2217ec007072e1c2c43d889b0eaa0c2425e842d029a2b1c103c55b040e14fc19442e78986057c68782e58872378c12342d38a362edc172424783162ee47c98d15085612341358ed881d7005c0758246850702a4064836705063c8c14cc0a90506168c58c8ecc85070fbc3094249973a36641368294848f1f643e882990fa903ae00b87d1002e034427380eb1932057c114c03f122903ae3ec84391a1e057c26180b100260854075800702da1c8411485530ab6155453b854f0aea092c2dc87cd0b6e148c17c83a909720eac56b848300a20efa075c439151a057c07542298452296433f4229990629645bd83f90dfa0f5415e88fe844b0e8c5bc40d1802e244c06841f389be1952080c36719ae39540c18185038a389c0808e0681d731c4065c0cb031d0346068801703e61bd440e80eb1d9507ce21c82ff07ea0a5c37a8a4301d70be417a87c081a3005c009882280f30a1414183c518ee205200bc01709ca005c00980d100f20dac3a189e71ed637441fa84e311ba11cc455844314d501e6009801701a2138c1fa864900f1034600b80d107ea2374271836b1ed6056c22340d18026005c271873507ea01e61b587b50ba1007617c8dfc802f03440f984e1003a03ac03f801700260dfc0ee8078843f36e451f40798622001c476815b03123bc403c41f381d6139c1b684c303571d0c7b589e702b6102206aca6f0f2a228a00ec0d1043e07cc27780170026138400e80d518ba0dfa06ac67100210076009821f09c200740f9801706fe03440ee8b0d01aa07746238da881ab03541888189019601e61748226803b07cc27780d1043e393c03c84e102da004c10a89e71c620ee43a78dd1002206ac050801c835701e4277801114ea06ac0c28224843f07cc273836d0666012c7b541f3802e004c1fa8cd506da3d246c341ab81420d3c27c40d181a21384009801719f50346009801701d630242c780d106da130c7b58f7102b602946784157949619ca068c3f502ae110c0f9858f03560c4406884a1048e))) (q (q (ReplayFast.packedGroup 6 0x6342224027872e0e6c1c783990012033c01380d103b2079c09c813500ad079e392823f0bed076636086bb0d7a04d6188813483af1aec09ccf9101d708fc2f84027872e002401386bd0e4208fc7dd402780123c3c1c7839906c203ac01387230e4a1c7c71881390e5903ae004839b01a20e3c1cc801d09861b041888e830d7638c425a40cf898600241fa80cf02e903460ec8626819f0e5c1cd8009019e034402b86bc81a3130c004801d06c203440758311044a38c437f8cbb0969033e0ec80ce82eb111426a40a586da029406d4149896e11ac2998577090205e40ba4057994608fc7dc4027847e07da012c6bd072e1b0a00ec5830292009c270800903ca007436180570fa206946bb87fd050a0e740ea8bbf0f82119423485970ff500760eb8397073206946bb87d90f76075400e82f90fae009417341d783ca18241cb86d51ade0be418289b280af0fd422289b902fe00ac46c4027804e130c00483f506da1354270844503ae009c1fa84c306da135400484e1088a06340a480570772079436187fd0dce1f7c3f581d5075a26da02bc02707ea130c1b684d500121384222818d02920e3c1dc81e5136a273c1d28d6500ad075e187887d1e2506361b6831116362c3443e8f791c65009e2c18026819f075c361402789c2009a05ac261019d009e00480b5031a079c0138fba83cf081c1cb86bc831b002478783f5040e02d4261822904860d8468d830f1a1a135413f806b010611141ff8bbb1772063443e855d0aaa079c41a8c650a4215d410582ff05f223fc23f89cb11661cb422689ae8487090c0048f0f040e07dc013cf0f03ca08fc01186db03aa009c46941f783ee0e3c1cc85f71c6217c2121c0091e1e081c00e838f0d920e643608e310d7508a6004822183f6081e3618727047e17e20fdc1d7073607662e7823f0c6d075e1cd8626829300240a440b58012160c0a4406388ca165a012c27f00490136026896d1e5e2342026c17902e205f446d40479d2e13ba00bc1f91ba1002600b804d00c602d4271833b09c2002407d81a5062e2b440d280470faa1f5c0fd806787ae388c70b8c248013138c26184e10012001c1fa8361061e346c34a827f03a2019c149842d04d6154c5b78a770746306c3fe83990f9107463a1883513ce11c205ac4e3151a0d840d283b7193102662a8865480c7005c27180170132074400480628133005c04c80b48177057c10381130836130c2558ad8816b13840048373151a07640eb4099802e02640268009044a081c27084c311aa001c1fa8221017603ac05a87f90fbe1fec3d685610aa215dc15540bb8986235427083f5151a2c6c07582890b1e0fcc7b840b587ea001c00484e109862354110822509a6081c239822908d202d44bb80bb1516243a114c80918ee1f92112c1130cf108863fe839907361f24335883503ea3b241448e7913ce2e0408d8f1e840f057c03bc077044d026600b84e10012013404c81f78bfe17e409c85f483eb2c24041847882730ea417c84b9108502660048600809b005c270813909c60cec0048099009a07d40fb8047850a0e441a183d7085a154c53b854d072e12dc2358ecb17ee306c20882f105f617042df81cf008d07d63ea87d908d60f5c6fd87d10f760be471181f5034907ee17c87d08133005c09c84e302be2a3421c83e906c237341a5822701320692026c3610f6234345a48519009a3b3209cc01709c604e400b84e10012018c0ecc34303ee0e5c0ec41f7872e1ff20ecc285066d04e600b84e30012005c03184e103ae04e40e8c4e101a307440ec87eb0ffa03443ef41d9871e1f7463b87f283a307443fc41d78faa1f643e68c770fa104e6004801700c6138471880eb80ce03ac1cc8b750aaa15d46fa87fc81d71f043e48c770f79019e3fc83990f89018e21c81d8802f004c03380170fb6018c2728013102603ac40884690026204459883d90b260ad422786850ad503ae009800700122cc458587aa80c7019c27280628133046403bcb5f05d1018e009800700c6204c00b880d0fb61fa418482850f5a1cc403b856080c7004c409801702be018c40880130fb61fa45be8553072229dc3fa84b901322c72031c1f700c5026613086190131018e00980070012005c3ed8067073a0e44735839f0fea0af478888a103ad005e03384e50026018c03380eb0c761fd44088f5304fe2d3c1af8813002e20342168b6d0aa60e0469a40178026001c004881308d20f641878017011e37ec735813590fa20d2075c06709ca019c0318f5304fe0d7c009881301d620341eb84b708d610b42a98a770a9a2fdc60d8baf055e09841d18d9281d7004c003800900c6019c5a7830f06be005c41881350e861fd41c98e6a80c7019c272806303ee004c3f481390026204c075880c83ef07dc166412588d22b3426d406380261fa40338063101a04942728139802620442398013101a11bc3f483f508860a946844125802603ac272881281d7004c07587f501a30eb406840eb8012001c23583d701d637ec73540eb86222bc41d180d185363b3a031c4e50026001c004806310220f64263815f0fd212e440984691bf639ac06887f5075a0c3426c859d09e2079c26e40d180262044409815f0fd212e418882750133089c089841a80c7131c46a815f000e0fa456c8063095602643fa839507263c4473588310442) (ReplayFast.packedGroup 6 0x2a434841cd81c201dc0db812709c619b427281f70cda11245d981d8824f138c4fe40e1836e14dc0e68077036e049c070826581920d9434487b101520d940088253974a09ac203424b81921c6a070c077036e138c09384c901c239ac123cd1f06be1bdc7a940e19026203423586f103f61f6c1cf8f1107221fd459c8b0b1b7a0c5c3d488b308e6204407083df0332094c3988205136107ee1af8e8e824f07340db853704ca07ec03b81b709c6204c271880d09c61fa42718d3109c60eec13b812f054a03e4058816d042a1f6c125829b0a4a11ac2828391024e1fd4123899884ef1f6c13ac39f0cd9099603b81b709c607ec3f488130fb6203423583910fea0ddc14d87ab054a295c123c19708e507ee03b84e5036e14dc03b84e3036e07ec1b5817b04fa1f2c1d0866c83f701dc27181b70fd207ec3b187cb07260da43fa41fb901a204c25c8f11072a0e843fa8e6b032e2044654823f0ac20e8c27e8d7915c907362728076836f002403b814789c6201a037c37700de025c0a3419787c619ca0a3c8ab08e6254a060ced31aaa030427d81cc81a7133c2c884ed05c103066218d55032e099203bc0c101a601dc64840d380ee051c06087fd00121fdc04f8c9900ee07ec00480c10fee051c3fe809f087a194c5d98cd88183030406981fb00ee27f46508d56818303040db8c7b01a603040db8077013e02ac66c843d0995030606981fb072e03020a7c3910fd9034e0fd81b7029e091c63d84af099e16442c4856514ee150469786c715ae0a6c1d4826101a623da123c14f03f60024120c6c504821ca20a7c1b700ee053c04f8c9900ee06dc0a781fb087a06c45d9837902f5053e004881b036e053c0fd80090e2a0e6c1cc866507da1f0a0a7c00910360024114800903f606dc123871506220e6c3328e83029d091e0fd84af099e16242a0800910021f8455b87ec847f12e412341fb80ee08fc0fd809f19f5091e65a8c5f1951090e3d88095812a036a105c37b041508fe0a38077102508961528a52841704c4037809701c6251a0fdc07703eb002440341e796a6162c27e852b180a11a41d18452836f01dc27340c180121c5406087d282eb10d41f08d411bb9051e03b847b09cd033e1f18b9e80ef05d443c817500ee138444a407782ea01dc06784c300120db427088051c1e079c0b783a507721b2c39786ef028e273a0bac077019e00240ba87f71c1e07d43e880250e4e1fe46bb8c99034a07540a384b708d634442ba85770ae6144c28e85350aa229dc0db8c1b032a0e8c5ea8b790f421f7c75e829b1c360c9c0bb82b283eb00243fb80cf09860db40f38c091a2633ba0bac17500ee033c0fa839708f607940128d770e4207540a381fb06ce26d20fdce0f05f907d606784c306da079c6048d131915079e1888b1b051a279c3cc417588f601dc0678009071e1fb47ba84c306da06340ba4077819e138403b8a29087e383c0f389a50ffa1fe43ef846b0536296c56f847283cf033c03b843f1a42383c51484e1112a0e5c17e407780121fdc06780771a1e05bc2708009109a0e5c5bc886310c20e8c0a840778012033c0f387f709c2002442683971082218c25c83a900ee0be4065cd2510c101de21c8a8d02be032c03b41e780121fdc067814500120e6c1b684e103ea0c4458d81e71b122f3c239869f0d161a742478aa483eb0e3c1b6853d077221cc4468c61186e0a6c5e78a5283cf0db471887b483af009c103415d9a361a8468640cf82ba081c0678027872e009c35e40cf8012057478284c3019e10cc1f084d501a22ec2067c00902ba3c1410384e103f6130c1c78399019e089418886ff095a279c0fc828d03ea075a0aec20b087e383c0f380ab15ce1012055c00d01560c6c0ae8b0283cf13840fd820b03ce130c21f857883cf130c21f84d503ce332c1478ebf04f6115a105c20b001202ec683420b80123dd4105800909c21fdc0fd84c306c20744114c3990f85082e0048f75001213840f9c8050fee082c40087e103e6200a105c0090fee0e646838e310f8507ee0a48e0f029204c40fd82070ff210fc72a87fd08d6082c1b080971e1611cc4d18957017e17e2105c1fb040e052421f8e5506e61ff43fc846b040e10fc0f383e3054e11cc1a48a5a83f707ec0a4843f1caa082c1b08c988417052421f8e5506e6079c60484a7044a0ba46e941e7887e39540688402829300243fb839b0cc904e617a88be826b0a2c4f340d189860cac1468b50803b11cc00e40098b06002200ec8ab1425004e15f8ecc8013004c00e87310272139409c80d10292002400e801307ea04d432487db035a004c004801d029221dc09a4149827213940098009003a19b41fa8813089605240ecc39f0fb5052609c80d1003a002400981d9029220340f381f787421a9a0f3c36b03960ce209acc2307ea07942e9813483b3002400e80130d99052e2d28ad6827304e400e801303be002400e8c9101a2004c044838f1b461fd209cc0130012007466f8c90826b112c4dc40d1801200744fe405788d22dca00ec4e30039009e390823f0be500762c184e1004e007400480570fa20e7464c88770f81015e06884c300120fd41b684d500ae034400480a5181103460138009040d009e2708026819f079c3604027872e0e6400e8009004e326443b87ba804f0024013839b0296029604480a480af)) (q (ReplayFast.packedGroup 6 0x12d2021c2611bc6054c02187e3096e3b0a021c2611bc6054c05080950b3a167c29d855101f612e4239804313ae10441cb8309065208243a9409589722b5c5fb8b1d1131010e25c8473037a136c52d89d712ee16742cf833d09e2154410284110e8100ee021803b00121f4c1ce87c28087010c01c801d0076192400486d2808700ec00487890012201401d803901760bfc02180090846241c04a40bb801200ec33a40958fc2110c400829b054a2942021c03b00720db400487b505fe20141dc8c370846298201dc0430072007401d812f165a01ec01f82d30012138c3f08649100a025425c84c702be2ee421784650132133c562859104c213b456d847f03f20bbc35840998012051a021c0090086034c33240958012201440087e10012201c3e98073861202d2021c0390076237401c803b06d63dac0ad800909c62014221818f00962a84062822704c20ba43518c2b100100ee0048805003a00ec49a80090fc200243fb801d007600e40998101075212e400482f9072e032a01dc4e70012195c261803906da06aa01cc039003a00ec6b484e30086035c0398077185a39ac3f4887f08d60bd423f8a9d0aee0e8c1d685510fea32a45c08811002e37ca039c043007201be271879e808700e401d801d00861d8c45d4043807200ec2718043012e0ddc6b48077185a11ac04a806f08e61a3c09b895300e61c8a04acd6907c619cc30787470722313a021c03909c630b46b48077051e232c57c849109521284021826117ee30ac2cf87e90132204203bc5571019010e54a822a807700e400484e3152500e627380430076130c21f8c270072101470284d5094e3afc6db8ae6808700245498009008608a43fb40438012007401d87f7007e0b4c03b8043103501de00487e10986057c21c80bb178a13743f64043801207ca01dc03b0292007406b813105fe010c1bc80d501c6266a021c4c31e162354021860b04ce3d0201dc14900720de40bd835d041500e6261843f184e13541478372803b002403b801d099a00ec0608365015200e412080d703ee05ec3d88277013e025201cc077018200e401d40f58d12092a060c07709ca007406082230f0234bc259803b00ee133c2c884ed01ea31f417a839d09061d7c0ea827d0742189a07ac01d01820024120803b00ee03d41188d2f0ebe0c243c084b3099a133c2c48a770b2213b42c584fd0a56088c0048241016a1b1c1c88c53023e2fbc2348c05163a34441d182610d6a114c5d586b8823f049c56f40f5803a03043c08d2f0966133426782230012090401d85ed0ebe03d40e683e1023e11942348b9f17dd047e2c884ed1a22047a093caff019e056420e826e818301dc27280c1003a06c400e8077007603040f7823116a605d40938283032e079c39685910aca162c27e821117c209845d5823d0fce32a43ad423d8e2e1cac62186da83cf00740608175007607bc03b8231024e0a0c0cb8b530b1229dc2c884ed0aca08440f387e7101632a440741e7825e079c60d8c2b08d632b41d1826109020bbc5c083d303a608f4008815b18d5079e375880917fe079c1308bab0f490a0e1c887f306161fbc05a87dc846309ec13e41ef803a08c40f7425186d63e2453a86ae8463030401d801d00ee05d40708127039b2d4c2c88565073e17bc0cb866b036f199c7e786550cd1049e3ec87d50f9a205c24d80b481c30dac0bd40c1807601dc0048805018203843e1827d0c39038601d801d00121f8425984cf0b12038400487e10fa60c241c880b51002131c0af8c1f0fda1f8425984cf0b2213b437481270e521e8c0f38802824f1794200846508fe0bbc79d87ec816b12cc26785890a8216442b2829b185611ac1a280b50829038601d807700120dac6338f6b1db607e40ad84a304621fb2060c0090cca03041d087c28183002433280c101a70e7c3e940c1803a00243f0803b099a01dc1b588dd0e86200422182a30536295201dc01d099a002438a803b013e00744a2801d099a27f400487150a6e155c06086631cd5030600e84cd16a616442b2858b09fa01dc004871501a607ec627885313fa05b410a8c2b01821a3c585812681a700ec00e84cd00121c5404f801d099a034c7358b530b2213b44a280090e2a13344fe8df5122e349c2ab40d3807600740048715099a027c00e84cd00121c544fe80d3189e05d4070812787221d1a070c01d10a625140048715099a2d4c2c48a770b2213b42b2858b09fa00ec4fe816d042a155c2358c2b1836120413083a303a62eac5c080c115ce1a3c165846c81a7007400487150ec600ee00e84cd0f3e007403b8251003a002438a8077099a3c4425789fd00320e7c627828f008e1244347829f17fe034c1308557086a394a00ec1cd01c201dc00e84e313fa1cec5548bd6803b07340708077024e138c00e827d1a3e1a9a00ec0e100ee049c27181b7039a027c00e803b102609ec3ed87e905de0e443fa889717de12e442183a317022cf409a86210f7d00ee03b812709c603840db81cd04f61f6c04f801d07c2131c1c887f5047a279c6d68bcb02c200ea13dc089051e38b200ec5d303ca112456f801c824f0384093807681d71aec075871e83ef31ec0548b3d174e04d455f816108422e920e6c1cd036e31ec070807709c619b40fb80e100ee06dc271866d167a0a3c0ec424386ca02a4368824284ef) (ReplayFast.packedGroup 6 0xe400f81ad00d100ee025803b0012004c00c84e30016009c02f806d0862002c00c801300960d9400484e3004e00ec02f80a900da01840378ba280db02a41b283e1039601bc20140619e2607e43ce405f86ca138c0fb404b80261394005801309c600ec0048027174e002c00984e30076010c034839d0d4e012c5d1800900260064271800b004e010c034839d0d4e01561f0828b026a36b4310896f151e00ac77380108097006400984e3001600ec004802700560f3c1e8804b1db223e2025c3e1098e04d4310805e80870024009801909c6002c01383e1098e00741b5878f02f6094400781610d4a143c35688f280770024009801909c6002c013824300761394009403b8016004c271804300d2015401d804b061202d413a40438012004c00c84e30016009c2728039889233d45d440278482201a00cc00b13fa138c009c019002635d400580390086132426a8367040e009c00940398086006427084c9003a002c219806106ce02a437f8039195e094c4f340278032057401340618032004c021815d0016075a021c01900862e9c0308019008610c427340618032383c021c019002635d400584e103c6007400c80610086130c26a836d1f62004a030c0190026002c036804300160184269824c80c30064009800b00c201b604f844880c3010c00e800b09c218943cd40438032002c4fe84c300860f845d88d2b01a20dca021c00b040e27f42618019008613541cc80eb0dae0dca021c00b13fa1384261801d0032075c637828d0c4a279c56c401f9d0e132a00cc0130016002412087f71e0a201c052881a8027002c00c84e10026007a01dcd2f0fd1004e009801909c2002c64880f10bda27f201cc4c903f233d42198625015a08b200cc01903f200e4263816115b100e600c81f9003a004c67a800b0892130c3128ad88033004c00c84c70076002c02180a9007234ac648806105fe3c4c353806d00df177c06d4061898e34ac0fb4039808600ec1b3803906c6004c06b86808073004c00c800b008600ec1b38c9100720034476838f00c101b614080698ebe1f6a030cc530fe9017e14580110142356406d40438016004c00c84c700be34ac021801e80bf010c00980191c1e0dc2021c013008600ea02ac6c71019006600c84e680971e0440940198076004c0218c9f0016004c01d84c3009636d400c404b85160062021ca7509ce0db46c38331051a3bd201dc00b044100e61f089e70631007e2a28680803300440b28de2802f3a5c6dd40138016002400982410de5004e0058009048207d4004800b0986004c7828017031a195a00bc0090a79004e782844509aa0db432b400b802e139400b84e10026027c0054013803a005c0ee8019001700243fb82290012005c2708013003a002c5498e4f10022af42c48a77015213240b787d3029e140c5bb83a31bfe200a009c01709c2007c04f8012803f007400b81dd0026006667c843d038a38fc31484968027004c00bc00b003a007c00c8039008635a401d80d7128a155c00b8cbd0b1a1a3a021c04b0073007400f80190016138c01c803b008630b201dcd6906ca02a4097878d00761012021c01f0016138c0218e6b007235a412340438016007c271801d007235a400c807708d6005c5898cbd1022074c0ca8481187e355200cc01f0016010c02a8d6904ca006202ac0430097002c00f80090e2a20141b284b1100211ac6158eb91585010e005801f007235a4132804300de007a021c0391ad2002c00f84e303f6010c1b287b101e9010e0ec8f108073026400f4017802e0f8c0518490803f002c00f803909ce132421f8c27080a13541f28361052100e6273800b003e35a421f80ab0995007e00f8038807703240548e0701b2061c0c2805f037e2afc6cb829904a900e600487c300120e643fb401f89ce002c00f80091ee9007e26483611a1a2a343d8816f03a2023a005c00b09ca007400581dd003e375c21e8c891baa12840c98143183e00a200fc01f003a002438a87f7072e0e641cd87d30f862434332401f8016139400e800b03ba138400f8dd7087a32246ea84a709520f941f3818b17c600440308dd304ae01a40ef8ef500d9007e005801389c207d2005c16d003a06bc01d8d690026084402584cf0b1616442c484fd0aca13b453b800b00861f943f184671da62b8c00f80548017007401c803b1ad2002c00980d70bda1f641cf828300e619aa021c039003a002c01d8d690026084406b85ed099e16442b2804b00861f541cf8283036e01ce097806b807e03a4082404380e6010a025c039003a00ec00980d70bda002c6b4801707c61244145801100d619cc2f740138016138c01d8d690096004c3f484e3115611cc271880d0536025405d8406812b21fc1538094817721fc5e7829b012b272439888110fb608141ef83090a61004e02580390016138c00e803b1ad2005c24883e3012a0b540098290812b0f8c145801100d619cc307406b825e3a1a025c039003a002c271803b06d603840358bf9051a09440258edb083e1742035c01704a1010e32a87d68017139c01d8d690072130c21f8c271e1610146908bd907ca0f54253827f134a132c0508dd304c2378c0a9801d0086002c43d8397108d002e25c806b001614e453b8ad7106e136a035c4b910ba06f4434865d15ae317c20b400b86120ca434c806b0016)))) (q (q (ReplayFast.packedGroup 6 0x5c6187870282df1e0c08a8c3c82d300b45fb416580123c520b1c8cd009a175a0b0c29b149d057e0048d5a809f0024027415d8012212a0adc0091d29054e0048e08829f0024699414980122f9a0a3c0091a79050e0048d5c8283001c35f413d80122f0a016c3d708d616742cf85a10aaa1544276842d175e0aa423f4023804600b4470413b8012345a09bc6c3001238443b741359682070a099c33100c9049e69e8d5b04721c4a06ac0d5153a1cb423283e9090e2e4c14f411f88d61eb426f847e820311a479a408796e20c44584808715f503ce0048f0680f3042408f84e11612049c272811f06223cf40798079020239da093c08b0141047e548806102120a241888f3d1a7e001c10f410989ca0192080c1c1057a0ae41c2811d1a8d03ee21d805e81ef1d0c00840f59f4e011a079cfc301e6138407a81dd023a398c02f40f581ee0ae407a81be81ef03cc0ff8db881e703cc1c58387063a045472440f381e621540e081f1057231e412f80f5833a0042078cd690012267a076c0090ef103ae05880a081d3030c0048d3301861c9c06185f9000e018c0618aac80c7030c00480630edd038e2358dfa81b7002438940d980121da2031c0c300120e641cd806500c61904004876701a3372c1478cca80c7028406c80c300ca03441c7839900121d9c3b6876b075212e406d84e10eee0be406a8a9d00c61dd206dc76b0ee60a6c17284e10eed0366004877081ab0be442140d186c23b7a065c0090bc1030e27180a18142009a060c009115d023e4498b9e810f016c07f808e80ab0a6c34640039522030401080d50e92276c06888ef010e0434001857f140e01540654087952203543a480c101a223bc4c880c30196021c2eb40d181aa030401084f312c2012c2ea80870197035431385d70116179a027c4cd0195000e02781c9021a000c4b14055810e034402a40d5804200ac06a88df02fa26a206ac17102ee235a069c77708d61dca010c0210183032401580c08043034c068802102760354010874902c604ec6b340d58e3a06fc35540218042034e71c8af4819701d44b4402181a2008406540d189c2078a065c02b11ca05e446b4021804205fc0be89b502d22744210817313ed03265488268818304640878121119a34f42ee40b593ca299c2068a5080a3076c0288516815b3d9c1dc409b88b206a2049cc6d07a5016602c80c509e6001c049406580ca02d40568215010213840ef4065993201940d780b5042e09cc56880ad03da326403281af016a085c66e809b015502d66bd8065035e326405a8079034902d60d280ad1af609cc04ec2bd04c602742328f2d08c20e8c0ca8ab115ba38a2056c00916c502ae0cc8469049e3a9c29784990b4a2c72032cd7b015601940ef40ab81560e5c0328009192a001c30a40ab80ca35dc64c800903be020468b84e71f7a003c006842480cb01946bb40798c6a085a032c4e1034a32646bd887700f2019437a409b84c609ca03cc0791931019664c806500f30c14035824880cb02b4032847301f6002400381c70ef61ccc40e82ff097607a41ef8079062e02d43c480ab00ce0e8c17c8595078a026a03cc81d00f202d621f8bd880f31e2414b80791bf6291417c88190f262092056c4391ad212fc0328009016a03045f18ed10159030664c8aeb032a32641d180c1038e1e2437a81410ef5030607780ba816b32644b580650012001c64c80b5018212ac7288387197a0b0a060cce91932002403280b5097e2f2c5c08bb8816b02d467484bf17960fac06080ed002103065c380bb82223d4205ac4bf000e12a405a820101da356479f870c816b12a421c84bf027a02b623a842680cb002464c8f0b015a12fc1f480b50746019473d845f0dea1dec23284bb09b216842768e3a80cb001c0d0819f179608040328d591aa502d60568c991702325c25580f71be502b60038c99015a02d41fb81be816b001c64c81d3192e0c1c31587890dea1dec399881d097607a423583d70af902b664c83a3015600fc15e8b711d9a0fbc14a40ab8f121bd43bd8733103a12ec0f483d71c46306c2ce855509e210b419282d10f75027625d826309b616742958e2904b22b52035ccbd007202b45968f5100b602745898763099601ac573840705161614008819d015501ae056806a8157044c0f18c33000e366405588570796037204ec09d113a004204ec28b013902b6095803909ce02b401c8f0b10ed02b60948039015a001c43b40ad815a138c01340ad8072139c01c80ab016a350401c80bb015a0b1a05dc4cb016b10fc43b40ad82222e02055c3051b3102a60ce81a3006d02960048968814711cc5398a4c8143001c02a409f8012325204cc009075d0256004882f0fd101de23584bb14ee15345fb8219055d01ce0458cf31b0d01be1b3867c80930f8c4b381a10922012473d8e4680db0c3c1b084c11a360a34150870280d30024134406189c2017e0048af480ab00242f1404b816200b2021c08d0112009a01dc217035100e6270809e804f00245e6401f811204bc084401d811238b200cc1c5092a0c12009c6310581002e4ce89a308fa263a004c58300260064005803b025e00241b283408013004c00c84e30016007401d8009004e007c0218069035a04bc01f810500aa2e741e581131861007e00580130032138c0048027003a00ec04f812f0892) (q (ReplayFast.packedGroup 6 0xec026802309a62582026c04f02da13cc01a804c809f084c01a816d0066008c11c85dd009e1c9c11d87310e5e0be41cb872106da01a4391811b060a0ea45304069804608ec0198731006a05b468684f3009b078c026404f89c6017a01dc03502da078c4d6403589c200d40848023047608e45ab8602806b008c019823b18a1008e01184e3006a05b402f403582da00d405080ed1b2a15a4027403589c6008e011803502da017c2b480ec806b05b401180a5010603b2011c0090ede00d4011800900d2032c03b839701b20e6c56586408047008c01d406980121dba01dc00900e61c4a01ac00910b500ce0198023806a00ec1c78022807700d4119800902da051c1cb816506da0c4455385ae806b080c0b684e3026d00ce0b681428063023c2bd402f939e08244a8402380121db4119872504761fd401185f709c61fac1cb80730f9d008e00482390ed900660aa821502ce008a000c001001200642d885ad0476001c2d540198002002411b85b08027001c03b40018002004c1cd85a88027172c27185c08017319c05040018b96138c0098001042e170400585bd0c6a025a005c38f0b8100060048001006216cc2e085b104c62b5429785a5071e2ac477e85bd074616542dd4001806200041d180090b6616c456a8add1df500062d9800b0002002401982690b62098c4f8400b801600d400c80e501fe000407e8033001209a44c5894b04d200cc05f85a706ce27ba00cc001005e00cc0058069124d002e00580090b61002e13185b28003004c01d80350026026c540845b0002002c00c84290b862c644f5401989c2078407e84d3016a00a4540811302c5002e00080d509c21704017893f05f2171a000c0d509c2002c0008013006a078408a802f003201bc2e3847d09a624ba037c02f0032036c4964019805e135c499400b8002116c009809b006a03fc07e801909c217040f0806f0166002c05ac0fd01fe0c82005c36709a6002a059c0fd150202cc26980f90017002c06940b39336036c245406f88b6026c27081e115020ef403780d3016a044c05e894d12e202cc2d340bd89a61344275846b0b8502d619084d309a213ac28d80b50b8501be1de80bd06ce01bc1348f28817b0ef407c894d0b4e02f4014890481f3134c014854711ce06442e1846b0d950006009809b150200d407c80010b82039409a80ff01fa006427081e1024e0ef44a78a0f14ca0d9c01489091e6202fc0914127824e171a09ac0350026170404d802f01aa25041de810b1249049e00584d31341034e1d485cc806b004c01a809b002600d4069803a81cb17041d485ba81a7004c018802f01a6247c4c48019130a13840f0897d01b711f42e340d381a60356270830481a7034c018800904d216c42d9826312fd034e01a845b09c217042e382f70b6a0e9c5cf85bc806b00c4019897909a625ea00cc2d90601004e00c80d500261a1c09a8035005e24f40858301124624ec1de85c08033004c06a801905c5004e09a80db01aa034c65e8033005e066c089891112562a640098929067e16ea069c135024e036c5c680d5006200bc61980d31a96246c5c988b701ca004209ac0d51a05049e06d80d501a613840938031005e00cc073891903420b1c1368192824f0c1417140db81aa01941888d89191a023403b85a681ab170401f809681a7170404bc3990b69023e297814a8027044c54c84c1175a004a045c31506220c4c0c080108107019400480751596002403a84cd01422aa4040813b012a30a4232839902a60e3c047813c80ef03ac27080d3012e022c11a872f010603ac06d8729072e1c8417c84bb00ee1cac54683610e460ea406a40db9ad21cac63b81510e460e8c1d384c11e6e1c92069c097011608d46c5407788d601dc3374097811608d459580ea811702c404580eb01b6018c004814708721dca045c0eb09c600243b780b100c603ac0418441087e102c00487770ee2034c17c8c7715e61dac75d806481070024058812680e32d14149405d81060d7c7a98b4f00e23a3c14684e501160f8c04b805d18223c24448409787820042045c07100120d7c747863b010602042e8407189ca022c6ed8f5300e20b6c16b859b06be022c3a18ddb169e3d4c0048097098a0fa4416818f1ab2304c1a68200812f3d4c045835f0106376c5a78097014218347d3407180e20ed409a409789420fc4525817f012d04d60458f5305ba0d7c18783d3021a2a22038c00901163d4c1af82e3078e01c409a8bc70332020209ac08b1ea60d7c0388bc702260664045874300120c3c07b818b04d236bc0dd84c50269066628c8463033e03da045c1990142022c079819d073204ea0cec1990142022c0798f5319ca164c1c9813c83333a340504149813205243ac40839552020c0504193860a2e72041cd1b1a1a002418784c106c21c0c13580831566064c008818b168232f4117806d9c1e01b20c9c30f0226064c04180ff031a0d842608d1b06b209ac09a8010832734340c6418f87e218320c6caa90141024e2c983b11a5a31cc04941638312058a0c0c00f07e2067c0c0418b802234fc5a541818582118a0bfc3ef1eb105f60c08216812f05f404b4041837e01020bece970541025e0b8809682f30a8c5e7833482ef22d45e7878482eb2304485833f11f9056e003815a82e70074097801f01120b7408181170c2d) (ReplayFast.packedGroup 6 0x4c1ca812f047e020a01bc081024e00dc00983950106004c1ca8115075a036403e4037816a045403c886d004e055c01b402d805a02d408a84e501960e540098027018101062218a5a805b012405a8115005a01740938041010205a406c8261019e004c1ca812e819f392c7244049822a00b42728127016a046c25b809508d6033c17a8df5153a15d41d1855509fa2b945ba82b501020ff402480bc819f04542728095016a046c067809d8102049c22180d907462b947a38b1906d60d7c04e40cf822a13942ed80f2812b032c1d080d6805b00b404a80cf0bb6037e04c83a101e5033e08a811b024e02d404084430f6a0f5c1b5835f054a02741d080e30195027609380d701be3ccc08f827f005223ea04ac4e5022900b608a809d00260e5404a802d00fb1394065402d80260e540938041010200b40dc807c813b03ac05a800901fe049c04e80bd198e0ad471a409d813a02e203ec00900f902d601a839f01310106052811308f6049c05080cf032e02f41ef80b5096e103c2b0855109fa15dc6aa8b691d1612040ca82b505de074c02082e2816b049c1ef8113022a02d42c983b1062e0d941ad82b5184a0bbc76240b5816a049a067c465019e040a05ac125073e0152052c01d0229025e0f581e90149013e027805f8046025a027c04f1912017a027c0fb002602d402740fb89ca03ec07ec37d01f902d607d84e50342095c003811d0602051c00981410169051e490838a828302f41be83a7058a0adc047c023011d03ee2728257021e3d4407d40b5804602d2027c1a104ae04747e0404d809a274c0274139827203ee03c80fa81eb003c07a413982722434050413d9dca004a09cc0f3026b0e64072402796ca0282005c00b004d025e005809680ab002c02a412f80163c92093c00b1019049600583cc8247002c3ed411b8016174208ac00b19f5044e005860e8207002c45540ff801636ba07ec00b17e503ee005837e81f3002c44140f180161eca076c00b0e9903ae00587a881cb002c3ff40e18016204a06fc00b1051036e00587ca81af002c41d40cb80161aa205fc00b0e6102f600588108173002c3bc40b580161b62059c00b0de1029600587648133002c336409580161962047c00b0d9d021e00587048107002c346407d8016194203dcb81002501c603e808e80b30c44009400d801e00346f9400b8012002a023c387002501165de8012806f011c1888071010d007e1b5801f02e60112013c0370406009c02c8649013d01661018037064601ec02c83cb049101ee01b807b0406009c097808301ce3d42041c20309ca030440380f3050e083c0798323052e0bd4520407b8406009c39a809f00121de40048daf0f52080c25d8807050a13940608125102200f61c8839d002602740794037807a080c013880704062f7c044809f00f6004c1ce80370c6a03ca03dc0890722027a01ec203004e04bc004880709ca36bc13480c10106338c04f8ab500f6025401e8391002502561018009004e201c27280c10106338c04f82691b5e1e4404a403d813e0ec42c983d31c4a00f402cc39d01e500f618b859307621394075880705922c2c15c82d706b606ec008828500b213145a0893111d206cc01e89ba812b0c8c1018807050a0e7450c8125072203cc14a801301722042041c0091b5e080c1b58365013e1e441ce828501e604941c8877900261ea404e881081030294003814880eb020427187df00ea0e3c00940758fbe01d42fa8081072e00d41b68311154e0e6c32f408182b6025203ac023028201da021c00f04a1002e321800a803b0384050400b8132020c03a84cd003a002c04c8083003a01d404084cd006a0a1401180a1025e0e745a9858b0aaa14ec021863502b21d240038bd3161604b452c83090dbe31041944043899a03cc003815c803b004c00e83910069007604c8075099a010c04c808300ea1334050836b003e04bc00e86490ada040c08b83d28133133431c80988033008c3a44013817a02fc2fb80b309a6004c06b87ef017e17dc06580090eda006436040b3817a032c27087f301ae1fbc05a87eb18ee1f7426084d5087e02ca06bc0bd1c1e032a05fc0bd017e138c3f540bf817e0e5c01a40bf817a032c27087f3017e2aa41b68c610e6a02243ee828f1c1e05e417f8ef902c21fba065c0bd0196138c3f582f91665032e06b80cb0fe5035e06b85f7002602ca06bc7ed01ae1fbc05980bd028a138c65f803481af02f408f80d31d96035c3ee40d9805a306a06bc27f1a3600d2069c2851d95032e27080bc813707c404d40bf817e02d605a84e3027902fe3f5839b0cc102f609e80b5800e02ce01186c081372c840504097800e1b3203ec46f00f9023e4528469114d01f623588a880a3013453c805080df07f479540699f8a037a030c02302bd0146078805e809f002402680611ad237c2026c04d110a10f407d404d81ae10f421d80230d9900ee1b78064806b008c35e8007013e00ce271806480030004028401b8002006a011c023006a05b40048e38804705b402f8023006608e42ee803b06da00d4004816d004100ee019802304761cc4271804e806b00ec00480c902da00ac0198023006a1cbc11d873109c61c9c17c8305117d00ee01d8035004608ec11c816d009a180c02f8813089601a403e87cb060604e2034c16d0055013e0198374809b))) (q (q (ReplayFast.packedGroup 6 0x240088a73030a060c4fd8905139a001450640338016009c019403580460024010c6b70042278c018c21d043225c408c8a2a805b002c270800b000601840188439006e004401685fb0bfa00e406980348073002c008800300c200c421c85fd004e01d414d8039003e293a01cc00b09a600c60088003006e030c074806309760e641c780650be2009c03a83a9108600f42ff402d8016000c0088061087e030c074839900ca0e6c2f880d10b9d009603882850379007e0138bcf0f4d007603b8606803312dc25c87e280272ba4577401180ee000e004800d00220324001400789c2002a001c0070026084c063800280270064003c00b001a001c01180130bae01cc0124013800e012c009800d016215fc04888b9026202341b94019815e382c58840178066002a009ca910012001c00c4011804e0192006c4e3001700440058827003e004c0088017001a0074045802c803b003406f40178016007c008801d0026002c00f80490022036c1c980590062005c01c8aa1014100c6008801f01b60e4c02c802c803f004c005804109cd004e02f801301b600360058011051e0074008802701ca010c0064013874202641cc800b00220284118813a80170034008801300161924050400b801604d406d40138016036c09a80130019002e006800b0022214405f4013803e0042005c00b00260044013807501ca00c4059804f0102004456b838f0b3a0164167403181ca004c0758011004e01d401f800901fe00c40508143032a022428881dd16cd010e1c7813c807b009c02c805d015a0174023403980b2010a008c00d0012004401c8203013e042401c809701d603fc028820301c202e405980ab007a02f2028c03900a20e7406d405180d6002c08484e6809f002407f404d871e0172021c0430586019a024c04d001900e602f80be804f009c01c800c8087016c16188f480730634013cd0d00da13041b081711a3615c4013803900c20d843a184c102e22a34150402789c20c3c1b08027009e010c0138145053a3bd418784c116823d12013c30f1b1200e42608361009203d40134049861e01b426083611a3615c4053835880870c3c6c4806d09820d84004804309c2138c6878d1b04fe39640288571052633941a9835904e20e8c06281890146117402440519cb20d8418780390982010c687807f1b1203d46f680f7018a04fc0c440498cee19d462d8eaf0c95010e02183611dbe00ac18784c106c20124053835680930d84036830f09c21114024804f814e3b52024c36100da008c01c830f1b121384365844509c6346c004835104d6106406e8d3f01aa14040878749026e0be45028933137a06d42c0404389c2079201cc03906c213040b88a871a3500e668d8361098234340b8830f010a1e1a013c0a71bd9004600880270722048a013c013009a00e42738027002600e4273827b0141004e02480430026048c1c8801080270124273804d042e013c2448012809f2e4c445864f1185010e032804d042e03f402140498136015200fc01f0141010e028804900de318c6b94013918e222c327816f00dd0046028804f00ae01bc024801300860042009c04d0026019c1e4805d1b1d015e0268057094e12a42508b3e80af015c03c80670956367a02bc04d00ae2a8c0094057809e0134255825f034e02a40958081020a1acc203404f809a085c024806f1b8e004408e807a8093012402b8066809b013c026808303e20152041c04d009e083402ac00b017d013e02a804d0102021c05e808300a2139c027817d04ba2e5412d819509561294254806700260ad463983a3199e1c040938567017233242d084bb160d021e04180510342097402784e68107139c04180fc80ab020c273404d809a01ac1c980da809b0134043805509cd021e028807900f6004c13c818a80f3014403c408389c2013c04180e71781020e270804f10ca020c04381c1022e02ea043c03f00d6330407381071ea204a462b408389c2353c09c407d80b20cca023c059008d004e1c4801280f30e2c0094067871a004a02ec2bd0025015e15f801280ab0ecc009405181de004a024c31d0025010e18f80128007001c00140178086005a020c4e100a100860048020806f01dc300402d9db60282013c27d014100360068099074203cc006809907420102006c0a1009202f405a8027001a04541b5817b01020f6401b801306222d9458d8e35005a21f416b82b50f223c045de83a309ca015c0604049816a38c4024402d86d63daa013c0b5022a017401380b5022a0d7c3da811a804f02d408a8f5306be0a3c1468f090235003605a8115004e046c016835f1ea60ec4049800d06a900b601380db004e045401684e5012a049c1d080831bea15dc29a855100aa0f54203827f056101560938055175d0106003808e805b0454272812701020f5c013811b016a045404a846b1bf60272013c0b5022a017408a84e5024e01e4040807d004e004c1ca812f01b1009e03e80b5024e01e40408027005a0c441528e31017a040c020829b010e03c403382a9020101f603c80b5024e032c07c83950536004c1528e310083040c239804080f3029405a4027816a029405a8115004e01766ed8049802600de1ca8098804f02d40938081005a045401b80bd009201e401382a5020611cc020829b01f2021c07680d9029a0e8c7af89028093) (ReplayFast.packedGroup 4 0xbb479087fd0b8a0ef40008a53023a288a007c00d0016005c00f8027001e001c0018305022200140088a530056042c0224011821a007c01382ad002601d40088175019a01f41d6802e80270a6c03a40118e4e0be43ad400f8012001c008800d060a00140058027001e05ac086801c801f003c1508012803b043c001896100ee091401b4011802e0024008802d00160a94087811102160114014832f1a8a0eb40964011805a001c018800d021e00140018011106a0072008c12b002100c60068130805b001c006830480570eb403a40258062357c0164023804600ea009c0351522009472d8013005600f4011812102bd00f654880130056003c0068d470022042c01e4035804a396c009802b000a09a401187490659009647c8f270056004c0c28005004a21241348041001a39a417980b7009a0b7a012c8f91e4e00140c28035030e11cc0128605149228ec4ef840d1015009623982a9004a295a008c00f002101065118a2b0552286201fc077006e177417c814e807b01a4030403b8d960be409b40138062004a005ca8d001500e61b7800a806b11040054031887e002a016c4d5001500861b6800a802315240be4005801600b4002836d007500160058023001200145468020800b002400b8027003e01d4527829b0ee600c44f18a63006a)) (q (ReplayFast.packedGroup 3 0xe400440038006003401f8004801300840324001801a001c0008003004600161828004800300040168004800300cc00480250016001c000800d001e00443fe8013002a01d41d6806500b204ca00acecf0fed0046007801905de0be403a829b075200540088777100a086410d83d70826150c1a34015823a0892008c2a5008100060058007001a0004009800f90160be43fc40018006001c177800f001a00fc0058bcf00ee05b44cb80530002005c511801102ee23f461d818314a627144f082eb002a073c00d401782da001c005800f001a2f3c0018997000200fc7b080118b0a2952000c00108ee295a000ca0b05de) (ReplayFast.packedGroup 0 0x380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24620 : (runProg 6 (evenMask 217) (s24620,get4 s24620 0) p24620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h66 h79 h82 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s24620 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5638 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1282,(R Z7685 u52 52),Z1282,Z1282⟩,Z2589,(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z472,Z5812,Z472,Z472⟩,(R u36 Z1723 36),(R (R (R Z2900 u52 52) u54 54) u64 64),Z5015⟩,⟨⟨Z689,Z6869,Z689,Z689⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3422,Z5277⟩,⟨⟨Z1002,(R Z7366 u44 44),Z1002,Z1002⟩,(R u46 Z2297 46),Z3837,Z5457⟩⟩,⟨⟨⟨Z141,Z5714,Z141,Z141⟩,⟨Z1384,Z7777,Z1384,Z1384⟩,Z2649,Z4899⟩,⟨⟨Z522,Z5848,Z522,Z522⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u121 Z2955 121),Z5044⟩,⟨⟨Z771,Z6931,Z771,Z771⟩,Z2131,Z3570,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z1058,(R Z7485 u44 44),Z1058,Z1058⟩,(R u62 (R u46 Z2368 46) 62),Z3884,(R (R Z5514 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5755,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u28 Z1409 28),(R Z7808 u44 44),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2710,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u28 Z560 28),(R Z6760 u44 44),(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R Z1919 u69 69) u103 103),(R u121 Z3047 121),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),Z7030,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2210 u44 44),Z3716,Z5377⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7536 u82 82),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2485,(R (R Z4443 u32 32) u96 96),(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5774,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z7843 u44 44),Z1553,Z1553⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z599,(R Z6816 u52 52),Z599,Z599⟩,(R Z1973 u118 118),(R u128 (R u126 Z3301 126) 128),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨Z958,(R Z7223 u44 44),Z958,Z958⟩,Z2271,Z3786,Z5415⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z7614 u44 44),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u121 Z2535 121),(R (R Z4800 u32 32) u96 96),(R (R Z5619 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5643 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1302 28),(R Z7708 u44 44),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z4853⟩,⟨⟨Z479,Z5820,Z479,Z479⟩,Z1743,(R u128 Z2912 128),Z5019⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6877,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u57 Z2086 57),Z3498,Z5293⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z7396,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R (R Z2344 u110 110) u125 125),Z3858,Z5466⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z5723,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1389 u92 92),(R Z7785 u52 52),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2662,Z4911⟩,⟨⟨Z529,Z5857,Z529,Z529⟩,(R u36 Z1819 36),(R u121 Z2962 121),Z5054⟩,⟨⟨(R u79 Z785 79),Z6975,(R u79 Z785 79),(R u79 Z785 79)⟩,(R (R Z2160 u44 44) u58 58),Z3589,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z7497 u44 44) u82 82),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u63 Z2407 63),(R (R Z4071 u32 32) u96 96),(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5759,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1418 28),(R Z7814 u44 44),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R Z2717 u100 100),Z4958⟩,⟨⟨Z579,Z6786,Z579,Z579⟩,Z1924,(R u121 Z3060 121),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨Z877,(R Z7092 u82 82),Z877,Z877⟩,Z2219,Z3722,Z5382⟩,⟨⟨(R u7 Z1135 7),(R Z7551 u82 82),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u128 Z2490 128),(R (R Z4461 u32 32) u96 96),(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨Z436,Z5780,Z436,Z436⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R Z7849 u44 44) u52 52),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R u63 Z2827 63),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u79 Z629 79),Z6848,(R u79 Z629 79),(R u79 Z629 79)⟩,(R u7 Z1981 7),Z3325,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z7266,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z2280,Z3803,(R (R Z5433 u32 32) u96 96)⟩,⟨⟨(R u57 Z1239 57),(R (R Z7628 u44 44) u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2544 121),Z4807,(R (R Z5623 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z5648 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z7729 u44 44),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R Z2635 u52 52),Z4862⟩,⟨⟨(R Z488 u66 66),Z5833,(R Z488 u66 66),(R Z488 u66 66)⟩,(R (R Z1760 u66 66) u100 100),(R u128 Z2922 128),Z5030⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6905,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R u121 Z2115 121),Z3519,Z5305⟩,⟨⟨(R Z1021 u92 92),(R Z7457 u44 44),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u62 (R u46 Z2354 46) 62),Z3862,Z5479⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5732,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1393,Z7790,Z1393,Z1393⟩,Z2693,Z4927⟩,⟨⟨Z546,Z6723,Z546,Z546⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3020 57),Z5069⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z7001,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,(R (R Z2183 u110 110) u122 122),Z3609,(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1077,(R Z7511 u82 82),Z1077,Z1077⟩,Z2428,(R (R Z4319 u32 32) u96 96),Z5549⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5764,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7825 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),Z4964⟩,⟨⟨Z587,(R Z6793 u82 82),Z587,Z587⟩,(R u46 Z1935 46),(R u128 Z3103 128),Z5149⟩,⟨⟨Z885,(R Z7167 u44 44),Z885,Z885⟩,Z2233,Z3763,Z5395⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z7562 u44 44) u52 52) u82 82),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u128 Z2500 128),Z4743,(R (R Z5610 u32 32) u96 96)⟩⟩,⟨⟨⟨Z453,Z5786,Z453,Z453⟩,(R u65 Z1695 65),Z2852,Z5004⟩,⟨⟨(R u79 Z638 79),Z6853,(R u79 Z638 79),(R u79 Z638 79)⟩,(R u36 Z2036 36),Z3353,(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),(R Z7283 u44 44),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2289 u100 100),Z3823,(R (R Z5437 u32 32) u96 96)⟩,⟨⟨(R u121 Z1268 121),Z7657,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2551 121),(R (R Z4827 u32 32) u96 96),(R (R Z5628 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1346 28),(R Z7772 u44 44),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2642,Z4876⟩,⟨⟨Z493,Z5843,Z493,Z493⟩,Z1765,(R u57 Z2939 57),Z5039⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6920,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R u121 Z2123 121),Z3546,Z5330⟩,⟨⟨Z1032,Z7473,Z1032,Z1032⟩,(R u62 (R u46 Z2362 46) 62),Z3880,Z5506⟩⟩,⟨⟨⟨Z268,Z5736,Z268,Z268⟩,⟨(R u28 Z1402 28),(R Z7796 u52 52),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2701,Z4942⟩,⟨⟨(R u28 Z552 28),Z6755,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1902,(R u63 (R u57 Z3030 57) 63),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z7014 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2188 u110 110) u122 122),Z3707,Z5368⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z7520 u52 52) u82 82),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2448 u103 103) u127 127),(R (R Z4431 u32 32) u96 96),Z5584⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5769,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7830 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2761,Z4977⟩,⟨⟨(R Z595 u92 92),(R (R Z6804 u52 52) u82 82),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1954,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5176⟩,⟨⟨Z940,Z7176,Z940,Z940⟩,Z2239,Z3780,Z5406⟩,⟨⟨(R Z1203 u32 32),(R Z7586 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u57 Z2512 57),(R (R Z4771 u32 32) u96 96),(R (R Z5614 u32 32) u96 96)⟩⟩,⟨⟨⟨Z466,Z5797,Z466,Z466⟩,(R u65 Z1703 65),(R (R (R Z2877 u87 87) u103 103) u127 127),Z5010⟩,⟨⟨Z652,(R Z6859 u44 44),Z652,Z652⟩,(R u36 Z2047 36),Z3382,Z5269⟩,⟨⟨(R u28 Z981 28),(R Z7339 u44 44),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2293 u100 100),Z3829,(R (R Z5441 u32 32) u96 96)⟩,⟨⟨(R u121 Z1276 121),(R Z7671 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4831 u32 32) u96 96),(R (R Z5633 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5639 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,(R Z7687 u52 52),Z1288,Z1288⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨Z473,Z5814,Z473,Z473⟩,(R u36 Z1724 36),(R (R (R Z2904 u52 52) u54 54) u64 64),Z5016⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6872 u52 52),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3428,Z5281⟩,⟨⟨Z1003,Z7367,Z1003,Z1003⟩,(R u46 Z2299 46),Z3839,Z5458⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5715,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1386,(R Z7778 u44 44),Z1386,Z1386⟩,Z2658,Z4901⟩,⟨⟨Z523,Z5850,Z523,Z523⟩,(R (R Z1815 u67 67) u100 100),(R u121 Z2956 121),Z5045⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6940,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,Z2136,Z3581,(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z1067,(R Z7488 u52 52),Z1067,Z1067⟩,Z2401,Z3885,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z5756,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u28 Z1410 28),(R Z7810 u52 52),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2713 u100 100),Z4955⟩,⟨⟨(R u28 Z563 28),(R Z6762 u52 52),(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1920 u69 69) u103 103),(R u121 Z3048 121),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z7032 u44 44) u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2212 u44 44),Z3718,Z5378⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7538 u82 82),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R u128 Z2486 128),(R (R Z4451 u32 32) u96 96),(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1566 63),(R (R Z7844 u44 44) u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z609,(R Z6827 u52 52),Z609,Z609⟩,(R (R Z1974 u110 110) u118 118),(R u128 (R u126 Z3302 126) 128),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z7261 u44 44),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z2272,Z3787,(R (R Z5418 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z7623 u44 44),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,(R u121 Z2538 121),Z4804,(R (R Z5620 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5644 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7714 u44 44),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2613,Z4855⟩,⟨⟨Z482,Z5821,Z482,Z482⟩,Z1744,(R u128 Z2913 128),Z5023⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z6878 u44 44),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,(R u57 Z2089 57),Z3500,Z5295⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z7425,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R (R Z2345 u110 110) u125 125),Z3859,Z5467⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z5725,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1390 u92 92),(R Z7787 u44 44),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2663,Z4913⟩,⟨⟨Z535,Z5864,Z535,Z535⟩,(R u36 Z1822 36),(R u121 Z2963 121),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R u79 Z788 79),Z6979,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2164,Z3591,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R Z1074 u69 69),(R Z7498 u82 82),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u63 Z2409 63),(R (R Z4139 u32 32) u96 96),Z5540⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5761,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z7817 u52 52),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R Z2718 u100 100),Z4959⟩,⟨⟨Z581,Z6788,Z581,Z581⟩,Z1925,(R Z3069 u127 127),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨Z879,Z7109,Z879,Z879⟩,Z2224,Z3754,Z5383⟩,⟨⟨(R u7 Z1137 7),(R Z7552 u82 82),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u128 Z2497 128),(R (R Z4463 u32 32) u96 96),(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨Z440,Z5781,Z440,Z440⟩,⟨(R u65 Z1689 65),(R (R Z7851 u44 44) u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 Z2830 63),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z631,Z6849,Z631,Z631⟩,(R u7 Z1986 7),Z3326,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z7267,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2281,Z3805,(R (R Z5434 u32 32) u96 96)⟩,⟨⟨(R u57 Z1242 57),(R Z7630 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2547 121),Z4811,(R (R Z5625 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5650 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z7732 u52 52),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,(R Z2637 u52 52),Z4866⟩,⟨⟨(R Z490 u66 66),Z5835,(R Z490 u66 66),(R Z490 u66 66)⟩,(R (R Z1761 u66 66) u100 100),Z2923,Z5034⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6909,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R u121 Z2117 121),Z3528,(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z7458,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R u62 (R u46 Z2356 46) 62),Z3866,Z5481⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5733,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1396 28),(R Z7791 u44 44),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2694,Z4935⟩,⟨⟨Z547,Z6725,Z547,Z547⟩,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z3021 57),Z5071⟩,⟨⟨Z811,Z7004,Z811,Z811⟩,(R (R Z2185 u110 110) u122 122),Z3620,Z5363⟩,⟨⟨Z1082,(R Z7517 u82 82),Z1082,Z1082⟩,(R u79 Z2431 79),(R (R Z4371 u32 32) u96 96),Z5557⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5765,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7827 u44 44),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z590,(R Z6795 u82 82),Z590,Z590⟩,Z1937,(R u128 Z3114 128),Z5150⟩,⟨⟨Z917,(R Z7169 u44 44),Z917,Z917⟩,Z2236,Z3775,Z5398⟩,⟨⟨Z1182,(R (R Z7563 u44 44) u82 82),Z1182,Z1182⟩,(R Z2502 u110 110),Z4749,(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨Z456,Z5790,Z456,Z456⟩,(R u65 Z1698 65),(R (R Z2872 u103 103) u127 127),Z5005⟩,⟨⟨(R u79 Z641 79),Z6855,(R u79 Z641 79),(R u79 Z641 79)⟩,(R u36 Z2041 36),Z3357,Z5258⟩,⟨⟨Z973,(R (R Z7288 u44 44) u52 52),Z973,Z973⟩,(R Z2290 u100 100),Z3826,(R (R Z5438 u32 32) u96 96)⟩,⟨⟨(R u121 Z1270 121),(R Z7658 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2556,(R (R Z4828 u32 32) u96 96),(R (R Z5629 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5711,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1347 28),Z7773,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2645,Z4881⟩,⟨⟨Z503,Z5844,Z503,Z503⟩,(R u36 Z1773 36),(R u57 Z2945 57),Z5040⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6923,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R u121 Z2125 121),Z3547,Z5333⟩,⟨⟨Z1044,(R Z7479 u44 44),Z1044,Z1044⟩,(R u62 (R u46 Z2364 46) 62),Z3881,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,Z5750,Z269,Z269⟩,⟨(R u28 Z1403 28),(R Z7799 u44 44),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2703,Z4944⟩,⟨⟨(R u28 Z554 28),Z6756,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1903,(R u63 (R u57 Z3031 57) 63),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z7022,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2189,Z3708,Z5374⟩,⟨⟨Z1105,(R Z7531 u82 82),Z1105,Z1105⟩,Z2454,(R (R Z4435 u32 32) u96 96),(R (R Z5598 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5770,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7832 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2764,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R Z596 u92 92),Z6807,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1957,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z945,Z7193,Z945,Z945⟩,Z2240,Z3782,Z5409⟩,⟨⟨(R Z1207 u32 32),(R Z7601 u44 44),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u57 Z2515 57),Z4782,(R (R Z5615 u32 32) u96 96)⟩⟩,⟨⟨⟨Z467,Z5799,Z467,Z467⟩,(R u65 Z1704 65),Z2878,Z5012⟩,⟨⟨Z654,(R Z6861 u52 52),Z654,Z654⟩,(R u36 Z2049 36),Z3386,Z5270⟩,⟨⟨Z982,(R Z7341 u52 52),Z982,Z982⟩,(R Z2294 u100 100),Z3830,Z5454⟩,⟨⟨(R u121 Z1277 121),(R Z7678 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4832 u32 32) u96 96),(R (R Z5634 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5640 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1290 28),Z7700,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4849⟩,⟨⟨Z476,Z5817,Z476,Z476⟩,(R u36 Z1726 36),(R u128 Z2909 128),Z5017⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6874 u44 44),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3471,Z5283⟩,⟨⟨Z1006,Z7389,Z1006,Z1006⟩,Z2336,Z3840,Z5462⟩⟩,⟨⟨⟨Z162,Z5718,Z162,Z162⟩,⟨Z1387,Z7781,Z1387,Z1387⟩,Z2660,Z4904⟩,⟨⟨(R u79 Z525 79),Z5853,(R u79 Z525 79),(R u79 Z525 79)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u121 Z2957 121),Z5051⟩,⟨⟨(R Z780 u15 15),Z6945,(R Z780 u15 15),(R Z780 u15 15)⟩,(R u46 Z2141 46),Z3583,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z7490 u82 82),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2402,Z3886,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z5757,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u28 Z1414 28),Z7811,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2715 u100 100),Z4956⟩,⟨⟨Z574,Z6784,Z574,Z574⟩,(R (R Z1921 u69 69) u103 103),(R u121 Z3058 121),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R Z859 u82 82),Z7044,(R Z859 u82 82),(R Z859 u82 82)⟩,(R Z2213 u44 44),Z3719,Z5379⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z7548 u44 44) u82 82),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2487,(R (R Z4457 u32 32) u96 96),(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5777,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z7845 u44 44),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2825,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u79 Z626 79),(R Z6835 u44 44),(R u79 Z626 79),(R u79 Z626 79)⟩,(R (R Z1975 u110 110) u118 118),(R u128 (R u126 Z3304 126) 128),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z7262,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2275,Z3789,Z5429⟩,⟨⟨(R (R Z1234 u72 72) u96 96),(R Z7625 u52 52),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R u121 Z2541 121),Z4805,(R (R Z5621 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5645 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z7723 u44 44),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,Z2632,Z4856⟩,⟨⟨Z485,Z5823,Z485,Z485⟩,Z1746,Z2914,Z5027⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z6879 u44 44) u52 52),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R u57 Z2095 57),Z3501,Z5296⟩,⟨⟨(R Z1019 u82 82),(R Z7440 u44 44),(R Z1019 u82 82),(R Z1019 u82 82)⟩,(R (R Z2346 u110 110) u125 125),Z3860,Z5474⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5729,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R Z1391 u92 92),Z7788,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2664,Z4914⟩,⟨⟨(R u79 Z538 79),Z5866,(R u79 Z538 79),(R u79 Z538 79)⟩,(R u36 Z1825 36),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5063⟩,⟨⟨(R u79 Z791 79),(R Z6988 u44 44),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2166,Z3594,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z7499 u52 52) u82 82),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u63 Z2413 63),(R (R Z4263 u32 32) u96 96),Z5543⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5762,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z7821 u52 52),Z1461,Z1461⟩,Z2735,Z4961⟩,⟨⟨Z583,(R Z6789 u44 44),Z583,Z583⟩,Z1928,Z3071,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z882,(R Z7163 u44 44),Z882,Z882⟩,Z2228,Z3756,Z5388⟩,⟨⟨(R u7 Z1141 7),(R (R Z7557 u44 44) u82 82),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2498,Z4611,(R (R Z5608 u32 32) u96 96)⟩⟩,⟨⟨⟨Z450,Z5783,Z450,Z450⟩,⟨(R u65 Z1692 65),(R Z7852 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2833 63),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z632,Z6851,Z632,Z632⟩,(R u7 Z1987 7),Z3335,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z970,Z7273,Z970,Z970⟩,Z2284,Z3806,(R (R Z5435 u32 32) u96 96)⟩,⟨⟨(R u57 Z1248 57),Z7652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2548 121),(R (R Z4813 u32 32) u96 96),(R (R Z5626 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z7769,Z1341,Z1341⟩,(R Z2638 u52 52),Z4868⟩,⟨⟨(R Z491 u66 66),Z5839,(R Z491 u66 66),(R Z491 u66 66)⟩,(R (R Z1762 u66 66) u100 100),(R u128 Z2924 128),Z5036⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6911,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R u121 Z2119 121),Z3534,Z5318⟩,⟨⟨Z1023,Z7460,Z1023,Z1023⟩,(R u62 (R u46 Z2358 46) 62),Z3868,Z5488⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5734,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1397 28),(R (R Z7792 u44 44) u52 52),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2696,Z4937⟩,⟨⟨(R u28 Z549 28),Z6726,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1871,(R u57 Z3022 57),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z7005 u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2186 u122 122),Z3654,Z5365⟩,⟨⟨Z1088,(R (R Z7518 u44 44) u82 82),Z1088,Z1088⟩,(R u79 Z2434 79),(R (R Z4427 u32 32) u96 96),Z5559⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5766,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,(R (R Z7828 u44 44) u52 52),Z1484,Z1484⟩,(R (R Z2744 u54 54) u61 61),Z4969⟩,⟨⟨(R Z593 u92 92),(R Z6801 u82 82),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u46 Z1942 46),(R (R Z3121 u92 92) u122 122),Z5154⟩,⟨⟨Z926,(R Z7170 u52 52),Z926,Z926⟩,Z2237,Z3776,Z5400⟩,⟨⟨Z1195,(R (R Z7564 u52 52) u82 82),Z1195,Z1195⟩,Z2507,Z4753,(R (R Z5612 u32 32) u96 96)⟩⟩,⟨⟨⟨Z459,Z5794,Z459,Z459⟩,(R u65 Z1700 65),(R (R (R Z2875 u87 87) u103 103) u127 127),Z5006⟩,⟨⟨Z644,Z6857,Z644,Z644⟩,(R u36 Z2042 36),Z3375,Z5261⟩,⟨⟨(R u28 Z975 28),(R Z7290 u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2291,Z3827,(R (R Z5439 u32 32) u96 96)⟩,⟨⟨(R u121 Z1271 121),Z7659,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2560,(R (R Z4829 u32 32) u96 96),(R (R Z5630 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1349 28),(R Z7774 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2646,Z4886⟩,⟨⟨(R Z514 u15 15),Z5845,(R Z514 u15 15),(R Z514 u15 15)⟩,Z1805,(R u57 Z2946 57),Z5042⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6926,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R u121 Z2126 121),Z3564,Z5338⟩,⟨⟨Z1054,(R Z7481 u52 52),Z1054,Z1054⟩,(R u62 (R u46 Z2365 46) 62),Z3882,(R (R Z5511 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z5753,Z270,Z270⟩,⟨(R u28 Z1404 28),(R Z7801 u52 52),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2705,Z4945⟩,⟨⟨Z557,Z6757,Z557,Z557⟩,Z1905,(R u57 Z3032 57),(R (R Z5117 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),Z7024,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2204,Z3710,Z5375⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z7534 u82 82),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2463,(R (R Z4439 u32 32) u96 96),(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5771,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7834,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R Z597 u92 92),Z6813,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1963,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z947,(R Z7198 u44 44),Z947,Z947⟩,Z2241,Z3783,Z5410⟩,⟨⟨Z1221,Z7604,Z1221,Z1221⟩,(R u57 Z2516 57),(R (R Z4786 u32 32) u96 96),(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨Z469,Z5800,Z469,Z469⟩,Z1706,Z2888,Z5013⟩,⟨⟨Z680,(R Z6865 u44 44),Z680,Z680⟩,Z2070,Z3388,Z5273⟩,⟨⟨(R u28 Z984 28),Z7350,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2295,Z3833,Z5455⟩,⟨⟨(R u121 Z1279 121),(R Z7682 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4833 u32 32) u96 96),(R (R Z5635 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5641 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1291 28),(R Z7701 u44 44),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4852⟩,⟨⟨Z478,Z5819,Z478,Z478⟩,Z1729,Z2910,Z5018⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6876 u52 52),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2083,Z3489,Z5285⟩,⟨⟨Z1015,(R (R Z7393 u44 44) u52 52),Z1015,Z1015⟩,(R (R Z2342 u110 110) u125 125),Z3854,Z5465⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z5719,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1388 u92 92),(R Z7783 u44 44),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2661,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u79 Z526 79),Z5854,(R u79 Z526 79),(R u79 Z526 79)⟩,(R (R Z1817 u67 67) u103 103),(R u121 Z2961 121),Z5052⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z6973,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,(R u46 Z2154 46),Z3586,(R (R Z5345 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z7496 u82 82),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u63 Z2404 63),(R (R Z3999 u32 32) u96 96),(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5758,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z7813 u44 44) u52 52),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R Z2716 u100 100),Z4957⟩,⟨⟨Z576,Z6785,Z576,Z576⟩,(R (R Z1923 u69 69) u103 103),(R u121 Z3059 121),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨Z875,(R Z7078 u44 44),Z875,Z875⟩,(R Z2214 u44 44),Z3721,Z5380⟩,⟨⟨(R u7 Z1132 7),(R (R Z7550 u52 52) u82 82),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u128 Z2488 128),(R (R Z4459 u32 32) u96 96),(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5779,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u79 Z1591 79),(R Z7848 u52 52),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2826,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u79 Z628 79),(R Z6837 u52 52),(R u79 Z628 79),(R u79 Z628 79)⟩,(R (R Z1976 u110 110) u118 118),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R Z967 u67 67),Z7265,(R Z967 u67 67),(R Z967 u67 67)⟩,Z2278,Z3801,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨Z1235,(R Z7627 u44 44),Z1235,Z1235⟩,(R u121 Z2542 121),Z4806,(R (R Z5622 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5647 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7726,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2634 u52 52),Z4857⟩,⟨⟨(R Z487 u66 66),Z5826,(R Z487 u66 66),(R Z487 u66 66)⟩,Z1755,(R u128 Z2921 128),Z5029⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z6883 u52 52),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R u121 Z2112 121),Z3505,Z5303⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z7442 u52 52),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R u62 (R u46 Z2351 46) 62),Z3861,Z5476⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5730,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1392 u92 92),(R Z7789 u52 52),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2665,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R Z543 u67 67),Z5869,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u36 Z1831 36),(R u63 (R u57 Z3019 57) 63),Z5066⟩,⟨⟨Z797,(R Z6990 u52 52),Z797,Z797⟩,Z2177,Z3596,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7507 u82 82),Z1076,Z1076⟩,(R Z2423 u15 15),(R (R Z4317 u32 32) u96 96),Z5544⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5763,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7823 u44 44),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2740 u54 54) u61 61),Z4963⟩,⟨⟨Z585,(R Z6791 u52 52),Z585,Z585⟩,Z1931,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5146⟩,⟨⟨Z883,Z7166,Z883,Z883⟩,Z2232,Z3762,Z5390⟩,⟨⟨(R u7 Z1146 7),(R (R Z7561 u44 44) u82 82),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u128 Z2499 128),(R (R Z4738 u32 32) u96 96),(R (R Z5609 u32 32) u96 96)⟩⟩,⟨⟨⟨Z452,Z5784,Z452,Z452⟩,(R u65 Z1694 65),(R u63 Z2836 63),Z5002⟩,⟨⟨Z635,(R Z6852 u44 44),Z635,Z635⟩,Z2030,Z3351,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z971,Z7278,Z971,Z971⟩,Z2287,Z3809,(R (R Z5436 u32 32) u96 96)⟩,⟨⟨(R u121 Z1265 121),(R Z7656 u44 44),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2550 121),Z4824,(R (R Z5627 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5709,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1344 28),Z7771,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2639,Z4869⟩,⟨⟨(R Z492 u66 66),Z5841,(R Z492 u66 66),(R Z492 u66 66)⟩,(R (R Z1764 u66 66) u100 100),(R Z2927 u118 118),Z5037⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6912,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R u121 Z2121 121),Z3545,(R (R Z5327 u32 32) u96 96)⟩,⟨⟨Z1027,(R Z7470 u44 44),Z1027,Z1027⟩,(R u62 (R u46 Z2360 46) 62),Z3875,Z5504⟩⟩,⟨⟨⟨Z247,Z5735,Z247,Z247⟩,⟨(R u28 Z1398 28),(R Z7793 u44 44),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2699,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z551,Z6739,Z551,Z551⟩,Z1879,(R u63 (R u57 Z3029 57) 63),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z7006,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2187 u110 110) u122 122),Z3656,Z5366⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7519 u82 82),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u79 Z2440 79),(R (R Z4429 u32 32) u96 96),Z5579⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5768,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z7829 u44 44),Z1487,Z1487⟩,Z2758,Z4971⟩,⟨⟨Z594,(R (R Z6802 u44 44) u82 82),Z594,Z594⟩,Z1951,(R u63 Z3231 63),Z5175⟩,⟨⟨Z938,(R Z7172 u52 52),Z938,Z938⟩,Z2238,Z3778,Z5401⟩,⟨⟨Z1198,(R (R Z7566 u52 52) u82 82),Z1198,Z1198⟩,(R u57 Z2509 57),(R (R Z4755 u32 32) u96 96),(R (R Z5613 u32 32) u96 96)⟩⟩,⟨⟨⟨Z460,Z5796,Z460,Z460⟩,(R u65 Z1701 65),(R (R (R Z2876 u87 87) u103 103) u127 127),Z5009⟩,⟨⟨(R Z650 u69 69),Z6858,(R Z650 u69 69),(R Z650 u69 69)⟩,Z2044,Z3378,Z5266⟩,⟨⟨(R u28 Z978 28),(R Z7292 u52 52),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2292 u100 100),Z3828,(R (R Z5440 u32 32) u96 96)⟩,⟨⟨(R u121 Z1274 121),(R Z7665 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2570,(R (R Z4830 u32 32) u96 96),(R (R Z5632 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1378,Z7775,Z1378,Z1378⟩,Z2647,Z4892⟩,⟨⟨(R u79 Z520 79),Z5847,(R u79 Z520 79),(R u79 Z520 79)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5043⟩,⟨⟨(R u79 Z754 79),Z6929,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u121 Z2128 121),Z3568,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨Z1056,(R (R Z7484 u44 44) u52 52),Z1056,Z1056⟩,(R u62 (R u46 Z2367 46) 62),Z3883,(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z5754,Z293,Z293⟩,⟨(R u28 Z1408 28),(R Z7806 u52 52),(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2707,Z4950⟩,⟨⟨(R u28 Z558 28),Z6759,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1914,(R u121 Z3046 121),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),Z7028,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2207,Z3713,Z5376⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z7535 u44 44) u82 82),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R (R Z2479 u44 44) u64 64),(R (R Z4441 u32 32) u96 96),(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5772,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7840 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R Z598 u92 92),(R Z6814 u44 44),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1971 u110 110) u118 118),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z952,(R Z7200 u52 52),Z952,Z952⟩,Z2269,Z3784,Z5413⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z7608 u44 44),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R u57 Z2518 57),Z4797,(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨Z470,Z5809,Z470,Z470⟩,Z1712,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5014⟩,⟨⟨Z683,(R Z6867 u52 52),Z683,Z683⟩,(R (R Z2077 u100 100) u103 103),Z3418,Z5275⟩,⟨⟨(R u28 Z987 28),Z7365,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u46 Z2296 46),Z3835,Z5456⟩,⟨⟨(R u121 Z1280 121),(R (R Z7683 u44 44) u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4834 u32 32) u96 96),(R (R Z5636 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24620 ok24620)
