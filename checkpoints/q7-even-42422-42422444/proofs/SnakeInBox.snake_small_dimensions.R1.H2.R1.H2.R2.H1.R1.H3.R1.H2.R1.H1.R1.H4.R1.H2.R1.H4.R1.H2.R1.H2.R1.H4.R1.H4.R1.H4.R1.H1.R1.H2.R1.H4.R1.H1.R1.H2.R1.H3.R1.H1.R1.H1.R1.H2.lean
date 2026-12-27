import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32450 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 8560054936911655288840) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 10470088732) (lf 1155211) (lf 1155211)) (node (lf 1026915284114751620) (lf 9150395803058917769260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097415308) (lf 136347495776346) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 876623) (lf 6125012668180596998164) (lf 876623) (lf 876623))) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 136351522422836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068487) (lf 1130507970007253012) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315284712) (lf 7453277329477995986980) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48930482233353) (lf 7822122132363240767512) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584834534455803985946) (lf 14227816532) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832804045) (lf 1130525563669954602) (lf 14832804045) (lf 14832804045)) (lf 3490077))) (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 10469720092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564253833) (lf 1008922871206723668) (lf 14564253833) (lf 14564253833)) (node (lf 7584161895) (lf 5534689831825006821388) (lf 7584161895) (lf 7584161895))) (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 401447) (lf 7822338316140471222316) (lf 401447) (lf 401447)) (node (lf 53331750412365) (lf 1117018059967381604) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011597586608) (lf 8560262109091584475156) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 99516339626131) (lf 16643981323) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 8855392017465150701620) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 1130522263792844822) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 8191327237512327004198) (lf 1941725) (lf 1941725))) (node (node (lf 972865490711134344) (lf 8486313005409049673752) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341791) (lf 15435874394) (lf 4228341791) (lf 4228341791)) (node (lf 122609909481630) (lf 1130512371275055172) (lf 122609909481630) (lf 122609909481630)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 15100813465) (lf 9150503880653881835548) (lf 15100813465) (lf 15100813465)) (node (lf 58829979607107) (lf 1080980466318524500) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081641) (lf 7453160222693544607756) (lf 16712081641) (lf 16712081641))) (node (node (lf 1302667) (lf 963869282075574283) (lf 1302667) (lf 1302667)) (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 882787995705966614) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 117656804606038) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 8486511179185817124916) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 1130493677161185312) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 8560289168072744091736) (lf 3227907) (lf 3227907))) (node (node (lf 711654513434574986) (lf 8855355973274968883224) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 16107044970) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 5534689829625983565832) (lf 1859683) (lf 1859683)) (lf 3293511))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 9150593952646429409308) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1035945569153761366) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8560027917512914272268) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957257) (lf 12483387450) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 1035922479409578028) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1130494775330652172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991351) (lf 8191210137324945391642) (lf 991351) (lf 991351))) (node (node (lf 963857191810515078) (lf 136348502523994) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134152566751396) (lf 123157785346106) (lf 134152566751396) (lf 134152566751396)) (node (lf 12765561280206010400794) (lf 1130525563267301412) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244303)) (node (node (lf 88521223397517) (lf 1080947480969560088) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868503918561476612) (lf 8412670172889455689804) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307766132933) (lf 8560009900915381501960) (lf 130307766132933) (lf 130307766132933)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 98966515908636) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1035940071595622476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 7453367386077380771848) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 85769020735499) (lf 1155085) (lf 1155085)) (node (lf 6912598055) (lf 117659287601196) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 8855464099248444571744) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 918833286070501428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191327264458147414166) (lf 137998642053140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 8191264186018032074788) (lf 2056379) (lf 2056379))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 14227947604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 10625473221738958618640) (lf 10469851164) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637979273) (lf 1117009263874228308) (lf 15637979273) (lf 15637979273)) (node (lf 8121032805) (lf 6124985642184786214924) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980775231620) (lf 94567328989228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 860199) (lf 8412634126500250615852) (lf 860199) (lf 860199)) (node (lf 12396644407632502292496) (lf 9150666050922397696102) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 8191048005539336503318) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 102263910383674) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 8412679166894570913844) (lf 12819226791) (lf 12819226791)) (node (lf 12691900403601495457816) (lf 1130494776270176282) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 778303) (lf 8191264189316566958122) (lf 778303) (lf 778303))) (node (node (lf 32437539397651) (lf 102264782405656) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015844126878) (lf 125359358771296) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332287299617) (lf 138001997496390) (lf 53332287299617) (lf 53332287299617)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1035945568885227606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181459531) (lf 6125012663782550487052) (lf 7181459531) (lf 7181459531))) (node (node (lf 1433735) (lf 1008905281906409524) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 94565114265644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 963886882651390098) (lf 1130496974085505032) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859763) (lf 999881586957221910) (lf 1859763) (lf 1859763))) (node (node (lf 47830836371475) (lf 1035945568885194763) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026649) (lf 1130507970812559392) (lf 136903762026649) (lf 136903762026649)) (lf 3482023)) (node (node (lf 1286173) (lf 8265096191712208519192) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 918836585679126586) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 8191020976244990836744) (lf 15504023779) (lf 15504023779)) (lf 3293515))) (node (node (node (lf 1368199) (lf 810731505138958360) (lf 1368199) (lf 1368199)) (node (lf 6778363941) (lf 9150620974244193681436) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939109294114947084) (lf 1117010363385987158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 7231889365801174908940) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 14228185172) (lf 9731940489) (lf 9731940489)) (node (lf 90673421184014633310388236) (lf 1116987273641803820) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761367) (lf 1130511268005314572) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 6494001599448057430048) (lf 974935) (lf 974935))) (node (node (lf 1677910037) (lf 123152416636939) (lf 1677910037) (lf 1677910037)) (node (lf 434201) (lf 131953878499386) (lf 434201) (lf 434201)) (node (lf 6241869909) (lf 1130512369261789222) (lf 6241869909) (lf 6241869909)) (lf 3178773)) (node (node (lf 121506572230797) (lf 8855446045267516456984) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311491) (lf 963882476483821644) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 8191093033839028895752) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 8264952078723155656732) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 1117004865827848268) (lf 15503843527) (lf 15503843527)) (node (lf 9076843046387410583718) (lf 7969885227341442498568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 42334217674757) (lf 11543085067) (lf 42334217674757) (lf 42334217674757)) (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647243) (lf 9150621011627589025888) (lf 647243) (lf 647243)) (node (lf 62129454063665) (lf 6494001592850987663380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 1106026) (lf 29139004497941) (lf 29139004497941)) (node (lf 401455) (lf 918833287144243252) (lf 401455) (lf 401455)) (node (lf 9076798001593970114710) (lf 1130493676490096662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 7231916401692590342182) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 119307280507017) (lf 8264916047727113371672) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 123159664394326) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 1130531061630828592) (lf 6376087639) (lf 6376087639)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 15100813471) (lf 837755299711893532) (lf 15100813471) (lf 15100813471)) (node (lf 127556637982856) (lf 8855446078252865290324) (lf 127556637982856) (lf 127556637982856)) (node (lf 136904835916005) (lf 7231790286609372577804) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 1116987273641295883) (lf 647199) (lf 647199)) (node (lf 7046832165) (lf 9150503889449974857772) (lf 7046832165) (lf 7046832165)) (node (lf 12396716473473078755344) (lf 137999850315814) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056437) (lf 7969741119849947774998) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 112159515033676) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 9150548929844295155764) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441764505) (lf 1130507970409906202) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105593) (lf 8191327243009885143088) (lf 2105593) (lf 2105593))) (node (node (lf 50031738707987) (lf 10201284632) (lf 50031738707987) (lf 50031738707987)) (node (lf 12752126112) (lf 136354475212896) (lf 12752126112) (lf 12752126112)) (node (lf 12986944727638820388896) (lf 1130525565817438282) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 8486466129995403804700) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532298) (lf 8412724221582542372950) (lf 113263389532298) (lf 113263389532298)) (node (lf 1941613) (lf 6051252709085342334988) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 98965107064884) (lf 1695919) (lf 1695919)) (node (lf 783720904639398026) (lf 8486511174787770613804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726248130400632900) (lf 137997836746760) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 6051252716781923729434) (lf 958565) (lf 958565))) (node (node (lf 10256777031044749778950) (lf 123154362794074) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 137999447359520) (lf 16711884953) (lf 16711884953)) (lf 3227913)) (node (node (lf 15944730714125) (lf 9150539907251877609496) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1026922976736215098) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7969669054559328321544) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 10268778629) (lf 963853892201398296) (lf 10268778629) (lf 10268778629)) (node (lf 125905692565667) (lf 7527082324569524437036) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1080987063388209242) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 7453277316283856453644) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 14362001419) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130525561656688652) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 8191264183819008819232) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910025) (lf 1080989262411497483) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 13690945612) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1130525563401519142) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 990879889489084556) (lf 1035911484293300248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369674949) (lf 963882477557563468) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041038983332) (lf 7305658325498614562824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 9150395794262824747036) (lf 14966579355) (lf 14966579355)) (node (lf 14564253893) (lf 8412679184486756958292) (lf 14564253893) (lf 14564253893)) (node (lf 62129454243941) (lf 999873890375827464) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288653861) (lf 8486340038001930223660) (lf 3288653861) (lf 3288653861)) (node (lf 13893198023) (lf 1035953265735155812) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011597586608) (lf 882786896194338836) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 83417800140907063963435012) (lf 16107044875) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 954862083089530932) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603545) (lf 1130507970141470742) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105589) (lf 8560081975002093977638) (lf 2105589) (lf 2105589))) (node (node (lf 119307817394313) (lf 7822230218754297856024) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094074909) (lf 131955757547606) (lf 4094074909) (lf 4094074909)) (node (lf 1008928926440472734) (lf 138001460625470) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938193) (lf 7896125283639350624284) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7969660049559096819724) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187975) (lf 918833285130780683) (lf 1187975) (lf 1187975)) (node (lf 401417) (lf 954857686116761644) (lf 401417) (lf 401417)) (node (lf 6107619411) (lf 138003608412254) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 855766397941694486) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 1008922873824018516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 98963160776756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 137999044706330) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 999910174259544138) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 10201415704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17181311136) (lf 136354743648356) (lf 17181311136) (lf 17181311136)) (node (lf 9445746397716005191840) (lf 5460866824533992112136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 8412724189696705167388) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 9150593984532266614870) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 7231862344203410636812) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 1080962874132037643) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1130485979237498892) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 7969741122048971030554) (lf 2007269) (lf 2007269))) (node (node (lf 711652314142883974) (lf 7114276875) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074901) (lf 9150666023434607001652) (lf 4094074901) (lf 4094074901)) (node (lf 50033349713947) (lf 1130500274499485732) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 963853890255241240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1116994970223198266) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 7969687068957837836296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260753))) (node (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 8412526040109193527340) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 126450951569498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584178255) (lf 5903633724897170210836) (lf 7584178255) (lf 7584178255))) (node (node (lf 1812111379) (lf 1138778) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 125356405981236) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 1130493676355878932) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 8191102056431446442020) (lf 8121032793) (lf 8121032793))) (node (node (lf 1677893641) (lf 136347495776263) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 13691076684) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1130512369530224682) (lf 6241755165) (lf 6241755165)) (lf 3195163)) (node (node (lf 2214846491) (lf 6641602571436743295004) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1117004865827717196) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8191102041038283653128) (lf 57731273252903) (lf 57731273252903)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 774704904928591900) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 1026932872340865100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805324288167) (lf 7453277314084833198088) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 1026919682161262724) (lf 102266124582956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 1117024657037197402) (lf 1695823) (lf 1695823)) (node (lf 876591) (lf 7969687075554907602964) (lf 876591) (lf 876591))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 8486340042399976734772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976533143) (lf 1130511268542185492) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315284696) (lf 7305793448880598712356) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5972959257) (lf 8412417942723020161048) (lf 5972959257) (lf 5972959257)) (node (lf 11584825526706189451290) (lf 123159530176596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832803997) (lf 1130507971886301232) (lf 14832803997) (lf 14832803997)) (lf 3522845))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 1035944469373599828) (lf 15637995657) (lf 15637995657)) (node (lf 8121032807) (lf 5682263784414951669772) (lf 8121032807) (lf 8121032807))) (node (node (lf 7526974222789667537028) (lf 1008900883859898412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288653833) (lf 7896125292435443646508) (lf 3288653833) (lf 3288653833)) (node (lf 62128917192781) (lf 9150666049822886068324) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 5903651740395191353366) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 16644137080) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 9150539922645040398388) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 1130525562327777302) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058959936815324) (lf 8560289140584953397286) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 972865490711117960) (lf 810731502924365848) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1432179320012783646) (lf 868442) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1843297) (lf 1130514570298343492) (lf 1843297) (lf 1843297)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 15100813457) (lf 954848888949997596) (lf 15100813457) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 1117009263874359380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 675616915288408076) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433739) (lf 98962086723595) (lf 1433739) (lf 1433739)) (node (lf 58826892337187) (lf 963864885371519020) (lf 58826892337187) (lf 58826892337187)) (node (lf 14295916691) (lf 1130491476527284232) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 8191246163922941165590) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 1008923973335646294) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 1008905279691817012) (lf 3959840803) (lf 3959840803)) (node (lf 123709622493337) (lf 1130494776672829472) (lf 123709622493337) (lf 123709622493337)) (lf 3252619)) (node (node (lf 837756402579759242) (lf 9150503878454858579992) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5570617411) (lf 16643981418) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 5903624711100845686792) (lf 6913040483) (lf 6913040483)) (lf 3342663))) (node (node (node (lf 581639) (lf 1138695) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 51132727140421) (lf 8855473100950141190230) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 6494001588452941152268) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 13691314252) (lf 3288604689) (lf 3288604689)) (node (lf 33538124898317) (lf 8855473077860397006892) (lf 33538124898317) (lf 33538124898317)) (node (lf 9002984002601856041108) (lf 1130496974353940492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 7969885237237047148570) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 1026943867054456843) (lf 1253401) (lf 1253401)) (node (lf 134152566751380) (lf 125356808634426) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765570287405265141786) (lf 1130496976098770982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260687)) (node (node (lf 121506840682651) (lf 1116976278525394968) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295802051) (lf 8486457149184428113996) (lf 14295802051) (lf 14295802051)) (node (lf 130307766132901) (lf 6125057697579801018376) (lf 130307766132901) (lf 130307766132901)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3391845) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 7527082315773431414812) (lf 6375858207) (lf 6375858207)) (node (lf 14430036163) (lf 8855473095452583051340) (lf 14430036163) (lf 14430036163)) (node (lf 1108013067185963206) (lf 882780299124572168) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 24740957921293) (lf 1116978478823964700) (lf 24740957921293) (lf 24740957921293)) (node (lf 10847144907794593103878) (lf 11543461932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 663631) (lf 9150612004428334268512) (lf 663631) (lf 663631)) (node (lf 7584194641) (lf 7305649324896429572116) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 1130525562193559572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 893021) (lf 999889283538616356) (lf 893021) (lf 893021))) (node (node (lf 119307280507029) (lf 7527046284777389129752) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004372998078618) (lf 131955623329876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 138000521101360) (lf 53332690034775) (lf 53332690034775)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 131951865233436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638143113) (lf 8412724220483030745172) (lf 15638143113) (lf 15638143113)) (node (lf 8121098345) (lf 6272559594774731063308) (lf 8121098345) (lf 8121098345))) (node (node (lf 253969) (lf 1080958476085461003) (lf 253969) (lf 253969)) (node (lf 7046750217) (lf 8486421102795223040044) (lf 7046750217) (lf 7046750217)) (node (lf 12396716465226540220432) (lf 1117024657037197418) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987))) (node (node (lf 117108525703317) (lf 1008918475777507404) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 8486466143189543338036) (lf 1450033) (lf 1450033)) (node (lf 123709622509781) (lf 765696606900404250) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014640521278) (lf 999892582073499690) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50029725442067) (lf 112160387203096) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819243169) (lf 126458870415456) (lf 12819243169) (lf 12819243169)) (node (lf 12986944728738600517712) (lf 1130525565549002822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 954848890023739420) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 117654858448982) (lf 113263389532354) (lf 113263389532354)) (node (lf 7181459499) (lf 6272586616372495335436) (lf 7181459499) (lf 7181459499))) (node (node (lf 1695879) (lf 1026919677798285323) (lf 1695879) (lf 1695879)) (node (lf 90068884532267570048622602) (lf 1080958476085837868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 1130507969201946632) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 8191327228716233981974) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 117654858416139) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 1026919678201331764) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 1130511269347491872) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 18143888236565) (lf 8412670144302153367576) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1035930175722438714) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635)) (lf 3375437))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (node (lf 6778429477) (lf 1080949679992946716) (lf 6778429477) (lf 6778429477)) (node (lf 100344827939107644646129676) (lf 9150666042126304673878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 7453250294686092181516) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 14227767307) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238057828838834188) (lf 9150666019036560490540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721031) (lf 1130512367516958732) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 8191102054232423186464) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768329) (lf 1080987063388209163) (lf 18143619768329) (lf 18143619768329)) (node (lf 991285) (lf 136351925076026) (lf 991285) (lf 991285)) (node (lf 6241869901) (lf 1130514568285077542) (lf 6241869901) (lf 6241869901)) (lf 3195157)) (node (node (lf 88521223348365) (lf 9150593950447406153752) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 8265105227498765598796) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 8560027915313891016712) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 8412526031313100505116) (lf 14966595743) (lf 14966595743)) (node (lf 15503909063) (lf 9150666036628746534988) (lf 15503909063) (lf 15503909063)) (node (lf 1108013067185733798) (lf 8191246156226359771144) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 42334217805837) (lf 11543863340) (lf 42334217805837) (lf 42334217805837)) (node (lf 126455045701766) (lf 11543593004) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989319) (lf 1080987063388291168) (lf 6375989319) (lf 6375989319)) (node (lf 13577312604388730732592) (lf 8191102047635353419796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190542357) (lf 868363) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 8855355988668131672116) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1130494776001740822) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 7453277330577507614758) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094124077) (lf 125358687682646) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 1130511271360757822) (lf 123710025162959) (lf 123710025162959)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 10805813401) (lf 8855274910680699322396) (lf 10805813401) (lf 10805813401)) (node (lf 1044953874094915720) (lf 9150593983432754987092) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638257893) (lf 7305577262904345001996) (lf 15638257893) (lf 15638257893))) (node (node (lf 647215) (lf 12080701492) (lf 647215) (lf 647215)) (node (lf 303113) (lf 8265096202707324796972) (lf 303113) (lf 303113)) (node (lf 1728595) (lf 138000118751274) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 8191102048734865047574) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 1080976068271767563) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 1008905279020679220) (lf 16174686383) (lf 16174686383)) (node (lf 15101272279) (lf 1130511268944838682) (lf 15101272279) (lf 15101272279)) (node (lf 17248952545) (lf 999906875724660804) (lf 17248952545) (lf 17248952545))) (node (node (lf 85231410240267290920763402) (lf 123155503644696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17181425840) (lf 126459138850916) (lf 17181425840) (lf 17181425840)) (node (lf 123710025179297) (lf 1130531063375659082) (lf 123710025179297) (lf 123710025179297)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 1035913683048022044) (lf 11476967587) (lf 11476967587)) (node (lf 112163810721930) (lf 8486511197877514797142) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584194667) (lf 6125039685380314759180) (lf 7584194667) (lf 7584194667))) (node (node (lf 7600842271574581133446) (lf 98963160465419) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 837765199746654346) (lf 1008900881645305900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102762974726248130400632852) (lf 1130525561388253192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 6125039693076896153626) (lf 958549) (lf 958549))) (node (node (lf 10256777031044682629126) (lf 126452897726554) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187621) (lf 9150620987438333214772) (lf 3557187621) (lf 3557187621)) (node (lf 9150593986187843240088) (lf 1130525562998865952) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260681)) (node (node (lf 33537051025429) (lf 8265105198911463276568) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161633475) (lf 1035930175990972474) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 10268844169) (lf 1035911486239457304) (lf 10268844169) (lf 10268844169)) (node (lf 125906229436579) (lf 7822230229749414133804) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871693) (lf 1117015860944044122) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994217999302828) (lf 891789697402585100) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879587985) (lf 14362435670) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1130485979774369812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136356019618006) (lf 8560262115688654241824) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 48929945346057) (lf 1080989264223535204) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638710399003) (lf 123158993305676) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321693) (lf 1130531060959739942) (lf 6510321693) (lf 6510321693)) (lf 3293463)) (node (node (lf 990878240020267148) (lf 1080947480969691160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295801989) (lf 1008918473160212556) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 7453232278088559411208) (lf 1892455) (lf 1892455)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 102265050841116) (lf 12819095703) (lf 12819095703)) (node (lf 15637995717) (lf 963886875604074580) (lf 15637995717) (lf 15637995717)) (node (lf 66527500755045) (lf 8191327221019652587528) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 963864884028997643) (lf 112710479126669) (lf 112710479126669)) (node (lf 319525) (lf 837764095804915756) (lf 319525) (lf 319525)) (node (lf 14966972619) (lf 8855473108646722584676) (lf 14966972619) (lf 14966972619)) (node (lf 132506990739632) (lf 909808493958610964) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 83418980732527781374738436) (lf 16107266160) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 385063) (lf 8412670159695316156468) (lf 385063) (lf 385063)) (node (lf 66526963769431) (lf 1130512368188047382) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105581) (lf 7453376409769309945894) (lf 2105581) (lf 2105581))) (node (node (lf 720660063086346376) (lf 7896017195049270280216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094009373) (lf 136353804124246) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340830) (lf 1130522266477199422) (lf 123160269340830) (lf 123160269340830)) (lf 3375405))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 15100813469) (lf 918820091930968092) (lf 15100813469) (lf 15100813469)) (node (lf 50032947060803) (lf 1035944469642133588) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905372803301) (lf 8191020978444014092300) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302673) (lf 954862086109429812) (lf 1302673) (lf 1302673)) (node (lf 860209) (lf 8855392013067104190508) (lf 860209) (lf 860209)) (node (lf 6107586627) (lf 1130480481410842632) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 7969849206241004863510) (lf 2023651) (lf 2023651))) (node (node (lf 6641530511650192507012) (lf 116555346771979) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 1080962874132348980) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 1130522264061280282) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 8191327257303536304202) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 15435907174) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 7231754255613330292744) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 8486511165991677591580) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140427) (lf 1026938369899003990) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194661) (lf 7453223273088327909388) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350187) (lf 1026915280154820652) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 8191102050933888303130) (lf 2007253) (lf 2007253))) (node (node (lf 7895918115861830975622) (lf 9329000538) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557072917) (lf 112162668904506) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287955625001034) (lf 1130507971080994852) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260685)) (node (node (lf 85837127663780156267462668) (lf 8855401009271242670104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042021443) (lf 7896161338824648720460) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678058756990325784612) (lf 6125039683181291503624) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342673))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 8486313016404165951532) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062962225558880396) (lf 1080990361923141722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 925799) (lf 7969669061156398088212) (lf 925799) (lf 925799))) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577765) (lf 126455917625396) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881943) (lf 1130494775867523092) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 8560036937906308562980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48929945329673) (lf 136348502524010) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 131955086458956) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1130514568553513002) (lf 15101305045) (lf 15101305045)) (lf 3244315)) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 8486511192379956658252) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024071) (lf 8560036922513145774088) (lf 6913024071) (lf 6913024071)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 8855211860285916020764) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 8855464088253328293964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608413863) (lf 8191147077034557440008) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1400971) (lf 918820094950866972) (lf 1400971) (lf 1400971)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 843855) (lf 6051252713483388846100) (lf 843855) (lf 843855))) (node (node (lf 10403111059) (lf 15301640203) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 7822338320538517733428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653068439) (lf 1130512368053829652) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933528) (lf 882795692287361060) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5972893705) (lf 702645111867277336) (lf 5972893705) (lf 5972893705)) (node (lf 105015911276715) (lf 125358553464916) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 1130511270421233712) (lf 14832738461) (lf 14832738461)) (lf 3178785))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638143173) (lf 116555346821204) (lf 15638143173) (lf 15638143173)) (node (lf 66528037642341) (lf 5903624713299868942348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 1026915279751708683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7046832167) (lf 918828888023990316) (lf 7046832167) (lf 7046832167)) (node (lf 53331750395921) (lf 1080990361923174502) (lf 53331750395921) (lf 53331750395921)) (node (lf 974931) (lf 6272586621870053474326) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 102263910252602) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 963869282344288308) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 1130491477735243802) (lf 66526426865689) (lf 66526426865689)) (node (lf 974943) (lf 909820588586516522) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 8855247886883911794712) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 16107044954) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 1130525565414785092) (lf 53332690018385) (lf 53332690018385)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 8264866511433774596240) (lf 8265096193911231774748) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 99740291179273090748661770) (lf 9150666041026793046100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 7969669056758351577100) (lf 7315742795) (lf 7315742795))) (node (node (lf 1695883) (lf 1008905281637974068) (lf 1695883) (lf 1695883)) (node (lf 58827831877675) (lf 1026915279752085548) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130493675550572552) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 909809593470238742) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309060) (lf 1008923970718318603) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959840787) (lf 8855446060660679245876) (lf 3959840787) (lf 3959840787)) (node (lf 16711885013) (lf 1130496975696117792) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 837755303000948874) (lf 7896161310237346398232) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5570650179) (lf 136355548954736) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 666607517010395144) (lf 7181475939) (lf 7181475939)) (lf 3195211))) (node (node (node (lf 1122439) (lf 774702701744422923) (lf 1122439) (lf 1122439)) (node (lf 6778298403) (lf 1035913683316555804) (lf 6778298403) (lf 6778298403)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 13691347020) (lf 5436088337) (lf 5436088337)) (node (lf 33538124849165) (lf 9150620983040286703660) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002017000365523092) (lf 1130500272888872972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 7969903251635556663322) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 1035951068658057312) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 126456320278586) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 1130500274633703462) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 86322065875085) (lf 8412724187497681911832) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543875) (lf 954875278302806092) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 6493992579054663139336) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 7822230220953321111580) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 9150621000632472748108) (lf 15503777987) (lf 15503777987)) (node (lf 1108013067185963174) (lf 7453376393276635529224) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 42334217707533) (lf 810742494416699403) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338427555) (lf 123156845821996) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 1035951066711900256) (lf 5302214727) (lf 5302214727)) (node (lf 7584161873) (lf 738671708118220820) (lf 7584161873) (lf 7584161873))) (node (node (lf 7748434236364146507923) (lf 15436177510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 9076770979996205891734) (lf 1130488178931875862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 892989) (lf 6494019617145101828134) (lf 892989) (lf 892989))) (node (node (lf 88520954929289) (lf 7895981166252251250712) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998013082) (lf 136353669906516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338139) (lf 1130522265537675312) (lf 6510338139) (lf 6510338139)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 10625756950164884619280) (lf 136349911810076) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127557845958852) (lf 8486511196778003169364) (lf 127557845958852) (lf 127557845958852)) (node (lf 13282196226605860044900) (lf 6493920523659648335884) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 647185) (lf 1080958477897957420) (lf 647185) (lf 647185)) (node (lf 401445) (lf 918828889097732140) (lf 401445) (lf 401445)) (node (lf 101553901350691461298487312) (lf 137998105485324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13651122103079349665842) (lf 8191075027137100775446) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 99516071190661) (lf 1026932871938015243) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703085) (lf 963869283418030132) (lf 7583703085) (lf 7583703085)) (node (lf 14564384981) (lf 1130496975293464602) (lf 14564384981) (lf 14564384981)) (node (lf 17249018097) (lf 7969885249331675054128) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248542897) (lf 15033253984) (lf 17248542897) (lf 17248542897)) (node (lf 12986944728738600517664) (lf 138002265931850) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211583))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 3422904355) (lf 8855392004271011168284) (lf 3422904355) (lf 3422904355)) (node (lf 927853687049044106) (lf 1080981565830021206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181262891) (lf 7453178237092054122508) (lf 7181262891) (lf 7181262891))) (node (node (lf 1433759) (lf 1026919680415924276) (lf 1433759) (lf 1433759)) (node (lf 90068884532267569981440010) (lf 1116987273641672748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 1130512367248523272) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 8560262110191096102934) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 1080981567373705302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 9150611980239078457396) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 1130512368859136032) (lf 15101272217) (lf 15101272217)) (lf 3383707)) (node (node (lf 18143888236557) (lf 954846691000483864) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 102261695660090) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (lf 3391821))) (node (node (node (lf 1122313) (lf 10200743947) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 1116978477548781596) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114897932) (lf 1035951066443415642) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 765688907835981836) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 14228217940) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307602444) (lf 102266661453876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 7453250305681208459296) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 1117015861950873696) (lf 2214797335) (lf 2214797335)) (node (lf 8120606745) (lf 116561923440716) (lf 8120606745) (lf 8120606745)) (node (lf 6241869853) (lf 137999850012710) (lf 6241869853) (lf 6241869853)) (lf 3162391)) (node (node (lf 720662262378037388) (lf 1026904285038542872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 8412679180088710447180) (lf 14295867589) (lf 14295867589)) (node (lf 9003056068993060733092) (lf 6272640657369000624136) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 8486313007608072929308) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 963886874530332756) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108012517094375590) (lf 909801896888844296) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 80999653353768227677749252) (lf 918828887084204043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 126455515504774) (lf 131952938975276) (lf 126455515504774) (lf 126455515504774)) (node (lf 647239) (lf 1117015860944126048) (lf 647239) (lf 647239)) (node (lf 132507057856689) (lf 7453250299084138692628) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801155093) (lf 1138794) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 9150503893848021368884) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348821) (lf 1130496975025029142) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056429) (lf 792724799251415078) (lf 2056429) (lf 2056429))) (node (node (lf 119307817394325) (lf 774702705905336344) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094124061) (lf 126458199326806) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 1130512370872401982) (lf 123710025162911) (lf 123710025162911)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 9150422815860589019164) (lf 123705863938201) (lf 123705863938201)) (node (lf 127557845958792) (lf 8486529211176512684116) (lf 127557845958792) (lf 127557845958792)) (node (lf 136905372803303) (lf 7453151215494289850380) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723245044590002182) (lf 12080021515) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 860197) (lf 8412670155297269645356) (lf 860197) (lf 860197)) (node (lf 5839167571) (lf 138001460928574) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7010555464011580047382) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 1117004866834595916) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686381) (lf 1026919677798596660) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930391) (lf 1130512368456482842) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105585) (lf 972886377069412422) (lf 2105585) (lf 2105585))) (node (node (lf 85232590831888008332066826) (lf 125354526933016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17181425824) (lf 15301689444) (lf 17181425824) (lf 17181425824)) (node (lf 1153045214564942040) (lf 138003608223824) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 85769021243420) (lf 12013838499) (lf 12013838499)) (node (lf 113263322349706) (lf 1008923971389489238) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315742821) (lf 6272613637970259607564) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 98965375500340) (lf 1187857) (lf 1187857)) (node (lf 837764100167843978) (lf 8855446056262632734764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726246480931749908) (lf 1103463281961631756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958517) (lf 7969714100451206758426) (lf 958517) (lf 958517))) (node (node (lf 118207768879251) (lf 126453166162010) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187605) (lf 1080962874132480052) (lf 3557187605) (lf 3557187605)) (node (lf 51133398212635) (lf 1130494776941264932) (lf 51133398212635) (lf 51133398212635)) (lf 3178765)) (node (node (lf 18143888187405) (lf 8412679151501408124952) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 8855473085556978401338) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 8559964864919107715080) (lf 57731139264581) (lf 57731139264581)) (lf 3211601))) (node (node (node (lf 684626317392527492) (lf 83569997447179) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 99517413499013) (lf 810742496966901804) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 125351439925338) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584178279) (lf 8191264172823892541452) (lf 7584178279) (lf 7584178279))) (node (node (lf 1204243) (lf 1106010) (lf 1204243) (lf 1204243)) (node (lf 130303739125925) (lf 12080332852) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151126) (lf 1130488178797658132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 6494001601647080685604) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 131948912394251) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 125358016593996) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 1130500274902138922) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 990879889489035404) (lf 1116976278525526040) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543813) (lf 1035940071327088716) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 747672310303211528) (lf 7047274567) (lf 7047274567)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 13356277897) (lf 8855401042256591503444) (lf 13356277897) (lf 13356277897)) (node (lf 7047274597) (lf 8560262102494514708488) (lf 7047274597) (lf 7047274597))) (node (node (lf 112710479093893) (lf 94564040146955) (lf 112710479093893) (lf 112710479093893)) (node (lf 2617548809) (lf 8855274919476792344620) (lf 2617548809) (lf 2617548809)) (node (lf 14966972615) (lf 9150621013826612281444) (lf 14966972615) (lf 14966972615)) (node (lf 140753663525040) (lf 8191264177221939052564) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 86321931657363) (lf 16643981319) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 8486457135990288580660) (lf 516143) (lf 516143)) (node (lf 53332287348761) (lf 1130514567211335702) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105565) (lf 8191246172719034187814) (lf 2105565) (lf 2105565))) (node (node (lf 972865490711134356) (lf 8264952076524132401176) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 15033172058) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1130525565012131902) (lf 123160269275294) (lf 123160269275294)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 8265060165114212745244) (lf 10805780625) (lf 10805780625)) (node (lf 58829979623499) (lf 8855473099850629562452) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145189) (lf 8559955859918876213260) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433745) (lf 954862082686615563) (lf 1433745) (lf 1433745)) (node (lf 7046832137) (lf 9150539918246993887276) (lf 7046832137) (lf 7046832137)) (node (lf 6107586579) (lf 1130484879457419272) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 7822122132367603810436) (lf 1080980466318344203) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 1116991671688183860) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043033) (lf 999883787524096026) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195139) (lf 8560289160376162697290) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 131956831289446) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 7453115184498247565320) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227975))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 15235080355) (lf 1008892085552283676) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162635) (lf 8855464093750886432854) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 7969732107153134878732) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731785) (lf 1116991672963498036) (lf 2214731785) (lf 2214731785)) (node (lf 59926672416811) (lf 8855464070661142249516) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330671253) (lf 1130491476795719692) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007221) (lf 7453250302382673575962) (lf 2007221) (lf 2007221))) (node (node (lf 963853893275631750) (lf 131948912263179) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025196665124454420) (lf 116560715481146) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765570287955625000986) (lf 1130512369127571492) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162383)) (node (node (lf 85837127663781805736230924) (lf 9150548914451132366872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55531042086981) (lf 954875277229064268) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 7969714090555602108424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375445))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 352267) (lf 352267)) (node (lf 810742502000967812) (lf 810742498040643628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062970472097464460) (lf 1117019159478976602) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 925743) (lf 5903651739295679725588) (lf 925743) (lf 925743))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 12080463924) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 1130496974890811412) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956185305) (lf 7231889378995314442276) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972893717) (lf 136347495776267) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455804051498) (lf 136353133035596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305037) (lf 138000118448170) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1008918473831350348) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 6494019600652427411464) (lf 7986798663) (lf 7986798663)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504854511622) (lf 9150611993433217990732) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 8560081958509419560968) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 963856091224653852) (lf 1663115) (lf 1663115)) (node (lf 1026919682631049348) (lf 116559775957036) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436465223) (lf 1026943867457142880) (lf 5436465223) (lf 5436465223)) (node (lf 13503521123394619293742) (lf 6125039689778361270292) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 12013723795) (lf 15301959780) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 7896125296833490157620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 1130514567077117972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410180968664) (lf 8191237164420267802660) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 88520954929301) (lf 9150287705672744402968) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008927826794610844) (lf 1130512369932877872) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211553))) (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 53328528777233) (lf 126454307012636) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564237449) (lf 1080980466318393428) (lf 14564237449) (lf 14564237449)) (node (lf 7584161893) (lf 6051198665889813790732) (lf 7584161893) (lf 7584161893))) (node (node (lf 7527046286980976582794) (lf 94565113888779) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 319497) (lf 8265060173910305767468) (lf 319497) (lf 319497)) (node (lf 62127843418129) (lf 1117019159479009382) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091))) (node (node (lf 86321931657349) (lf 102261695397895) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 8265105214304626065460) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1130493676758532122) (lf 66526963769369) (lf 66526963769369)) (node (lf 974911) (lf 7969903260431649685546) (lf 974911) (lf 974911))) (node (node (lf 32437673631771) (lf 9150395792063801491480) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 16643981402) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 1130514570432561222) (lf 53332689952801) (lf 53332689952801)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1026938369496268886) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742763) (lf 6051225687487578062860) (lf 7315742763) (lf 7315742763))) (node (node (lf 1302663) (lf 1008905279020367883) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 1035922479141044268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 8191264178321450680342) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 9150593965840568942644) (lf 12550840499) (lf 12550840499)) (node (lf 14564368537) (lf 1130500274231050272) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 837756402512576650) (lf 954846689926742040) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6644392003) (lf 8486421110491804434490) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 7969660047360073564168) (lf 7181492323) (lf 7181492323)) (lf 3244363))) (node (node (node (lf 1237127) (lf 810731504870522904) (lf 1237127) (lf 1237127)) (node (lf 3557138469) (lf 8855473069064303984668) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939109294114947140) (lf 1080981565830152278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 8191102043237306908684) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 14227767303) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651620) (lf 1080958476085968940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9003002018649834291348) (lf 1130507969470382092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974951) (lf 8191327230915257237530) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 123154362876000) (lf 13745439023113) (lf 13745439023113)) (node (lf 134152566636692) (lf 12483117114) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510321755) (lf 1130507971215212582) (lf 6510321755) (lf 6510321755)) (lf 3326223)) (node (node (lf 121506572230805) (lf 1008889886529028120) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 7453223270889304653832) (lf 130307497435301) (lf 130307497435301)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 810733700873879580) (lf 10805829783) (lf 10805829783)) (node (lf 14430101703) (lf 1080976068272013388) (lf 14430101703) (lf 14430101703)) (node (lf 1044962122311188646) (lf 891787498379329544) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 24740957888517) (lf 810742500255236140) (lf 24740957888517) (lf 24740957888517)) (node (lf 95668720124038) (lf 125355869110316) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 7583965233) (lf 8191093040436098662420) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 868359) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 8486421107193269551156) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061472918) (lf 1130491477466808342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 761917) (lf 8560054953404329705510) (lf 761917) (lf 761917))) (node (node (lf 119307817394327) (lf 774702704831594520) (lf 119307817394327) (lf 119307817394327)) (node (lf 1126002723126591642) (lf 14362034262) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338135) (lf 1130525564072607792) (lf 6510338135) (lf 6510338135)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 10805829785) (lf 8486340029205837201436) (lf 10805829785) (lf 10805829785)) (node (lf 118760544960648) (lf 1008922871877861460) (lf 118760544960648) (lf 118760544960648)) (node (lf 132506789404901) (lf 7010429357724455305228) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385035) (lf 1116987274648551468) (lf 385035) (lf 385035)) (node (lf 3288637449) (lf 8855355984270085161004) (lf 3288637449) (lf 3288637449)) (node (lf 12396716473473078771728) (lf 137999716098084) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023669) (lf 8560009908611962896406) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 112157300195339) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 8855401024664405458996) (lf 11879702701) (lf 11879702701)) (node (lf 136903762043093) (lf 1130500273828397082) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018081) (lf 8191246178216592326704) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 117657945423896) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248428193) (lf 131956428636256) (lf 17248428193) (lf 17248428193)) (node (lf 12986944728738600452128) (lf 1130522267282505802) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 6644129827) (lf 9150539909450900865052) (lf 6644129827) (lf 6644129827)) (node (lf 927853687049044106) (lf 1117010363385856086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355929156955920744490) (lf 7969687071156861091852) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695903) (lf 1035926879402246196) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 8412724198492798189612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 1130514566271811592) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 8560289131788860375062) (lf 991349) (lf 991349))) (node (node (lf 10256777027746147745798) (lf 1117010364392734806) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 1035926877456089140) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930329) (lf 1130514567882424352) (lf 136904298930329) (lf 136904298930329)) (lf 3178761)) (node (node (lf 51129505521691) (lf 8855392002071987912728) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235326147) (lf 1080966172667232314) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 675614716265152520) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 9739988966106397196292) (lf 10201686040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793849541) (lf 123152416637018) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 8191120057635816423436) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 137998105182220) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 7969903254934091546656) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233367) (lf 125351439925259) (lf 48930482233367) (lf 48930482233367)) (node (lf 991257) (lf 117661435084876) (lf 991257) (lf 991257)) (node (lf 6510321749) (lf 1130522264866586662) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 990879889489084564) (lf 9150611964845915668504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369609413) (lf 8486466156383682871372) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 6494001586253917896712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 810733701947621404) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 8265105231896812109908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 8560199052099731406856) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 918828891312324652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 140753663525096) (lf 7453367392674450538516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (node (lf 385067) (lf 7896161325630509187124) (lf 385067) (lf 385067)) (node (lf 66526426882133) (lf 1130500273559961622) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 8191147093527231856678) (lf 2056413) (lf 2056413))) (node (node (lf 119307280490633) (lf 98966247473176) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 14362165334) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340878) (lf 1130514569895690302) (lf 123160269340878) (lf 123160269340878)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 7822338307344378200092) (lf 10805813393) (lf 10805813393)) (node (lf 127557845942408) (lf 1026937270387376212) (lf 127557845942408) (lf 127557845942408)) (node (lf 16175145191) (lf 666609716033650700) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187979) (lf 12080734260) (lf 1187979) (lf 1187979)) (node (lf 7046733833) (lf 8486457131592242069548) (lf 7046733833) (lf 7046733833)) (node (lf 6107603027) (lf 138002266234954) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 8191147084731138834454) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 963886877550231636) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 1035926877187555380) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509721) (lf 1130514567479771162) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105569) (lf 999907975236288582) (lf 2105569) (lf 2105569))) (node (node (lf 85232590957989897477251082) (lf 126454038577176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750240481440) (lf 131956697071716) (lf 140750240481440) (lf 140750240481440)) (node (lf 1013431976714764448) (lf 1130531064717836382) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 1116978477548650524) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 8855446079352376918102) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 6272631652368769122316) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 1080962874132037639) (lf 1140957193) (lf 1140957193)) (node (lf 837765199679471754) (lf 9150593961442522431532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102762974726248130400518164) (lf 1130484879725854732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2040053) (lf 6494001596149522546714) (lf 2040053) (lf 2040053))) (node (node (lf 118208171548823) (lf 9060565082) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074917) (lf 1116991671688314932) (lf 4094074917) (lf 4094074917)) (node (lf 52232909840411) (lf 1130496975964553252) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 8486466127796380549144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8338874188302428700867) (lf 1080966172667363386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 7305604282303086018568) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369))) (node (node (node (lf 1138699) (lf 1080947482513244184) (lf 1138699) (lf 1138699)) (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464516) (lf 1117018059967332442) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 925803) (lf 8560199054298754662412) (lf 925803) (lf 925803))) (node (node (lf 1543675923) (lf 737291) (lf 1543675923) (lf 1543675923)) (node (lf 130303739125901) (lf 123157382692916) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610110882003) (lf 1130491477332590612) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147497) (lf 7453232293481722200100) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214797333) (lf 131950724382826) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 126457528238156) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 1130507971483648042) (lf 6241820701) (lf 6241820701)) (lf 3162395)) (node (node (lf 1302559) (lf 9150666008041444212760) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 112157300310092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 7969741112153366380552) (lf 7047274535) (lf 7047274535)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 15638143175) (lf 9150548947436481200212) (lf 15638143175) (lf 15638143175)) (node (lf 66528037642343) (lf 8560289124092278980616) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552966797) (lf 1008900883591462956) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046750245) (lf 9150422824656682041388) (lf 7046750245) (lf 7046750245)) (node (lf 122059683872966) (lf 1080989262411546724) (lf 122059683872966) (lf 122059683872966)) (node (lf 140753663492272) (lf 8191327227616722354196) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 954862084163272756) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 137998776270870) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007277) (lf 8560199068592405823526) (lf 2007277) (lf 2007277))) (node (node (lf 972861642219094152) (lf 8412526029114077249560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341807) (lf 15301640282) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926440472734) (lf 1130531062570352702) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506477))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 123705863905425) (lf 8486421093999130017820) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979639883) (lf 9150621005030519259220) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016101) (lf 7231799293808627335180) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695889) (lf 954862086377865268) (lf 1695889) (lf 1695889)) (node (lf 860169) (lf 963864884297777196) (lf 860169) (lf 860169)) (node (lf 14430150867) (lf 1130485978969063432) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 7453367393773962166294) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309074) (lf 1117009264881107028) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187619) (lf 8412724202890844700724) (lf 3557187619) (lf 3557187619)) (node (lf 15101272277) (lf 1130525562596212762) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 999917870841004112) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 918817892907712536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 136354877866086) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430691488) (lf 630578719991365640) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3260743))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 8855446047466539712540) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 9150611998930776129622) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 8191093036038052151308) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473609) (lf 12483354682) (lf 3288473609) (lf 3288473609)) (node (lf 33538124898341) (lf 9150611975841031946284) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 1130493675819008012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 8191120065332397817882) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 131950724382810) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 99517816152213) (lf 12482986042) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287955624935450) (lf 1130514568150859812) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211535)) (node (node (lf 88521223397525) (lf 83569997987864) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 8265096220299510841420) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 8191075019440519381000) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391829))) (node (node (node (lf 614411) (lf 810733704162213916) (lf 614411) (lf 614411)) (node (lf 1026919682631049378) (lf 8855247897879028072492) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854107422429315212) (lf 131948912394330) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 876647) (lf 6051225691885624573972) (lf 876647) (lf 876647))) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631447) (lf 1130500273425743892) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360920) (lf 7453250307880231714852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214797321) (lf 85772107743256) (lf 2214797321) (lf 2214797321)) (node (lf 11584834534455804051482) (lf 117661971955796) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304989) (lf 1130522265135022122) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 6375612447) (lf 8412490002516081475612) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 8855446073854818779212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 7305676339897124077576) (lf 6912794663) (lf 6912794663)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p32450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e285fc6b10d721c4c381853d0a9e2e5c8578baca14b245438987091a6242941da8369041a26e411981c2a17b216c3f9c84d0fe520f641f883c8ecb1d9405a50bb9a623f9c68c50b9873a0ed285bc7ed100e217a3efc84d0fbd42d638983b4a16711546cb50b185ae35da857c6e90b1e1caa856c4911b2d429e0418709214d42ae10b83a8a1530c7c1d950a785aa0b4c01780cd1fa9429604186b10d8a1c4c3848afd076a0d8c10680ff038d428e38983b29fcf08547f3509f81061c2484f50a181061c2401b803919ce340484fc0ff03ca071280ac0eb2029427642c88571f75426e696864d1a6d40260779008a1330a84694459b8b36330283cc493091e41e284bc2af1aa942560749054a12703fc7f75091817603047f1508fa11e424466b81cb19b542460ea81cd19e9423e67b8d2503a2337280fc1f71a8a07e40fd8d2d1fce3452342d01f00c21d8c3c880b50d0a0a2a846c0e900e9422e6bd8f991af1422612585ff0515421e41b878ea10b345467e8cc92107059c0a55081906e1d4281dc70900ee01ec03e8d291ac6085c81d5073a0e6017c0a684e9045a168c2cb858f1ae141fe3268d6aa0fb05ac114507b8922125483ccd6b1f3235a283bc05f016a408c0a9507381ea03ec839507589d213c42d08d708f4f21643d350739fde34a2838cf991b5141be5e0867b177541b66b585ff1b4d41ae4238756a0d334a469b85ff1f3234d27aec6ad0e223d7441747958eba1e5405a81af05994196832872aa0cf1b3c7dd90658e223d7442b50638da21764404874d8e9a215c39550619b5241646da505f80a6028282ec8470f2d416e11d83b8a0b3127481a50578eba21143aa50558102012405050538e1219dc5e950518e1231ec5ea81ad14cd413e38b8049009607ca3e1c491092a369a3a3c7c3016a1d1c3b347438e8641363b080b4a0970ef4824c0b5080a1d84823c8370f7941163c987fd0f81410e03080631ad141061e08404a07f0f042788408a07b17fc202503b9faa0c9c81cc02f05ad40de0f08d46a06b140c2d0503389221254818cd891f32361a817c64d0782155c2244fe781063f9a816cf991b5540ae07a80fb1fde34b2813c709204d40a61198074a04f08441d450118e2640448005021a04202d2812c8370edd408e3b788370ec140863b1901f9f1e052a800c329200140763268d1ca03701ec03e8d2ca03319fc53d50179a5e080468b5015810207ac7f15013908a1db239dc05f0e753f967f2874e8efb208c3be501184220ee2807c5f30811403606680c71051402e100814a83c307847f85009831a01d2803c713077140160328074a0070c8c800c70907513ffe12982d69ffb21143dc4ffb8ef23fe6423875e9fef038c7f94ff581a6120c7f9c229016a3f943c24ff18e12020c0e1473f87520c8c1dc473b81f602d43ae875f0ec21cec39f87430f0a1de43b7822b036a162c0a64fef842e3f527f6c0fd02b13fae3b888230f211dae423876a850f1c2404282869eff021c7bf47458e8a1e4a40cc84d10313f9e3848fe6850f0c9c169427f84fe00741434fe981063f9e08281c69fcb21143ae4fe380a202827f0c709018e03241d44fdf817602f41d44fdd80d23f6e194882984a20a3a3a4c74910513f6638a86c10d62013402785ee9faf03c419c4fd58e123f4e04181c6932709044c94fd18db60fb42c084de9f9f1b6c29787029f9b096c12e86cc9f4b16147d24fcb8dae151431c86fe8e971d2c4214fc98ae608942d64fc7835a075a7ddc6e10e5516be38885af1f76212a7e2cf8100693f0e2d686d3096a200c3f084d29f8304a436b834706c53efe32086969f7b16ac3ef8fbb909a20027dcc6db097e14c42c1812b09c13ede36d834702620d8a7dac6ef0a723ece3988fb18dae1c0a419c8330d591dfe3bf87e1907e1f827d7c6d70c6a1bb43804fad8fba1fc642c87f09f571fc442c88389f5308ec2df47e990b21fa27d3c70907160e341a682d08f4720fc3d14333866e0ccc0694fa5846e026c0f846b38d821acc7b247b7864a0b4239cc5810cda0fdc23b43e1896e12f41f080150f6e211439c4fa38b563e8641e883f10053e7e36c85e90e42137a12ac25504a60e3a7cec38b071e0214129832705a1043628184fd02193e6e03280f100e90d7e1af8101027511361e8844c9f33021c24c83d108a93e5e36e83609f2b04ec0178282871f1c241c74f93817e033c1224f918f7e3e3e41187709f1b0d1c1b04f8b842616727c4c0c5019600d27c3c65b1f0b1b442ef8f838e22203441f884e9f03095412b86cc9eff126c22a4f7d8dde165a383c7310e0d3dee37687049ef303bc107818d04893dde07e813c9eeb15f42404f738a961c1a7b8c6d70e0d3dbe3dc8f6d908a1f4a287c11f04de00d2226c08709321132284c50f0d7a1422669c7130e2e16fa2cdcccf0aae334a2cbc59b019e165a7b5c4c5098e1b2c35a83611ed309ec139803489ef13fc27b819c9ecf1b0c35a8f658b0a1c8a7b1c56b087a195c7b0c55b1ebf1c443f88f5d90b221227adc83b101721344054f5985ce3d5e388879d105621427aac6c30d6a19c42be87229ea715ac21e85609ea3159c2ae4f4f90b2215a085c10b03813d367a68c310a2e315a7a6c51b0a4230727a5c4c1098600d27a4c54713493d1e12c8325052d3d162b3858b0972156a7a1c6cf0df5) (ReplayFast.packedGroup 6 0x3f66129829d1ac1073e33c820f04361c4c1db849721f6439c0fb80cf018201740e781c31a52440480d8d2d213602d43268f9908aa1d848348fd91a69440687390ed85aa0a7469341cf8cf2083c10d81cf0e5235220e7c49721f607dc02e807b016a073c3ae88450eaa19e410d872900f6033406087091aee0b4c86b82d921da339a87fc7291aed073e87d80c1019e19e410d820f092e07dc02e807b016a1d7c42387790f2e1f140e7845507763e643b088370f7a43fc6a1903d1a9943fe33c820f0182033c10d849703ee017403d80b50ebe211c3bc87970f8a073c22884570eba21143e987291b32169c25441cf80f6125c0fb870921ea1ca46b38787196a365c2ab864d179a0b24223844906ea0dec39281cea1eb1c2487a8d48a1fb19345e650fb8cf2083c87cc0dd01c2354287acd4f06f219342ab8bcc8cf319e41538d12839f199400883c5078e3d740e781b4a1e319e48738709043e087468c8d0d1a260a8c14e8d171a220b5468a837921e219fc5b350f18cf2087468982a31a2e439c686821f1a320a7468882d51a2a0de4878807b0632084c68780dd03ee017487a86c10d721c241668bd30f2e18544238f990ebe347487bc491016943d610e86791a260a8c68b90e71a1a087c68c829d1a220b5468a807b0632084c68780dd03ee033c060805d0c9a1a0468e80b51f3211543b08d1b1fb30eec7ec50f1819a0304384824704960b5c68a50ab892212548554679854e19e283cc64d1aed41ce109821f1a9120c642688310d59409e6ce90271aa540ee1258379200f0b641634d259a7e084c69246798cf2350c1098d71019a409c7edc7291acd19e60fb805d01ba05ac33c821f054e35c483c87af1fb6358c16a8d55856635527edd03b062e02d43ae8761108a20dc3c2876f20e51ebe11190068eb70b64848467982d6037487381f700ba1d6c15186791a62360c07d90c11fb61db40e481cd108a339c3a7806f149600ec6ad467983ee1d6c0b580dd04460334060805d0e261c2418c829d0cf20b4c87880fb21823f6c3b781c9039a20dc3d783b707460de46718a4b1aad43c687380cd01821c24169901b03ee01740e18d2d049634e4245864d016a41a43b09087051519e63ad829d05461ae487386c10cf2070c6978d2705aa34b419a909b0c9a3e6483486150cee2ef233cc1f702d6037418c822300ba1c4c03d80fb21823f6c3b8876f104620dc3b187af076e0cd405a83a3035a2e8c33c8ba48eb7088c0a390e7044205ac0fb80cd00ba34a46b380fb21821d6c7ed876f19c207240e5883719f61ebc84890f11ac60c54879c379074543c686b82f3212e35923add0e71a5201ec0b580dd03ee0334060805d0e12073411490b10f160de44118d630eb60b4c16c8037012942c607d807b0ef606ca3c3c0cd01821c24123824b21611dee3bd8779106e211c3b78787029a08ae11590ef89d2168c2cb50ed806e073404a50eb80ba01ba874c7170d721c4c361807d00fe35146bd908b1f3213c428885bb1afa169c4a2430d862a0c346c150e7841a085c85a50e58c9a36c2871c7870451427e01b803919c2427c67d50e180ba00f4037500f819e030402e8d5f1f3211546ae83bb09e2100a14bc0cf019a031c0608d971f3211546ca8033077613c48078296a1bf17cc14850dd8b4e12ba855cd4f1f3235327ffc709064642aa7fcc015016a3fe439e4d598e1235646ba80851ffd0b5612982d4a1b7019c10e84fb02b543661298304a1af020438482f105a5435682b80b4a1a7094c13e50d1908e433e3af80b49ff70de405a8ffb0365433605a84af1eda1d72865cd7506f2360a864c0851225431e1f28f6885ab1c2404282ef05a943161bc81b299f300dc01c8cf919ae292c67f50c3a1021d62860c0fb029542fe1bc82c6a173159c25c858b0ab920a60348828a1331c4c38a869682f705ec0b98cf2a0bf0c7c16b49138e12244a3d4c84d0f513f6e02e80dd03f608a40a58789a04a1e227ecc83719eb1ef42024a4b810203b417c905e930b019438b81f3209e4232489c259064a0b5a487c90f02220454525490f939a045c4c2486184460ed21d0c7291a450e7e190828e838b1c4441d884d1095070e0e28d3b10c21c244878913174624541cf83a11fb63f6484c8163046608bc12081c3175a33d42c680391a7e16742418d3901c2429605a8fe59fca01ba84ccfd9038a26e484c8cf51fce05c46795099937205e47eccfd9122a07143848cc1197a3f9c1068cbf038608cc0b489b89fb324540e287170d621b1438486c301de3f64119822f033228a40e1836309c233d457e811717113f6648887170d621b1436189b900ea01340278fd906ca13945da8afd171209ac08a8cf89fb7426443041c590c21c247ed808301fe07140ef90998e2642e27edc861073a1c4c1d98861073a3f6c84c8cc112220a9c1598d27105234a284cc71303260ed27edc861073a1c4c7ed8d0d137205c46608065009601d407880ef076d3f6e03380fd02b20574107821d1a4a34fc7ed8d390b4e2eb27edc7170e2614cc2dc4d3b8e122d9a3a5c74b0fc920a6190882890c31c245b390a512221ac436286b90e121b0c4308afd06c20d8c02b90931fb642646948d2f054e0c8c66083a91f36065c0c4821f1a76142c6868d3f09da2e5a430c391067a0dfc3d587b510c20dac5e190bf06d2)) (q (ReplayFast.packedGroup 6 0x208c1dd87bf080533a600281f70eba1d8442288370f0a1dbc6748589043e41cc115d10102d608ac6a54ce98ec220dc3b7875d108a1e146a0800503ee33a483e900d9a8212540e780cf019a031c0608d230aae0f9c68e4d41800a125487381cf2192406c0fb805d028e086c8808d77062e02d43af88470f8a0a5c8178d96852f439c0e790c9203612540fb805d000a35dc18b80b5019e033406380c107cd06a6002840121ce073c864901b00ba1ae436181ad03523504111820f0422084c8198d190a2235dc27883171896193414b4d418742087c1d0821b0802073c86486b90d8614446818d11862e34546c084f10d06312a681c3a104360b740e781c9000a125487390c9203607dc02e80b50ec220dc3b78ce9039a33e46a584f119e2292c1598d6099f3336452582b31a2133a60fb805d2066343c278910887430724002849505ba439c0e790c9203607dc02e8d771a920c5c0e581cd016a3404673875f149642444238d5b05b21cf43cb90b2800b125487381cf2192406c0fb805d063a02d43af88470ef21d6c002820f042633a480d8cf9037203ec1d04cf986f2443267bd0e7039e432480d82c7059609246b0864d201d33a60e790e72192406c24a81f700ba0c7405a875b000a08c487381cf2192406c24a81f700ba0c7405a8761106e1ef406680c7052a17cc203859122051d6e24a81cf019e033406380c1222a0f9e8858454800b439c0e790c9203612540fb805d063a02d43ae88450f0a00141f391111a890f9e00290e7039e432480d849503ee017418e80b50ebe211c3bc837907ce06ca110c45708a1001687381cf2192406c24a81f700ba0c7405a875f108e1e5c3bc80bb019a031c06081c9000a0884847875b06f2447c0dc800f01f20b1c68182d900aa02823adcd45039633f2110c00521ce073c864901b092a07dc02e831d016a1d7c423877904420de40dc83e780224482110c1c921ce073c864901b092a07dc02e831d016a1d7442287d30e9e0b7405d80c11afa35140e68ce3149601440518d5708ae00ec254822500dd00160e490e7039e432480d849503ee017418e80b50ebe211c3cb82dd065606b480683e70442001401d8cf91aae337c3ad82c68443439c0e790c9203612540fb805d063a02d43ae88450e9e1c5c38982210b7608746748d411a1e33dc87ac16700dd35060e58d4119e533a63898717044216ec10e85a3039e4324873901b063a12540fb805d016a1d7c4238797035a40341f381c90eba21143e980bb018233a48918d411aa2337405184570951350687381cf2192406c24a81f700ba0c7405a875d108a1d3c0b5806e8443073c86490e720360c7424a81f700ba02d43af88470f2e06b43b08837201a0f9c0d581c90ede088410e859709d2350487a8d0f19ee44960b3814ca1eb072c6a58cf29a83439c0e790c9203607dc8918d4b19ba351487a8d40a247345466c8d1121eb4244803c249200d352e02e816b02990f9e0e68d451a82092417082c68443125487381cf2192406c0fb805d063a02d40d6900d035607243af88470f2e1cf41ce80cf018e030438b86b10e2a1b0c1108d4b0396073489280fd19d2448c87a912709be0f9c22a803508fa091c848801505b20f041638d7aa24f03f435886c506c2050a892c7291a15448e35886c501fa062c6748361027543d606780bb018211440518ced0aae33c2674c1cf21920c7424a90e7203607dc06680c700b2014488f8ce89a97073c864831d073a1254873901b03ee033c06680c7018235146a9911f21ea352c1e58454a01b40340e75121a1ce073c864901b092a07dc02e831d016a1d8441b87bd019a031c88e511f80ba02d43b088370f7a0ef488ec405223717cc14a5119849e093488bc6651eb944560e790c921ce444e84d81c2889319342245111a21a443e0e790c903ee087483e8d14a21b1ca46c0510b8ec220dc3de83bb0066017486f8404a16305ac858510380ba101c20284e90782165c881510982e20532819d0731b3a08446a94d47a1021f5a16ec1cf05ba351c8088d829a8f0b748198d46a20f0e6c7ae50f3862a0de40088013037211041664d47a1ce073c864901b05ba35d418a81f700ba02d43b088370ede439c16e8d2f03ee01748798d470e52363c10e8d17220b05ac86050f384261ec63948d8e8f5f1d1c20342dd8f5e439c0e790c9203607dc02e90110cf21ec48398d491a6232d46bb8d9d041e42ac68c80b501f61d7c14b88470c9a155c3bc87970f8a06e40da844708920dec1ba85790e4a004c1e383c505ba0b223d8c1cf20221ebc38990ab0f620eda855c49121551ec610987af039e4044864867921ce406c0fb805d016a1d8c41187b10e5234948798d80a207033c060805d1b623e6422a8dab07761012855d0ab092e1254109902c891f3e646d842dd85ba3d7214bc1f7091e02d43b088370f7a0a5a859c1cf219235dc873901b019e030402e803b0492005416483bb0c9a42ca880cd9d043a346287dc75d016919e6186830f1aed123e24784931b2e3e646ca41cf8cf2086c0e790f186360c746b341cfa1f619e410d90f121ce073c6b88d9d1a7e44046c083792206124424a902da05a36c2881d1011b02092c8738d3f00f607dc06780c100ba02d43af8761108e20dc3cb87bd059a19346d88f9908aa36ac1dd903ca2030334060870905ae) (ReplayFast.packedGroup 6 0x168738005014e34d47cc9114814f001487381cf2192406c0fb805d014e02cc1078211042608ac24780b50ebe211c3bc87970f8a0b240da81b71a050b263ad8f990362401c07d81b9072a0de41bd8cb51b3a365c3268449088e004c1e283c70af21c9488b82c88eb7346c6bc8d9501f60b761bc81b88167029c87381cf2192406c0fb805d0e1233e410f821d04560b740598f990eb606dc3bc88470ebe403c05a41b7836a06dc07d83791a311d6e0e78005043e08ac87390c9203607dc02e8cf71a2202d216eccf9043e029c00287090eb60b748068f99201f42b41bc8681179940363e18ce9891641c216ec75b039e001467c821f0456087405382dd21ce432480d81f700ba02d43ae875f108a211c3a787790f2e1f146748f99200e03ec0dc83791a92365c0b5902f0891401e68c8d1d21e61122674cd9506f233a23adc1cf000a33e410f822b043a432467b875a99f3029c87381cf2192406c0fb8cf90456086c18b8d451a2a40ac0b59007036a1de442390e2a00f073c8648cf9062e351416e81c9201933e60e782dd000a123c05390e72192406c0fb805d016a1d7c42387790f8a401c10d8cf9036a004407d8d1b1a2a3e642248d1c99f340747cc82dd201e439c0e790c9203607dc02e80b50ebe211c3e2875d108a1d3c0538cf91a1e353c0b89073089133e67cc81c921ce073c864901b03ee017405a875f108e1f143ae88450e9e029c16e81cd19f205ac839844919da292c1598d5ea0e70174817c00700dd40760e4800505ba35340e68ceb14960acc6ae500f8392073c8648d45201b07346718a4b0566355a803c75f108e1f143cb8779203607dc80381b7036a00440d883791b2a3e642248d96a00f02ec06081c90362401c6ca8d491f32072c0e68d971a02339c3268051088e115c05150078e120de46748bcd1f32350639490e4836344346bb41a98ece02d2053c00521ce073c864901b03ee0174053820f0422084c14b822b0352123c1bc80b50ebe211c3bc87970f8a06c47cc873b1a8203ec0d94d418ef632e63948db08ef715b41bc864d0aae156487982cb059a111465c87270736446239dcd230aae34720d8c7291b55029e00281cf03ee1cec10f821d014e08ac0d88d4101663e648568379200e1dec8555007892234723bdc05d216102ce10e821f000a439c0e790c9203607dc02e8d4d1a3602cc07d816b0ef535068648cf684570c5c864831d1aed06c6053873b043a087c00290e7039e432480d81f700ba02d43af88470ef21e5c0598f991a2206c40d9800f01f6407416641b18e76029c6888761106e1dbc3ae88450f0a087c2c481f703620de41158d489a231d744228785039e43248878d448167346c6bc8d9501f64312053c73b043a029c85581cf2192001467b80b3035a072416e90e7203601740e581cd091612448388d1d1a0e33b40b58a4b2122357c16c803b04920b1c3cc88370ea201ba67bc4912115029e39d821f039e43240538cf3863a40ba053c73b043a06b40e4800505ba439c0e790c9203607dc05d80c100ba02d43ae875f0ec2211442388370f0a1de43cb87c50ede1d6c6748f9919e641cc6a790f30c9a1114165845701260b640538cdc99e706ac0d681c9043a0b7487381cf2192406c0fb81cb039a33cc0b58d4b09d2165c2d1822c99e733cc66c8a4b224533a60e48d4d039607346828ceb149642448038d5c8eb7439c0e790c9203607dc02e80b50ec220dc3b78d45220a345239dc00521ce073c864901b03ee01740d4848f0eb60c5c05a875d108a1e14674873b1a4641f46a9473b99d2073c86480050352439c3ad8317091e406c0fb855719ee3e646a7873b1a3933de00290e7039e432480d81f71a9a346c39dc16b0e7533a687381cf2192406c002848f03ee01740d48317016a1d7c4238797039206b467481ad0392439c0e790c920360b74002848f03ee01740d4875b062e02d43b088370ede1ef43af88470f2e155c6888f991a9e34740e581cd1a0e33b4525909105b233da688c1ab03ee353468d85911a951d6e0e78005091e43240d490e7203607dc02e821b052e0de418a80b50eb61d7c42387790f2e06cc00782cd0e5236ac7cc90e4891f125c6d58491091d1d6e0e481cf219200140d4821b052e0c541bc90e7203607dc02e80b50ebe211c3cb875b19d336ac6a98f99039607346d88d0b19e2193484882d905951d6e39482979b2a36747cc85571b2d06a684585571b01001687381cf2192406c0fb805d092a0014696875b062e02d2002c29703521c240028bcd08021b0435c867f0cee2f2c5e783a18c6e182a002c2970352350400281f700ba0e84674821f20e642c468c4ce9852e350424a90e7039e432480d81f700ba33a405a8317201e340e07d8d1499d30e8414b8ce901f640321d0c2971a8212540d583a1043e403c68142979a82001420081cf21921ae436182230422084c8198d77052e346428884f11b2e19342ab8c4a835306a46a08005092a439c0e790c9203607dc02e9103221202d485984010d721b0c2888d10a213350487381cf2192406c0fb805d0eba1d7c42288470e9e1de40da800301f6343c0bf806ea20706a46a08005092a439c0e790c9203607dc02e81b119d202d480790b3843e40be18b8d76a01f073c86481f7019e030402e83171a8a34546c084f10aae352c6bd877108aa))) (q (q (ReplayFast.packedGroup 6 0xb2c22b8665001e0924127824d05b21c9c0d981c90736024c7ae8cad195e014c0544cb192260c5403d820300ba02d43af88470f8a1e5c3bc81cf0d721004360861506f20c54101807b0e1215642aa90f30c9a11141668bd305961994007824b049e09342fe81b31962441a681c5a3095d33de02e840321de12a2489c203059201ec3848cf7010e3e6424d84550066340c881891305ae0c7c24a8d10a20710e484584871af9340e002849b0b4213a40438455077600cc7cc839d00ba1c24681891305ae43c418f80b50ec220dc3de8d1120f701742014d03800a126c2ce85a3010e11541dd845108ae10e4845900f0f7221143e984a91af933de16480051a0612543e1849119ee01ac042891320f60a8c6c4831f1abd340e18e8203059201ec002805d016a1d743b08845106e1f4c3de876f1a0643246bd907d1af2416424e8d150b4203ec27484f9029a05cc6bf500f800a0174807507d8782432402e8d7d1b6f410420184e90b2e168c33d84ae9a070c7410182c90e8606ac6db82c904060c7403d805d016a1d8441b876f1a0635be002805d1ad2416424e8d130b4203ec27484f9029a05cc6b74d03863a017405a8761106e1dbc002907d01a216842748d0320b213e41518d8d80ba363468b817302a141f604280050e2e1c4c38a870905a60b5c01282530612340c24e85a10b3a034c27c80eb0b7d36de18e82030877403403d805d016a1d8441b87bd000a0f0421d8d651b6e0344807c5a109d2100a6dbc0850e120b5c12990968877017405a8761106e1ef42ff9041201d06ae042807b00ba02d416480050e120c7c16a909105a60b5c16c8025048e06ac6af843b1b4d357e38b8713093a16842ce80d309f2337e07985be88771d7c423873d0eba21143aa807b00ba3574675803b087506ae03d805d016a1d7c423873d0eba21143aa8cdf00760a746b58ce1078206aa66fc75f108e1cf43ae88450eaa01ec02e8d5f19be0f0401b81ab835602523a1c31d00f6080c02e80b50ec220dc3de80051af6358c3bd8d7920b212743a18d148ef717fc8208d7c8e87168407d84e920ed12b607d9076859312b43a182c91ac2367400287090ef53586881807b04060de418b8f991b56125402e80b50ec220dc3c7907d220a363c6b08db51b4b1c4c38a87090d1e1a7433f8bd69ac3017405a8761106e1ef43af88470f2e101415e82af00260ef46db8d61058e369412885e500b60b6414051059f3236ac24a831700ba02d43ae88450ec220dc3de878f20fa01a43af88470f2e1f4c1908db5220a33d42f98291048e19fc1665105862e021c1dd801308a60b3422b8677095541f618b8dab00ba42246b842c9895a1d0c6c08087122635c483e8087063e0b223a1c4ad0e86440e0708db4a1cb35c436086b90e1236ac86fc61521af17fc5e95091863e435a3a1c4ad1b62001438487431b3a1dee15390511ae11d0e256849100f60174101831d016a1d7c42387790f2e1f143a190c91b0219341bc877b059a003c0d94743895a124403d820300ba0c7405a875f108e1e5c6b887431b0219341bc824b05991d0e2568d71092201ec101805d063a02d43a1907d8546363a81ec6491eb91d0e042875f108e1cf43ae88450eaa12b403d805d0e120c7c86b82d305ae33c416c8247006e10ee8558095087606ae0d58014895b1d0c39484ad01ba03846cc90e7202112b6256907d0e861ca418b8497040a01ec02e80b50eba1d8442288370fa61ef481e9011052e42446cc503d892e01ec10284ad20fa1d0c394831700ba02d43b088370f7a1d7442287d30f0a0014384832121ca42ca3a1d0df0e521d0c06f80e11b320c8c6c54743a0fa437c394808701a211541dd830b1f32125c102807b00ba02d43b088370f7a40f41918d110e8617fc15c8d64a07b017414b903d1acd437e39490df21f3037406f80e11b32362c873c3ab1aa1437e2568729062e41f47cc8497040a01ec02e80b50eba1d8442288370fa6439c68887bd2122437a873c49700f608142568729062e017405a8761106e1ef43ae88450fa61e1483e90df21cb3e642c690911b2a0eac6a6817f0459438e6b383ab1a8605fc11450df800a1c24859c3a91b3142c61e580ed0901424602e80870b22163420184a90776115c22944ad800a1c2439484ad219235dc828c329075112b639490b3095a0c9c18f8d671aab0a8c6c144ada16641f4043870921620b5c12984ad06363552256c0870e120b5c019845308ae094c16982d90d723e643608615092e081403d805d0e261c5405a875d108a1d543e990ab2122435c04f869d0b1a431482884ad1ada17fc6d450c58cee19ec82981ad14c942ce1538d62a163037c06b80e11afa362c86b8ceea15700dc04c509199c20a7466f507d8aae41f43948d9706520c8c806507d8aae001438487291fb14106242805d208133d602e840485931c2448982c88e870174249874319e9339606f80d719c933d602e8cf4a05f35d41518d62a05702d43ae88450fa612aa80ecd6d201f0a8c6c5500d9b123f8e1518d6a9fb30ea46cb4d119ad2340e1518d8699f3100c03784e902c6056a3adc05d048e004c125840521be35aa247c1c9017e03140e581cd1a0e3f8c67642c985ae3f646b841cf854e35aa0dbc29d1abd029e6d8837921f900160538213042200140708d9901671ca46da40a7a1f2) (ReplayFast.packedGroup 6 0x112c2fe81ab059201ec02e84950df61d5c3de88370ec202d40d786b908021b0430a87130e2a35b434e85ff0eb1112e2fe82c9000a06ac2ce85a30b4213a4056807b00ba121c22590c9202235dc6c183170d1e12bc3eb87db106e1ecc3de8767080e02d40d78da48897121c2fe82c9000a06ac2ce85a30b4213a403d805d0eae1dec0d780b50596112a3bdc6b908021b0430a877b0f3117f61648005035616742d080ad0bfa2f244944bd18e1207e41d48d4892531c5c38987958a6616fa2fec5fd0642001416481ab0b3a244c05687091fb201740d582c9000a1684274859d0b4617f4243807b0e2e1c4c38483c108061ee43de8845106e1f4c3b084af095210f433e80b5035e24a4657853319bd1e162f987948bfb06ac05682c900f6017424a85fd0f0a1bec3de88370ec202d40fc8bc921ce35225e4c3ab1b311bee24a8401000a1684274805d0df62f1e1dd83c110ae41b42034857810e11523c2c31b1ad91bee24a900e8bfb02b40d58495059200142ce85a30b4213a403d805d0bfa112c37d85ff10ae359c18b83ab016a07e46a146fb80ba06ac16480050b4213a42ce85a3015a10042fe844b092a1ae4360861500f6101c3cc87b9035e06b442280b50f0a1bea42bc4010e1241b42ff808708aa358c019905e8f3312548298795880e3dbc257444b892a10043ae8761108a20dc3e987bd0952100c20384570776112c83645fd815a10040d584950d721b0430a82c9000a16742d185a109d201ec02e83c108061ee43de8845106e1e143e98761095e17f40d781ad016a1bee18d90e28bfb1a2433d8758839f0a8c6b441ab800a034438480ad059212740d583a91b2906ae00280d10e1202b485980ad0592126c241858900f6017438987150e1206ac18b81cf0d3a1bec8088d97196a360c2aa864d0d1e2f5c0d78375016a1d743b08845106e1f4c3de84ab208211742fe90648df70b243898715039e1a740d5831709361274241807b00ba1b0435c87090c2a403432682cb016a06bc2fdc7590cf62f5a165c761106e1ef43ae88450fa601741e09041080617fc2748d650b2e1a3c68141cf815a0b2424d80d1000a1c247ec85fb039e02b416481ab062e127424180bf01a2032c2c4807b00ba1c4c38a8709078219341658bd30bea17f433d8bd70d2e18f43208bd105222f6436882471f760b343ca88570f32211442c88370fa620e43de84af0df6146c20142cb8d821ae42f9860b208218dc3dd8339108e0b643cb82ca8bf70b2424d80d1015a00143848fd9090601ec16481ab062e01740d780b50ec220dc3de875d108a1f4c1e08db6839f0b240d5849b178e073c16486b9093a1b0430a80ad0b121c243268bd30cf617fc2fd85f50bfa2f5c6b9863d066a2f4454d82b30cc6418a5e3c0ad059206ac18b849b0906034403d800500ba1c240d781ad016a1d743b08845106e1e143de90e30bfe41047ec41ab815a06ac5e390c9202235da5e3c2c90e261c540d5869d0936127424186c10d721854817843b035e1d643bdc5ff1b4a35923acc70920a62f5221dc43b0eaf0c4418d8d648357034405680050e1206ac86483a91aed06ae05682c90936127424180d1018a01ec02e86c10d7218543ab8bc70eb206ac8488d771ac60eac18d877b203e1d1a0d5c0ad19ce06ac1d581f919b91d6638b87150112117c23e8758978f1c246bd906d05a6414c19a8bd48eb31c245e4867f178d1d5e05682c9090602fc06880cb018a01ec002805d035e06b43ab81b3035642446bb8d6307560c6c6a2817f1fe906ae164849b0906338c0d58ce08eaf0b2424d84831af635ac0d5c31b035506ce01b83c108be025c3ac8757106e211c3de87d519ed02b60d980df01ae03846c58cad06f202b483887091b5a33a63268b66996312746d440ad859206cc06e80d701c233bc04080df1b1632b41bc80d5000a01b420080ad0b3a32bc24784511aa211c42d9842e995f01a419080d2815b0b2424d80ac891f36b4326848e995b33bc8488d7c815b06cc07080d701be02b402e80cb01a236b46c58cef078242446be83790c9a123c12688470f764472126c7790f2e1f14126448f88021b0435c870921be35b20d9c1b3091e33a424a848e9227021c22a83cb004e114438a832101a603b47ba448f8366021c164849b08aa00142ce845108ae0eec2d084e912260c5403d820300ba02d43ae88450fa61d8441b87bd20f6168c2549070836706cc247875b891636b2247c91303660de421f8d3a8367244c18a8203059201ec002805d016a1d7c3b08847106e1de43cb87c50ede06cc1268da720b2127468e85a101f613a427c814d02e636ba16dd0611a3d093e101807b095906ce489831500f6080c02e80b50ec220dc3de875f108e1f143cb877906f20b242c48005049a32dc12785a109d2100c3cb877900f6004400983c303660b34163856d0736191c7b0424f92260c5403d820300ba02d43af88470ef21e5c3e2824d196e32c40348761106e1ef43ae88450fa60de4164858901a236b43ad82cd058e0b641278d891b4a0b6c347840509560f0c7b1424f81a201a403d820300ba02d43b088370f7a1d7c42387790eba21143e9874f049e446c67a424f817e034403d805d000e004403781b302c6072424783391a9e1a246818f92849b0de418a820300f61c242ac855521e6193422282cd1252)) (q (ReplayFast.packedGroup 6 0x126c1bc82cb20da1d623b3c4010d721b0430a87091aca432c69d443b80de10ec1518fda88771ca46c1422b80de03440628709205e0b5c019840100f6017405a875d108a1f4c11587670876127a3b3c45308ae1c9634784aa88b70a9c6b243c581a208ae6b281b7853a3562037c005036e01bc241848b092e12440d3cdb51b5a244c2ce406f836e0c84002806f034e080c5e48bd0834f06dc19080050e120ea40d3806f036e4324056807b00ba0b7411580b50ec220dc3b78d990e521c9216eccb11b3206ce39480a6834f06dc19080050e120ea403781b7219201ec02e81a719e602d46cc872905b9069e03781b7219201ec02e81a719e602d46cc875f108e1f1403781b7219202b403d8ac708b6126c1e38dac834f01bc3948d9880df06dc1908069015a01ec002870900de0f14101820117a20eac07986fb1a32034c2d085030102021c4928d9519ce365c0d381b2878b06dc19080050e120ea41e243e78b422f5c2ce43c580de06dc1908069015a01ec002805d07ce08ac05a8761106e1dbc1e287251b3a36547cc8d5f0ece365a392c321219201a405680050e12029c2d0859d122611741bc8bcd124a19346af8da688bb13a402e8d790a0613e468a8d7f01f605cc0a640a78e1236ac6c08f99014d0f1603d805d036e0f9c11580b50ebe211c3e290c9015a1c243948cb51aee36547cc83c51b2d0f9e03781b7219202b403d800500ba0f9c67980b50ebe211c3e282dd1aee36741e3859d1226365a16ec761106e1ef43af88470f8a1de40db90c9015a01ec002805d08b616842ce84e91226100c4aa801105b9116e056807b1b0235841e38db087cf01bc0db8321219201a4056807b00ba33cc05a875f108e1f143948d77078e365c04383e680df06dc19080050e120ea403744478f1208b21e3c3c1089101be03783c704061bec24e8d94878f01bc0db90c919e602b403d805d0e1202d43af88470f8a1f1c65a8d771b2a3e6424e8d971b3a0f163268cdf179a111c1e283c706f60dd4392845b08ba3d723e3c1b7219201bc05687130e2a1c24394875106f22f3432686770cfe2f3c5e586970c0a36ac24d8da68ea3360424e8d7880df06dc19090c9015a01ec002805d0e12254c1018bd10df635dc24d8d970782193466f8bcd0f8e069c41b81b314aa1d4467381eb1a0200e40bc806e92a706dc8648cf3015a01ec02e80b512a61d7c42387c517aa367424d8d970782337a5eac1b7219233cc03d805d016a1d8441b87bd0ebe211c3bc8953064201a40568ac706f206e4008911c958f43246c0849b12ab1d8441b87bd0eba21143e990c920fa35ea4a9c0c5036e0c8403480ad00f6017405a8761106e1ef4394895312aa17cc14882510566356a4aac05d016a1d8441b87bd0eba21143a7806919ea0acc1dd8007077a356c0378d9304a2016c0bc803501fa34024a9c58908021ae436185111a3213c4625867f080d1bee10182051b3906de00287090f3206dc37d8d988ecf021483c895a8663359c36086b90e1210042ff861512a6255463c8bcb01a619dc18f8c7b1aee0cc41628ac68e870f042ff90488df702b437d868117451bee3b381b70e86080c03d805d000a43c405a8761106e1ef437d85a109d2162412782da8e8702b436086b90e120314068849d093632c46b68dad0c2a17fc63c864d0cee1d0c63d8bc7866a0b4a3b3c0b3036f122c0db8d6719ba02b403d800500ba2f1c2d0859d09d2168c87887670d821ae420082c90bfe18543dc8c79108a19dc5ea4bc7815a01ec24e849b1b2a365c2ff83c12082337c3dd8443908e1f120dbc48b04063374056807b000a017438b8713036e16842ce84e921e202d43af88470ef21e5c3e2844300d63e6482c84f9049e401c2df874301e61dee042831f01a5110e00285a109d201ec101805d016a1d8441b87bd05921d7c42387c50f2e1de43ae88450fa616742d18d690952115c2218da7095b021c2284443815a01ec3bd845f089233ac8488d788593017416441b784063374056807b00ba127424d90f1016a1d743af8761108a211c41b87d30f8a1ef40db8d691ad60f042568cf6836f01ec101805d016a1d7c42387c50f2e1de435c86c1093a185424d80ad036e369c5e3877b088506de0568709036e0de469dc5ff179506de03d820300ba02d43b088370f7a1d0c2ff82d5208206da66eccdd054e359a681c0f30489337e22484431aee117c8488ce699bb0a9c5ecc7291ae12f1e18c80bf018a01ec22b845908be3684675909100aa35e481d80a48ef7080c03d90f31af20a7416a8d5c895b112422f844b9ac6424467042c988022f1c20141ab99ce42446bb40ad815a43e422581ab20221dea0d5c44b000a1c2419083a90356112c00282c90b3a244c05690ad17b1112e256901d089624a600290028897112c0568d9512523e64856477b815a3664256c0ad095a122c66e90111b060c443bd4cdd800a12b43848321075212b42458bd984561dea5ebc5330a1912b622582c9000a06ac2ce85a30b4213a4245892920061d5c6889059095a2f5c10082a31a252f5e347848b00f601748664bd58fa612ba256c07b034a405c2568d16925343c43bd479986460ea23bdc44b059200140d585a109d202b403d805d0ecf365482c84f91a32366c07d820102e617f605a90230299112e05685fd08961d9c8088d988ecf) (q (ReplayFast.packedGroup 6 0x46c864832105920dec043845108aa42c4657411b844201bc00287090456046c0438f9908aa34d401881c6823708ac878822100de070c002805d0e12116c0418fe71fe2071c16481c901ea03fc18f87c70b4213a4489864d1ad6369c68e8d07049613e401c81671b5e053c3b68771108a208c3b4879102360a2c26785f71b46106c6d949139fce35ec68a82070f091f1e18f806f03661e143e2c72920591e163848083000a071c07f80f51fce01bc0e1805d00fe12443268cfd1a2a059c0a5877110461d8c05a80dd01ae35140f08ce288b701bc0028d3506f601ac042831f0893357c224422ba1e20884037800500ba1c2422d85a109d208ac21c808708aa00cc01883bb1faa34a4834849508121f043fe879320be01bc02e90891a5908ae110800508b616842ce84010d721b0c1158fe717ad116e110806f000a116c043845500623f54224445b844201bc0e1800508b60b2418f8d4122190b2638b870905910dee0379112844308841bd845d81a2031403781c3000a1c2424d8d391b5a071c326802f05ae35f21bdc221016508ae03781c31a5243b484d42218196031403780050e12117411581b304420c741bd8784844301bc22e822b036643c4110422b81a2032c062806f038600146af849b045619346d3422181c2120c06880c5000a017438487851fce071c01780f501fe0b5c03684391f32422c68d8d0500fa059c810406d890601bc0e1805d00da01f405a8761106e1dbc3268d1d2106341a036c48301a2031402e806d044201fc05a902321091e16070848301a2031403781c300ba1c2469a8f99213634dc16a909105a601fc6938cdb05b202d401d845f20ae02623accd1d1a0e01f401c81672149117622e868501961c24062800506f51a1638480d1018a00140e3802f05ae03fc07a8fe700de070c3ac849b0d0a1de61038d1d0ecf193468a4685863a01bc0e186850eae17fc83f468581c2120c06880c500ba02b46b582211a3a1a1468347599fce1c2406880c5000a071c01782d701fe03d4070872900de06cc18e805d1b0235c46918d0b0d0b01f412581670d091d5e2ff8d6288bb01bc0e1845d21921d5a22ec06f038634a422e8757a136192e24d844888bb01bc876445b80de11263948d3e88770c646b142c981063fc40e3802301fe0b2406943c780de001406e80d701c2354467781e11a710f0e27891251a110dee0e3802f073d0b2607680f303e90b1e7fe874e836f01bc00287091a6235dc04181b6845701bc00287091a6a06dc6bc422180de00143848d371af606de81c81c68367081c1058d231fce34fa056c05d00fe1d1c820406f80de037c05681b3125202b20d3cd670d821ae430a8d950bfe31e2056c005015a01bc06f80d701c21b0435c87091b16366465683790e522f346da864d0cfe36b45e58f990936069c30a406f857201ba0d9d01108b501be0d9806f1b1506ce24582b9044201bc0d990111a221d5c03d81a5000a01746b281b7016a081480b90591b1d06de3af88470f8a08ac6ba8327036d08ae7cc8d89015a01ec22483bf0556361420d8d90836701bc38987150d3a0884056807b000a017438482c7036608ac8648cf30786080c05a8761106e1dbc3478729179e029c1bc845d0b4108ae0d982c700de1c4c38a869d015a0014164837b0406080411586fa86f70b1c1bd90f100f6017405a8761106e1dbc16382210e520a8c6b78d7083670b1c03787130e2a1a7411080ad078e43240d983c39b2a35dc3478f99078506ce864806f0e261c5434e8221015a10ec24e81b288771c246bc868f06f22f3a1e3c2c706f602b403787130e2a1a74164849d05462f62164c6c10d72185432542c780de088403d805d1b06361c101831d016a1d8441b876f058e1ec400285a10a0613a427c8d8c858f01bc24e87b0845740d468c422180de02b436086b90e261c54200869d0442404430a864b059635942ff867718f1088603787130e2a1a7411580ad000a017416490c90eb2088437d85a10b3a1a3c32584e90b461e12110c2c9219233cc056806f0e261c5434e8759045601ec02e80b50eba1d7c42288470fa61f141638d770d1e0f1c4af84ab0442365a163c2c9219233cc03d805d016a1d7c42387970ef21d7442287d3015a01bc38987150d3a1d64115800508760de4163443b8d1e12bc39485a30b3a3602164c06f0e261c5434e822b080202b403d805d0d821ae48788615059202d4101864b1b050b2620086b90d82185438987150d3a00143b088370f7a0b2427485a10876192e34782ca88771ec46c1437b8546359a115c06f015a1c4c38a822b2192404434e875906f6080c37d8d7709361a3c1e1cd970c9a31fa1bdc0ad00de08ac86490110e261c5434e875919e601ec02e80b50eba1d7c3b08845108e20dc3e987790f2e1ef421d82c706f20dec1ba8cb50d1e31fc25784ab0c96191c33f857119ea101c37483c31eb90b1e056807b0e1206e45e7800f065a0b1a3acc70921962f3433b8bce88771c4c38a869d1aee35d43478c7f0e5219fc6c09041093635ea1e2cd8f09e2345a115c40100de02b436086b90e261c5434e861504560814165868f1aca363c1e285ff093631e4326900c859731fc33f8c7a845703440028709075201bc3ab822b058201ec02e80b508021ae436086150e261c5434e80ad08761d9c1518d711ace) (ReplayFast.packedGroup 6 0x59c35c86c10c2a073c6cb8d671b2a17fc3268bba839f1ae4360861502ce444c3848379039e41b45b241cf82ce444c0d9c3790e1233a20b3d11300ba00e46bb8d7b1a2a1244036910d093a1684274824f093a168427c859d000a332438b87130e2a35f42df80db19c6059c0bdc41d08ed059e024808101e2028c11a81eb130901b665986c10d721c246bc86150eae2d945d08bbb06ee0dcc2ac85550e4e19243228f5c80bb017488981cf02f60174889806d02ce416420080390366365c14b864d1b3a352438b87130b7636642d38c6e83674164200911320361f141bc90590802051c38484910c9a249c5e68557049a354c423875f016a039416d4167839e059c0bdc18d00ce06ca0b3c6b90d8218540e780f100ce1c5c384817b1b2e359c6ca83310bfe19345e981ad14ca413c0b3417b8e2e1c4c110872902f636c2110c7170e26029c0bdc59d0b4213ec2df40a786f2193439490e480db01740e7806d02be103c0e7815f00ce127c2c9817a80db017424180392036029c82c904300da35ac6d3806f016a1d8441b878f211101b680d805d014e41648218589090600e41108d671b2a01b43a14221828e1c241bc822b044243f2115c48f05b508861bc86b90d82185482184830e1219341268bd3108e1d7c05a80e51a8617fc6a640a7893e100411087130e2e16ec2418039045636746b88d531b6a029c03080e521a20932115c55705ba1ca46a485a70c9a31ba110ccb91b2d073e00286c10d721c246638ccb199e0de43268bcd0b36416430a90d7199906de0c681b382b2006c804417b9ef2413c804415f831a0376033815e80df36b40728d4e80db36640728d4880bb019c01c901b000a33246bd8d6300c21244037818d00da017406e8d7a80db0014664818d1af612446b1806100ce00e4036805d816a01746be40b38d1a2ef2037cd7b0922358c03080392036351405980dd00dd059e0f7811b831201d206ec4911ac601843b088370f7a06c482c85a11af213a41e08757081102ce6a28d7b0922358c030803900da01be05a80e51af901b62488d6300c21d8441b87bd21fe1d441e087570809017606d8ce30092423201cc039062a0c4c6b34039887635da002c03900ba0014800405d80ba021c002870900da071c018845501a202ca02ec039000a1c24828806f0386017401c80b3064e0f14817864d1fc502ce3848005075200e2036c30d00bb24a401cc06f000a0174384811b007234c46c190bb01063f9c0e380dd005e00c407a80ff00da365c7cc845508a6365406884830936115c0db82d719e6367403e820902f602d2036c06f0072070c0368d67219241e2036c11b1aaa00e608d806f000a017401c80871f3201b403490c9059202cc05580b10366126c2d0885708a2116c27483bb08ae3f9c6978d35080634e43dc8f6d0e4902ce7cc8087087201bc0028709016634d40e3803108aa126c3e240b3810e001402e870902ce02cc0e380dd006203d407f845508a6120c24d84570f6205ec05a807d00f234546c08ce303c243a20bdc05d0eba1d8442288370fa61dbc3928d1f078636d2059c06f000a01746978d0d2036037c24a80b50ec220dc3de80b310ae0eec20184e909e2168469f416780de001402e8fe71a5e406c06f8495016a1d743b08845106e1d3c3de80b310ae00c41dd83cb1a6600f467c40b380de192a036c11b00723e6421c806d039e40c2036c11b0072021c0028709061a071c01884550d0a126c059403980de070c03690c906f63f9c3bc806d21920dec3848083000a071c07f811b01ba3f9c18e805d02f634746838d7b0072059c03e82210eb602d2110c05d1fc905ee03690c906f61c240418005038e03fc08d80dd1fce0c7402e807f21ee01bc0e190c90ece01743ae88450e9e19341108cfc80db01b408d806f000a1c5c38987150e120c340418fe71fe2071c07f822b040e07f40d98d171a363474687849d0b4216740f084f9046a1a7468f847d19b23484347845f02f62702115c11b00da08ac7f19030845743c408d830d0f0a124485382d900fe1c240418005038e03fc07a8ff1039203747f3805d016a1d743b08845106e1d543b7822b0546427c04a8ce105e6425a115c05d1a2e420c67f406d823601bc0e1806d21920dec7f380dd0ef20dec3848083000a071c07f8fe7063a10043e1805d04561d646bd422b863a017403f80b50eba21143a7806f03863f9c3848083000a071c07f864d04550f166c4864d1ae901b6200811b00de0c347f3806d0366116c342845c80db046c878830d0e12020c00281c701fe03d401786b91fce037420086c300da0f9c878811b061a020c7f380dd0e1200140e3802f01ea03fc03684010f86017426780b50ec220dc3b783c7023643c41868fe70e12020c00281c701ea037420087c305460f12267c6c30d72100428886c10c2a01fc68e8db120da13c44a443c59b12345c1e2807f20ed01b638480d105ae01b222dc06f000a1ae4361820703fa06cc68785a10b3a16cc28640dd800a037406f903719c90f1e6898cfb20ea4492186c06f1a5e0a8c69442c9861a19e46ba422b878e017467e8d15044300e487a411b80de070c002805d0e12046c69890bb0106071c850803101fe34040b3822100fa0c5c3268d9708aa120c24d83c71b3a08248524221823606dc18f8d768237001438b87150442))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc094819715fa1c0c1b58bc280eb00e419187090752087c03a81b1222501d601c83ab06461c241d4821b0166059c024821f1fc21c5c35c86c3211a06cc0f781970a161d9c03a864d1afe13b45c741b3949619346b1829b1aad06c62ab807482cf444c38b8039075607c40d8864d02ce35120d8c03906461c241d4821f073a1c5c38a843d0aae409c67881cd08fa28720d7c1af036206b48628a6a83631c242fd41af859606ae33d8c78833319dc165417b809a3e6a08dc04b0235059e38b871519c607346be847d08be28ea020c0051982330c2cd8cc5197603ec02081cd01b202540da80b58eaa21143bb40b3800a193466440398e2600e41d940a78e2e1c5423e40758c9a3602021c03107fd00e601c90b50e12020c10681c70036008c7f881df01e607840d281c31fce40a400287170e2a333c65f8cbd046605a44d8843d08fa26aa01cc043007243248894043808600e485a90a3000a332c4148d5b00d203bc38a90c9016a0c1c0248075032634041ad83210d8a1ae480482950d620d8438981990e06366c68c80810e2e1b0c19a8233045e028c657841108ee3654286842909de2cbc6cf862b1661010e851803900d242d48648cf30406010c05388290e2a02d4183804901e602ca05ac0f3064202d2053c379040600143848ccf092219345e680a70499010e85a80f30072432403480050d621b143848cc91052355c0b38049201201d468a81630326017c07d90c106c233f43b6804306b621145768af50ed206b408c41678072432485a80f306421c544148307016b0ce41908069052a18dc84c40b380ea0e7c12390b506f20c5410180392192406c119905505b242fc3cb80a7908e1eb41d1409984a20a02037c4130a1901b62ac85551eb901763b180b48073428c3848039018203340fb806d1a6234dc694807f00c20c6488982d521220b4c2488d2719b60b64020806f00ba03643948d2480df117c69c406d800a01b40378ccb1ace02646bb82d51ab6108c14f8d9e813301bc6b38d97000a332c03686c10d721934211860d1b3e17dc5dd406f80da00e406680c1000a1b0435c90f10132333c6b5806f084618346d985f7035e02cc6d6406f9ad6018403d81f70e120de41258b670e521a0433f8db10516084c3c987fd00de1d9204cc7090072033406080a705a60b6438b909105aa1ae4036807b03ee1b043898715013211f421186970c1a0b22053c0390362059c878806d039e084c0bd81ab06f21c5438b80a6836301b401c81f7019a030438481b105aa424416982d900f61b0435c80990846183416d41b1836644320d7c709178e35ea0d5c2130176031c00287170e2633246be8d451a2a012424280e5049e13a42cb8075034f15342df417b8e2e1c5423e81f1034e35f46a281b119c5029e0bd80a6834f0de4053c70916ce2d7c21e8b5a80db01ec01c81f720861f0c878806d1b2e359c6ca8787078217fc0538d1901f6069c3268d7703560b546ad8041002a1cf4423875f0f7602d481f80d92065069e35c8d671b2a17fc36086151775029e6b38d950bfe1ae436086150e2e051c10791011a92155c0d3864d1aee06ac84881cd03e2294a036c6b900721b0430a80cd01821c24036906d16ca2eec1bc86771af62f1c5de406d8072029c10981af21221c24036837919d1073e00281b3199106be35c86c10c2a1c5c38a847d03e206bc6b68ce11a8606c622f81cd143906be38a871708fa08ac0e740a78d721b0430a87170e2a029c0d8909108fa08820b3c0390e26083c1da40398e1200e4042831f05ae00940b38d31089200e40b38d291a6e424438b86c10d721c5430a8d350bfe11f40e741678e1200e4042831f05ae009400287130e2a059c66580f101a606bc2008d5f0846104414b8d990d2e367c34682ca835f00e4160816703560b546ad80411ace01848568d9700f643c43848085063e0b5c1238d95078206bc68c80fb0402005439e88470ebe02d406d8d98835f359c6ca85ff0d721b0430a8005199600e416081ab1b2e1c24042831f05ae00bc01290910e2e1c540ac847d1b3206240c6845f03e6423c51f416780f61c2401c8085063e0b5c01282d305b2424416a820302ce10046af81af01e2034c20884230f8a0b6e38987150d2e1c5c23e82c9839e19fc83741af800a333c04cc0050922331c030809882cf080c03d90f10e1200e484887170d821ae438a87c30c2a06bc0b3858908fa0b2465b8d1d20da36b46768ba117762d945bb80db06e6093c25c8f6285931c5438b909108fa1ae436086150443424416081cf0456112c1108d6c839f073c5d0422b8bfe36a4675822188be19fc5bc41cf977610f45bb41678e1200e4042831f05ae009416a909105a60b6403d820302ce03c424f80d282cf1f0c8218166835f1f0c82187090072021418f82d7005e009416982d921220b54389816702b206341da4167800a333c04cc005198e33446628cbb0632010422f80db00bb435404c40398d821ae438480392226080c10086fb1b2e359c6bb8d1920b2193430a8d95034e17fc0d78bd2807300e402e911302ce073c1108d971ace346432680fb049601840028ccb08022e8c14b849d0b4213a40a9877110461e4414585f70846367a110c0390e120de40d98d6b1a3a018412580fb16ce1ca433f8db1051612742d0879309d21ff43b98152839f) (ReplayFast.packedGroup 6 0x157265ec06b0a1132ee02b81409973139c2244cb781ee03ec7114cb582123f4a2fec05f0bf932ce24a85f5080932c610a810502c132b61ce82c1039d0bf617e8bd981da02925ebc585013e07d25eac4590b552f462a88366979f1c3c2c789c1179621861ce8860979b09042bd85be97971c3c28a8fc29793170c2ec4bc7896a145426949c1896a2702563c80b0bb129962d684e710bd270628a90af09a61f8442e4985825208ba4afc3e300692556098822e828b15ec143413f828a006c09f4953873a42ba4a4c0ff038124a614389278d8e0b6a492c7310e45244e2cd881a90b31cb439148558cce1a82429c4090e921a4a428c6c90595213e2708448909b1bbc7d8484b8b1a159c2d6484984821cdc2df4847868e0e3a422c7df1016175c35384d0907f18f416d4837868e0d8a41ac347045d20ce1f884bf052d20be39b85b490571ccc2df48258812208e247864e903b12fc16e445b88b61e6a40bc83b101f18a47a1480d8a7e0a1a403c3f70595201636e87228ffb1cdc11d83b48ff320042d547ef87e23e7a3f6c5cd00691fae2c6855e8fcb01ec03f8797096e1f6e3fa87d18fc2134a3e7c13504991f362e685cb00691f1e22d84168f8b148426883d909011e5e2b487968f8704dc1b147bd89f60baa3dcc53f0b691ede19a83b8838b07147a147b5868e073a3d9c25305a11eae03f80790f551ec603f807d0f411eb609b822a8f57128c23447a18b8a193a3cec7370e451e5e25b85608f27006c13e47918b0a3e94069808103e108e6256885707963dd2105c20b040208e2105c20b1d4e0824770420b840e080c1058ea8847308141018ebc8217127410684fd021608e42cc409583aa02523c7c6dd0db20a0a3c5c57f03e91e2601e8405058f0b1c87547878092028a3c2c67108fd1e0e34685f50d0d16f62a685b78b7a1c742db476386460ce41d687628f0309fc1408349045d1de62c280a48eef01f418a8ffa8ee30ce439a83b48edf019c10d80d28edb11542574769843a05623b3c3af0e451d96215819c8ec719a439147618b021c8a3afc3a701a51d7611782828eb70eb43914759827a05140808f968eaf14b425f8fd08eab16a42544751877a100a3a1c0fd02c1004e00984048e8303bc802409788ca025a39ec58105b91cee272855a85ff0bfc39147278f4e105a388c71b07711c1e12a827c8e0b0f24053470389d217cc05347018bf21bfe1de84048df7086c361c0fd02b10f3e1f7866d0d660b6a1e6c3cf079a1b32358c72d1ee1064e077819300964012356c44909ce16aa342c04d20090e8e0b583a28977411420243e189760f82056c48d0159143e096850e8d03122486e424f8632093a33cc0632111192e39a8fae8bf7015c7ca45f18e123e722f7c1fb1a9517b603c90aa8bd71b5c7b945db8da2176a2eec6d10bb906d603d81b4837301ec0dc440580c6101204ac0790129111603f84448807018c201440780c6101a145c0610515054e02f8152829b017c0a6414f80be053a0a8c05f02a1052e02f814a812f01e404b435d8daa0d7226bc6d309ad135636984d489a71b4c26942cd80fa0b32268c6d309a1177e36885de8baf1b442eb45d98da217620ccc6d70331046e033811a8bd320fc41945b3907e1faa2cdc83f101910ee426843a8ab321343e64015906e00522aac84521f5142e3da87aa89f71ed43d044f98f6a1e0a273c8071009139640387f889c7201c3f644e1900e1f9226fc8070fa1133e4038780891f20ac40e447d90561f3a22ec82b101d0f1642c83c488b7216440b44558f661f6a229c7fd1049114641187ee889f208c3c543c3908e0f0a225c8550e21112642987108877212c388441790921c42204c8510e210f9e4278710878f20d435643c5905e1ab200ac74100290f0e39e8014874703ec02f900a873f01a41cf438d80ca40221c5c6ed1f950e263778fce86f702143db43778dae3dea1afc05706bd0d9e36b87068153020405440a5810202921b2c6d90bd50d8e36e8364851f01a41474361810e113a198c08708a50a4e0348292852301a4148429580d20a5216bc08505ad0b3e04282ce85a30214168430d8e120e2a179c6d70dfd0b7636d84e082b3019c0ac416180ce0582051c0810145028604080a082bb019c0ae415b80ce056a16dc6d90bd10b5636c85f085a71b642f642cb8db217ba164c6db09cd0a5e36d84e2850f1b6c26f424d8db61392117c6dd06c508ae36e836684531b5c38042218dae1c120f0c7090719073e38483888217020c08541c1810607020dfc083037d010621c8040838f1b747c641c380d23d1a002c005199d06de0028cc28367001465f41b1841e019c0c38fec835f20ac3ce418d80ce083c0c68158833314e437786fe832f019c10781b682cf1e2411440b38092019484640a780d6105a03ac2a1054e380a020c0391ffe00e41d5832300fe1c5c38483a903ee086c10f807505aa424414381f105b20cd40208167014e06bc0e140a780720c8c38483a900ea0a1c19a807f075607dc10d821f05aa424416c804102ce029c0cc4041800a010465f40a780720c8c38483a900ea0a1c19a9091043e00142cd80a702ce0b2203ac07501662e8a0b3c6c10d7218342118614816701d40e1803906461c241d4821b043e0eac1ce80050e2e1ac435c87130b361cec2ab902702da26e45b381ad1452)) (q (ReplayFast.packedGroup 6 0x10fe2e4843e9263137c408446d881211f423648f3869604941b148e58ace16342ad48e187ca0fd401a40438036010a02ac055015122de04586471236243433a891491271bb4441c7310451218e04080850cde09dc18347918e6215247d8408b81162382393c7dd0fd213d2285c241076911062bb811312ed10fe31982da87130e2472184591c7d0e2622f84611d810e0e376822887031cc41da434388520a1a0ebc02b051d063e19c83b88117022c491818f11f223fc449879107261cc404080830ace075c44183430b060e240f881f311e6088c11981370b1621bc45b851d0daa0d1665c85ac8687075c44188ff0ace224c3c883930102020c47686d31f6a23cc1a181f3021e213c5e3434391fe23cc2c588ed096e1b4c2c288e51ec62452187c5391099075e47f8731018202dc0148019010607240d681d707123394476886f048a04f411281131cf9075e47f856711261e441c980c50182020c2cc88f32172162c2728d3d0891063e045892311f21cc40eb8cf71106063c44941db8a963ec20ebc5351099063e0d680c50182021404188f30b4216440c78ede8117063444981d71262220c47c81ad0ada1e4443183930d9e021c0408077010a020c22584f909f6142c68288b703b624541628e4b07063b74752838105ce022c0478345068610fc220830f040e3fe20edc1ad0ada0e4c1318f9704560cec087872705c2076a682c79107260cf40c7872699e309040ce4ceb84820ee2498ccf711fd241e1e3881789c213421bac6670e45075e44981d7031a0dd22d1c66512610dd62d183930d9e0204041879111060dd467888ed0ade112427084e7102e21bc11981ed021e33aa40bc56f0102020c4838223102e07b2483c56f010e02042d889070b0a239447c84b719de1344232845902d23902483c56f0102020c0f98817821e33bc47c43758102020c2c181f103e608cc09b886f06da22da0ebc89307261b3c0c6857306ea1e44476844b082e13e43f888f9035a42e447984bf102e241c2b981c90b46030405b808310de091411281d702d23a8a483c4bf0102020c2988e4f01263f4447248178ae6144c293886f1fa2239404981db03b2043c111819c86eb224c2b985211a0a1384687801906ea205c35284d3021e1e0411548178a4215cc1c986cf0f22241c21d88169a1f14842b98d0f018600ac147808507261b3c3c8891508960b1427d8d110c56188c48d890d0cce17241b282db04c60fbc175809311c9344678782a105360b9a687c3930d9e185c3c88d0d8876342e41d8d098dc23d0a683c6c91f2d34161c986cf0f221122454c65711511e9622e87a48c8f020404283350c8d33de040808319ed340608781f28a5715ec295881c99ff3a140e68e2699fb112c27c81da99f717142ec4cf9875200e267bc57f047607c2498c659126133d631385d899df148c676c4b709a533ae26984b711f125de25a851909a514f62c4855c831b063401480c102b2058467589770a7a248a675c731124525de060802902c206346754727810a020c1c18d2b0e4d191e33583048c8b185c21a418f858a24520c6c18d010a23840c7897711060e542b286cf010e020c67688f9122a191476e864708921394394855e8c8b191432684490896139428583830d561ca42ae4ced91c2063c44181ad11f125de0c7897711050df61c9837c92ef063447080c101860ea467648ad915a25dc32f88a8915b194c32c88ac99db159438e8375072a1b3c1da81b10456098c6778ced081211744838cf50b8a245267ac6290bb133b6676827711262454367837c99df24543c88655112609dc4834ced86760cf411788b686eb0dac45b418d805203040ac818d0a7605820c6c8f9018200a40ac8849018200a40b08375103a063c470808319da063444181ad19e23764061802b01060a9c1478ed899db0304014816106ea20740c788e1110633c40d6808101063a0c76a81d51c9d0dd606080c307520dd23c8c65912290dd63c8871b06e91e460d883b486eb0dd439b88fe86eb00a40608159021e063c47083750262220c47688f90ae606b425b85210bdb134c3ee87f1099f16342ae4375916e03040148161031e00640a184bf050e043c47088f90d9e159c1ba4037806e43ac86185ec86eb0cf41c88081010a220c0d683ed07e22394483866108920f9c26787a303b60d740498263060e224a0c7cced0d9e00a40608159031e05847dc88e1018a030c0108081010608cc3c88cef03da07c4087856511da23fc47288f9096e148426984e1122a021c04280830cae10f47938ee506ea1122679c233076933c6476852111fd33be04080830afe08d40f84ced805203040ac8233005203040ac818f02c2020404181f10e3a33ae42689228e971d2c269418f8102020c0c5818f03d933a625b87d18fa20f9a673c84f09a1071636781c499cb1bbc29e8fb299b30c8466c47a780aa02921bec659058a105c3d3837c84bf097c13086cc99c71c64389834d19c31b34130838e99bf3d1428d858b19bb1fcc66dc8010b593366128829099a317fc2034ccf81f617f2666cccb1e76169c7774ccb8b4a16a477842f181da0bc40524cc99992381c1538f188d0b03bc3424cc985760a8415c8dfa998f196c5e44cc5a13a20e265ec0671979330e2e285dc9983117c22c8e30858f0b1c20141739c7205cc7104cbfa17a) (ReplayFast.packedGroup 6 0x22662af89588ff7128c2d541d98cee2194390871b0ca201ec03c87f70ff611f427c87ab12d222642df82230476076244dc55f1139222603f894b1e8a25623e5c5630cee22244b486770ca221943d587cb0fe201ec03f87eb12b121ee1cc839710f522262b187210e3622642da41d991120e640ec48998cee152c2a6887592fa0db443a489584763412446c6d50f8d219643286670cda24bc33b893290cb2194496866912e219dc4b748658ca201e403e8865111a116c3348975115620863d8826d072e1ef4410445b911a194403c807d112a09b41cb892f05d6116c3d8488d8cd619c449948658ca222344328671125e1ec42e2881b0b362302446c6d50ca201e403e826d072e3d5c17548658daa1c6c3288895114e1ec42e2881b103e123c2cd87e109ca219445886251119219645c8899117a066444d88c310ca15447b848c3822a25da460c26b19e922f630b826b0bb122e603d807f1a2212cc2b0889c911b10241ab85d88ac7230446c888d0ca201fc03c88c30ac622e42b588bd0fee11f46bd48bd9186158c45c856b1aee231c6b988bd0a7e1c8438d807b00fe157c2c485b48ac735dc46388c31ae622f429f87210e36194403d807f0cda3f4446588d3096616d43d88589103e13942b14d738ca201ec03f87970fee123c6b9807b00fe1e5c3fb847d0ad2230446c888d0ca201e46bdc68f08d135de461856700f601fc6bb87f70fd535de46088d90ca211f424787ab1ae722e433688cb0f62234a460c7210ca201ec03f80790cd2199c46988b911961ec440f84df09ca35cc234846b07b20f7445e8d77118e230c2b08f45096623046bac52d050d35ce33488b90ad6230a446c65100f201f46ba88d90cd6199c44688d311961ec441084fb1ae535de03d807f07b20f7423188bd0a7e35dc1434d79850e1af41794d77896615844614d758cee234a6b9c26905d135c629d85089adf18741348663179135b619082949ad700bc00d82829ad309441494d678d9218423a1c3470619037606e874303450c4e1258312947715a451d4d6587ba330a6b1cd63193e19846074d638ca6195c32a8c049ac32ae432f8c40947715dc2ba8a3a9a4f0e641cd8a80938f349c6e881691b8d26fe2bd82dc930326042b48575137d26064e3856d130105f60be8dc082cf16a425740fb82da03ec0e680d902cd1e1e07487869abf012c07e8189027935762b68fc69ab71b341e68d598ba200d26abc56f0a4207126aac7350d390ea61c783a886f709641bd416783f6059c0a54d53893616726a8c60b0de205826a7cdc702e239ea6a6c5190a3a147c619474780f6018c27582050e8e1d426a5c6610bad24de6a589390a3624da6a5c5210a2e250a3bcc0b9002e1de40504d498b0a07d26a2c569096e134265cccb90b61350e03c807f1cc9025e2788870808b011404b4d4180d601a437886109a7f172416d4d3d80d6019c36386bb0a21010636586bf0a21001602080049a7738542308dbe99db15a4676414d8f7e411c7c7904d0012053269cc5c50caa176269bc5c906c934a636386bb0a19348e2e185d69a3f1cd468a46138c261aec3074d198c5e1bc468c4ccf8402333a228c4510aa2347c4354d2180ce01946944d1f88a2151468f8d210c7e114430b85130a72190431c88ef11d2245c25a890312121bac14d8cc710121fa42ff84f29a43114429c8d230196031c2cc4d1f8e62019c11486ed1a3e34dc6918d21121217e40b88ece9a4301946908e1e9a6f01ac03380651c2605c47614d31850634b63378722929b1bbc44144519a5e11424a3c4b509a11146228878980d2019470d82a71e411146398884d1a5a11444a6887088a311443988fb10d7e21344aa88ef11f6145447444519a5e34b44a386f500d601a403380650046005c3c483670342067c1198143099634c46fc8f1d1d66038424384509a63019400b80250c7e0a9c14d82831bd11e26698894d1a6a23ba294c3bd0f111146277852908a202d269ac6ef1a6701ac03384bf0a1934c643588fb0a4623a268fc0cb018e1bbc2cf494d90d6147447d49479a3e01ac03380651a5e14244a38e1b1ba6384c27788ee928f347c7d98d1f1a5e0d9c376806700d614240348641054e3c8478e8eb309de251c33d894c9a5f032c063859c9a5b34b406580c700ce05c40c28ecb0e6221342cf4d2d8196031c03380650e6221342cf8e1b02ea374a695c1751b9534a66938d2902ee05b46e04d2980ce349c0328dcb02d2370a693c17f02f205c473c4d2585163fac0a94d218bf2242268fcd1f018e032c29c859f1a41348e034806700ca37e40b88eb29a43019c0328ec902e2386268fc55110d53476337827710a321447cb4d1b90d60da44594d1980d601a458dc5c90c2103e603480f905720acc77a40f980d201946f782ad1bc5036e802801d051d02d63a987bf20e6100a04bc0db040a07442ab8097016a03e24e5c3cb06c106d60fe8ff281f303e40e881b48f933f341474687888a1a1c22987c88d3f02847b280a48373155c0dc4187830e056a189c31305151a6e34d871b0d3d267e12185ba9307267c4e58983022a291a4e5c111022e272a4cfc99f1426044c58d4d179312024c4bf4d158e121c8a689c6e31e85119e33284669a2315147e84d0f8b8a175a682c57f0b75133635384cd0bb927062b789c099ef07c40f780510149))) (q (q (ReplayFast.packedGroup 6 0x1f3a6c0c6ef19ca3e642838509098a131c42b80cf02b135fe3f987f89afb00c400f81409af719dc6414d5d804e35726bbc6d70e5e1c8a1adc4d709a20d6c2664157990a2794289851718a21bc428385090c6e1b1c26381571aa11e8632a87a09ae708ec39b8d049acb10942da4823969a208c5a34d5d8196215a3e2c4b70b0a232c3fa87e10f89354e1c883991435350e33b836b190534fe37785069a6b13844084cfd87aa0f2c16d426184c2094c1b24a6b896e14844658a6b0fe933e633f8b4099eb131c01a4cef8a422eb2668c61f1a25331e33d8ca692bb257458f4cc387de10fa629cf4309a2185c1ec82da978f20f430b8d0896a33d147d684629643185c3054a6b8fc227161ac84d292fb25ac64047db919612dc29087da9047208c4654977873a25d60d2830c92e318c42e4893c92df18c469f496b9ebe232a4b4c33b0619258e318889292bb19dc59049598c7e0b6a4a5c6ef0a72141a49ec6ed0c1524ee33d8c3a926729ac08b8c40916322c4216492f9d260a9c6e4492d96aa19ec5a749258cee244e33f8c8e904319dc41048cb896e2392463c4b711ca14847d58d08917b12dc45e879691832ce45a18b57096e148447288bd9f5a1342452c5c5114a175a45cc59118a522c62188551200922ae073902a90b31b5c42c45bb8e6616ea454c7f10f2d208e2e288230fed21d639a887481bb03740d048a78dae2492452c9130c9d228627088431a1122762a585b48edf1dbc0ce489ba15e2cb244cc3351aa922361f782ca911320ec7a1487b833a109c0cd4875866a0eca432c6150c85209628d89c4901b195440648218cfe2d42406c5c510491fae3698399022e33f23f2c5210a2a2cc2343cb590cee2d5a248c4910d0d1a7e384869e8eef080c3bb474789261d1a05ac0e101691e0e24a8782815b038405647cb8caa35923e3c3951ab9036e19080da840b15a467741b9840a06e204ac49519a100fe01f80948f7b159c3f547ab8cba1eaa3d8c6690d411a0607286808cf30c5c33c46198af62032307c2191aa517ae10c81c08b8f1cd43db4187841e061a2b1c6551985157e30c8cc688c715bc5e3445b8ad21f921dbc72f0bd50bd638480c9018e009c065885719f10a7e2978d34853b199445441d98cd20cc414c866b0cd2158c0ec829d0b8e01e403e83cb1cd2118c736429d8cce19a4344845b12590a663358669053202fc2af42998cd212b20ecc1d90ac61b543288299053a0a7c3de807900fa01fc735866f05ea25c41358e5a855f08dc1db429f85320a7403c807f0cd6199c2b1829f04fe396a14fc6670cd6183a14ec56303b20a7436a8651055e0a7c3de42f78796093214fc6670ac6076414e82af0532219422b87210e3601e403e829f0b8e0bdc03c807d1cda01ec7258e6f06b638ac0ef8e550b76169c450826d12c5171e25680d105a200cc198429f8ac6076414e82af10f60a7c14c807900fa158c0ec829d055e199c13f860f1cad0bde13f8e56853f158c0ec829d055e0dec14f886508ae171c068836107a20bda2e3c37b10ca115c168803306c2126417bc6510b8e194403f807d0d2a184c17b45c780fe01f434d863705ef242c44685c70c9d0a662b181d9053a1b5432887b105ee0a643dec8ab072e229a14cc7bd0e421c6c07585bb01da0a7c17b865100fe01e403e866705323ca47928eed0b4e22844108962853302f41bd82d104a60a623dec2f710ca115c390865100f601fc3d380a500a21ef44558397113a1fdc4ae85610f2e12cc126893c8f7b21943338457014a014c03f807d0f7a183c77f47bd88ae02940298049003a0dec168831f0c1e01fc7808de705463bda17bc7210e3e1c6c38a807f00fa19bc33582ff05ee25c41358efe8f63158c0ec829d10ca115c3d880bf09591ec64328457055e157e2af80a48f3f1b2c1c7460f84d6099c45242af853e219436a865100fe01e4337866b12e21ec440f84df08d60f7449e82af12d61f1c44d858d12b90a7e43287210ca201fc03c807d12ea1f2c333839712de09b4175879b0f3e1fc426f846b07b20f7449d82af12d20a7c14384bf1111157e00f8330855f1c8438d87b8853b07642b1865100f601fc03c807d0b12226c14e89750f96199c4b7826d05d61e6c3f88898853f151c2a28874853b158c0ec858911361b54328807900fa22e414e829f04c6112c3de855e853f01f403f8eff00f239ac36a88650f8e115c15780a900a20a7a157c07f00fa01ec76e80791cd6079414fc35b1d290a7645c856303b222c436a858911361f1c03f807906f60abc05e82d104a60a6434a80ed1cee350c14f8e5a853301fc03c829901d20a72157c5630daa07642c4889b0f8e0dec45c88b10cce0abc307827f1179183e03d807900fe393410c837b1a861a5418f8e7705a217dc012826112161dec24e860e917b01e403f82999cb6350c14c8e70855f0dec4328457014a0074024805305a20c7c14ec07f055e0a746f382a31e010a7614c829d1c050abe77b8f13055e37ca45cc56310ca115c24d84ac91631b542c4889b0f8e194445588a78812227603c807d035e099c17547c78ca219bc33589710f8e1ec244dc3970f96157e328807b00fe157c4558667114a1ec440f84e51135157e328807b00fe19bc33589710f62207c272855f12b91f2e4ba866b114d07662b1807b00fe19dc3e5858903b2) (ReplayFast.packedGroup 6 0x1acc2b48b3f11962ec259fc65509ca112459ac397152d1ace39a86d3159a31cc52b839704da15bc73b8d8f17f219fc30b86b30b0a31f468f86af0c152b1656f8c77072e15a45624b2187ba21121d0cb01074239bc39a8f990872363459a8b21167e32b45088a771ece161468f86af0c52206428985170a0e2c9a656c4b70b8a1b8436988cb0b1a1fd43fb84e50bd2123c42f833b0f4232b47dd4b3f966629d4290862910331714684883b101620642ec82df0f412cd621c8b35167e36d66d388c69b1b1cd421c86970c2e2be42e28d13118e2bda689cb331612148473e499f872e267a67cc5690da6232c5358f5e97e70e5c73b43a18ad215bc59943418ad215d42b78bf282af381c44c81570aee072436984390682045c1cc83a10dea344c11c8cf9178e198c20b87f1175a232c5d14bc788722b245698b51178e2b0a67cccf9190d344e2bb8db499f331d421c8b5118b62f1e29c8d8087430d041cc81170aee07243698439074208e46018e0315250e8636983a107be2ba464a866312f90f7e36985370cc609b41f387a30b361f841ae86a90d56371c2ec43a1874232821a0c57703921b4c21c8b39169629f440f8663073608e420b8b430fe2232a19fc6d30cc609b41f38e8d1d163a2474787a30fc2122403183df06ba1aac1a0833f09a60f0c27587bb0ea114de56487db15a50e8663a87db190d077604981dc82af0e8429b88990e6a055c6c68735073215dc3698bc719f209b46d38d8e99f31cd47324bc78e6a396a0abc1c904721cd46c6815684731cd4043857d0472347c2dd80d1019e355435b83ab1f4e073c0e0802f05a1055e1cc81170aee1b4c5e3865907ce1e8c3f08dd902ad33a62908ba882af1cd47cc84391b4e055a5e3c7350cfe395a56cc6d315be31dc32c8ce8959f2b344658ad6958b1b4c6458adf18ee19644b5499f84da363a0abc6d3133e196468685210a4a19fc0ab499f958a1f6c567453787420e6408b857703921b4c04384ad0662034406780330062070444c8db305a236fc1f387a3107a1f8439a8d550d2e3e9c1c7861707560cec35b835d1a3e161c2db851309a61a947a1826715b108e642b801f0afa08e44cf80a087430e8439a8e4c874315dc39a83a111322f1c29b8b2107363952590ce430da60f9c41e8e4f1a2615f42908cf88a6f0e8444c8735087214dc1cd8b2114f114de1d0857711322f1c39a86d308720f9c20b87e10fe2363429b4bc78e6a10e432c8e6f16431b6468f857d1b6e29dc34b87f50a422f1a1d0c7350aee07247cc84ad06620344067869d006600c41ea869711320b440e086171b660e3c0f086bf07562c842db8af90a2617141d08e7d87ba36926dbca75119629da29bc57703922cd425b88cb0ab62cfc2c8857d0e662ca42da85130a6e260c2694da3835e0bb4195869a81b703c406d4aab85821e8240fc5771b6d206e6d1881088d719a4335867f15550b961ee85751036207c2cd84df0f960b942354b0f8cd22c3a73dc66b203139e62ba8408913b1c8438d889c9cef15d41704e718ade288a737c6550cb229e2736c52116811fb616a836507f61fb2735c6c90be1339e3698ce69cd31b4c22484e1118539965dc867f1f5e2eca72dcfbf1c862b9272bce431521395672190189c9f344c28985210b6a33e2689cd1315f539367218fbf0cfe2d4a725c6f10826141a721c6370d2d38fe2898617085938562cd85d90c2e220a505c7350d2d24c65058a1305c218a4452ca0b14260f742e28657114a352c171893085c30f7432b86d308920f9c40684df0b3611ac17087ca9c0f1cd46c64db59806045c1cc86d3089a10e47038b79012636d4650872d0892137c270846b07b219040cc842d18b6144c25a84d29b6b1b4c1ee8db49c0f300c3698aad15b62ba41ee844909c2135c26a8513096612d469f8ac29c072de4049844909be11ac1ee8bb495cb19fc5724c0d8cfe30326f3c72d0c761a5a5a4c62f1b42184c414869a95b336fc6f38b4915be19fc7d78ad896931b4c5a44de7956219fc55586358c6a1a5a6ecc6d304da363c1ae86ab1b8f1be42694b4987ba2d226dfc6551b7d36ce019801f1b65370e32c865714e12d262e283e70b36369c6a54b21961a2c842e283a107ba370c1cd8a770a42369c6d24b218da629e459f839b0a4219fc6868b2116910e861d08b0e9b870f742e286d307ce166c3148d4a9807300c33186611559300e56d86651805370613687ca9b7f196432b8aa89b6f29f41cd86d314fa2d2c588866507ba024c6dac44909be11aa6d9c3d5079636c613e82ca9b5f18f41b24a3d8c2e1a6a51bca3d1b5e28dc2b88a449b5f15cc2bc8bde947b15d42b78577147936b602980a29b57293c2bc8be68f4b1e941ae4d138c36344a586c6570caa2c326d4c6570caa301a6d3c6170d2d36966a58f5b1a11368e27084d6926324c42354d0b908a342a587c67f161d36862e4862f06c9367e47082da9b3b1cb46cdc6411ee1213e42784d6928f0f744a348a59416284c1ee88a49b3314ec2834d978de2182a6cac62916950d162c783449b271afc1c74d919f561e5a6c7c5c50caa23667c185d891a7234c33b88d89b1b18f434b4d8b8de218526c4c0871e960a1c16e83cb1b0f048c01a4d858b22156a6c1c6e90b22419217bc087006a04ec17b4c478b5a3e847a147cf8b1e311a1fcc58107f2)) (q (ReplayFast.packedGroup 6 0x39ea4f6c4ad01a20cc401985d50c362c341ea8031019e3e6404389ed03823e9c507839d0cfe29ec50a8b41166e0e6c2c69066947b243c0ab4a119682159c59b4a0f93fe1afc30a83a106f60ca40f043f98b02021c1fc8035079612040f2824c93ff0e3c186832705a127b64f68a110ada2cca4f6c5670ae6283a17bc7350af622542dd824105ed264e1b689b493072ea44bbc567173d24c61cc839713fd243e36d86690b02347a460c6ab11c922c67ad8f42914b1aac40b489d834a22661ce81e090470f9c40bc7a30b360d7440b85dc8f4318a43d0481f873210244cf809304da185c6d148198cce172431782da902f0f64087824c8f831f04520857114c11f062bc857318011e5e33f8c908c6b16343fa885d0f7a08e64bb8fba82af055c11c8b8887bf199c6d9423984720f7c3348de70f2e0f7c33482390e5a055c3e086350e1219a445385650e5a1a5c30b88168f2f1e5c1ef47c18f820f7e11c8f99095a0f7c19848178cfe1b5461a899f156d11ae3338de68473055c11c846b0f8a0dac33f8c3e8f8b19fc58e461b8cce0cc444c8db28473186c11c87c48d6b0e9c0e742398cd21cd43cb823902ae1a5c30b86b510232e042b38b828f8b186c3e0c6690e6a055c33f8e4316391e8632a88191a191e5e33488988c37055c7cc84ad066203440198031003e0f541e585d505a22bc430d8c2918722f9c2b585d5157a1b544cf867f0c2e30fc14786128c3717540688af1019e1cd43cb889503820e3c35f83a10daa2e145b68b81150e2e1c2b5861b133d1e5e57880bf0baa02941428b8516da2e045c18a8704da16347858f070f07119472f46b58daa2e144cf8a868bab19ac44c447188e2159c2b68a4488e330842b98a4288d7199c7cc8b48867f3e8c68442df8cc610ea14cc817102107662bb8e7082af055c16f889d02ae1c6c334872105be16ec33583310066007c333828507960eec018829903b219447cc843908d6175435a84711476050c120890f15260e5c19f44718b6a144c35a86d3039208d423881410ad207cc0d288bd0f2e0f742728aad072e112235acca106da09044f645d5903e1752235c1570e3619a416f846b112a28ea235c6b502ae1c6c390866b0cd20b7c25685bb0b6a144c06883310062033c36980870f06171444a81c11f4e0eac34d8617133e18dc23583dd1b4a2b923c1c6b502ae194438d87210cd6199c33482df095a16ec2da851301a20cc401880cf0da6021c3c18397112a09040e089831f4e2b641d58a3d1a191e0e56f836d13251ad60ab86690d6a15a42ba8b088d6b10e47cc81570cd619a4256833107aa034401982d10e361c8416f85b50a26199c2dd8af90d6a171401880cf010e22540e08fa707561a6c30b8637161e0f7473b8da51a4e229235aca7114ea40642ba83dd0c6e22f430581a51b25114e1cb826d1e063c1477e8f85062e32cc3c184530f810b961a086d3155a2ff41728bf68bd31b4c63a8adb05ca321a16fc1570cd20cc42568f9905be0f7e00f83cb017e0b82172c39712d50b8632088b085bf055c334834106620f2c333866b0ca23e6421c82df06b612dc1708dc715a62ff4643839704da0f747c28e3f19cd0b861a08b4b11820f7458842df8872055c328866b0532199c33483310796007c019828505be0d0436982e507be17a459f8acf11960e5c1708c008bd32fe45f98acc87bf0d041ef8cad151a0e5c1708b7287bf2a2c1cb8e7716e10e86147861485cb0dac56242df86822be41728b47162a2a0459e88230b1a0f7417082df1e0d0b962e2834107420f7c6568b0b07ba0b8417287a105be0b8c72c43df8c52344a1d0ca77195a29d20abc93102ae0e841ef87330bd2225453645e98e660dac2eac895142d11c644a8a5487bf0e840ab843911320f7c36c8db306621cd4531869714ba29545368617118d0d5637084b70da610e446588c70fb61f143fa861706aa11c42f485c105b50f7e6db8f990872393c39a835b07be17545748ca1192a198c6e345d5896e1b4c1b68db514ba321c56989e714c60e5c33186b50d5e1124272855b0b22366462a43df86b62d5c6ca8e4c86b736dc3698ac9167231d46408c6f072e198c13686e10a420f7c22484091c06138422e835506b613342ea8f5c9c9f36dc21c8c030e6a1a5c30b8e031c9a371c6438ad317fa0e5c13683dd1f0939365ab88c71685380e5648b39190231bc1cb86e11aad371e3698cf915d20e5c4be4db78ad215bc6374d918cc20f746734a638e123d924fcc58d1e150e861d089318e5a3efa11cc89504710e861d089310db222646d983310afa347a498c3a102ae226449889f90afa16ec11d823893f31ccc21c84ad06620344067869d006600c416889f90aca36dc51d49f98e661a5c4fc88951482281c5f98a6293f3185c6df87330da622540e081e1075627ec2db83970a263432498c3a10e66055c21c89310afa16ec2da851313f208ec50c49f98e6627e4384869d0d2e185c684883b0e461fcc35b8797034a34161d5830c93f308ec507493191320e843998157087212b419880bf0062007c34b80a50c2e371c4fc8569126127e644a8a1892631ccc498857f1a0a08d42da81410a2607cc68481a51b2124c649889f89b8f22545074db7847616ea1d0ce07074136360d282c1071d1ace25b8ce68743055c3698f99087222641d0836b158a) (q (ReplayFast.packedGroup 6 0x2eb425e856f08d21b541ad896b15910d6e2b786d50bd20f9c20b826d0b361fc42af88cb18f20d6c34dc639112517062a883768a6f055c05083a10b8214dc56445c18ade1b5421c86b30eee144c2908d8112f914de7cc83a1087215bc36a85e907ce105c136859b0fe23e142af85dd1196185c63c85c1127a0d6a25ec15707421b546208ab9186e0e5c13684391f32137c61283e7082e11242c6859b0fe2139c49d855b1e8a12cc3538c1b0bb21bc4283868d0a2616aa253c63906ed028605083cb07de0cc21aac5150b1e16aa0d5d095086102860ab8355011a10e47cc84bd095a0cc41ea80bf0062007c0508143094e11a439d81aa894f0f5450786d5185e31bc6498ad314ba2ff46db84b7022e024c1f38e310fd638dc71d8e330fc2129c33e874709a512f67cc84390cda2eb434d8d610a6e1e0c32f8ae912de12f23c1c933195631fc5a88c670c7e249c4a545379ac228443c1865f1406045c29b4783942224cc3ed8c7e8d372eb47cc8a0f087211a434d89591746284436a843912d51a6e50784390d350d560ab808d08723e645d683550f060f5423481ab89be1b544ac8a55082e25f43f88971119606aa234c6d515ce0e5c2344959988625c449d4783975a1b64384866d0b0a1c8c3c18731118332ac32f8ae88f07137c21c87311886371c640446989be31044b58c7e86ab055c0468bad08d20d5439dc43907aa1bd426f8b891b8e2e8a1aac4390d3e137c336869b1ac2197c1aa8ac88d3f137c1cb8ab914d62b2234dc69b0a422e2234dc6d509be0f9c41e866d0dea33446618c3b1b8e31e226fc56f0ace3092234c439188231fc6db8cf90ca20d541ea44538e1200d41a68d5a87bf163c7e443d588d2303c3328ae6811b055c38484391f320dac04684df095a0cc406880bf0066007c1dd83d307960a1416880a50ce60e8439d8a4308a61a6c3c183d518fe2b2463a8bf7189609b4251858f1e150f561d086d50d3e0f5425c83de8f070e641cb88a70b06280a1efcc5b15860f7c5f8473b8daa31bc5698c9517fa0e5c39d44df87da137a3bbc5670daa0f541f386a70972166c62d8ac304da177226fc58102ae0dac0468bad09be09343bb8d1119011dde08783a1087234442b386d515d232841cb826d07ce105c3d187f111820d7226fc157074210e45d184b30daa159c52a83d4811b02341fb83f987960cc2046cf9908721e0c1fc84ad06620344241803307a6290c0468c7f190225c40d5408d85a21b5434f8469011a0e5c5748963097b19ec57044698cba197c556408d882e1fc47a2808d12e21a6c33d8c60811b112426f84170fe22ba44bc8c110946163447287bd08d23cac35284bd011a024c3bb90648d3f1b546078ae719560e5c332869b07aa12e463343f98f0619b41fc8c7f190225bc0d543f987f2160434f824d050e043c4ac8a170cbe0e5c4fc4a178a8a2ba24fcc6d5082e1fc41f387a30cda10e447286ab06ba098c17b880692b31514655481f8b661fd234fc5810cda35747cc86db010e1af436384c105960b6c42b80bf0902014c0508f4b0d3e094412a861503ca0b2437e8cc719550fe62c0866d0db6159c50883f919011e0e7cc86d5087231bc6498ad3192a197c1cb878306622ff41e9873b8ad61a6c62a84b90892164439d47838cda25bc646867b19250fe653183f9050e0bdc37e82da87f31b1c4ac43df84da128c4fc43a18742197c32d8ada87ab112427288e48743327c3318ae685ef16041fb824d0cda357436485cd07aa27fc42b80ff019e0fe40e042e180a202820abc1571aba0bdc2ea83a105c228f419883cb1f32055c1ef8b570a8a190421643df85c20e8451e833107be2d2c3688c03006612b4068801f050a02fc0528a7d16862ce42b38b1107960f4c0ab80870dc216343c18721049a0a1c2898d951a1a34241cd8839142e3d3c395839d103d1e0e36d8d1f0b06285c04982691cbd0b862ea8a3d06620f2c1dd801f006612b405f80d11f320e841ef80a5050a0b44522878305c2114a3c1c2e11929114e5218c0319022ba46508c1104da114c2c687831e15291651e83a106620f7c60184ad01a200c40678157010e2eb45218a5703823e9c1ce8a0f1489295e5218331095a03441ef8c0307960f4c0438583049a207c1ce8a4514ab0e5c5494a458daa1b84832858d1745290e2b8856717ed28462b9856714a9283e1cc83971405208e1cb826d10451f3e2c687ce8743055c1d0872d0a8a366a34dc52f1a7d0e860ab8d5d07420bde4878331006600c400f83d305ed0e8634d8b010baa0e823d0c7a30d520d721d0ca3d0d36055c3d0833107a60f2c2c1824d0256007c1ef8da9095a03441ea80bf1f3210e452283a1141e290c508839715c928462e286d507ce105c3cb87f111822b94136881687431b540198c0715be31dc6458a11072e16341d08f630de212e462f4a4587a60f2c2c1824d0256007c7cc8a45141f18dc8028430903f1cd47d381df07691e8651e869b066200c425680cf03821e841ef8da900660f547cc8a0f14221b546068ae5103e19fc5344a459486159c3cb4a438cfe31f2508c67f193927b62c8858d18b11e863d08c730ada29823d0c5670ae6295a34dca3d06620f4c00f803100660dac6ae8f9902ae1b6c21c861b05ee27b42c18d891a3e144c57c867f0f4218dc34d839f0c251e863678a110f42) (ReplayFast.packedGroup 6 0x13246ae84768e7300cc00f85cb1b6113262c2866d09021324040809d0e72283a264c6c70d96132416581bd0be102861f880a0918b23244628a0e919f1b6468c82209137163459c4899967a146c592445388a610f457e4807a172162c6bf470b8b06144c164812b125a2d1c598851d134d18d63728af281430284297c34703c304dc11740a183c2160c0508513050e1b1c31f870b0e360b6a050c1e10b06028430b85450e160a1c38d8926814302842c181e111321c244b18a4305ca14bc2a2863f1e810b962c7858d164907862c1847f03c108de2ce8d3c83c302844678237025604d409b82e50d920d340f0827d05a50786343892d0c2e226c13e839d05961c6c1d983b501e6077c19c831f03c10b9605088cf05ca08dc09b8a4302561a1c4968583100e0a1c4cd863512660e74315889a926704d4091830d0106077c49e89328c6b285c5978b131e922cec5aa86e90b1e12e421e8cdf0c6a16cc0b684f4933708dc09588070142233c09b8687125a04d438486170c66226c1ce830d039e020c53086d90de61b32403c0a1046e04ac09b88cf0d0e24b4403899b034a185c186839d113529a621e855e927b17342e585c9127a3e240538065086129862e6893d133b0324168499b8d8e201c16981a50be124b6261899d0a3e2c9a44dc6871486342441c8f4f113619dc8578b2e900f08dc36586c709660284467813702560b9452186870986201c684862b06de2692403ca43125a0e7418681df100e24ce49982da900f290c3438a610987149c28d899a846f0b942c1824d0d9608dc0d2822f098508de4ff81ef03e6007411b80a48987028446785830592093436384b30a260b9453082db05a6130c34385131a1218ac1b78f48898720ec42187f309ce29a450b892d0986201c1ce84a3055e16c411181f494d32ccc5858f53168529861ea861714861a1c50b8d0910762104421892d0fe61d24273839d0986201c25185b10d26088c52ec32b0761201e58888071611295e0768338925b20e47a7883b0fe6226c40390af1649201e85c8f53160d130e59790b916750b96467864f0b06130c496869f026e04d4336847709020b940f286f3100e338c13e492d8cda160c36386cb100e17c40f28480898719b40508583049a25ac36384c109861a7c40384771aba3da4410c82112592916658819a94872d0c33b8b44919f02842c18667103218f416d82d50d8e1b242e685cb049a17c40918135026e020c01a88d10cfe233a51ec6651621285e2b885671611284618681e1010a27c2507c9f1006a27e60de89fe93e30d341a7803492d7020c04081f2929715c42b38b7091831b945c848ad973a11a45b984170fe23d4a297c5970b0614bc44c473b8daa10f42af8677072e2baa297c3fd07d6165c25f85890b063df4228852f05ba048c39c80351f1203042ce47398db21c241a685cd0d991c2e2a2863f1af111fe25f8d7488a7162c6bf8f4487ab0f5432b86590ca62aba050c3f10141088637884528143028439d835106d6088439c87eb08fe1bf637e8c7f0cb22b2a37ec6530cbe2b2223fc5830ca21b643848723129604d444c88ad0e161634228893d05b60b2c37e827d050e0d3412a8253096606940f281cf0aba11fc1ce84e507aa217c32b8659215e2a8a3f5c8c10cb2194c57547398b061c244b1873907170e2c32b865915610e2e574866518210886110838b0c630e5c545438b84420dac05086d50b061fac1c5896b0cee32045218bf7113211242518c4b09ce163c33d85ab18f2144c31886ed12de1c6c179496b98fe320c33f896b18f50e2e39d873884430dac050873b0fd608841cb8a550cee0e2a25ec43d15090e2e5758731071612f2110c7eb0daa1ce4110855f0cfe10f433b8c1312d6302a110c5670daa1124273858d0b062f0433d89f9094616bc2d5851303060a1c16486bd025627d44f88631044127e6608896b1811265632c865315290bf62c1812b0a8e0b22157c71b00a6029417e82ae92f32b243328bf692d718c4376896f0e3608a24b1c66710b102860508b9c927b160c36385cd0b96361c12640a187e22eb41b587eb0e761ce405083970cee2b52050c93d0daa160c33b8bff192e10f42b58899082e315c3f880a092b30b6c73582d492970b2412686fd124d24f6329865915a924ee259828692671c6c1da4899897e14bc14347eb8b061b643338d1e8f070fc440c473b810e1cec24d860f0b3a1dde066821f1f4d1cee1a8808c8d3f19b4661464f8db219b453144bd8cee19fc571408d897a02340ab85378cee2a5225ec4bd1f32023436a8439072e196429b89710abe19fc5d045e98cfe2fd22afc5670abd14de0ab808d097a19641cb86d5087214dc6a1855f882e1fc4204848f0b1a1ef447281a50d4e1a9432790650582226229bc5671a8512f60ab808d08e719dc5d74469973a15ac5b9435b86da26ca17bc67f17550b9636382f6814312e46c2408d9526055c04680a105ca2e245d68a0f074210e41ad846886bb1b541f384090f4606bc1ae82eb01123402172c15701420e840468439175a12f42398331079611a4172839715b62ab456484a307ba163479942e58ade055c05083a1011a10e423485370bd20f741724473811a02845d684bd0e12157c1cb858508721a7c57488a7178e11cc08781151a9208cc4ca455f8872055c04680a10742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330c33b867f195100fe050803f011a046449f83fa83c718f41c54119896e1b4c01f808d068e0d5439c86d90b1a19dc08c863d0cce0e2c68f8025004e031c0658935115e35743bc89270b3a10f47b18e7505c63ca208cc347130a304c4fb843d11961fd43f08091855e081201fc0d9014218fc39881990b2e1e7c17287090cee2bfc30d896306f607a40f181e7196219fc57785d3039210f401f8f3d1cea3bc474e8ec70c5a02440b280f7102a1dac08c47c5887a2bba3cfc731068e08a47cb822f06ce1b7c2f881df0a2606941da839d0ace1634395885b0fe613243de843d16d913ce31e84771aba0e2a1fdc6770cfe3114279838b868e1ce41aa83fb0cce0e2c41f8365037a431a3a1c1e7045d18ee1a3866d0e0e06f41aa873907f60b6c1b283e91ed118be2c684b70ade0d1c29084a50fea21742678fbb034a0e743a144a58fc21292279cc3f0c5e3112264c4b70fbe1fcc50b84d0894b0abc26944a1868e17c40e344678fe215721aac13304f60d8a157c10f045d03661aa839715260d541cb84a106a202343988467055e06642cb8351151610f401fc58d0cee19fc54a87310c9e1bd42e987090c36258c1bd8f3d03d2079c0f1862d1cea3a74778881501b241ac01f4355894202841a8808d0e62193c1a08467055e132453687310c9e1b5421d83e710021f84279837b06aa1294612435589e60dec36a83e70fc210ec40087310332193c1aa84a5894a0d9a279c6d5082e1fc43988199034a13cc61290b9183513ce0d286d5082e1fc426786d50876200439881990d0e0d5663f8c4b09460d52264c4a101420d4404687310c9e0d0423382af0daa195c20b87f10fd20664264837b09e619dc31d44f3955a13cc5c744c9834a13243cf843d0f791e7e441867f0dda308a264c73103320694507868709e6220c37684c889e7145425a86e90b1e13cc33f8677080225c463d46878e6217a63338696899319fc62444a181420d4404687310c9e0d0423382af0e62193c5bc87310c9e1284449867709911286398864f06f606944498a6d09420e5c54244a18bd21b5422484e509411a0e273882c8c7729a461344c98cfe302a252c513033215445bc8b89096e134c08a89d913e6162c3fd44a18abe133c21e867f17c511f6228858f12810e0e1fa82d2855f0234157837b08ce11f433b808d0e620abc1bd846708fa0e0c489447d9926220c376867b1919119e31f808c86f7199c396863b0e0e1afc11442af811a02840d287310c9e13245d682af06f610561cb8a8c86f706945ce86d5096e22b2157c3410daa2acc1cb844909ca30845ef8f530cee12e46188c170e5a18ec0cc426187de11da0f9c56f0d5906d624d8360811b0dec57a837b036a2d5c0468b15087a2a045a380a11646236c46e83410db21a1c4658667071619fc3fb81a5037a2d4c23e85c91032368430d8d1f07b20fd41f288e103c622f423382510fca332c20a88ce839f17243cf41b5811a0dec0508af7068207240f981cf04c20abc469843d0a4212dc2c688cb0fb619dc53a84e50fe6235c25084a510be20047dd85ad0d0605dc0da42af8cee2c4a130c6670e6a2bbc21e8db4839f028445f8b05117610f42c687c512ba18cc40c866707160fd41f281a513e209843de81cf09ca0e7442f8fba83e72c7c46a88d11622226c25b85210dc225645aa84a30b5619ec40088030ffe2d3c3ef87f3107a3d3c2e4863309a6351462984cf1f76043c1ec8721034a0e7416982af03e5256629086670e6a0e2c6da81a5099e1fd43f987e110022f546a2483f8cce20fa39dc11504090e2e31e86670e0e25641a6834f11c10dee046836b174e0e2c1bd839715ae1cec5584797882610d239dcae90e761ace3338e0686f702841a08a6b0d662f0c28984b70daa0e2c22484e5156e02841a0838b08921394600899d1ec606943cb858906f627b2359ca6b01420d0436a838b08921acc1ec84e512fa2a9c55bcb7d155b10f44654aa78cee1e5c40c8c9692fb1acc22484e7192a30444be858d17a929ae05086d5071629ac6194a438b920b4a50bc3d909a6043c52181a5099d1e7e2098d9686f7285c31984130de21844283837b0f3d29f63338da092f3199c16a4341868225e253ac58d1afe2392536ca6d0cca195c5494a6d96f219645424a6b988629a45f34a43942e17c44ff82cb003a1c845214a3d9b8628f453e4a61896e3d424cecc01133a31cc7a98c94948707bc0f980eb0149283e25b8f5292f325e42b8856717b925e65ef856b18411c1e50b85f106c918564bc86570cb22a92267c4b7099d132626486570cb22a9a264cbfd0cca2b4a1fdc5cd0b96283a11bcd610ca6196455d409b8dc62e1a046c08d142e161433683ef05961c1c04e805703e5023604685850cda02741fd8480811b132404d808d07de08da20ac6f109fa185211bc66d0596434c13e834d039d02361f784c9011a026e0de81bb010617342e58f89046e283a046c3a50376020c2c2866d09920b2c13e8fdd004a120404d80d3011a10546c5408d8b0a1b643368d1f08ee2084307808c942f1b242e689fe933b31cc25b8c32933742bc5cd477781821dda264c3ef099124f625a8ce69267309c85c8c1c917b15a445e426184c2249a496c23303de32c40ce4927933a283a464c06700ca067a39cc083005627fa264c0a10cda1ce42c2869f0de6) (ReplayFast.packedGroup 6 0x16cc27a44158972114c2ae435d9a6a158a0f3c2990f9501b601f806d1752079c0368bac83cf3ed4036847d03ce2e7420a8b910da212e42c88f6316e5079e23e873100da1b5c01f8347094208bc0d2813703ce077c1a08d1507720ed43398695073a0d9c2898b9d06ba2fac1c58c1688fb01b42c2870909be11ca20ac41515ed0d7637484b90b2232fc39542eb805e27e20abcd8d1019027604e8d4880db3ed425e87310dae00fc0ab853715f21b540368c7518b6159c3bc876a80db00fc25e81570a6e2be439886d705d61b540368b9e85d719445318dbe80db1c242af8a690cee19240368bed0e0e31720abc4bd007e11f42cb81570ace2e8c01f84bd08fa165c0ab870905d61c1c4a542eb82ae159c39641578e621b5c39d85831a2a19440ab8ba3172e1b4420b87f10876216c85c8f450d06069403682c10d520d7454941578da21b5c398873b0b06345432887090b8a055c33b8a690abe01b45cc870716dd055e5c786d10dae1cc439d85831a2a194420481af08ba10ec40084f306a21c242c7862d174a1c1c0ab8b7104fe09ac2b18f0908c2116432685ab05d614744c7473b8e621b5c3a1873b0ef319445318c028e771d0c368873108760f9c42d87e117461f6c1ce876b18361cec67989d88ed710ec42d87db073a105c3f8873121721a0c0d2808521523e9a3a1c6d10e1219542e283e70e861c1c3b58a690abe19fc0368bef15461bb41368e148ed71b4432a840908ba1dac55f8c151b822fa23b5cb7117020f7428a893c8e871b4432a85c50c9619dc2af806d1731192e3168ba489e7160c279447d897a1cc436b803f0e121d0c23e85831a2a19443b5870715fa1e7c33f864b166d1dae3b5856715e911f6368870908fa1dac383837b07ce1f843bc879f15f91ef63208bd08f3f1b442e28a690abe01b4583476b8da20e8420b87f115fa1b442e2867716762cbc25c806d11c91d0e36884bd0e621b5c1a384a1045e077c087813703ce0ed468a839d0ca21e7c3de8743068210ec42d876a8f7b312c4e08c24897b3ed425e46318ef60eca25ec03f097a14dc2a4caf9072e2a3a29bc731007e0d1c250822f034a04dc0ef83b5073a2e7c3e785490e56216c3f98a612172306225ec03f0b2e18c43cf87bd0fee1f141cb853702ae09ac2c6827f097a3c223e2c7c50fff09a453747c58b1a1e440ab827f0f891fe6532872a8f8b1f1478447bd8c621e7c3de87f794aa2bf23dec6310f3e1c242c284df0a6f1e441cb85368f2319dc57f44f38f221af4279479f8e621b5c01f8347094208bc0d281e7026e077c68a83b507720e743fb879f0ce61a5444186df0b1a1cac42d87f3217229843de843d17b51fde2c687db10b61fcc5308b888fb742bc5cb479f8e12137c39883b5073a163433b879f10b61fcc53089328f3f42bc5cc46878c2e224a318c6870c611de65928b19161214544a3476ba15e2e3a383c58509bd18c63188af48d0f1cc436b803f068e12847cb822f04c6043c0f3813703be34541da83b9073a1c1c3a186730d2a220c36f86870e56216c405876b0f962e023b5cbe9179e2f723a1c70909be1cb633b8ba48e0f312c5e78c248d0f163c5c7406d8ace105c3f8843b10b61ba485790b900da0e740d289688d0742e444e90ae8c9f128c65c463b84c63e5a1d0c3a10ca6196432a8adc8c5b19dc5d1461b887211e230ac58d0b1e31322f6cf5f217115263748b9286bb09b41ae44f38256152416e44df8cd22162264c70919c227fa247c4fb102511f62b7856716310bf61f682fc88a7207c27a43fb84c6071a0f9c26903e50e2e21e83dd1a8a22f43f181a5091e2aac1c7437b9b7e300a171c7f110110abe350817b086108163688d8e83e70f746a281e39a6a177a06cc4b50e4d0286336888c811b1a0c2d5403f807e1bd404680a10b0a0fbc33684f303c5028606c803f0dea02341a380a10682078c31e866707161c1c49c892b12a2259c0d284b7141e19fc3fa8965094a17246a0893683c7036401f86f5011a0d1c0f1898506de279a0f1c03f01b21bd40468347130a19dc1b789e881b300fc37a808d014203641a381e3130a07a61b789de83c70d1c317898503330dbc4e640d9807e1bd404683470db2036431e86670e0e1d0c68f40d9807e1bd404680d90cee0d1c4c2836f13c10366050803f0dea03640464119868e261206cc3470c5e261433b836f139d00fe01f8bad007e0364327866d19861cc4653808d12f618ec31e867b1955036601f80d9011a25ec0f1803f01b202341a38c810b1a02846218c1109be32ac251898513ea148c26487f881b3028406c863f02322ce461289570c2a2fdc1a38fc10da60e2c4ef8c7f0a46128c3988199045e312c087858f179e07ca08cc63f0d0e18fc05084df01b204645888b1f16aa128c3988bd10332268c596852308a504661a3863f0142137c5e0811917ca128c39881991f2e0d9c60d85f10a2606944034119868e18fc26f84b71f2e08bc1b385f1021e144c0d285ec807f00fc5ce803f023202344b0867703c6320a08cc0d915ea18fc05081190e5a0e2c0cc847c8233046433b8c2682330d1c31f873103323e5c11785f1021e077c1da839d13822e3a01fc03f023202344b681e30cee325a08cc0d915ee18fc08c872d0716066422885911285046631f873104521bb4492403f807e193c39887350cda)) (q (ReplayFast.packedGroup 6 0x1b8441d8da71e8506ee2d98ba482af00fc0dd833b0d6e076c0ab873308fa2e340f08bc3047615fc5d3835d096e1714368852f07f6241a297c3dd16f90f1e2a6882a82af06ec0ed803f0afe055c11d87370f29055e3418347067600fc2bf823b0e6e2c045c6815715d231a464083970ad239a40d389f482af00fc39b823b0da215fc2e283fb1af6055c2b483c5078e1f7427284d3021e13ce0f781a50a7a22520edc03f0d7e076a1aec533105506ee0dd803f069b1cdc11d857f0f29079e1ae8d44837706ec1a6852f03c2079c6348c11190212d41ee859109a21f743f8855d034a13ca0f3c1e10a922df41c583dd159a313c0f38b3c8a932df41c583dd189e12d426887e308ba18ec3e5452f83760d345c644f3807e1cdc11d857f13fe0e3c0f8801d05e20ee20f3c4b504da079a1a6c03f0afe1c246bb86730c820eda0ddc03f0afe0d3411d843d0cd216ec0dd85a1093611dc01f87370cd215fc11d85bf084a1a5a0ddc1bb0eed10f621e8bc288cf119c20b443d8cee2f121fdc6e917350d3601f857f04761cbc2a585be844302fc2d041db8e5e076a0f0c1e10ad215ac5f341e1985215d45fc4157896e12e460f40918b060b72036c9e50a3e314201fc09100da00fc5d4406d807e01b4048815719420784297822083c30dac5a5415782ae024401f898282af10f41a68fb9007e07841a3815701220d3a1a6c03f03c21adc1a683470676055c04886e10d9e2e7c5c284b707f510f601f81e10d6e0d341a38157012210f42c186cf173e2e4c1a7812b046607bc2a481a50bd910f6048803f03c2055c1a386e1173e0cec3678b85172612d41fdcaf90a9240f467c41e1812200fc4bb81e1007e08840ab809107f63ee41a743fb83c200fc11086db0b06157c0ab80910d9e2e7c5c9858b0a921aa20f0c1e104410b9628d82e48443055c048803f04420d6e1b58af8869f264c57c434d9b7e16142af4221807e0244110815685cb149c4ea4221970a18bc5cf4157807e02440368bb8812308845d6822102ae0d3c1a6833b0d9602442c1835b0a260b74143810f026a0f641fd82e5113e228c4af43fb8122055c365858306b6144c16e8135050e08841a3834d07c623121adc43d07f602442c1822102ae0cec3658a8d0b8a1954136835b08d21b8448784bd0c4a2eba21ec3fb0442055c1a3853714ed0fee036822117610246048822102ae0cec1fd8a8d087a2e0c266c569173910f62e286550da209b41cb899f0892102420b83e717061bdc270845d078a1e8c2668dd887f708840ab834715ed08861fd836b044201b45e143fb8442055c1a38afc85cb09b41cb87a50ac508861fd82e50442055c1a3834f069a1afc365870b1f7213cc2938869087913ce0ab834709e629ba385c157068e29bc0ab8221068e13cc324c52115e113ce29b8220887b160c2898d3305ba0a1c09a895e85cb0b941fdc36b04410b960ab834714de055c1a382e5044218d4036843d07f613ca21ec635113213ca1adc6d1104508860368a9700da1b440ab833b068e171404886cb1602160c32a826d072e205c1f381998ace2e9a0abc199175a19240ab8fb90e1606641ad822082af1c2c0cc8649007e1b6c2c1855f04422a34368826d072e2e445ce84b90e7218945d7890f16e611a4456843d02ad1ce64608583097a0d6c289812b12591c2e0cc806d17611aae37886cd0b9f173c6ac46a9897211246c184e5073a25d42ae464981220dac110c19915ee08840cc898509930dbc4d944c387b224ea110c19900da08845a342eba16e13d2110c1e1012107a6355855c833306641b581e8833307a40cc86490a36149c2908221165a268c7dc8b1e844313242c681e90332192429385210a260bac39c806d07f608847dc8af08443266443386db0b0612fc40e8287026a0f8c33f822113410fee28d851307f6130c385859704660bf41f18b07066210f46668f388c9306643248afc847320ec41c87f31e9e08e42ae46498c920664537464983d214de37084f38caa09a429b44c983d206641b58af487f7146c3f28b1683d30664036809103d213cc36d84bf0ace160c34186d10b1a2c0426481a5152e09b41cb83e7089213941fd8f5089931a0c368830d09920e7436f86f120ca0e5c5728ae889e707a403681990c92069458084f3173519262b386830da20c341ce899b10b610ec59a8b0089e7159c34184f287f71a9c45241e980da2e9a0ccc1e101220664317898507f607a22afc6511a3e0e8226fc65509790fee29086e10caa18a41fd4199812226140cc84df012218a432485270abd19264c289ac8abf1b8431d84bc812300fc0368bb900da2ec4048806d152d0246324809100da1a0c3548bc30da20e5c5d3873b0c9a157a39dc26d0da215bc1cb844b09f6267c15d82e68d5301b458042e38cd2390a048c3470dba19240368091192a071c13185f1034a1aa464b862d1802267417187ca8d5301b433b8c94812301b45e1806d0c920d1c4c2856f0d52071c2f881a5099e1fd43f0809113791aa60368649068e08bc2b78347130a278c29181c704c61b7408786a917f218b46bd46a987ba206c3e546838cc61954574464980da2e32316c73508f916ce25b84a487f70fec25e45378c5212f2279c6d1166a112427290b9174d137e3318655157112f67a18f5b19f51286292851713a511f63348a6288a7) (ReplayFast.packedGroup 6 0x3b440e88e8480430afc010422983a2394a010c6170452031406180c1004202dc0eb8612920f09f43648364845308a405b80190c2e241a484c5570115241e8028bd11245211e35f8d66845308a448a80c300560a440428847114217e448648a18c9a37b2423c0c300560a4404388a11219167682384048aaf021404188468453155c49180831bae02146ff80871c1a031406086170dda08a22abc907121908a6114872f0b3a155c326895a920f030c01582910bee37c23f6c66d0fd9239633682da916322c439d48e38ae615bc52348dd846604ac5eb40ed860e03b405148db873615cc21d45dd8e421a5a247c66305da123c2ee48d782f60ee246ac36913a1234e1b58afa91a30dac57b48cf926e253a465ca4f022a286234ccd6d0d31231667e836084b70ca47ee828f04b63e5a1e9c3d310ad0b9e1c982e6908b211444440a980a202a2460c3491f2d0bae33782771a6d03a625a86e9215e163c28a82ea8093012407448bf8cda0b5245ec583049922ee0ea81cb1c9122ce194828e915f07f407281a8915b160416448a58da615dc21d48a18bee17d478d41cd9c523a040e68e86913f228444f48a384ce09a45a647ff8ffe2be41338a8e8fff09ac3ff48a18c4618a43158c9a913f227c65186211939227e30e86271951075e0eb80d2913b05b40bf81831ba1097e12f82d68aaf384c2ab8e0c8b7315ec2dc42858bca0a1244dc53f137d226624584951ce522560fd844702952236026828304fa19bc16d488584b20c941474871901a013405e900490d3012c0a0486789320f440534497892e122c2d5463181fa05721d2c3a50c621ed242fc48509550a1602d828489231cbc248485d8a7a00d408f822e90b30dbc4c54839896a145c45084d2905b04c42a3829690471afc7cb481f898e143240ec2330761205e1ca843a902b19ac68f472581ce1c92409cfcd05252036128828e900f121c2778750891b12341e084028bd704142f547fb8ea643aa3e3c7c711f51eae3d584508fef1ecc22887f5923e0dac45947e58ae615c444247db8ae21fea3e7c1ad217114c6459836b0a611f2e48b84a311c51f1e2c784508f8b11443d9c79111f51eae2c788708a6314c447d87910f4b114448f47a387e220fa3c8c58f11dd14c6377891f0f2222cc065806700ca0db4435853103423e2c65e479f9f06352a3c8c6ef11f6019c0328023002e1e8c3c888db117614843cf8867028205e23cfc06700ca008c00b879e8f231e8c3d2806700ca1e440d0886a8f23019c0328023002e1e4443547a586da1bbc48f47a38dde247c459836d0a7621aa3cfc1a10f231e440cf47958a5a34ca3c9c589065d1e4611981428a7314e465e474b8e963d0a3c2c66b0e6a0cd434c453589d224dc49f851512d91246377853488e3027c24841d983b211c239dc6551a1d17be2b887aa88f719bc39d418781fa061a23cc05f20410b1e39b8bcc829b017c0a640b588f61c8423c400382d602d47c785ef0022000c163477f80f6333a16fc6d105bd14d629a82f28b7314fc2dc4779869608ba3bbc56d096e044c269877f0f8d0cbe6628d0886130c24183832f05ad03a607480a48ed7172c1f582da8ebf29140f6474384761e2a29bc4b709a90ff61fe85368e77173413883648e7307d40f880ff19751cb602c81408d5b163c356456184f61582173c2c505cd13061f584c104991c2e0418085071d1bde3338dae859f0c7c16746e786d22c020bccd4f02f205a46e843cb842e3f4a067c02f0f2500e617a81f103ea020c06780ff2126016401c83cb00691aa619a83088d070c9c16b46738dc20712067c033005e3f4c7f780cf0c37215c01c45ed8d9608ba110c0bb044106ee37481ba8ac33da429e85608b6719941764561824208ba2afcd0706c9156e1b286c90b9617341b18549824200d229ec349069600d229bc3eb026e23cc1b18349006914be094822a89e714845ae44bd99920afc15d82a91bdd040e2bf8d768203040408186cc87f71b841fd44918b0a1e121edc9090c46247a1d2c3a50ebd0e2e2bf879c83cb005c013806500d60ffc2174157807e15fc0ab851303c908e624e843483e71ecc3da4157807e055c29f803f03cf15fc0f2c7371f51078628687690a0d06ee3738c64834b1afc7d841578376078434481a5007e1cdc0ab857f0dc22e245d188950b12079419d86b70abe18a425b85690da23d0c41d88390fe621144188f4f0ab60f741ed85c31f760c7424841e5974615a425b82391a120dac6ca41e18376069401f873702ae15fc36e855f08fa2e245d18a9316f218a40f941bb834a00fc0ab8b890dc22f043128f4310761f7c3f98ba30ad212dc269810f0e6e08ec2bf84f2834b171401f873702ae1b440d2833b0d6e06ec23e81e10a6e1b845458569096e241c1ee8a84837706941a3833b0b8a19540ab86d103ca0e2c0dd86e10ad212dc1e28f5d03ce1f744e2438b8b8a1954368872d0ad212dc3c883970dc23d720d2c157034a14dc1aec36b14dd079e33b8a7e83cb2a1c32a8b8b15e209b431286e1097906962e2803f0e6e055c36e81a508fa078429b81e507162a120f2caa507ba18a46d241e18a6e2a1a0d2c03f0afe1c2439b8805034a19ca0ddc677159506960f0803f0afe1cb42b484b70cee06ec3fa8f9704c617c411781e7034a07941ec861b0ac1078633b8b8a83b7))) (q (q (ReplayFast.packedGroup 6 0x108423c825982de38e2057ce3701c2001c719803b1c5201ec0578e23042a085c10c8e211c5e38ec3c584ed0fb1093e870841b1c61092601d8e291132091e1538db881c3038407282488013001c719803b1c5200246dc84230bee38f204ac45708990026004803b051238a2004c0071c6600ec7148095001238c420d848c8013096401d8e2900c207dc870874f2026155403d80091c46052c10a8e20812b001c719803b1c52107c24640079c6e02546dc803b1c5201841278e21041e38940728487042a388c03d81f7043638bc18c904d2102411c12385ff21d6001c20240959c6e121c1278e21042a388c03d81f7007638a4030820f1c4a039410d8e2f06324134823821d1c76100471c84eb0129093e71b8487007638a403081f705de38e41278e2501ca0c5c2788e3b043e08647178e23196e0c6403d904d08f2411c0b58db9080310ac2138e3d0e0238c218bce37049e38940728487062e38bc10b8e23080205b43bf440180760f0e18d8e28862f38dc1278e25090e03940018db905de38e401d8e2906321e2c2fc8932849f38dc243803b1c5222641068213042236e47118e3b1c5e0384278824e85df38dc243803b1c5213bc1778e25113208341088db91c4638bc070824e85df38dc0fb80e50b5205bc223816f0fa9038e01d84aa81bf038c06f82499c4a036c6dc41b582e236e201dc03b1c42086c10e893d1c5d00ee05d80cd051e007401d8163200a091c6dc403b910a38ac03e80cd051e0a5402f80bb0492036c71281b50846108401d8e3d1c7238dc717831709161a3407285a90eda22ba0dace33019a0a3c12488851c5601f41288e2703ee125418b81b501b638942158e391c6e13bc0728010849336e4066828f04a209220a8cf9102a10ade10781831c49096671c81730302083c712424782fe389410781711c4105262788406815b0bbc19c403b8c0a00ec71e8db904a20adc713403b865200ac00e80db200a00ec719842108221dba01dc01d01b6389480282591c560c5c03e82510652174401785f319ae335420084950076101c0568e210436354440386031f9a38dc27b80e51c7607fc3d740ad82c6036c71281fb029a039471b403b805e13a44038e21007613c410f8e3a8077389c71084ef1c7213c471d824700560094069849b1c6e38d401d89411b7100ee1e080630076410405687bb02920f0a403c21b02c11d4624d8e3a84930acc7134015808e0ef424380630fae411c4038751080a388427484eb0be638ec0e1821d1c5601f4124801501ea05824a0c2b5126524fe1e0840481b7226406d8e3d056a0aec71388291c5924ee2108e32913338a444c80db8846036c71948ab885238c2447c2bb1c591f662108e388fa7034406687290b4238ea3c5c20700be002c8269077210e003c145400b8012002c69240e78f16039c03e830b0f5f13a42f984131c66018c3d747bf8d1e22aa3c5c495082638ca3aac2bd1c791c9610f85a08bd7108c0ad8e328b4b019407880d2895f1e2c2f5431580fa0c5482644ab854e38a2246c2ab1c7906461508e2c82b70394031848500fe056c716831109561f5c82681ff03f607e471d8e211c46041434781671c72064486d415b81ca12142148cc102b612bc0fd81f91c42388c0c88e390eaa1f5c823848d09d232c2257c15b02c610a4660893901ca12142d487550fb2113c116415b895e38ec2148cc11c6203c407284850856401471c801b0eaa1f5c823848d100e13a4710821d02b512be2148cc101ca12142d384a90fae411c49d848c8957411c24684e9095607ec0fc8e211962388a255c31100c601fc24280e50aaa1f4c21580e5090a38e43aa8429198106d615a8e3c832f0ac4716415f81e238b421182b11c79053e1508e2881df0ab471340db82be065c71080db1c5a06d40b182a11c52125407784291c621d443df90471f1e1f5c032814f02a232dc0fb82070412020c7178e3b0652034c71b849b111e1c9206dc15f092a10a471887510f7e3e3c06d816302a2081c49a40db82f6389c06d829b1c5106d60779005085238c40af8495003e10ac71c87511c6e411c34780e70fae12ac257845708c216940da8e3a927b1ca471d415f89d224f4710820f02bd24f62778938927713ac49cc42b1c7124d61d58e2e926710ac71e43d389360f4a496c4871c6d249615c8db8897712ec44cc2a91c7912ee2148e31084638cc44c85ff077a12ec33c491780ae04f2483c9071bba05c47554907830a34aa466ccc11d3111864478e9b08c238da447c46508b238d23eac1fb09de05420b3c48702cd03de07b84788c8f122c32340d780b60ffa01bc0d7006d111622c86870c9a110e3ea84430889217e02c81428d0f116442f464781c212bc6a390ea802317f40a680110805022e0458efb057e378a045c2b3056a37ea010c109037d006644780210cce185c323808b003200ac2ab89070e15008601086290d0d21fe09b887e8d0f1a1c48b88cc92370fbc47248bf87de22fa447c925123521fe2c1896a90fb21fc1cc887c90ff21fc1cd888e8c9f15c432745b1894616c2495c4b50a2e134a493c53f105521f61cb887c88ff0fc423f49258c56008248bc36b00411a1e2ab80210116191c43186870c5625ca343c6290043248c01080c5005a185c343894d014d24563388f648c171afc364860a922733fc73f41d19ca2) (ReplayFast.packedGroup 6 0xc06d8e25093a38ec2d3849900c2282c390866b0cce19a40fa8ad1190a2fec6468a5b073609a42e28461091d01862dd803d8e661772001c013065603440058e3d054a38a420880028027002c71e888f001638f400c800f01b63894032800701e21dec2d28caf1c560c8c714807d049638bc03081fd1c6e0a2c07090870129002e01e80a71c5a0c440058e211c6e036c71280e11272121c0fd816f09de004c0068010802705bc00940a7885238c471b80db1c4a108c719801502b638ec0438e34801738dc053800b1c5a10a405780ab1c76140c04340af81b638942f58e348157108c0058e2d085238c406d80151c49029e000800702c10176712800703fe07e471d8e23093612bc2cc400b801600f62118e32801722ac215814f0622036c7128e39077a121c07081830026388400580ee802707ec277803a8017000406d8e25000e3f747178d69101a22140b081fd01ce38aa004c4870dfd000e716829104a20ac47134001800238cc496800b1c76002410e8013000238cc02e8e21042e03d400d8029000e00f47168e37014e38940fd80031b721694078849b200a38d40b1807f0bf9029e01e8e2d0026017471080a71c52087410b80011c6617fc3c58934807b029c0a740098026029c71480011c6601747108217001217fc3c58e2f06460642004c013014e38a40008e3300ba388407a80ab01be38b418f81531c561dcc2ff80088027087402e8e21014e38a400981fb0371004e27480af014e38a40008e3300ba388402f82170bfe00f48269047210e004a01ec00b1c76008c014800700fe38d424d803c815f002c71d800701a21682053c1f7014e0c94715807d042e0c8471680df00ba38841948e2f040e1ebc3e940a7805e0a4a005c02f001638a445987291c5d002e0008e330bfe0174710820909e2085c07a821d001641da01ec22101a5000602e8e2100be085c07a80010906127424c8e3b1c6a38dc104807f01c206a483b845509da38e420c841f1c6238f43468686800301740538f8f0ea600f46dc80011c5a02bc0b9841f0ea902be06f90e1030100060578000807b029c3ba845501b610742108e251c6e38c471c85a901c600f4716848b0001029e02e8e2101aa38bc05380b103f600047128e2d01b636e410183290209029e02e8e2101ea052c05381b481ab017471080f5040e052c0538db902e6107c71b8e3d0916000415e8e2c814f036c21082591c49000602e8e2100be085c07a803100020c84191831f1c5238bc715820700fa029c10e904c80030174710821701ea008c014800701a6169406a80f31b7238940b581fb029611e47c780010ff504160148023000e034c02e8e21005e335c66a820903f6080471d8e251c46042c08482190521029e812908702a61c0c189405d80ba08b4716831f064238ac71482470f1a029c2f98312814f091c3c6805d045a38b41908e29063e38ac05386791c65029e02e822d1c5a04141918e2f020e034401880a7021a24f2123c1051c4601741168e2d064638bc18f8e2b06f20c84714824b01a2085c018905d059a193442b8e34845b249402e82a11c520ca406d8a5c84070a8c714405d8052001c02e81f71c520a8471685a5048d01760fb8e29043a017471584bb048d01760fb8e29020a388c02e81f90373389406d824680bb120c1018e2f03ee38a403081051c4601ec10b8cd719aa4134823805d093238cc2ff81b9077a38c41508e2d006200bc16883310ce211bc3ad41b98906101202ec1051c4601ec10b848303ee38a4030805d0efa413482380f5005e38d416b8371037238ec24e8e330bfe24fa101c203043b038471b401380260a2a101c1051c46080c1ce81f71c5201840838217006200bc10e8e2b04960de411682cd0c9a38d47bf893c845b01ec10b905d015e433a10ec30d05ad086630386090d99085e1e1830b03ef00bc14741819c62106c3aa414d891638d423080e30c9a0efc22140af891638da04ac48b063a413200ace33012a17cc2fa85ff1c7a38a42158cd91c72389c00a867b0d0102562d382230b1238cc1de848701c2001c20290470fae1a043468e3d085638e42db84eb0cfa1ca405787471c5e01f44a28e231c5614241c38fe8810f38c471983bd090e018c04380e1000e126c04a8e25029a019407885a5195e1dec1918e291c5638bc2ff81fd0b3a0c520a6c087093602547128e331c6236e40a685f30bfe35b4714414d890e03840bf8528812b001c06d80f31b7232bc255403d81c200f4719868f02cd00f671885a9012a108c6dc803d03021a3c32340958b52038471e8691012a12c2071c0e11c6a118424284a8815f038403180db0852389471881ff209500ee0a68402801f001c18583110b4a38b2004c7450625001e71b80e1000e38cc01d8e290012122471d821d0432084c7108e231c4a003c6dc816b07460aac7c78e3d0ea6093a007c0071c661f6471b8009091238ec10e8e210426389410c8cb701c216a40b78894801338dc070803b1c5207dc00482491c4a038c6dc80af001e38bc10d8217043e388465b8e3b02da08b471c84ed063617f2116c0e31b72001c49d400f9c6e038400480e31b7202bc1248e25000e38cc01d8e2900c207dc18c805d089e003c710821d1c76169c1168421056e38e2007c03b1c52018471b80e1015e07dc18c904d210e001c719828b001e)) (q (ReplayFast.packedGroup 6 0xbce4988a790736284a164c6e511dd0a3e1c98395140d082678782a71c0107562a3818d92aa1b2435f86c50d9604c47db86db052e23240ea80c3031a1f2445b819f0852107430841d592aa1b2c0ea820884bf0c9c12f417d996205f2125ca830736286a104c12f10ba0f8c1c441d5869225520e8c63f07e21514179871b0e3a24a20a8c6bb0d7a15143f741018db6040426c824a807700ec48941498e3e1c6434b403b83a207540e58e4680230824278815102910036008800d007500861908020841708842db41b982f61c42010c0211ad102c61b58afc81571b443698c38813314fc2bd82c880bf02c4055402190e201341928633066e1b2c1288283106a026430084230c2e0c7c0a3832900ca06e42158637033a2214414828f1fba030c06680d1061601bc416853d07ae10e406d8305048208cc2cf80210f0e082c22b837100be13bc18d84ed1e5e1a3c79b405f80be0de42788f3f1dce0c3479843799e6a3b8c796830d80f60c321b8cb7f17362e444638b8e864b0ca4128804d00ca0de4117828f01860dc218fcd69064a0ca4128804d00ca0de414780c3063e064c11783718c16103429e43259ad201940268251065221c43198283051e030c1c48371070e18e431b842b064a3f7441483b30e6e1ca41c1432580ca0134128832910e218cc141828f01860e241b8838701a203347ee88290c7218dc21583b30e6e0c921c4cf4b10590e1e03784c519e90c962cc8ecb1d920c9475b43839d723ad41928eba86f3013414185c91119054e1c4815306f239021bfc71d07710de62328ec486eb19c47ba432988520ca21b8c04d071a0c7a19bc2510eb90ca6414832104a222144388fdd1ad21074305804d045e09f414185e707de0c1440e8786864b1a3c18d432183260c7e4148fdd0761084e2df82130b690c6e7a68c9718d6145462243198db61d8208ec11d03d90c5e6d585770aea290218ac04d0f01074e0e988a486270c4c18a89bd0a2e26ba18ac5190a4a2e6a189c9ad16fe147c5c6430d89161efa177c0cd0176086c107877085cf0f2c0f640f38aea0f7440d80f2859b0b34603866515bd0b36331866115610b1e368865b102d0af625b874a856f128c34942b18a4233b20b7c58d02dd0aae018801f02850a9623d8d9e82df06b42b6816e82230a94465811302222c8a152c9d1130e045c4d342a383aa11b214acbb70caa2f0212fc6bf0d6e1b14365825e820f041c40341f78cc207da037c6f100dd052624981488517196417340398e1200e20abc5d302ad07ee2bd81fa825f151c097400b8afa002a130c52d106507ae33586a881d707ac075414b83be052a12cc543058d069e2be81a6849f15a4267424b80ae3f12124c57b0a821cbc2da42478afa19b413041818e62060211fc329052908b62b883dd0a42211210ec5710b61086630b8846842f1cd419b86670c7a1a82106c6d906e905ce335833502e61aa2103c4370e0a10d2097c12f07e60a5a101c63f1299080636987d083f7150416e41f98ada06b423341f78aea2c820f4c6711a29070e36c8d2c837318e42e041b5835232a433f8caa835319dc66341a58736024c2bc8f5705d9065e33288da83230fbc41f4181834a3e5a0bec049033505e628a804e82e709fc141866b21b104261b786291369022e045810882df3eec42d87a90fe607a41bf416b87360e5454f41678da6213a0afc0b1126e21e20adce0b08be38220a9c3891d7d007600e802f0279053e42b80b4829b1ccc12087b6829703fc10681c081d703ac086c051014501be29d806e8217159c2c68cdd0ab9022e154808a8213022c153829b1bd5002e35786b900150416017801b050103d66f085a71c3d03ce1ee8d4a81df1724319838281cf1c7424040e388262c6a070c23f0b79037e018801f027502c66a680b10a4a149c60b40db8e360eca06ac369166102c66a68c591a9a148c60f40af9892163c63640ad8c2a31c2055c0ab13d6274428a89dc815702ac25089c88157148441240a7814e3ab40b88dde814f05fc0b68dd2812b0dac4d2408791aa2c8a031c89d120d01861f688ac80bb1cd4402404f896a0f742ba84d0802b09d409c8362802705e40ba818502f9003e38e81f4800f3f341cf4001800e00044924007800e38b2005c6710f39002618f80ac800f00046dc82b3054e389c4148e288007013c8024001801638f400c80650002000c2f985f70bea38a471981c31c5638dc070848b0d1a001c713804d04a200d41dd83c907a238c42228e34800f002c71e80030bea38cc0af800b1c7a000c2f985f51c6638dc2fb8e29038638ac00c80db1c4a001c20e84211c6238e42d4814d093232bc0cb40039c6e003c71c80031c66002c71e82bb1c5a1a3407080db1c4a109c7188009002a411c71d87d7010e004a007c0611216000c719800b1c7a1a34070849500c6006406d8e2502ce1f5c22a9047080a101c1e084e909d613bc71a8e3b1c42017424d800f035101860018e33001638f415d8e2d01e21a3407084950032036c71280070c2632bc0308e31084e38e40b387d7208e101420383c109d61d4471a4061800638cc00586131c7a006400382bb1c5a03c4657868d01c2036c7128009002a411c71d87d70936004e3438e348007004c2088013001638f471b868d01b6389424e8e3b0b4e000c64784210b6d000e009800b1c6e) (q (ReplayFast.packedGroup 6 0x3e5a18ac32f0b1235ca116c4c5045906b607f813c82df06b40b78861021505be1ca816e861f0e6c16f42ff80221ff43cc821f1ae50bd611981290456171c18a81a2859308cc094822b0b8e0c540cd42a5813e16140f8429f8e6e33aa063c57d018d054e08085f0801b054c0b8800d1a7611642328dbc853338740b88ecc8513162c2d741c18436144202dc05b0f0104060e08949020a20da004c00902010a0600482a4849300242e7422d80121aaa113c0090f99075e00481d6843300241d2420d801221720fbc0090ab507a6004856083cb002429e41c380120ff20dfc0091421065600487ec82bf0024470415b80120cca0abc0090a1d05060048f68820700247b540d38012034a01ac009006903ee0048f4a81f3009467640c78ce2201205cc4b50a2e129204bc1e902ad019e33888a680cb15d41ee822d0d461a9414c8d4a80c707dc4444025821e20d2011c0090266152200bc7330d2d00360ad8dba8013002400680170046152c0c04023802e00241dd8d1a802f002422885890a721eca006c00d00121cc418788ee801b03ec004873105ea031c05c806700ca005c01281030046003404b8fb106ce004c03186bd0dbe185c09b82450af6051440283d90bca09242c4828105f60ecc1ce872b10b6202c192409782061514004400d820600242a284e901f6002400687ab11f5003600483670e623ec437686bd020603ec2bd81450bca003407c4023820613a407d80090e62008c00b87f7053e3ec404b86bd047604ec4df410381f6346c00487c701f600243988023002e152c7d880970d7e08ec09e822e81f7002467283bb0f8903e6439867b10ed025e00487311f621afc1d18d1b00121cc411780970e4215ec08140cb9baa05fc75740c982e205b46f0406b838e1e62034c4b50401011613b866f0abd010639b850a80231cdc82d40098642004429d87f506f2002438e83bd11f6010441a810f032a0ed41ce88ef138223a2020c8df002214ec1de88fb11de1e443fa837906520ef447d8041021e23a444084630fba23d43f887ce8083004429d891f0592144c3fa8379065200242b283bd11f601ac034806700ca066c1178223188e08641e440118fea0de41de806b00ce01041c380108083247c3fa88c9021e019403381a104460de419480090aca0ef447d806b008235c42c485ad10021f7c47484d309661a9403783c8808301ac03288e911de118c27088430c8a0322004c3bd0012010429887950fed010600483790641009e09b87c30d9622f2006c73505ea005c01283c106360a02004c00d057e002402083bd0282004447d80450f2201940348009004e0ebc25e8041077a031c065859f0e360504111801111f61e242128477110210e42b985ad1002200c3f9883d0192253c7a2896081930b247a14045844623ec3f287b3041a1e92013c3bd0082002405c80c70282091400682f5019601a403280270046005c01280f90f1e0f0439180c9097a178c14082ff0ce20cdc1ff81e5032a20d40df859905720a9c7488ed71e22398c78a8f13008a3c5a064c025002e1e3c06480b902be0bec0ca8383067103e61de8041001202e40638141048a0bd4034806501f2022c07d81c3044e08ac40281950ce20792113c3bd00821fda106c2c9188d03ee17a80c901720ce434a88050fed002600683bd008205043fb820d012e031c1de80cb0b3e1cd43fb88fb017201a4033802305720a9c1138a4b075a00243da81bf0f22399c76d8eeb01f63aca113c0691dd23c5c2d38f14812f0bd406480b9002e009404b420d8196031c034859f0f6603d615982a71df1003602083bd0196031c0348065001a167c3d98df9053637a2006c20d05ea032405c8017004a00341e08097900a0ee417d83bf0671003602083bd012e031c065859f0e6a1c6c106814111f6089c006806900ca169c6fc82a10552381407a8a4b084a12043e5422780ca1e446ef420d80820ef404b85530196031c0348065032a1fdc36e822b02be167c3d98df9054238120afc2f5019202e400b8767075e0bec19c820d0f01025e1de80410022032c063806b00ce01946e88e1111de13c42cf8e1a802314d4467400d80820ef406580c70b3e050411183bd0082025c0b188fb00d201941e8815f110e089c6fa83db02be07fc03580651c1e124c006828900210f6e03380651b9d057e033806502be373a1e8c0651c31057e035806509e2383a04bc06b00ce01940118017027a057c2a989c71ba2384404b8e1a8083050403580670046005c1e88d71027a346c117806b00ce01021e8c3bd1a5d0f2644088e907b615cc2908c46866f032c013867106c107e61ca81f88283050411983208283008c00b83c9066e0504690886a8783005c01283c104f90cde1de83c9066e1fda1e4c32906410f0e334805c87130e241b143c185ea005c012878f1a610ef61de8321923e0dbc43540f986420a9c07c43bf841a0a021dec54d07450ca6033806504660ca21ddc54f0747019c032824103410e0e334838287131b2c4df43879a5e35c2116c66104590e0e0358065086a18f40f243798a8e04c446443718cc2170c3cf433780ce019429d81a0865304a40cd4327826e17b445e429f8a820a7c3fb432592061cec488410385ea008c00b810302790c8603280f905360c7e1508de4863719ac402430d8af61ee2185c57b124d) (ReplayFast.packedGroup 6 0xfa2055c6cf0155097e1c2825e8433155c10c41e983d204ca14ac2950cb6194c5da43bf8c621de40ae43a5874a0e6c1c98a30875f0e544fd43a595360e5450141c390fe070a1c3c05907fd0bd6035861885d7098c26f4229845215dc2b48a2084532e042b68a1e834320442b784cc817321fc17a40738a4e26ba035c3f307c6088407d889a800b1164002806b04521062035c61708b20014175846e800b11bc22c806b000a06841e0839b08ee01cc05c41a188b201ac00280ef03e618ac0d080731f2e01c411785f1019a2522172c68511ad0696095858303dd068600280b98c56055a038c07114660e4c5024071872a0e6c54e406b8c5601aa036c2e500d901ae002846d000a06841c3818d00d601c405c418d8252185c4c282330456182c0f98413009a014c3af40738c2e04a44c28233045601141a4834b04f60e9438d8721076a0ee40fa832314ad01c60d081d508dd01ae237818d034201ac098852a80d706842a680050dea1cdc1208041034e079c1dc8071113e0c8c19580050c2e1b3c0228073075e11dc1df8339034a02ec131806a831b11bc0d084050a9a06342424405800a068430b8737080912162a680050dea079c038889e880b1534120804107720c8c06e80451fad009e09b8027117a09ec2024483843e1e621e4c2f917b10ebe3118c0a875b0fbc472857d0cda1b04402432187e20a5c3f785cb04410686002815786de26ea039c0050c2e01cc1e483af04ee22fa039c69f05d60f52038c00508de02e42a686170482010403883ad01b901c6020829f0646006430b807103e608bc7cb80210c2601cc20681570671037606e821b034102e631580b883e7006430b84808173116430b81cf017103be13d80ee817300147a6846f08b21a7c30b82eb07aa0c8436783e717322e2c34f80050c2e0bac1ea801903e602e413d848088b318ac00284588903182c20681e488ef18ac23b447b8a9a21220d3c7370482069a23cc4b30a76392a223c4470a42149c4d6431b88f20c6c5c144798a42146c5bf4407975e14845c54321800a28dc23c84070d3e18941904479880e187c23c856f0aee296a23ccc2d0ae62922210c42113f511be315846e88ef188c533446f800a11b61b58afe88b318a45db4451873228aa203c407149a15cc61844078ade15dc52f43878c462ef21aac3ed09010c6e28b8b908453185c02241f784ea04b441b41cd868e0c6c41a4005870e00120c8c1cd117608a47694167917e0fbc0c887b11496172c0a7409b8d4a1b8c04d8b771b222eca083c6e3080d001608380050cce006430b8167088a0d540fb8273074a00c40f44447936614945c1416782ce1062057c0af0b1a22e2222c6c906920d2c211c15f107d041e0848005020e108a002c617000a005c30b8005021200f601e83788357219c0d54005888a00143d185cd0d92199c0b38446889f113c50083951531113e1cd8393145d111e30b876b0032100420c4445800a113c211437b9cda2c720a3c7350bd100160a3816706f6199c39a861700090dee1bd844508b211420a9c1c7068e054a002c6990832085c33380190c2e157c13d8273074a00c41069005000a0cc62c3805c800b0cc400244198c46234a0a3c7350c2e051a17ac137064e08bc164c3f307c60792128c25107260e44537425195060e5c57640178cce005a0f0c6cb06960782099cf97045604cc0f2402380460d8a0b3c7350c2e17a40b382510845041e39a810684a31cd40848107930a08cc16482f5076a14ec08341db84a215cc2bc8b7282cf059c3c181da82cf059c22781db83b6111c1ae4249849218420edc41910320f941fa816714fa0f643c182730e6a00640f286670df20834117810f08ce135c3ef81da88cf0dbc4d644659a2e26aa22fc45f151e1954549445f8cb2198c5da44559f2e08bc082891688331064228c629144910660b38419089f0754084441982ce111c1bd844508a210641cd86cf08921384227826308a911663678451056a115615d81a488a318a45ba444f8c2e08ac7cb810f0c1624ac20986291725111e39a82e284a328742b88a2282cf185c21187830d3e206453e83d907ea09f412880e302ce0d7651d8b6d0af2287a0b3c35d08420dac5788a0915e628f428b816681c71bc4071432191c60c8461544458c522a3a221c2410615108e314835a88430e5c1cd8a08883318a45c244078dca2e521e8c56b0ae231b2182c30506050f1e1e383d0880b09cc07d43198ce20c620bec5831f7204ac11981f502fa07ba201c5790ada2dc2200c221045d0e8e54a839316d107ce52183d9074608aa0b3cce702ce12d408b8af2819b03341d381f287d30fa447243af8c460eba1edc05300ae07d21d7c3db075d0f2631183c9194a195c60543f787ee23921fec66f0f390f6e329865f15c10f4653d839307362c0c01f8a148793194c32e8c08878f0e5c1c88399153200fc50043c18c560efe3118ae2850319bc14043bd819a0eee05d8338812b0dbc04a43af994a196457143ad8a661e5a1d2c0190c2e057c11382da800b1c4c0028854860b36b418243a3821e059a1c3c6170f09015602a8049086d0e0e293851b13ad0de612083c6866f151c0ce4221827208820a3c6690d2d03a60a380e8866719940d24221824a00d2070c22101c10ca62a681e6864b1974327432191c615dc52c431b82ae))))) (q (q (q (ReplayFast.packedGroup 6 0x173401140ef81520f5403686e1004e0014165871b01de05ac1a681c506c60e8a077c0ef068105ae1ea80ef06c60d0437a83a309e503be11d83ba8153242403683e503d101b60e389090dea003433683ef10a10036036800d04963e5c055836f06ba02a431484110ce6144c00380ef1355001e0558f9706921b2435f86c50d9608ac36e82e90816062c28685891abe06c4833839d076a0ec439a800710ca12aa077c6cf08ce07841b889b6815308ac05483a5170a2d8c5128a8f16ea1b84148853b0cca024c2778311056a3972055c22b03aa04e4147400d80da02ac00280ef04963e5c115810306ba1afc364834906961114054815f05960f5438d86730776144c0d881930a1a102c22682e908060032077c0ef1f2d02ae25f88f304c20fc42968139044e0a62036c06d031e09340558317059a05ac22484e10456043c15e829102f2130215ec0ab059a0c5c22484e109e22e320bccb9b16fa2e340bc8bb0849b063c0368f9706921b2c0ea82f50f820b340b5824d0da22ee2126c44909ce2e6c51689bd1762088628e83de831f01b47cb807181de11140da406d8dc201b4038818f0456043c11082910636092c002824d03890a46120829f0082120c2de424d860620e42678a888443159423d8a36831f01b47cb86cb059101c60368f9706960d2436481d501de057c22282cb00e21c6c12083ba80db063c03686e1074a092c110835d0d9e10ec41d8313101d0886330866310b101b60c786e10d9e3e5c1a486cb05ea09341d284c903b6092c11584110876112c1108139107613ec20681f31e86182c20284c500da149c31b89db065a1194176424d9f2e063c365834905ea0e94264841103b6092c08486cf07ce124c2cd806d17920e0a0c7cf9701de063c115810f0579063e364834b0692057c16587210e360b4c22286cb049a0a6424d8221083e063c25683d684bb097411380c305210e3e31e897885d3047c096803485cf0cb41744101868e0e3c35a810084cb2614094823304560d2c1dc83b505ce014e02983c8808f011c13283e086c700141a0868907aa13dc1b18a910d9e0e4c19688531756128c5bb43638d120f541a083630cea2a4a1b1c6e3000a0e4c1b18d570cea2eb227bcb650cea2d9a1b1c62b0d9e0e4c196885316da128c5c140d7870e035c1b143af9816198464d424b84960e4c1d7448186de25fa077c0ef0c661202279c313038a0dbc37289ae89e32e6c5168441137913be5d48a25072a355a276c005176a2e245d6806516f113ae1498d69118101ae1b789a8802b14fc035849b00660d2400a4207840e0c32163cb85143e0b1c5c5437187ba0dc226bc3130962071426b84d9872a287226bc063038a0e5450f44b18cc2196c5bd42c9859220b200ac0151f2e09bc20043a586de26d2038c22b021e01c211bc36f096101c6083831b000a07647a1883b0fbe08dc0e28071089e19d41d242378dfa33b411b44cf8cc619945f644cd84e6108a15ec107000a0dbc4c08313135a0af44d8406d80da09a4262c4c50a4e146c4c644c59322147c56044c3832616fa211c227084508e6289882a840f08e410344c198be30e42318c8a897732243308bfe896713cc5b044b18a3626ba0f0c6bf0826078224dc13901f510d624d817503063aba181c4350cc2198c55040ed81da0c0a21acab50cca2f8214ec5a3053a225a208c6630cc22a1207dc0fb05e9087e36888d881a7034c208843483831afc365821f038110ce205843285730ae432f865d0cb62aa215cc2b915ba199460242b98cc2198c557425f8e36097a147cf970456070c296875882d70a3c0b58a3480eb01d415c44af85de05620c5c18b0a2112ae7cb808b06920e7a0c5c18b0a0d12a60a0876b0e421302068c0d1017e0ce2252c39b012616ca230c461119a3a5a14cc2870e420b2a0c3ce1d02fe0a640c38ef2894309a4199449b9de605b47664499853206140ba8dd4819b03340a943018aae22da12fc0db077203ac12f83008803079420044979bee05d46e64495830a05c475842a79c3e0a9c7914477853637e2237c823110501d615082a700e90ae623782b908ed032e06480ca8927041c0e2448f8cbe355a246c0dd076900364dc800d16f112264148fdd0765121e018801f027911a63ac822a8413082423482a908dd082615f82a70412193478f448585720acc1538ef480eb01d43268dfc88ef3c343268f1288df22846f944699c2e1934700418f81a202fc7c9818e815b185462b859101590236046869288b33e5c11780571eed080625a8bcf04010eee1dc83b50f320c8c1dd40f38b8603ca1e8c3d117ea159c5fd42e38e660b8a202c6e50a360712201c6770cfe2ef21ffc403143a15ac51043eb944615b45ce43e9929611a204dc09b03890f8e5ae8b6116c601945ad431199d22e1210ec80b0fbe175c35384d483ff128c32e821d0fb61a4c24b831103fe3fda1e2c27710c634747cb83e507ea079219dc5c5101620c469c833b0c750e262e285d709860f120cac38502820652035c09900d609bc1c443c18c7a22fa193c36f1371016e09a805a826f07947cb4135864e21fc1f581e8824704d4091822680b71eb409b805b064d070e35f81e108160792032c52100c9025e2c28096832b0e140ca4027838621fc01341cf8c66073a071c63301c5054631f815080731c5c01c43858b96) (ReplayFast.packedGroup 6 0x119c12185890b261954292821912fe26c44d484b703f103ae37080250452069c19386550cee07140ab85d501d5072e0e5802483a7342441d87f30fbe076c1ca81d316bd076e684883b0fe6286c510858d049e0dcc19740f9973a03e40ad41d79a1220ec09988d108da196c3f987df06d62bd450481d399da074c127405f9086139c41d87f30fbe076402f82df061e10820bcc1a708a9001e0ec86e10dea174c0e28513088e0c6c0038263040a05e20e5c1a704c905e65d68d57171104be368866304da3d6207dc3ed01f502662be83ed061a14fc30c80990b7e0f4c80a80b481f71cdc7aa86188187354c06140ed88a22bfa060c3eb0ae6159c510405f93f62a345438a8b0a420ac412781cb1095009631485d301da0034097826300be03ec368817303b628745b981d50dc22db42908f431076202c3ef85d50182176440b86a707c60094269412f8c52174c076805f01f610440b98a1d03aa1b845b98b6d1aae0e6c542405f8c5203b402f81d5025e17540a9c1570cee0c9a097c0ed00be075407d81db025e03ae1b781d680bf017c07680fb03b604bc1cd815302f2175403284ed0cee03aa0bcc0ed001a03ec0ed812f00be0e6c0a9826f099205e423984ec82f31b7443a85c70cd60cd411e83050d06161c40a4153951a01940e0412f801a098c097405f80be03ee07d80ed02e609040a985c702f22dea0a9c04105220e9c0a9417386de26aa07dc62901f50426195833281f70424076800d04c607ac097817304de09d40f681d501f60dbc43741ed84c607b40208241073a08741ee8b8b0cee2e2210ec6610bbe20247a78fbb0b1216f20f6c6e102ae119c03185250cee26e2016c031005907ae2bc835d03aa12020e0ca870736287a084c0ed001a042413181c1025d075e4bf839b131107062ea8173819a092a097c661040a3e141ee836f171207544dc41098aca15e41bc848081db0dac0068afd0cfe2bec13f8677015611b202fca1f00ca288a01ec3dd09a9008e28d8af2801b008c01e810d0dea0d6c1d281c7001a0a3c0ea8b850dc2017c38684ef16c5017e08680230dea0d6c37083a503aa2e14006828f021200f45ba8ba9176e19746ab402380be18a401180a3038e13645ad402381da017c386803d021a04bc0e3800d06de056c03280eb0046209c0b981d500d60e544bf41738e1e0b1c5ae415b94460e545b0412f81de03b6076810985320032076c73500be0dac504839b14de02c619a866b0d39026e32a80b080bf18a4086805f001a0a64060809b06de00f4006829903b61b3c370843b1aae209c0758023135607545b640eb82ae07545c540239f2e0d240e3822b056e0cac12f80228137043401e805f001a0a6406086f503b613240ea88ff0ce6144c003831a80bf03bc04d805f015718dc3c2405f8c52028c330803d03b6026c08686730a2618dc02a836b0ffe282402f8a6e81470dac577409b807a076c075810d0dea028c11584eb01360a6444f86430182071c45b8f9706921afc36586e1038a101428985270156075407682e88157071c45b8447015626ba060c65b1ac5026e086803d01d6028c0e388b704563e5c1a486bf0d9613ac31484c903aa0a6417480c1021a1bd4321803d03b6026c28980ed8636102c2868d5f0115028e1b588d104ca10640ed8aef0cc201942028af115e612fc076812f08da05cc2e3823d014503ae006836b15fa19fc57d40c586d62d02061caed072a2822060c65b097501b619684a0807b043437a803d018201b444f82610211030601e80c10186075423681d50151030e060810d018603140e38290818b0d6c1b58af115de18d4031851715e5030e06080eb00da3e5c0e3829f0082104c0e08798818303ac01e8737021a09941d28f970456071c36586bf0d920d2403581ed02b615ec24d8619016e030406180c503ae16846b2860c82b71bd4370835d09ad03ae39b806d1f2e08ac0e3800d069203ac120854d0b7e1c8401140eb9f2e1b2c0e388b706920bd437a822b09d600f4086864308d2012e025808a80db00f4077405f8126398201ec05f000a00f202fc33503d6171c14f80eb0456099201ec05f001a099431b803c80bf017c006c6f51212071c006405f84ca09041858265021a0d74165839d059a0a7412085bd0b123eec42d880b20ce21f403682f302b6145c02f821d1a460d64595429d84ca0a74181841106d6056c28b8b28859b099412087930b790b2e020826586d60dbc4cb422d823209920e6c5570399074627483fa82a305440e8402d805a08b2164c73707590af61968332853307ac11580eb0b8d0a3e30b82610f0a227a011c023061109861158f97025a07ca126c32d056d07b629981e080bf0bcc036851707ba017c51c415b848216f42ca859306f21c840ad8d5480a301240f6402380a2008a0dbc58d1591048e3638123117903860708338834705b40db419f847615fc67b418f884a16fa0c5c8d106d619220bcc67716f105ae2b8885282c319dc549413386d62bc2086c6b3003e03be054846c81db2bec33a8afc81530dac050c67715f901b60368399072e27f2036ca730736283202fc39b073229c2013c1a3033e083c0b0402381da043405e82d6803f0f14036852f038e007c05486331485007e054838f00da009c37a8909004602840778f970a2604cc0f3801f0386017a011c6c90b96)) (q (ReplayFast.packedGroup 6 0x84001802b821a25340e781b480531c6c38883b506460ce2010c003071e1bdc20e83f5084e34a4010822702aa085c802402180060e3c1fa84270dee1074694838d0cce29f445f810d129a020c0428029010202dc183809f04ba046c028803b1115000e0a3802101c601344a68003016609dc0da80c51219000e01585e707ca0fc41f7806b00060084071894d0db2057c0e981410a7606d40268035018a01bc66985b703360e2c0a1819c806b0904062806e805700840718035009a00ac0598277111a1b2438588b6816700ac180827c806b1b644a6804d0042038c03580030312089c14082db0e4211fc29d842d0816050438d87210e2a013401a81910b6a033c037c1a107aa2efc1e380050ce60dac1bd406b8006013480280b7044e01ac16d8685037101ae001804d200a02dc01080e3129a0f940a0806a800702cc00183f10042038c4a6806f009a401405d80bd0d0a05ec0188029005e01ac0f28277027901be0188029005e01bc17480cf11a62efa037c04d02aa10746b884c7084e207c36f858910f60444678822300de033e0da80c58cf611b2037c1a1177e0314002806f188d000e0598031005200bc02682170f0a000c10680ce816702cc01080e3009a253408880cf0f0a03bc0268111019e1e140da4111806200a4017820c816700c4026894d016640140bd8685017e04fc0a7836106fe11fc39c8265022104fe05d80bd006200a40178d1d03ca04f6168822f076203fc1d4409f85aa0d941fa8003016e089a023c13f027a015c0e34039807208ec04f86710afa069c1aa804706e90186030835a80db1b4403641ed8c7a17a20f5ca2d022e2e320eec4db0e59076e00281b48313089c4724051831201420ecc1d9114609ac54041d991462b7a0ebc277003d074e13c8271006907365168a9703ba2df20d1c1a3088e2e342918bb081cf1c6c07341cb83ea07c407f8868838322a43cd41b78cee2f0a0d5c69f177d06963698e788347111c4de419b89fe14147c041918a0213f47c0418b834606ca06bc6dd079a035a063c72f018d05f629f8206824f10ac1a14111827e02540888460812b049c4e1406b836a025433d806a81f703ec1da41678eca066a0adc58d1f7a33b207ac34f01e904ce34f82470cda0fbc0d58f748257199c31e873507de0f041e782af081e059a06ac0d513b9048e09183f6824f0da458a40f5969a0da44f7403b80760a6c0c840a3814603d423b40cd8ade0332039c26b00e503ee68183b281f30e5c331809a818715bc25a86e90b1e030a076c74d0fb903ae1358204819b02a41ac82008187030c0bb816d0e4e118a061c4b50b5a2f2c401816908a503061a2817700d102a62c786e9068a218483240a381ea37a204ec09d090a0c7c6f1409d855a0a6c1598dee80df0dac037837a813709b4039c6d1013901ae1b7836b134101962e985db0bbe170c32d83ae808f027c2c28bd7008e07c2031c00700c202e4035873500e608b40b984670dc218a403280630afe08ec11c407380d6018400380b90dba174c2c2862d005a0f0c17f84c908ce001419386c50dc214841758f9680d7001c03581e70a9a054a035c061000e174c04d80730c4a01ac0ab40738ba6018404d800700d601960308007017205cc264806508cd01ae297807300d5026e03085d3000e00b40a94073825208cc08c822d130a1c74007834b03de0be41e583b080d704a4119822d0f021c741ed4039813e19c439b80c7047600e47ba402d825208cc297802d17ae1e02030c005000e0184035823b0b8e03ba035c265000e08cc035812b1f7201cc0d2406b8136018400382330b8e161404f88dd17ae07c4087846d11a204cc32d856f00d60f64238818b1072183c37080a30cf61d2c579847915f5028e370865b1a1207143a5883b06ae1a9c563406184ca001c194800700c205f404d409d87ce1e8410f409b91a204cc03280a280e732c419b406184ca018417e800680c3001c03081e70a261ff41ce831480c3001c030823304c901ae4688133031615bc6854061800e00fc0358735076a23440c5839d00c20cbc32a8663036d01ae003803f0ba60e84030c8d102661b841288d5680bf1cfc1da404781fe1cb2016c1270139009642184e710821d2441d85590bde07fa003c629000d008e2a1813100c1001e0128007005a008c0ea84c90eae08dc011800703aa0c9c32a80250eae00b437084df04c6071c02f806a804700b40038025008e1d5c1b5802315ed011e0038025008e243c01680c1013619cc05480ec808f00b4060809b004a001c2c086e10da2030c1f38449082e07142cd84e50a26011c0398ba314522eb45b387cf0eae2e5a039c6d1040a0d4c1c4405f899203042408395038a1014039404795ee10143ab8af2805b1cdc003802501f60262003c0eb008e062c36e831b088e017c32a80cd0a4223b450f8007072a07042598709068e07dc0e6802d0cfe2e1a066c0eb008e017c32a844703161b7418d85d311fe001c0ad8709068e071c06681f7039a00b417b405f99de2e22023cd09107603ac0ec86e1004a115c368805f0396071407c8b811712239c47584df1162011c19d40f99a1220ec3ef86e101f2074c0e3862f04c6137c5d141cb8ba6117c2ea829480bf342407581d70baa017a075c0eb0a261cdc012857d0dea1b440e581a70b7e20bc10983270626) (ReplayFast.packedGroup 6 0xc04a858f044201544008b8d0fd62292001c3ef0d3e0e1400480030042076c0654021a02a3e4c0a74019811601ac0228909002202cc04f802b01c60064222805c803301ac04580b3013e00240228909020602dc010827304f600ac0718011045e006402e8667042e108c0188121048a3e4c108861b066101761b781b4803301ac117808b0166027c0108273005201144848103016e09ec015800300220024065818b097a017405d80d10032017c167871b000a231405f401980d60114004803f00d6022c059809f008a242408180b7003102ee11780451212040c05b802104e609ec39a842300be048400c405d92120ef4333805d084604842c34029808a00a411786c30df606c417783b08053011448486c9069611140ac815f0176083c01482da817f08245e140bd804209cc001815f0866050205bc02104e614b4190409f811601ac0228909003a004400483fb077e02542c7809f0a3a04d41f8804f044a1fe41ce80b70272049411387a305b61c6c06d83bd01f502de117822b069612a204fc0950346154c04f810f02d205dc11580131d5609ec3a040b382e62df204fc36f152e2e3433280c300d102561b78b9a811701ac022801d1126220c398836702a2253435f86bb0a2608bc48d846b01070f54087808504022dbc5cc84a3021e0f54042820102b62e3a040c06f002101ae008806f08d60d9c289894d02a2224c035801d00220204041817f02da05dc0458085012a128c5cc804b15fd0256577804b16dd022e6e286311b9d020e04180850186021e1b48af2810b2e2c33d8b868107020c1b48aef064a2bfa041c6d30daa2bc2040c36711061aec398842705ca0b4a035c66d00220fbc16d86bb110601ba02ac107000a311a025c5230b1e1ba4461804b0fbe05b466d404b81b2230a023c0c30181007600481a10ae6159c00e8199006715141b3401d80221bd41b6804f00c60e9409a8af48023007400889af097e011c4de8063136a21bc29687ef0b9a0c8401c4011808e26f403189b5001226cc019801d10de00141f88011080a15c42b989ab024625fa008c047137a018c4da801104c9011e00e85450d620ddc4dd867b136d00ce4dc86590ca6015200ec86d001226cc0d089ad003a00cc4de894d135e011c02589b50cc6196c02ac9890f0a26ea025c6510b1e12d428a804b0b5620043ef84d107b225bc4db867f1371012e345846b1375011e374858f096a1454369834500d21ab4224906503fa0394271848b063a03dc27a40338dea00e403189b5003a26b400489b3078a262437080330e6a26ec315848e80671b8403189b5078a262400f801d135a00244d984890066038c4db86231aae197c3328157025626aa019c063136a0f144c48009136626b4290801d0da606844d780a90cb20c9a00ec01d136a00cc03189bc80671c344d686d3001206844d9894d135e1454441873104021afc066810f045e265a00ec9ad001226cc008899706b209944de82030e622f3c4d7401180120f144c4839b072625fc01f89a88013002400883b7137900660e388350be203fc023401180321cdc0088007074a007c24482e504c60b240b980450d9e00244bf8989021212f200cc6f500720026004849100de002424885330dba1cdc008836f1246006400e8f970d961b1435f834903c2204c24d804a803b002424887370a660dbc491801900220b94244835f003a020c24c401d81fa06c422c87690b710066117822b0696070c0f082e51ad209d400984af0979002639b800901020064117822b0d7e1b24244860c803300441db804f06de2e6c00c8b8d08821f743f480330a261cdc00e848700aa05c40b6806b00960b9402b84bd035a02141d580c90552376a042c513037e2dac3bb8ba68097012c3ac406b873e22cc1d94055971a12d40e8806a8067006404083bf06de00441db804f06262e3408980330f0a0f145e28bb90c4e3a8424c8193086900ce00883b7009e0dbc5cd8019171a11043f384f9022615dc1898081077e002401982e3087900ce0278a97073601545be81cd012605b4722401981020efc00487370af614fc0198139098600640c381f31f2e1224041c2a9057e125a00cc0330a7e060c0ba81851b96375411882430032034c154849b051a3732040c36f076e1b9a004c3b7001201be13286e68013002401980090af614fc39b84c302f90026004816d02d20edc008804f06de2efc5cd8b8d0aee11043f187e708ba13e403787850cf62f12037ca97073635bc0e68133177100261b783b70e6e004437983bf06020024189804f03762e6c5c684b508821f743f4806b89ea16445d34009801200ce2f6889a801315ec29f81390936130c01981b3086e04dc12b8008809f0dbc516404986d229ba008c0110ffa35cc1a68724807309944de4011876e1ff40088d73090635cc2c9849d0afe1cdc00887fd03ce02fc384853f00721b7440283471f2e096c17282fb0c2610c43b186f30bce035a01cc57f002235cc0f3853f0ffa1c242c98589073a144c13280d5010e07440248051007203d404a80ed009d01266b9849d0e6e02fc0688049029211f2024c1e70a7e08ec2bf819f037a012421887a703ba1d0a024c0490395014636c83fc809b1b443318f608077201c0ce4035838e20d40a080ff13fd00ae0e78d69004300ac37b85cd14fa000c149808a8007))) (q (q (ReplayFast.packedGroup 6 0x7ec0a2857b00b2096409d80df004a00bc07f831900a216fc09385fb052600cc0df83ab013900ce5d98bbb1aa60ffc0754025802a0d443988fb10d7a002c0a28f7103f6079c02c813b005e0a146ce857b0d72129c36b84c3052602740c7857b0ece17840128bbd1766289c5bb806d1521002e0058731094e3dc43208bbc8017129c019865d0cbe2ddc25387311f62002c54840338e623dc431f8033094e2e1a019c1e7002a00a43988f710c2e3ec4253884d00be01740f3803314a212d403983971402002c51f835700dd017e2538bb280bb15dc2b48a5280670e640394015802a129c02f87311ee21904034401580ba060413187311ee218fc3208fb1094e0c0401981e70c2e1b7c35e81450af60bd400a8d1107b2359412982b90b122ecc03288091e9e01c2040c32d094901c6395839d0f6a113c7c28b770af2289a019c4a700661cc47b8806b8c822082019c05f0e623ec435e84a71ee219040198fd100d301ac61e4033894e2ddc2538bab0ae21cc47b8863f0c823ec435f822f0302129c275806900be185c426858f177a2ecc2588b87094604c41df89b705ca147401982a1011901ae33b8c3a80d31cc4253884d1729017e3988f71094e213402f864118c619dc630405f899600a43988f710c2e129c25a805d0302190431f826300be01ac6478c9b00d20ebc0378c0a80d71cc42538f710c7e2ecc39884a71ee2185c014818104c612d432d806b00de19dc604406f87ba078c01e406b894e00a402f84cb00d219dc64640698e623dc431f8fb10d7e1ae40f380c702f1017e23187df100215bc28a858f138216b41ce8223070101762538afa807735ac0514031847e35b41d940299b3a00a401d8031022e28ac33d8068806301a402f8d9d006100a602f8d9d094e02140f3810f1b3a00a4034803b0e62213408a89af00ba26ca034c05f0076367408784a7170e045c08a8a27005226da02fc03b0daa367408787311f621af4253884d012207ec39e829707d20f6402f8b95144e2ddc5de8bab17420e6432e84a305460a2202fc7311f621af4087873d03f6024401d8d9d109a1b5433d8b9914562dec0568ba5073212e47b18bc0807736743988fb10d7e043c11784a7104100a63988fb10d7e2134014823301ba0ee40ce803b064603c4658821b0036047419c82a505e20ea202ec115021e19ec4dd802904660e74074819c80771cc401d83b480b70a7c020832301c1015e5478063152d015633d86771775013e31f8366807b15d401e404b8ad214da024c863121101162368b5880731974126403584f61332019c495092d00ae251816a80531cc4679402587da1d5c29f809901ce0b8480a820a804715c4012402183d62c0200bc63d002d007603780388033106c24f4009803226f458080091772248c00e822f1f2e04b408f8273036e108c5e2401d924601c2004cb01003200740048a96803b174c4de82d9003a15940108023145a04a4297823507b61e02011c5790aee2df40118b8c80432ec40d0857300b628b200ec9bd003a187415d8bbf0042063451640218cc609a416c86d10ba607241cd8f5905822f0c162810116d500764de8021145a0e6c134801c804309a4094883516d60e4c00ec2051785006621e8163000618dc008cbbf0cfe2f0a004c5d50879000e004800309922ec40048367002215140d040118012000c44186ef17221afc39888930022006400e8a8d072e0e6c1c98af714462d8423783bf045e13ac1728b9d0b2e12f42c880a703be341200ec893003a2eaa00cc0090006224c5d58019003b1e1433d8bae803300240018011151a00641b48af68033220c3778b9106ce144c35d86bf045e15140878b8300d2198c3328ba912362dca001c01900060074008889311060d9c377851300421b442a2802b00521e1401a8047010900c633d8b8a805300ac01480190e620d9c2a288830dde1afc11788930022007400180210da2144c36b8455006200cc0418097006a011c054839316b900d65ca867b173100ce001801906ce00a42a288830d7e1154117810f0022007401085130dde1ae4449870700662e545b78b7f0c3a03ca019c011003a006444186ef06ce144c004800300421b440148545005600c435f84550e62011c0548393007e2d72018ca89008e2a1a015c02900321cc423782e506ce151444984eb0012004400e80030042220c37786bf0d72198c32d802b00621e14208870708a900c632d8b990b1e18742cb82a68053004400e80030032008444186ef0d721cc4014865b00661e140188b988067198c02480108063196c3c284b115fe0c640258b8a80572a443c28bbc8053004400c88830dde021c008801d0006006401086d106ce144c014804706d22bc2014c033003100861b388830dde2e4c0108af9009615145c2402191061bbc5c9889317660d9c28986bf0e6208bc2a2810f170a080433d86510d2e2eda00cc0030032018c1d2401980062ee400c8bbf0b86007400880090cf618745e28785152e198c134821f07360e4c027803f16d500660018bb90da2248c00e801101022f0c32a81b7178a1cd43c28a9700322e6c37884130c1608bc7cb8057020a122412440198a3a02a4061839b171a02e402740038d6601ac0228909003206541a5822f011600241c288bf04f609cc20081a303d200d41258011009e0894014869f003a) (ReplayFast.packedGroup 5 0x1cd400a81ed1771005600a86d5002e2ec45d38567072e2f0c32c8409035e0f9c2cd8a2d04ce2474102856305760f64097833305da0b0c5be8089011e16341f080b50872013200ec017176200742b38030803b005c5d8832d0cbe099c1cb82d90daa10240d782ed0042189c3108bb9177e1a7c5be8093145a2f0c01f801c80431b5432f839704ce10ec413803916fa2f0c01381ab0049005e0198a2d006a2e342bb83510042005c5e2839906d226f436a81a716fa19740d283e7035e1f8401b8a97174e12dc025803d07b22ee4337843f035100de1338080806b0da412c89bc802f0da44de801708862e3200bc01717720da44de82410b8e2a5c331835103b200cc51683990daa15dc08b8409013606bc15d84a5034e2df2019c369065226f200dc01b022100c632588f900622e9c1b5806306de2bd45cf89b1003e00d413d8110806319043de8002805f20d47ef402b8c86179421740278cea2f0a012c2051771007615a8b6b05162a5a00ac01d004a005200ec01d002a01dc01389190053007c139827b0c7a108c0888002803b23dc00a8063120a01ec03f802703ae007c1b7889104c621b432f81d5003a07044754027802a0dac45a402580c6241200ec07900fa0b9a00ac01d002a248200ec8fd124200042898fb50d3615142a8890b034221b447886eb11ee163c03d84b902161054475816508b500662a88000802b152c000401386d2058c00e80030c7201aa005c403178100060058d9d000219fc5e0400b8cf600063988f710c7e1cc47d886bd0016000400c80150052129c7b880130c2e03e45d940198aca0a1c0d04013801600543988f710c2e129c4268b9517662eac548826b177634e433b8809177a3d3c4a9887480033674000800b002a00a43988f710c2e129c31f8bbd17562a4432f83970daa0cb45d980f9005606841f68b768003002c00a83510e623ec435c84a71ee2213436b803108520064027800100260e1c48a8597015e00ec42f40138e6221341558d7d04661232000c04f00321cc47b88429094e21340008043004e057400989b680030b6400580290e623ec435c84a7109a115c03384750b2e02bc0008e9f1b92061401b401982a21cc47b886410e623dc425383f300323ec435c8319139610a401883d9001600541a880290c2e213401788a70b2e02bc1e880a304c60a0c12982fb004a01d41c88c991f0e3292012c731094e00c400a8351004a0a0a017c4dd0b2e02bc497402584a61cc47d886b90d7a129c16e88a705f61c4403a814b04aa2f4a00cc7311f621ae418c8f71001621342cb83f90031002e00a83510e623dc430b8fb10d721af425381e70016)) (q (ReplayFast.packedGroup 4 0x44000800906de004c0018007001607540318a25176e2404016822d0c562dd439b83111752008c684400b8016004c00880010012007c13d81d7000600540948233045a003c02980a5005e0ec200ac0070029002e0098049000e000c00d81950016005651586771451002e0948985023208cc2c2816703de085465a40078006004400080090026075400581a1000e007c0eb8263000a00541ea8017150e2a545428a8d0946148433d833f1522163c0e78a88802f1b840d086cf07360714203831b057a19ec0e78b76802b001434f86e1002a0e6c02a8b8b175e2f044ca8d56802b058454a40078002004400481c9000e0052005c011000200240e480070026000c14f81a7001a0104191800b002b2edc33b8bb48017153400d804903ae050402d80d1077a102c0e780bd0b4a00aa001c0110002054c00440018002006400186410c72002a000c0191f6a1a6c00080030a26152c2a2863f0cf600540d08bb3136e2e545d58b870cb6011a00ac6d10da62e12009c0110026265c00a80191601005600886f5002a028402240158d660182008c36b00220da400c869b000626dc320867b1375004621e8015152e02ac0084015802e2ec45d3856706d226f400e8bc50e6a1b5400a8233076a0e740108b6b067a0df45e1402185b200fa00ac01d178a) (q (ReplayFast.packedGroup 2 0xdbc00980630e6a26d40ea8b85000e289400281a706222ea401884b70c5e05bc5b140058022000400480630026000c39a836f136a001c51286cf001a2dd413180050016053414f810900ad00160088001000a0022005c063175207541888b750e6a001c51286cf1a1220ec0cb80b100ad001e016822c8007) (ReplayFast.packedGroup 0 0x22004c0008009000600140248028800b000c00880010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32450 : (runProg 6 (evenMask 217) (s32450,get4 s32450 0) p32450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h55 h63 h64 h84 h91 h94 h96 h100 h104 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32450 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2643,Z6827,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4062 u27 27) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z913 u84 84),Z5206,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1976 u104 104),(R (R Z5833 u109 109) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z7055,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4345 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R (R Z5325 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2232,Z6136,Z2232,Z2232⟩,⟨(R Z3119 u92 92),Z7516,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z564,Z4741,Z564,Z564⟩,⟨(R Z1471 u61 61),(R (R (R Z5465 u27 27) u91 91) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2391 126),Z6484,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z754,(R (R (R Z4958 u27 27) u91 91) u109 109),Z754,Z754⟩,⟨(R u100 Z1853 100),(R Z5761 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u20 Z2673 20),Z6884,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z294,Z4227,Z294,Z294⟩,⟨(R u28 (R u20 Z975 20) 28),Z5258,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2032,(R Z5858 u117 117),Z2032,Z2032⟩,⟨(R Z2930 u104 104),Z7168,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z472,(R (R Z4363 u27 27) u91 91),Z472,Z472⟩,⟨(R u71 Z1161 71),Z5379,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z6220,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z7627,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z597 u92 92),Z4794,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1569 63),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6604,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z803 96),Z5010,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1888,(R Z5783 u117 117),Z1888,Z1888⟩,⟨(R u100 Z2709 100),Z6911,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z324 71),Z4279,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1023,Z5278,Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),(R Z7267 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z490,(R Z4590 u109 109),Z490,Z490⟩,⟨(R u57 Z1245 57),Z5398,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,Z6296,Z2280,Z2280⟩,⟨Z3321,Z7849,Z3321,Z3321⟩⟩,⟨⟨(R Z647 u109 109),Z4856,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1672 1),(R (R (R Z5503 u27 27) u91 91) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6731,Z2507,Z2507⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z5040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z5807 u117 117),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z6957,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4316 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R Z5303 u117 117),Z1082,Z1082⟩,⟨Z2185,Z6052,Z2185,Z2185⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7367,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4642 u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5424 u27 27) u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2320 u61 61),Z6392,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3385⟩,⟨⟨Z680,(R Z4880 u109 109),Z680,Z680⟩,⟨(R Z1734 u36 36),Z5711,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2598,Z6791,Z2598,Z2598⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R (R Z4937 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5743 u117 117),Z1791,Z1791⟩,⟨Z2659,Z6857,Z2659,Z2659⟩⟩,⟨⟨Z247,(R Z4107 u117 117),Z247,Z247⟩,⟨(R u20 Z924 20),(R (R Z5213 u27 27) u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1986 7),Z5840,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7087,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4350 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),(R Z5365 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2237,(R Z6152 u104 104),Z2237,Z2237⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7554,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z574,(R (R Z4769 u27 27) u91 91),Z574,Z574⟩,⟨(R Z1495 u94 94),(R (R (R Z5469 u27 27) u91 91) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z779 u32 32),(R (R (R Z4962 u27 27) u91 91) u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1860 100),(R Z5766 u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u20 Z2681 20),Z6888,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z298,(R Z4240 u117 117),Z298,Z298⟩,⟨(R u28 (R u20 Z979 20) 28),Z5262,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z2052 u36 36),Z5866,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2946 57),Z7185,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z478,(R Z4408 u117 117),Z478,Z478⟩,⟨(R u71 Z1172 71),Z5384,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2266 u36 36),Z6244,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7675,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z605,(R (R Z4799 u27 27) u91 91),Z605,Z605⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5488 u27 27) u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2472,(R Z6636 u104 104),Z2472,Z2472⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5791 u109 109),Z1897,Z1897⟩,⟨(R u55 Z2731 55),Z6919,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨(R u71 Z328 71),Z4288,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R (R Z5288 u109 109) u117 117),Z1046,Z1046⟩,⟨(R Z2131 u109 109),Z5984,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2962 121),(R Z7284 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z506,Z4603,Z506,Z506⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2284,Z6316,Z2284,Z2284⟩,Z3335⟩,⟨⟨Z652,Z4861,Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5538 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6745,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z877 20),Z5049,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1948,(R Z5812 u117 117),Z1948,Z1948⟩,⟨(R u126 Z2812 126),Z6974,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4330 u27 27) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1099,(R Z5308 u117 117),Z1099,Z1099⟩,⟨Z2189,Z6072,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7412,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4659 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5428 u27 27) u91 91),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u62 Z2354 62),Z6424,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3412⟩,⟨⟨Z687,Z4886,Z687,Z687⟩,⟨Z1744,(R Z5717 u109 109),Z1744,Z1744⟩,⟨Z2607,Z6803,Z2607,Z2607⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z4945,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1797 100),(R Z5748 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2663,Z6865,Z2663,Z2663⟩⟩,⟨⟨Z266,(R (R Z4195 u27 27) u91 91),Z266,Z266⟩,⟨(R Z966 u84 84),(R (R Z5217 u27 27) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5845,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z2897,Z7096,Z2897,Z2897⟩⟩,⟨⟨Z452,(R (R (R Z4354 u27 27) u91 91) u117 117),Z452,Z452⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5369 u117 117),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2241,Z6180,Z2241,Z2241⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7580,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,Z4777,Z581,Z581⟩,⟨(R u62 Z1507 62),(R (R Z5474 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2413 63),Z6528,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z794 96),(R Z4975 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5771,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2694,Z6893,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z983 20),Z5266,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2056 u36 36),Z5902,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2950 121),Z7223,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z482,(R Z4540 u117 117),Z482,Z482⟩,⟨Z1212,Z5388,Z1212,Z1212⟩,⟨Z2272,Z6260,Z2272,Z2272⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7727,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z618,(R (R (R Z4805 u27 27) u91 91) u109 109),Z618,Z618⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5492 u27 27) u91 91),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2480 u64 64),Z6664,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),Z5024,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5796,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2772,Z6932,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),(R Z4298 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1072 u117 117),Z5293,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2157,(R Z6012 u104 104),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7293,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4622 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨(R u100 Z2288 100),(R Z6332 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3353⟩,⟨⟨Z657,Z4866,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5573 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6760,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4014,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z897,Z5197,Z897,Z897⟩,⟨Z1957,(R Z5820 u109 109),Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6986,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4335 u27 27) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,(R (R Z5317 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2207,Z6092,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z7476,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4683,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1447,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z6440,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨(R Z702 u94 94),(R Z4894 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1752 100),(R Z5721 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2612,Z6811,Z2612,Z2612⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z4950,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1846 100),Z5755,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2667,(R Z6875 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z270,Z4215,Z270,Z270⟩,⟨(R u20 Z971 20),Z5230,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2016 71),(R Z5853 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2926 u119 119),(R Z7147 u104 104),(R Z2926 u119 119),(R Z2926 u119 119)⟩⟩,⟨⟨Z461,(R (R Z4359 u27 27) u91 91),Z461,Z461⟩,⟨(R u7 Z1146 7),(R Z5374 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2246,Z6200,Z2246,Z2246⟩,⟨(R u126 Z3200 126),Z7586,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z590,Z4789,Z590,Z590⟩,⟨(R u62 Z1519 62),(R (R Z5478 u27 27) u91 91),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2449 u109 109),(R Z6584 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z799,Z5003,Z799,Z799⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u100 Z2700 100),Z6897,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z319 71),Z4271,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5273 u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u57 Z2095 57),Z5942,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2954 121),(R Z7260 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z486,Z4562,Z486,Z486⟩,⟨(R Z1231 u84 84),(R (R Z5393 u109 109) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2276 100),(R Z6276 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3317,(R Z7834 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z625,(R (R (R Z4809 u27 27) u91 91) u117 117),Z625,Z625⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R Z5497 u27 27) u91 91),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2503,Z6713,Z2503,Z2503⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z5036,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z5800,Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z6951,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4303,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4635 u109 109) u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u28 Z1300 28),Z5415,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2313,Z6360,Z2313,Z2313⟩,Z3375⟩,⟨⟨Z676,(R Z4872 u117 117),Z676,Z676⟩,⟨Z1712,(R Z5582 u117 117),Z1712,Z1712⟩,⟨Z2582,Z6775,Z2582,Z2582⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z5202,Z909,Z909⟩,⟨(R Z1972 u104 104),(R (R Z5828 u109 109) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u55 Z2828 55),Z7038,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4340 u27 27) u91 91) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,(R (R Z5321 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2220,Z6116,Z2220,Z2220⟩,⟨(R u28 Z3091 28),Z7498,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4713 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1461,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z6468,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3443⟩,⟨⟨(R u7 Z707 7),Z4921,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R Z5730 u109 109),Z1756,Z1756⟩,⟨Z2623,Z6815,Z2623,Z2623⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z4933 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u36 36),(R Z5739 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2648,Z6833,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4064 u27 27) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z914 u84 84),(R (R Z5208 u27 27) u91 91),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,(R Z5835 u109 109),Z1977,Z1977⟩,⟨(R u63 (R u55 Z2840 55) 63),Z7064,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4346 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),Z5335,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2233,Z6140,Z2233,Z2233⟩,⟨(R Z3120 u92 92),Z7539,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u28 Z565 28),Z4745,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1472 u61 61),(R (R Z5466 u27 27) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2393 126),Z6500,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R (R Z4959 u27 27) u91 91),Z758,Z758⟩,⟨(R u100 Z1854 100),(R Z5763 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u20 Z2675 20),Z6885,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z295,Z4228,Z295,Z295⟩,⟨(R u20 Z976 20),Z5259,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2044,Z5860,Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z7173,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,(R (R Z4364 u27 27) u91 91),Z473,Z473⟩,⟨(R u71 Z1163 71),Z5380,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,Z6224,Z2255,Z2255⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7630,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4795 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2454,Z6608,Z2454,Z2454⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z804 96),(R Z5013 u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1893,(R Z5784 u117 117),Z1893,Z1893⟩,⟨(R Z2714 u84 84),(R Z6912 u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4283 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1030,(R Z5281 u117 117),Z1030,Z1030⟩,⟨(R u121 Z2119 121),Z5972,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z7275,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z491,Z4594,Z491,Z491⟩,⟨(R u57 Z1253 57),(R Z5399 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2281,Z6300,Z2281,Z2281⟩,Z3322⟩,⟨⟨(R Z649 u109 109),Z4857,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1674 1),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z6733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3914 u27 27) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨Z1935,Z5808,Z1935,Z1935⟩,⟨(R u62 Z2790 62),Z6960,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4326 u27 27) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1084,Z5304,Z1084,Z1084⟩,⟨Z2186,Z6056,Z2186,Z2186⟩,⟨(R u57 Z3020 57),Z7379,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,Z4651,Z546,Z546⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5425 u27 27) u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),Z6404,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3386⟩,⟨⟨Z682,(R Z4881 u109 109),Z682,Z682⟩,⟨(R u100 Z1740 100),Z5712,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2599,Z6793,Z2599,Z2599⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4941,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1793 100),Z5744,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2660 u119 119),(R Z6858 u104 104),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z261,Z4116,Z261,Z261⟩,⟨(R Z943 u27 27),(R (R (R Z5214 u27 27) u91 91) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5841,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u55 Z2881 55),Z7088,(R u55 Z2881 55),(R u55 Z2881 55)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4351 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,Z5366,Z1129,Z1129⟩,⟨Z2238,Z6160,Z2238,Z2238⟩,⟨(R u62 Z3191 62),(R Z7558 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z576,Z4773,Z576,Z576⟩,⟨(R Z1496 u94 94),(R (R Z5470 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,(R Z6516 u104 104),Z2402,Z2402⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,(R (R Z4963 u27 27) u91 91),Z780,Z780⟩,⟨(R u100 Z1864 100),Z5768,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u20 Z2684 20),Z6889,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4243,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z980 20),Z5263,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2053 u36 36),(R Z5869 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2947 57),Z7198,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z479,Z4526,Z479,Z479⟩,⟨Z1182,Z5385,Z1182,Z1182⟩,⟨Z2269,Z6245,Z2269,Z2269⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7679 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4802 u27 27) u91 91),Z606,Z606⟩,⟨(R u96 Z1640 96),(R (R Z5489 u27 27) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2475 u64 64),Z6644,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z5017 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5792 u109 109) u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u55 Z2732 55),Z6920,(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨(R u71 Z329 71),Z4291,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1047,(R Z5289 u109 109),Z1047,Z1047⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z7287,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4607 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1271 121),(R Z5404 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2285 100),Z6320,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3337⟩,⟨⟨Z653,Z4862,Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5561 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3990 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z879 20),(R Z5051 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1949,Z5814,Z1949,Z1949⟩,⟨(R u126 Z2813 126),Z6976,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4331 u27 27) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨Z2194,Z6076,Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z7420,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z551,Z4663,Z551,Z551⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5429 u27 27) u91 91),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u62 Z2356 62),Z6428,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3413⟩,⟨⟨Z689,Z4887,Z689,Z689⟩,⟨Z1746,Z5718,Z1746,Z1746⟩,⟨Z2608,Z6804,Z2608,Z2608⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z4946,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1799 100),Z5750,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2664 u119 119),Z6866,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z267,(R (R Z4196 u27 27) u91 91),Z267,Z267⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5218 u27 27) u91 91) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R Z5847 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2904 u64 64),Z7104,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z453,(R (R (R Z4355 u27 27) u91 91) u117 117),Z453,Z453⟩,⟨(R u7 Z1141 7),Z5370,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨(R u126 Z3195 126),Z7582,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z583,Z4778,Z583,Z583⟩,⟨(R u62 Z1509 62),(R (R Z5475 u27 27) u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z6572,Z2432,Z2432⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z796 96),Z4976,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1868 100),Z5772,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2695 100),Z6894,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4254 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5270,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2083,Z5906,Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z7224,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,Z4543,Z483,Z483⟩,⟨(R u96 Z1217 96),(R Z5390 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2273 100),Z6264,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3304 126),(R Z7809 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z620,(R (R Z4806 u27 27) u91 91),Z620,Z620⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5494 u27 27) u91 91),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2487,Z6668,Z2487,Z2487⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R Z5031 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5797,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2774 62),Z6933,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4299 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1073 u117 117),(R Z5294 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2159,Z6020,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7294,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4630 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1290 28),Z5410,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2291,Z6340,Z2291,Z2291⟩,Z3355⟩,⟨⟨Z658,Z4869,Z658,Z658⟩,⟨(R u65 Z1703 65),(R Z5577 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4030,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z899,Z5198,Z899,Z899⟩,⟨Z1960,(R Z5821 u109 109),Z1960,Z1960⟩,⟨(R Z2821 u117 117),(R Z7017 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4336 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R (R Z5318 u27 27) u91 91),Z1108,Z1108⟩,⟨Z2210,Z6104,Z2210,Z2210⟩,⟨(R (R Z3069 u91 91) u127 127),Z7484,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z555,Z4684,Z555,Z555⟩,⟨Z1450,(R (R Z5457 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u62 Z2364 62),Z6444,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3428⟩,⟨⟨(R Z703 u94 94),(R Z4898 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1753 100),(R Z5725 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2613,Z6812,Z2613,Z2613⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R (R Z4952 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1847 100),(R Z5757 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2668,Z6878,Z2668,Z2668⟩⟩,⟨⟨Z288,Z4219,Z288,Z288⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5231 u117 117),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2018 71),Z5854,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2927 u104 104) u119 119),(R Z7158 u104 104),(R (R Z2927 u104 104) u119 119),(R (R Z2927 u104 104) u119 119)⟩⟩,⟨⟨Z462,(R (R Z4360 u27 27) u91 91),Z462,Z462⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5376,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2248,Z6208,Z2248,Z2248⟩,⟨(R u126 Z3201 126),Z7612,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z593 u92 92),Z4790,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1520 62),(R (R Z5479 u27 27) u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6588,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z800 96),(R Z5004 u109 109),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1876,(R Z5779 u117 117),Z1876,Z1876⟩,⟨Z2703,Z6898,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z320 71),Z4274,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5274,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u57 Z2100 57),Z5956,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),Z7261,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z487,(R Z4575 u117 117),Z487,Z487⟩,⟨Z1235,(R Z5394 u109 109),Z1235,Z1235⟩,⟨(R u100 Z2277 100),Z6280,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3318,Z7837,Z3318,Z3318⟩⟩,⟨⟨Z628,(R (R Z4810 u27 27) u91 91),Z628,Z628⟩,⟨Z1659,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1659,Z1659⟩,⟨(R Z2504 u104 104),Z6723,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z5037,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1926,(R Z5803 u117 117),Z1926,Z1926⟩,⟨(R u62 Z2783 62),Z6953,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1078,(R Z5299 u117 117),Z1078,Z1078⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7329,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z541,(R (R Z4636 u109 109) u117 117),Z541,Z541⟩,⟨(R u28 Z1302 28),(R (R Z5420 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2316 u61 61),Z6368,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3376⟩,⟨⟨Z677,Z4873,Z677,Z677⟩,⟨Z1720,Z5708,Z1720,Z1720⟩,⟨Z2584,Z6780,Z2584,Z2584⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,Z5203,Z910,Z910⟩,⟨(R Z1973 u104 104),(R Z5829 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z7049,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4342 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1115,(R (R Z5322 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2222,Z6120,Z2222,Z2222⟩,⟨(R Z3092 u64 64),Z7499,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z561,(R Z4714 u117 117),Z561,Z561⟩,⟨Z1464,(R (R Z5461 u27 27) u91 91),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3445⟩,⟨⟨(R u7 Z710 7),(R (R Z4922 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,Z5733,Z1757,Z1757⟩,⟨(R u55 Z2625 55),Z6816,(R u55 Z2625 55),(R u55 Z2625 55)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4934,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u36 36),Z5740,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2649,Z6836,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4078,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z915,(R (R Z5211 u27 27) u91 91),Z915,Z915⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u55 Z2842 55) 63),Z7068,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4347 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),Z5363,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2234,Z6144,Z2234,Z2234⟩,⟨(R Z3121 u92 92),(R Z7541 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4747 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1484,(R (R Z5467 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z6504,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R (R Z4960 u27 27) u91 91),Z771,Z771⟩,⟨(R u100 Z1858 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2677,Z6886,Z2677,Z2677⟩⟩,⟨⟨Z296,Z4231,Z296,Z296⟩,⟨(R u20 Z977 20),(R Z5260 u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2045,(R Z5863 u117 117),Z2045,Z2045⟩,⟨(R u57 Z2940 57),Z7176,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z476,(R Z4392 u109 109),Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z5382 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z6236,Z2258,Z2258⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7673 u104 104),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z599,Z4796,Z599,Z599⟩,⟨(R u96 Z1581 96),(R (R (R Z5485 u27 27) u91 91) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2459,Z6620,Z2459,Z2459⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z806,Z5014,Z806,Z806⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,⟨(R u55 Z2722 55),Z6913,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨(R u71 Z326 71),Z4286,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1032,(R Z5286 u109 109),Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z5976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),(R Z7278 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z492,Z4595,Z492,Z492⟩,⟨(R u57 Z1254 57),Z5400,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2282 100),Z6304,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3326⟩,⟨⟨(R Z650 u109 109),Z4859,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1677 1),(R (R Z5506 u27 27) u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),(R Z6743 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z868 20),(R Z5047 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4328 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1093,Z5305,Z1093,Z1093⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨(R u57 Z3021 57),Z7384,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,Z4654,Z547,Z547⟩,⟨(R Z1339 u94 94),(R (R Z5426 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,Z3388⟩,⟨⟨Z683,Z4883,Z683,Z683⟩,⟨(R u100 Z1741 100),(R Z5713 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2602,Z6795,Z2602,Z2602⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z4942,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1794 100),Z5745,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2661 u119 119),Z6863,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z263,Z4191,Z263,Z263⟩,⟨Z956,(R (R Z5215 u27 27) u91 91),Z956,Z956⟩,⟨(R u7 Z1990 7),(R Z5843 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u55 Z2884 55),(R Z7090 u104 104),(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨Z436,(R (R Z4352 u27 27) u91 91),Z436,Z436⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2239,Z6172,Z2239,Z2239⟩,⟨(R u62 Z3192 62),Z7567,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z577,Z4775,Z577,Z577⟩,⟨(R Z1497 u94 94),(R (R Z5471 u27 27) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2404 63),Z6520,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z783 u32 32),(R (R Z4964 u27 27) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5769,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2687 u36 36),Z6890,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z306 7),Z4244,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5264 u117 117),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2054,Z5878,Z2054,Z2054⟩,⟨(R (R u57 Z2948 57) u61 61),Z7199,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z480,Z4531,Z480,Z480⟩,⟨(R u20 Z1195 20),(R Z5386 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u100 Z2270 100),Z6248,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3301 126),Z7714,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,(R (R Z4803 u27 27) u91 91),Z609,Z609⟩,⟨(R u96 Z1641 96),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2477 u64 64),(R Z6656 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z828 1),Z5018,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1919 u109 109),(R Z5793 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2735 55),Z6926,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R u71 Z330 71),Z4292,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1049,(R Z5290 u109 109),Z1049,Z1049⟩,⟨Z2145,Z6004,Z2145,Z2145⟩,⟨(R u121 Z2964 121),Z7288,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z515,Z4610,Z515,Z515⟩,⟨(R u121 Z1279 121),Z5406,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2286 100),Z6324,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3341⟩,⟨⟨Z654,(R Z4864 u117 117),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z3991 u27 27) u91 91),Z141,Z141⟩,⟨Z882,(R Z5052 u117 117),Z882,Z882⟩,⟨Z1950,(R Z5818 u109 109),Z1950,Z1950⟩,⟨(R u126 Z2815 126),(R Z6977 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4332 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1102,(R (R Z5313 u27 27) u91 91),Z1102,Z1102⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨(R u121 Z3046 121),Z7428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4666,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1410 28),(R (R Z5454 u27 27) u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2358 62),(R Z6432 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3422⟩,⟨⟨(R Z699 u94 94),(R Z4890 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1749 100),Z5719,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2610,Z6806,Z2610,Z2610⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z4947,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,(R Z5753 u109 109),Z1808,Z1808⟩,⟨(R Z2665 u119 119),(R Z6869 u104 104),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z268,Z4211,Z268,Z268⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5219 u27 27) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5848 u117 117),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z2917,Z7112,Z2917,Z2917⟩⟩,⟨⟨Z456,(R (R (R Z4356 u27 27) u91 91) u117 117),Z456,Z456⟩,⟨(R u7 Z1143 7),Z5371,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2243,Z6188,Z2243,Z2243⟩,⟨(R u126 Z3197 126),(R Z7583 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z585,(R Z4780 u117 117),Z585,Z585⟩,⟨(R u62 Z1510 62),(R (R Z5476 u27 27) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2434,Z6576,Z2434,Z2434⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z797,Z4977,Z797,Z797⟩,⟨(R (R u100 Z1869 100) u104 104),Z5774,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2697,Z6895,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4255 u27 27) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5271,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u57 Z2086 57),Z5918,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7239,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,Z4546,Z484,Z484⟩,⟨(R u96 Z1223 96),(R Z5391 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2274,Z6268,Z2274,Z2274⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7823 u104 104),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z621,(R (R Z4807 u27 27) u91 91),Z621,Z621⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R Z2501 u104 104),(R Z6680 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R (R Z5032 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5798 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2777 62),Z6934,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,(R Z4300 u117 117),Z334,Z334⟩,⟨(R Z1074 u117 117),Z5295,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2161,Z6030,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7303,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z523,(R Z4632 u109 109),Z523,Z523⟩,⟨(R u28 Z1291 28),(R Z5412 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2304,Z6352,Z2304,Z2304⟩,Z3372⟩,⟨⟨Z663,Z4870,Z663,Z663⟩,⟨(R u65 Z1704 65),Z5578,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,Z6762,Z2563,Z2563⟩,Z3690⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4035 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z907,(R Z5200 u109 109),Z907,Z907⟩,⟨Z1968,(R (R Z5824 u109 109) u117 117),Z1968,Z1968⟩,⟨(R u55 Z2826 55),Z7024,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨Z387,(R (R (R Z4338 u27 27) u91 91) u109 109),Z387,Z387⟩,⟨Z1109,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1109,Z1109⟩,⟨Z2212,Z6108,Z2212,Z2212⟩,⟨Z3071,Z7490,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z556 28),(R Z4711 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1455,(R (R Z5458 u27 27) u91 91),Z1455,Z1455⟩,⟨(R u62 Z2365 62),Z6452,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3430⟩,⟨⟨(R Z704 u94 94),(R Z4899 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1754 100),(R Z5727 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u55 Z2619 55),(R Z6813 u104 104),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R (R Z4955 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1848 100),Z5758,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u20 Z2670 20),Z6879,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z291,(R Z4223 u109 109),Z291,Z291⟩,⟨(R u20 Z973 20),Z5232,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2021 71),Z5855,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2928 u104 104) u119 119),Z7160,(R (R Z2928 u104 104) u119 119),(R (R Z2928 u104 104) u119 119)⟩⟩,⟨⟨Z467,(R (R Z4361 u27 27) u91 91),Z467,Z467⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5377,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2249,Z6212,Z2249,Z2249⟩,⟨(R u126 Z3202 126),Z7615,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z595 u92 92),Z4792,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1553,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u127 127),Z6592,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z801 96),Z5005,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨(R u100 Z2704 100),Z6899,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z321 71),Z4275,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z989 20),Z5275,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2102 57),Z5960,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),Z7262,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z488,Z4579,Z488,Z488⟩,⟨(R u57 Z1242 57),(R Z5395 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2278,Z6281,Z2278,Z2278⟩,⟨Z3319,Z7840,Z3319,Z3319⟩⟩,⟨⟨Z631,(R (R Z4811 u27 27) u91 91),Z631,Z631⟩,⟨(R u1 Z1663 1),(R (R Z5500 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u104 104),Z6725,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R Z5038 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1927,Z5804,Z1927,Z1927⟩,⟨(R u62 Z2786 62),Z6955,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4308,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1080,Z5300,Z1080,Z1080⟩,⟨Z2180,Z6044,Z2180,Z2180⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7337,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4639 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1313,(R (R Z5421 u27 27) u91 91),Z1313,Z1313⟩,⟨(R Z2318 u61 61),Z6376,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3382⟩,⟨⟨Z678,Z4874,Z678,Z678⟩,⟨Z1729,(R Z5709 u109 109),Z1729,Z1729⟩,⟨Z2585,Z6789,Z2585,Z2585⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z911 u84 84),(R Z5204 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5830 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z7053,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4343 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,(R (R (R Z5323 u27 27) u91 91) u117 117),Z1118,Z1118⟩,⟨Z2226,Z6124,Z2226,Z2226⟩,⟨Z3114,Z7504,Z3114,Z3114⟩⟩,⟨⟨(R u28 Z562 28),(R Z4715 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1469 u61 61),(R (R Z5462 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2388 126),(R Z6476 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,(R Z5734 u117 117),Z1758,Z1758⟩,⟨(R u55 Z2630 55),Z6818,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u36 36),Z5741,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,Z6837,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z916 u84 84),(R (R Z5212 u27 27) u91 91),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5839 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u55 Z2848 55),Z7069,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4348 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),Z5364,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨(R Z3123 u92 92),Z7543,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z573,Z4749,Z573,Z573⟩,⟨Z1487,(R (R Z5468 u27 27) u91 91),Z1487,Z1487⟩,⟨(R Z2396 u109 109),Z6508,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z773,(R (R Z4961 u27 27) u91 91),Z773,Z773⟩,⟨(R u100 Z1859 100),(R Z5765 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u20 Z2679 20),Z6887,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z297,(R Z4239 u117 117),Z297,Z297⟩,⟨(R u28 (R u20 Z978 20) 28),Z5261,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2046,(R Z5864 u117 117),Z2046,Z2046⟩,⟨(R u57 Z2945 57),Z7179,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z477,(R Z4405 u117 117),Z477,Z477⟩,⟨(R u71 Z1169 71),Z5383,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6240,Z2261,Z2261⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7674,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z602,Z4797,Z602,Z602⟩,⟨(R u96 Z1582 96),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2463,Z6632,Z2463,Z2463⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨Z1895,(R Z5790 u109 109),Z1895,Z1895⟩,⟨(R u55 Z2723 55),Z6918,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨(R u71 Z327 71),Z4287,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R Z5287 u109 109),Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z5980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z7280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4602,Z493,Z493⟩,⟨(R u121 Z1268 121),Z5401,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2283 100),Z6308,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3328⟩,⟨⟨(R Z651 u109 109),(R Z4860 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1678 1),Z5537,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z6744,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z875 20),Z5048,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1945,(R Z5811 u117 117),Z1945,Z1945⟩,⟨(R u126 Z2809 126),Z6968,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4329 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1098,(R Z5307 u117 117),Z1098,Z1098⟩,⟨Z2188,Z6068,Z2188,Z2188⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7392,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z548,(R Z4658 u117 117),Z548,Z548⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 Z2351 62),Z6416,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3390⟩,⟨⟨Z685,(R Z4885 u117 117),Z685,Z685⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨Z2605,Z6800,Z2605,Z2605⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4944 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1796 100),(R Z5747 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2662 u119 119),(R Z6864 u104 104),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z264,Z4192,Z264,Z264⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5216 u27 27) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u55 Z2888 55),Z7092,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨Z440,(R (R (R Z4353 u27 27) u91 91) u117 117),Z440,Z440⟩,⟨(R u7 Z1137 7),Z5368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2240,Z6176,Z2240,Z2240⟩,⟨(R u62 Z3193 62),Z7576,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z579,(R Z4776 u109 109),Z579,Z579⟩,⟨(R Z1498 u94 94),(R (R (R Z5473 u27 27) u91 91) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2407 63),Z6524,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z790 96),Z4974,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5770 u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2693,Z6892,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z982 20),Z5265,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2055 u36 36),Z5898,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2949 121),Z7200,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,(R Z4539 u117 117),Z481,Z481⟩,⟨(R u96 Z1210 96),Z5387,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2271,Z6252,Z2271,Z2271⟩,⟨(R u126 Z3302 126),Z7715,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,(R (R Z4804 u27 27) u91 91),Z615,Z615⟩,⟨(R u96 Z1652 96),(R (R Z5491 u27 27) u91 91),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2478 u64 64),Z6660,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z830 1),Z5019,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1920 u117 117),(R Z5794 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2744 u61 61),Z6928,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4294,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,Z5292,Z1070,Z1070⟩,⟨Z2151,Z6008,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7290,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z517 u27 27),Z4614,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),(R Z5408 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2287,Z6328,Z2287,Z2287⟩,Z3351⟩,⟨⟨Z656,Z4865,Z656,Z656⟩,⟨(R u65 Z1695 65),(R Z5563 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z6759 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3992 u27 27) u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z895,(R (R Z5193 u27 27) u91 91),Z895,Z895⟩,⟨Z1955,(R (R Z5819 u109 109) u117 117),Z1955,Z1955⟩,⟨(R u126 Z2816 126),Z6979,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4334 u27 27) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,(R (R Z5316 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2198,(R Z6084 u104 104),Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z7475,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z553,(R Z4679 u117 117),Z553,Z553⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5455 u27 27) u91 91),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u62 Z2360 62),Z6436,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨(R Z701 u94 94),Z4892,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1750 100),Z5720,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2611,Z6807,Z2611,Z2611⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z4948 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,Z5754,Z1817,Z1817⟩,⟨Z2666,Z6872,Z2666,Z2666⟩⟩,⟨⟨Z269,Z4212,Z269,Z269⟩,⟨(R Z969 u91 91),(R (R Z5220 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5850,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R (R Z2925 u104 104) u119 119),Z7146,(R (R Z2925 u104 104) u119 119),(R (R Z2925 u104 104) u119 119)⟩⟩,⟨⟨Z459,(R (R Z4358 u27 27) u91 91),Z459,Z459⟩,⟨(R u55 (R u7 Z1145 7) 55),Z5373,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2245,Z6192,Z2245,Z2245⟩,⟨(R u126 Z3198 126),Z7585,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z587,(R (R Z4784 u27 27) u91 91),Z587,Z587⟩,⟨(R u62 Z1518 62),(R (R (R Z5477 u27 27) u91 91) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6580,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z798 96),Z5002,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5775 u117 117),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u100 Z2698 100),(R Z6896 u104 104),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4256 u27 27) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z986 20),Z5272,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2089 57),Z5930,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z7245,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,Z4554,Z485,Z485⟩,⟨(R u96 Z1228 96),(R Z5392 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2275,Z6272,Z2275,Z2275⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7824 u104 104),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z623,(R (R Z4808 u27 27) u91 91),Z623,Z623⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5496 u27 27) u91 91),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2502 u104 104),Z6704,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R Z5034 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z6947,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4301,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1075 u117 117),Z5296,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2162,Z6032,Z2162,Z2162⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7321,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z526,(R (R Z4634 u109 109) u117 117),Z526,Z526⟩,⟨(R u28 Z1299 28),(R Z5413 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2310,Z6356,Z2310,Z2310⟩,Z3373⟩,⟨⟨Z675,Z4871,Z675,Z675⟩,⟨Z1706,(R Z5581 u117 117),Z1706,Z1706⟩,⟨Z2581,Z6772,Z2581,Z2581⟩,Z3691⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,⟨Z908,Z5201,Z908,Z908⟩,⟨(R Z1971 u104 104),(R Z5826 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z7025,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4339 u27 27) u91 91) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1112,(R (R Z5320 u27 27) u91 91),Z1112,Z1112⟩,⟨Z2216,Z6112,Z2216,Z2216⟩,⟨(R u28 Z3080 28),Z7495,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4712 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1459,(R (R Z5459 u27 27) u91 91),Z1459,Z1459⟩,⟨(R u62 Z2367 62),Z6460,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3441⟩,⟨⟨Z705,Z4901,Z705,Z705⟩,⟨Z1755,(R (R Z5728 u109 109) u117 117),Z1755,Z1755⟩,⟨(R u55 Z2620 55),Z6814,(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R (R Z4956 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1852 100),Z5759,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2671,Z6881,Z2671,Z2671⟩⟩,⟨⟨Z293,Z4226,Z293,Z293⟩,⟨(R u20 Z974 20),Z5233,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5857 u117 117),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R Z2929 u104 104) u119 119),Z7167,(R (R Z2929 u104 104) u119 119),(R (R Z2929 u104 104) u119 119)⟩⟩,⟨⟨Z469,(R (R Z4362 u27 27) u91 91),Z469,Z469⟩,⟨(R u71 Z1158 71),(R Z5378 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,(R Z6216 u104 104),Z2252,Z2252⟩,⟨(R u126 Z3204 126),Z7621,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4793,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1568 63),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2452 u127 127),Z6596,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z802,Z5007,Z802,Z802⟩,⟨Z1885,Z5781,Z1885,Z1885⟩,⟨(R u100 Z2706 100),Z6909,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z322 71),Z4276,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5277 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u121 Z2112 121),Z5964,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z7266,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z489,Z4582,Z489,Z489⟩,⟨(R u57 Z1244 57),Z5397,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2279 100),Z6284,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3320,(R Z7843 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z646,(R Z4851 u109 109),Z646,Z646⟩,⟨(R u1 Z1666 1),(R (R Z5501 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u104 104),(R Z6726 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z5039,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z5805,Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z6956,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4314 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1081,Z5301,Z1081,Z1081⟩,⟨Z2183,Z6048,Z2183,Z2183⟩,⟨Z3018,Z7340,Z3018,Z3018⟩⟩,⟨⟨(R Z544 u91 91),(R Z4640 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1322,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1322,Z1322⟩,⟨(R Z2319 u61 61),Z6380,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3384⟩,⟨⟨Z679,(R (R Z4879 u109 109) u117 117),Z679,Z679⟩,⟨Z1732,Z5710,Z1732,Z1732⟩,⟨Z2586,Z6790,Z2586,Z2586⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z912 u84 84),Z5205,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1975,(R (R Z5832 u109 109) u117 117),Z1975,Z1975⟩,⟨(R u63 (R u55 Z2836 55) 63),Z7054,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4344 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,(R (R Z5324 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2228,Z6128,Z2228,Z2228⟩,⟨Z3118,Z7506,Z3118,Z3118⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4736 u27 27) u91 91),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1470 u61 61),(R (R Z5464 u27 27) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2390 126),Z6480,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3454⟩,⟨⟨(R u7 Z714 7),Z4931,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,Z5735,Z1763,Z1763⟩,⟨(R u55 Z2632 55),Z6822,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32450 ok32450)
