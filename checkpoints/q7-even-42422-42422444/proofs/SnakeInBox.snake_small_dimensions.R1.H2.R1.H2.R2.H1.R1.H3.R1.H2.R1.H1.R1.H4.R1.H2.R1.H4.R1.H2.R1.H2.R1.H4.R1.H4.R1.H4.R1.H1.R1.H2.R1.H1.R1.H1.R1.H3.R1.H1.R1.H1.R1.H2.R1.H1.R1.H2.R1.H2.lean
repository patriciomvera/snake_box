import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009264881107028) (lf 57349) (lf 57349)) (node (lf 3422904355) (lf 8264961099116549947444) (lf 3422904355) (lf 3422904355)) (node (lf 59928551710789) (lf 1130500274902138922) (lf 59928551710789) (lf 59928551710789)) (node (lf 13872496543863466164312) (lf 1071965570347876384) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 352267) (lf 9150539907251877609496) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1116998268757737530) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 693629111553441800) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 972888576092667978) (lf 3309861) (lf 3309861))) (node (node (lf 1812111379) (lf 8855392004271011168284) (lf 1812111379) (lf 1812111379)) (node (lf 4362526773) (lf 1080987063388209242) (lf 4362526773) (lf 4362526773)) (node (lf 53332690034775) (lf 693631313797922828) (lf 53332690034775) (lf 53332690034775)) (lf 3285391)) (node (node (lf 14496768148) (lf 136353669906516) (lf 14496768148) (lf 14496768148)) (node (lf 5033746499) (lf 137998642053140) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 999880487445594132) (lf 7315742765) (lf 7315742765)) (lf 12214951990))) (node (node (node (lf 1597573) (lf 1117024658312331376) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 7896161325630509187124) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 1130522265537675312) (lf 7449747535) (lf 7449747535)) (node (lf 210014103650366) (lf 7453340383171314171946) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 8855355995265201438784) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348821) (lf 7231916385199915925512) (lf 53332287348821) (lf 53332287348821)) (lf 3178809)) (node (node (lf 99516071190675) (lf 11543593004) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638710399003) (lf 138003608412254) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332689952801) (lf 8781442889593360089100) (lf 53332689952801) (lf 53332689952801)) (lf 3187075)) (node (node (lf 86871888846986) (lf 7084360466799689891884) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111747289221) (lf 138004279394326) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913489) (lf 1071953475719790614) (lf 62129856913489) (lf 62129856913489)) (lf 16643981319))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 100062672142390) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965261) (lf 1130514570432561222) (lf 7583965261) (lf 7583965261)) (node (lf 3227913) (lf 7969885249331675054128) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 9150666030031676768320) (lf 3691421747) (lf 3691421747)) (node (lf 6510288921) (lf 8560181037701221892104) (lf 6510288921) (lf 6510288921)) (lf 3293511)) (node (node (lf 7822122132367603810436) (lf 112162400469046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 1130522262853320712) (lf 4094074925) (lf 4094074925)) (node (lf 16040927431) (lf 81366008119316) (lf 16040927431) (lf 16040927431)) (lf 702645106632753159)) (node (node (lf 120956816359564) (lf 94565114003500) (lf 120956816359564) (lf 120956816359564)) (node (lf 5436399625) (lf 137999715434528) (lf 5436399625) (lf 5436399625)) (node (lf 974947) (lf 130849266335766) (lf 974947) (lf 974947)) (lf 98965375369268))) (node (node (node (lf 319495) (lf 819738702179123224) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8265096208204882935862) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 1130534362850115672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227927) (lf 1044942872669454404) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 819740901202378780) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9150548947436481200212) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570648) (lf 7305577262904345001996) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3490135)) (node (node (lf 2214797335) (lf 116561118134336) (lf 2214797335) (lf 2214797335)) (node (lf 105565935485086) (lf 1130514566540247052) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040041) (lf 972858889278324756) (lf 2040041) (lf 2040041)) (lf 810733703893778460)) (node (node (lf 35736342732825) (lf 9150539918246993887276) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979623499) (lf 1130511269615927332) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023543) (lf 909820588183601184) (lf 2023543) (lf 2023543)) (lf 123151745236999)))) (node (node (node (node (lf 548869) (lf 1008923970718318603) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 98963160514612) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 1130514568553513002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712007896) (lf 999917870841004064) (lf 16712007896) (lf 16712007896))) (node (node (lf 1400971) (lf 9150548914451132366872) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 117653784674362) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 891787497707929608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260711) (lf 1044953867785797712) (lf 3260711) (lf 3260711))) (node (node (lf 10403094675) (lf 9150593952646429409308) (lf 10403094675) (lf 10403094675)) (node (lf 8120705079) (lf 1080987063388291168) (lf 8120705079) (lf 8120705079)) (node (lf 6376087583) (lf 891789696731185164) (lf 6376087583) (lf 6376087583)) (lf 3457393)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 16844587030) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 107756703186966) (lf 1957999) (lf 1957999)) (lf 12886040640))) (node (node (node (lf 1597575) (lf 7526974227183351070744) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 963869282344288308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 1130511271360757822) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 8781541985277836836906) (lf 3227907) (lf 3227907))) (node (node (lf 7526974222789667537028) (lf 10469851164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 8855392024062220468288) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 7969849198544423469064) (lf 6510288983) (lf 6510288983)) (lf 3391803)) (node (node (lf 117110136283283) (lf 12080070708) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 137997836271624) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 7969876222341210996748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3416479)) (node (node (lf 18143888236565) (lf 810742498040643628) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 1130494776270176282) (lf 1630279) (lf 1630279)) (node (lf 13577312605488510992464) (lf 999903577189629974) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 864785690750451719))) (node (node (node (lf 9463472261) (lf 774702702684110872) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 7822284278442500816950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1130534361642156102) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 8781623053369664536624) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 7822230220953321111580) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 963882476483821644) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043093) (lf 8191327221019652587528) (lf 136903762043093) (lf 136903762043093)) (lf 3342667)) (node (node (lf 7822230220957885309060) (lf 123157516910646) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738356244535) (lf 1130484879725854732) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577847495) (lf 81369229344788) (lf 16577847495) (lf 16577847495)) (lf 10201686040)) (node (node (lf 4228128799) (lf 7822284272944942678060) (lf 4228128799) (lf 4228128799)) (node (lf 5973352517) (lf 138001460477984) (lf 5973352517) (lf 5973352517)) (node (lf 679987) (lf 765696601867157530) (lf 679987) (lf 679987)) (lf 100059450884103))) (node (node (node (lf 1630343) (lf 83568923983896) (lf 1630343) (lf 1630343)) (node (lf 96768634470564) (lf 1008906378532306998) (lf 96768634470564) (lf 96768634470564)) (node (lf 117112149942421) (lf 5460866824533992112136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162395) (lf 8781623064364780814404) (lf 3162395) (lf 3162395))) (node (node (lf 2214731785) (lf 954848888547131420) (lf 2214731785) (lf 2214731785)) (node (lf 3691307031) (lf 9150593983432754987092) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 8191020978444014092300) (lf 50033349713947) (lf 50033349713947)) (lf 3473755)) (node (node (lf 5972893719) (lf 12885770304) (lf 5972893719) (lf 5972893719)) (node (lf 4362592305) (lf 1130534357749841932) (lf 4362592305) (lf 4362592305)) (node (lf 61030211084363) (lf 7453250299084138692628) (lf 61030211084363) (lf 61030211084363)) (lf 864776899690758172)) (node (node (lf 35736342700049) (lf 1008900880974168108) (lf 35736342700049) (lf 35736342700049)) (node (lf 99740291179273090748661770) (lf 1130525563267301412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974935) (lf 1071953475719790624) (lf 974935) (lf 974935)) (lf 136348502523962)))) (node (node (node (node (lf 286739) (lf 7114276871) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 7822284277342989189172) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 120960038027460) (lf 1130531061228175402) (lf 120960038027460) (lf 120960038027460)) (node (lf 2048220) (lf 8191210143922015158310) (lf 2048220) (lf 2048220))) (node (node (lf 42334217805837) (lf 9150593950447406153752) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 123151745499194) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 7231871349203642138632) (lf 135804250415303) (lf 135804250415303)) (lf 3244331)) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 8120606745) (lf 137999045009434) (lf 8120606745) (lf 8120606745)) (node (lf 123160269340878) (lf 6494019602851450667020) (lf 123160269340878) (lf 123160269340878)) (lf 3506547)) (node (node (lf 50031738724379) (lf 16643981402) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 138000520839190) (lf 14161633475) (lf 14161633475)) (node (lf 7584211023) (lf 972868784883023894) (lf 7584211023) (lf 7584211023)) (lf 1138778))) (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1116991671688314932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 1130522266477199422) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 8560262121186212380714) (lf 3293443) (lf 3293443))) (node (node (lf 253969) (lf 6715389547731715719196) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 9150548936441364922432) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401625) (lf 882780299124572168) (lf 5973401625) (lf 5973401625)) (lf 3244351)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584825526706189451290) (lf 1130494775062216712) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101313240) (lf 8560181039900245147660) (lf 15101313240) (lf 15101313240)) (lf 3539325)) (node (node (lf 18143888187405) (lf 7084369473998944649260) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430101703) (lf 1130511268944838682) (lf 14430101703) (lf 14430101703)) (node (lf 132507192074417) (lf 972885277557686294) (lf 132507192074417) (lf 132507192074417)) (lf 1008900883859898412))) (node (node (node (lf 10000375941) (lf 8855211858086892765208) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 9150449851752004452406) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 1130531063375659082) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 8560181067388035842110) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 8855247889082935050268) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 9150593979034708475980) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043033) (lf 5682263784414951669772) (lf 136903762043033) (lf 136903762043033)) (lf 3178833)) (node (node (lf 84023517546404981246148614) (lf 12885426234) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 1130493675819008012) (lf 4362592311) (lf 4362592311)) (node (lf 135255904026822) (lf 7969687075554907602964) (lf 135255904026822) (lf 135255904026822)) (lf 918817896196046872)) (node (node (lf 6375596059) (lf 9150449846254446313516) (lf 6375596059) (lf 6375596059)) (node (lf 5973254153) (lf 16844980256) (lf 5973254153) (lf 5973254153)) (node (lf 2023603) (lf 972862187813208090) (lf 2023603) (lf 2023603)) (lf 100064886997046))) (node (node (node (lf 684626317392527492) (lf 864774697379168280) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 1080963973644107830) (lf 1433647) (lf 1433647)) (node (lf 990910679573217476) (lf 666607513789169672) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293467) (lf 999907975236288582) (lf 3293467) (lf 3293467))) (node (node (lf 5436088337) (lf 1116978477548388380) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161687) (lf 117654858448982) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305045) (lf 891789696731103244) (lf 15101305045) (lf 15101305045)) (lf 3408225)) (node (node (lf 5972893717) (lf 123158993305676) (lf 5972893717) (lf 5972893717)) (node (lf 12953567408) (lf 1130493676355878932) (lf 12953567408) (lf 12953567408)) (node (lf 61030076801067) (lf 792714903646765076) (lf 61030076801067) (lf 61030076801067)) (lf 1008892087766876188)) (node (node (lf 87046201075363972919820312) (lf 9150593961442522431532) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 927853687049044106) (lf 1130507971215212582) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130775) (lf 972881979022753824) (lf 16712130775) (lf 16712130775)) (lf 105562445267008)))) (node (node (node (node (lf 1106053) (lf 123154631311456) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 8855301945472603127860) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1130512369932877872) (lf 1695823) (lf 1695823)) (node (lf 7449862207) (lf 972868784883367974) (lf 7449862207) (lf 7449862207))) (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 136347495776314) (lf 16040583343) (lf 16040583343)) (node (lf 1108004270019068102) (lf 8560036922513145774088) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178801)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405189058061565976) (lf 138001460928574) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1008928926440472734) (lf 8781415867995595816972) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 16107044970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 138002265882646) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175194319) (lf 1071950177184858134) (lf 16175194319) (lf 16175194319)) (lf 1138794))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 954863182198292534) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130512371275055172) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 385055) (lf 774704903854850076) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 1116998268757950528) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 8781532959386884407304) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 1130511267736879112) (lf 4094124061) (lf 4094124061)) (node (lf 1900708) (lf 972854491232206860) (lf 1900708) (lf 1900708)) (lf 3441023)) (node (node (lf 86321998758028) (lf 9150404810258172526636) (lf 86321998758028) (lf 86321998758028)) (node (lf 7047012421) (lf 1130522264061280282) (lf 7047012421) (lf 7047012421)) (node (lf 132507124957360) (lf 999907975236206614) (lf 132507124957360) (lf 132507124957360)) (lf 98965106671668))) (node (node (node (lf 13221666949) (lf 8264952076524132401176) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8855355989767643299894) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 138003608223824) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7969885260326791331908) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 7527091322972686172188) (lf 1695903) (lf 1695903)) (node (lf 12148162724) (lf 963886874530332756) (lf 12148162724) (lf 12148162724)) (node (lf 1117015867454570708) (lf 6272559594774731063308) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3424597)) (node (node (lf 18143619768341) (lf 868410) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372719) (lf 1130500272888872972) (lf 106115691372719) (lf 106115691372719)) (node (lf 135255903748262) (lf 882786895388737556) (lf 135255903748262) (lf 135255903748262)) (lf 83572212711448)) (node (node (lf 12819095707) (lf 8855355984270085161004) (lf 12819095707) (lf 12819095707)) (node (lf 7047094281) (lf 1130494776941264932) (lf 7047094281) (lf 7047094281)) (node (lf 137455463973042) (lf 8781541976481743814682) (lf 137455463973042) (lf 137455463973042)) (lf 105562444922938))) (node (node (node (lf 83572548509830) (lf 954846689926742040) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449485359) (lf 105559156588602) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573102740) (lf 765686706262425608) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3244321) (lf 8560262136579375169606) (lf 3244321) (lf 3244321))) (node (node (lf 11879456905) (lf 864776897476165660) (lf 11879456905) (lf 11879456905)) (node (lf 135252682399922) (lf 1080981565830152278) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832803997) (lf 1044912086343401484) (lf 14832803997) (lf 14832803997)) (lf 3359083)) (node (node (lf 5972893705) (lf 117661971955796) (lf 5972893705) (lf 5972893705)) (node (lf 1581232) (lf 1130507970007253012) (lf 1581232) (lf 1581232)) (node (lf 13355938164705535279146) (lf 891794095449096212) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 11543863340)) (node (node (lf 1335331) (lf 7084369478396991160372) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 1130522264866586662) (lf 1679437) (lf 1679437)) (node (lf 16577650871) (lf 999906875724562464) (lf 16577650871) (lf 16577650871)) (lf 112159515033676))))) (node (node (node (node (node (lf 90117) (lf 1117009265149542484) (lf 90117) (lf 90117)) (node (lf 6644129827) (lf 8855256909476329340980) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 1130507971483648042) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712122600) (lf 118753162035232) (lf 16712122600) (lf 16712122600))) (node (node (lf 614411) (lf 963853889181499416) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 112157300195386) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907527) (lf 6272586614173472079880) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162407) (lf 999910174259544138) (lf 3162407) (lf 3162407))) (node (node (lf 1812127763) (lf 9150539909450900865052) (lf 1812127763) (lf 1812127763)) (node (lf 3691421721) (lf 1117015860944044122) (lf 3691421721) (lf 3691421721)) (node (lf 6510338139) (lf 7969687071156861091852) (lf 6510338139) (lf 6510338139)) (lf 3309935)) (node (node (lf 118757524668552) (lf 123159664394326) (lf 118757524668552) (lf 118757524668552)) (node (lf 5570650179) (lf 1130525562193559572) (lf 5570650179) (lf 5570650179)) (node (lf 7584194637) (lf 1071938082557263892) (lf 7584194637) (lf 7584194637)) (lf 1138746))) (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 8265096207105371308084) (lf 12148056197) (lf 12148056197)) (node (lf 5302214727) (lf 1130525564072607792) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 7969849217236121141290) (lf 3187075) (lf 3187075))) (node (node (lf 112711552835717) (lf 112160655638556) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 9150503900445091135552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973401685) (lf 7305703361494888349704) (lf 5973401685) (lf 5973401685)) (lf 3227961)) (node (node (lf 117108257235091) (lf 131952938975276) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064422427) (lf 138004682154094) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287299617) (lf 7969849200743446724620) (lf 53332287299617) (lf 53332287299617)) (lf 3219847)) (node (node (lf 85772310036618) (lf 7527082324569524437036) (lf 85772310036618) (lf 85772310036618)) (node (lf 13758931077) (lf 138004682096662) (lf 13758931077) (lf 13758931077)) (node (lf 62129856913457) (lf 882809985133166614) (lf 62129856913457) (lf 62129856913457)) (lf 16644104312))) (node (node (node (lf 1409392645) (lf 10201415704) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1080963973643714614) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 138001997496390) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 8781541988576371720240) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 6715425576528734748700) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 954875278302806092) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 7969903241739952013320) (lf 66526963769369) (lf 66526963769369)) (lf 3342663)) (node (node (lf 7822230220957885309074) (lf 116560447045686) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 1130525561388253192) (lf 4094074909) (lf 4094074909)) (node (lf 16040927399) (lf 855765297221779476) (lf 16040927399) (lf 16040927399)) (lf 702645106632753163)) (node (node (lf 1302559) (lf 1080958476085575724) (lf 1302559) (lf 1302559)) (node (lf 7047159879) (lf 137999849668640) (lf 7047159879) (lf 7047159879)) (node (lf 974931) (lf 999917870841004054) (lf 974931) (lf 974931)) (lf 98965375500340))) (node (node (node (lf 581639) (lf 9150404799263056248856) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486509076) (lf 1130531064717836382) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277079) (lf 1071964470836330564) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 8855256896282189807644) (lf 2214731789) (lf 2214731789)) (node (lf 3691405351) (lf 1117009263874228308) (lf 3691405351) (lf 3691405351)) (node (lf 1117015867454554264) (lf 7453151215494289850380) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3359067)) (node (node (lf 48930482233367) (lf 117660629778496) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144030826654) (lf 137998105182220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16712081641) (lf 1071938082556870676) (lf 16712081641) (lf 16712081641)) (lf 810733704162213916)) (node (node (lf 53328528777241) (lf 963864884297777196) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 1130512369127571492) (lf 58829979639883) (lf 58829979639883)) (node (lf 991351) (lf 1071950177184858144) (lf 991351) (lf 991351)) (lf 123154631229498)))) (node (node (node (node (lf 155659) (lf 1117010364392734806) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1080962874132086836) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531337228) (lf 138000118448170) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892989) (lf 7969849213937586257956) (lf 892989) (lf 892989))) (node (node (lf 1663115) (lf 1008889885857890328) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1008923970718318650) (lf 12819243183) (lf 12819243183)) (node (lf 122610110882003) (lf 74772159660040) (lf 122610110882003) (lf 122610110882003)) (node (lf 3309863) (lf 1071975465952673872) (lf 3309863) (lf 3309863))) (node (node (lf 12013707411) (lf 1116978477548781596) (lf 12013707411) (lf 12013707411)) (node (lf 8120623129) (lf 9150666047623862812768) (lf 8120623129) (lf 8120623129)) (node (lf 105784551419033653416149022) (lf 909804095509102604) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3482023)) (node (node (lf 50029859676187) (lf 15033172058) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 137999715434518) (lf 14161584323) (lf 14161584323)) (node (lf 7584211051) (lf 108856349032470) (lf 7584211051) (lf 7584211051)) (lf 14228217940))) (node (node (node (lf 1204363) (lf 702645111867277336) (lf 1204363) (lf 1204363)) (node (lf 1324083581831888902) (lf 8265105214304626065460) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 7449731143) (lf 1130512370872401982) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 909820588586516522) (lf 3252619) (lf 3252619))) (node (node (lf 7527046280383705464964) (lf 131951865233436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 9150539929242110165056) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 8560145008904202862600) (lf 66526963769431) (lf 66526963769431)) (lf 3440955)) (node (node (lf 86321931657349) (lf 105565196386356) (lf 86321931657349) (lf 86321931657349)) (node (lf 32439015923739) (lf 1130488177992351752) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025212121) (lf 8781532961585907662860) (lf 123710025212121) (lf 123710025212121)) (lf 3441021)) (node (node (lf 18143888236557) (lf 8855247897879028072492) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027664488512300269574) (lf 1130496975293464602) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577312605488510992432) (lf 891820483057057814) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 864785695783780396))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 864791190053584950) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 138002265931850) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 7969876249829001691198) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 810733700873879580) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 9150548943038434689100) (lf 12148170915) (lf 12148170915)) (node (lf 119311441764505) (lf 8560262102494514708488) (lf 119311441764505) (lf 119311441764505)) (lf 3391821)) (node (node (lf 47832447000599) (lf 12214681654) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244527) (lf 137998104707084) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577847463) (lf 999880487445118996) (lf 16577847463) (lf 16577847463)) (lf 774702708119928856)) (node (node (lf 6375612447) (lf 8265006130714777223212) (lf 6375612447) (lf 6375612447)) (node (lf 7047094341) (lf 138001863180320) (lf 7047094341) (lf 7047094341)) (node (lf 13651122103079349665842) (lf 882790193923620890) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 100064886734902))) (node (node (node (lf 1122313) (lf 1008889885857628184) (lf 1122313) (lf 1122313)) (node (lf 96768634470540) (lf 100062672404534) (lf 96768634470540) (lf 96768634470540)) (node (lf 121510599237781) (lf 7969624018563054534664) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195163) (lf 909835981749305414) (lf 3195163) (lf 3195163))) (node (node (lf 3288473609) (lf 85767947239452) (lf 3288473609) (lf 3288473609)) (node (lf 7986405399) (lf 1080980466318524500) (lf 7986405399) (lf 7986405399)) (node (lf 1558297154224275530) (lf 8559955859918876213260) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490139)) (node (node (lf 18143619751945) (lf 131954281152576) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592289) (lf 137998641578004) (lf 4362592289) (lf 4362592289)) (node (lf 61030211084331) (lf 8781415872393642328084) (lf 61030211084331) (lf 61030211084331)) (lf 918820090991050759)) (node (node (lf 53330676293657) (lf 94565114265644) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291233317385855918090) (lf 1130534359360454692) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974903) (lf 882809985133166624) (lf 974903) (lf 974903)) (lf 136348770959418)))) (node (node (node (node (lf 548883) (lf 9329000538) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 7896071253637961613364) (lf 1351717) (lf 1351717)) (node (lf 120960038027404) (lf 1130534359763107882) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986864223) (lf 882796791798988838) (lf 7986864223) (lf 7986864223))) (node (node (lf 80999653353768227677749252) (lf 1080947480969691160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 7114276922) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 7305658325498614562824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260715)) (node (node (lf 945853788618653843) (lf 11543199788) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8120705049) (lf 16845283360) (lf 8120705049) (lf 8120705049)) (node (lf 1008928926440472734) (lf 7231889365801174908940) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3252619)) (node (node (lf 50031738740763) (lf 15033253984) (lf 50031738740763) (lf 50031738740763)) (node (lf 945866985711370435) (lf 138001460477974) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 7449960527) (lf 999890383049900054) (lf 7449960527) (lf 7449960527)) (lf 15033491552))) (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 9150666023434607001652) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 1130525565012131902) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 8781623050071129653290) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 774704901707366428) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 1008911876090445888) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 7969876220142187741192) (lf 66526426882073) (lf 66526426882073)) (lf 3277119)) (node (node (lf 117108257235077) (lf 12080332852) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575931) (lf 1130496974085505032) (lf 4362575931) (lf 4362575931)) (node (lf 15101296856) (lf 8781541968785162420236) (lf 15101296856) (lf 15101296856)) (lf 3359103)) (node (node (lf 10478020867438799962132) (lf 7527091331768779194412) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 963883583311200390) (lf 1130512368456482842) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175186152) (lf 1071964470836232214) (lf 16175186152) (lf 16175186152)) (lf 94567328989228))) (node (node (node (lf 11074117765) (lf 9150359763266782461976) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7896125297933001785398) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1130534361910591562) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 7969903271426765963326) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 9150395794262824747036) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 1080976068272013388) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 666609712812425228) (lf 123709622493337) (lf 123709622493337)) (lf 3342673)) (node (node (lf 84023517546408279848181766) (lf 14227767354) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341815) (lf 1130494775330652172) (lf 4228341815) (lf 4228341815)) (node (lf 135255904026790) (lf 8781343814799604269076) (lf 135255904026790) (lf 135255904026790)) (lf 963853892201398296)) (node (node (lf 4228112407) (lf 7822338316140471222316) (lf 4228112407) (lf 4228112407)) (node (lf 7046995977) (lf 138003608223776) (lf 7046995977) (lf 7046995977)) (node (lf 2056403) (lf 7010528444612839030810) (lf 2056403) (lf 2056403)) (lf 100064887128118))) (node (node (node (lf 684626317392527492) (lf 8265060162915189489688) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 1116992771199942710) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217428) (lf 7969660047360073564168) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3391773) (lf 1044943972181082182) (lf 3391773) (lf 3391773))) (node (node (lf 5436219409) (lf 7822284264148849655836) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 1080981565830021206) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 909804095509020684) (lf 15101305037) (lf 15101305037)) (lf 3440993)) (node (node (lf 2214797321) (lf 13691076684) (lf 2214797321) (lf 2214797321)) (node (lf 12953567408) (lf 1130494775867523092) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 8781442893991406600212) (lf 61030076604459) (lf 61030076604459)) (lf 85771235967004)) (node (node (lf 87046201075363972919820304) (lf 1080958476085968940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113263389532298) (lf 1130512369261789222) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712130743) (lf 891820483057057824) (lf 16712130743) (lf 16712130743)) (lf 954875280517398604)))) (node (node (node (node (lf 1138821) (lf 1117015862219309152) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 9150449850652492824628) (lf 12148056227) (lf 12148056227)) (node (lf 5436465227) (lf 1130514568956166192) (lf 5436465227) (lf 5436465227)) (node (lf 210014640652382) (lf 8191327237512327004198) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 1117024657037197370) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101254) (lf 6494019600652427411464) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3244337)) (node (node (lf 46732801155093) (lf 117659287601196) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405189058732671000) (lf 138001997799494) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 122609909481630) (lf 7231916387398939181068) (lf 122609909481630) (lf 122609909481630)) (lf 3449251)) (node (node (lf 85232590957989897477251082) (lf 16643981418) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13758931139) (lf 16844980246) (lf 13758931139) (lf 13758931139)) (node (lf 16175194287) (lf 882802288551657494) (lf 16175194287) (lf 16175194287)) (lf 16107044871))) (node (node (node (lf 872488965) (lf 112160387203096) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 963870381587251254) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 138001863278660) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3383707) (lf 882802289357127728) (lf 3383707) (lf 3383707))) (node (node (lf 647199) (lf 8264916049926136627228) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 9150593972437638709312) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901717) (lf 891787498379329544) (lf 8120901717) (lf 8120901717)) (lf 3162439)) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575925) (lf 1130512367248523272) (lf 4362575925) (lf 4362575925)) (node (lf 15570862244) (lf 999876089399083020) (lf 15570862244) (lf 15570862244)) (lf 3473791)) (node (node (lf 120956816408724) (lf 864785690750566444) (lf 120956816408724) (lf 120956816408724)) (node (lf 4765294601) (lf 1130525562596212762) (lf 4765294601) (lf 4765294601)) (node (lf 16175136944) (lf 1071965570347876374) (lf 16175136944) (lf 16175136944)) (lf 918833289358835764))) (node (node (node (lf 13221798021) (lf 8855247886883911794712) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 9150503894947532996662) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 138004279394384) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326223) (lf 8560181070686570725444) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 7822239228152575868956) (lf 1695919) (lf 1695919)) (node (lf 12148162708) (lf 8265105231896812109908) (lf 12148162708) (lf 12148162708)) (node (lf 1008925627905638552) (lf 6493920523659648335884) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473749)) (node (node (lf 13745439023113) (lf 16107044922) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 1130507969470382092) (lf 106115691372703) (lf 106115691372703)) (node (lf 1908841) (lf 891794094777696276) (lf 1908841) (lf 1908841)) (lf 1116976279532273688)) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 7047159817) (lf 1130496975964553252) (lf 7047159817) (lf 7047159817)) (node (lf 991349) (lf 972862187813601306) (lf 991349) (lf 991349)) (lf 112159514787898))) (node (node (node (lf 1138699) (lf 8265096191712208519192) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1008911876090232890) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 972852292208476168) (lf 1761367) (lf 1761367)) (node (lf 3277089) (lf 8781623065464292442182) (lf 3277089) (lf 3277089))) (node (node (lf 96766755176584) (lf 9150449837458353291292) (lf 96766755176584) (lf 96766755176584)) (node (lf 135252212596902) (lf 1117010363385987158) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832738461) (lf 693631310576697356) (lf 14832738461) (lf 14832738461)) (lf 3391851)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 1130511268542185492) (lf 1597507) (lf 1597507)) (node (lf 13355929156955920744490) (lf 8191246162823429537812) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 12080701492)) (node (node (lf 2617548835) (lf 7527091336166825705524) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 1130525563401519142) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 108857020432416) (lf 2039929) (lf 2039929)) (lf 1080976070084001868))))) (node (node (node (node (node (lf 155653) (lf 117656804606038) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 9150404814656219037748) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1130511270018580522) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712122584) (lf 122052099571744) (lf 16712122584) (lf 16712122584))) (node (node (lf 1155211) (lf 8265105198911463276568) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1117004865827602490) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 7969687068957837836296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 1071967769371213898) (lf 3211559) (lf 3211559))) (node (node (lf 3422773267) (lf 9150548916650155622428) (lf 3422773267) (lf 3422773267)) (node (lf 8120623157) (lf 131948912394330) (lf 8120623157) (lf 8120623157)) (node (lf 6510338135) (lf 765688905285763084) (lf 6510338135) (lf 6510338135)) (lf 3375473)) (node (node (lf 14496768136) (lf 14362165334) (lf 14496768136) (lf 14496768136)) (node (lf 6644392003) (lf 1130534358286712852) (lf 6644392003) (lf 6644392003)) (node (lf 7584194605) (lf 8191327227616722354196) (lf 7584194605) (lf 7584194605)) (lf 12886007872))) (node (node (node (lf 1204359) (lf 6346382606463792283672) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 8855392017465150701620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989323) (lf 1130531061630828592) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 891806190077001770) (lf 3195139) (lf 3195139))) (node (node (lf 112711552966797) (lf 10469720092) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 7896161332227578953792) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882133) (lf 792708306576998408) (lf 66526426882133) (lf 66526426882133)) (lf 3277113)) (node (node (lf 99516339626131) (lf 136350985551916) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115755) (lf 1130480481410842632) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 7305793435686459179020) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375485)) (node (node (lf 86871821664394) (lf 7822230229749414133804) (lf 86871821664394) (lf 86871821664394)) (node (lf 14295801989) (lf 137999044313114) (lf 14295801989) (lf 14295801989)) (node (lf 62129856716849) (lf 104458973855766) (lf 62129856716849) (lf 62129856716849)) (lf 16644137080))) (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1116992771199549494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 1130525565549002822) (lf 7584096337) (lf 7584096337)) (node (lf 3293449) (lf 972874282441506864) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 810733698726395932) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 8855392030659290234956) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 972852292208951304) (lf 8120901657) (lf 8120901657)) (lf 3162443)) (node (node (lf 7822230218758660702340) (lf 117659958689846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 1130531058946473992) (lf 4094009373) (lf 4094009373)) (node (lf 16577798343) (lf 882786895388655636) (lf 16577798343) (lf 16577798343)) (lf 702645114081869848)) (node (node (lf 2214846491) (lf 1116987273641410604) (lf 2214846491) (lf 2214846491)) (node (lf 5973270537) (lf 138000118136864) (lf 5973270537) (lf 5973270537)) (node (lf 974899) (lf 1044953867785797654) (lf 974899) (lf 974899)) (lf 1116991672695062580))) (node (node (node (lf 1122439) (lf 918817891968040984) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 963870381855916086) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 1130534363252768862) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 8191327254005001420868) (lf 3293463) (lf 3293463))) (node (node (lf 3288473613) (lf 864776894657544220) (lf 3288473613) (lf 3288473613)) (node (lf 4228309031) (lf 1008922871877861460) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905995) (lf 666609716033650700) (lf 52232909905995) (lf 52232909905995)) (lf 3391835)) (node (node (lf 1677910025) (lf 12885639232) (lf 1677910025) (lf 1677910025)) (node (lf 105015575691422) (lf 1130525561656688652) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712081641) (lf 6494019607249497178132) (lf 16712081641) (lf 16712081641)) (lf 85771235573788)) (node (node (lf 53328528777233) (lf 8855401020266358947884) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979607107) (lf 1130514568150859812) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 882802288551657504) (lf 8121147479) (lf 8121147479)) (lf 7114014727)))) (node (node (node (node (lf 286731) (lf 1117010364661170262) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1116991671687921716) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 1130522265135022122) (lf 112713566560397) (lf 112713566560397)) (node (lf 208914994790460) (lf 972867685371740196) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1155085) (lf 1008889886529028120) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 117654858416186) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 972852292208558088) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162411) (lf 1044957166320730192) (lf 3162411) (lf 3162411))) (node (node (lf 14161191059) (lf 9150666010240467468316) (lf 14161191059) (lf 14161191059)) (node (lf 4362510361) (lf 1117024657037197418) (lf 4362510361) (lf 4362510361)) (node (lf 123710025162959) (lf 76971182915596) (lf 123710025162959) (lf 123710025162959)) (lf 3506545)) (node (node (lf 32437539397651) (lf 868442) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 137999849668630) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929871) (lf 5368971286) (lf 62129856929871) (lf 62129856929871)) (lf 14362402902))) (node (node (node (lf 1335435) (lf 8855139800492854706200) (lf 1335435) (lf 1335435)) (node (lf 1324087979878400006) (lf 9150548929844295155764) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 7449862223) (lf 1130514569895690302) (lf 7449862223) (lf 7449862223)) (node (lf 3260675) (lf 972870983906623530) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980976582794) (lf 136349911810076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 963875879414054976) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 7305793433487435923464) (lf 53332287348761) (lf 53332287348761)) (lf 3506491)) (node (node (lf 99516339658901) (lf 112162266251316) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455804051498) (lf 137997836353544) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709958095064) (lf 891789697402585100) (lf 123709958095064) (lf 123709958095064)) (lf 3473789)) (node (node (lf 33537319477275) (lf 9150395803058917769260) (lf 33537319477275) (lf 33537319477275)) (node (lf 13893165251) (lf 1130500273828397082) (lf 13893165251) (lf 13893165251)) (node (lf 13577312605488510795824) (lf 909834881834975254) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 954857688331354156))) (node (node (node (lf 11074084997) (lf 8264916047727113371672) (lf 11074084997) (lf 11074084997)) (node (lf 95669055742090) (lf 8265006136212335362102) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 1130522267282505802) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 891817185193279550) (lf 3260685) (lf 3260685))) (node (node (lf 1433739) (lf 8264952078723155656732) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 1080976068271882316) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 8560289124092278980616) (lf 136904298930391) (lf 136904298930391)) (lf 3457357)) (node (node (lf 84022336846697872777953286) (lf 131953610063926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592315) (lf 1130488178260787212) (lf 4362592315) (lf 4362592315)) (node (lf 16040648871) (lf 6272586620770541846548) (lf 16040648871) (lf 16040648871)) (lf 810731504870522904)) (node (node (lf 2080595991) (lf 864785693569187884) (lf 2080595991) (lf 2080595991)) (node (lf 5436383241) (lf 138001997414432) (lf 5436383241) (lf 5436383241)) (node (lf 2056439) (lf 909811792090497050) (lf 2056439) (lf 2056439)) (lf 864791188308672523))) (node (node (node (lf 13745036271621) (lf 1080947480969297944) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119165653132) (lf 1080963973643976758) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307415701) (lf 8559919828922833928200) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 8191264204709729747014) (lf 3244315) (lf 3244315))) (node (node (lf 5435957257) (lf 85769020981276) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680279) (lf 1117009263874359380) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275482) (lf 8781316788803793485836) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277151)) (node (node (lf 2214797333) (lf 136352327729216) (lf 2214797333) (lf 2214797333)) (node (lf 35738356162593) (lf 1130488178797658132) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930564976683) (lf 7231916391796985692180) (lf 59930564976683) (lf 59930564976683)) (lf 918820095219302428)) (node (node (lf 87045020344130017658339344) (lf 1116987273641672748) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385788735498) (lf 1130496976098770982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 891817184522125344) (lf 7986667575) (lf 7986667575)) (lf 918839886428602432)))) (node (node (node (node (lf 548899) (lf 136348502523994) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 864790090541957172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 990904631520952460) (lf 855780694075883568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986864191) (lf 7969876236634862157862) (lf 7986864191) (lf 7986864191))) (node (node (lf 81000833945388945089052676) (lf 1116976278525526040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 131948912263226) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176198) (lf 747672310303211528) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326251)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 1405158271735988248) (lf 137999716098084) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 123160269340830) (lf 7453250294686092181516) (lf 123160269340830) (lf 123160269340830)) (lf 3375481)) (node (node (lf 50031738707987) (lf 131956428636256) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 138001863180310) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 792726996127137814) (lf 7449960495) (lf 7449960495)) (lf 868359))) (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 864791188308705334) (lf 12282355879) (lf 12282355879)) (node (lf 14966972615) (lf 1130531062570352702) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 855780691592855600) (lf 3350935) (lf 3350935))) (node (node (lf 647185) (lf 7084324429206577840156) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 105560230543424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 8191237149027105013768) (lf 6510288981) (lf 6510288981)) (lf 3309887)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 1130500272620437512) (lf 4094124085) (lf 4094124085)) (node (lf 15637979301) (lf 909804095912099852) (lf 15637979301) (lf 15637979301)) (lf 3383707)) (node (node (lf 86322065875085) (lf 8264961094718503436332) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436399685) (lf 1130514567479771162) (lf 5436399685) (lf 5436399685)) (node (lf 132507124957360) (lf 108857020432406) (lf 132507124957360) (lf 132507124957360)) (lf 1116987274648551468))) (node (node (node (lf 13221601413) (lf 7527082313574408159256) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8265060179407863906358) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 118755108257872) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 8781623061066245931070) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 819740897981153308) (lf 1695879) (lf 1695879)) (node (lf 3557072917) (lf 1117004865827848268) (lf 3557072917) (lf 3557072917)) (node (lf 136903762026649) (lf 6051198665889813790732) (lf 136903762026649) (lf 136903762026649)) (lf 3375445)) (node (node (lf 84023517546408279781031942) (lf 737338) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341807) (lf 1130496974353940492) (lf 4228341807) (lf 4228341807)) (node (lf 130857454583974) (lf 765693303332274196) (lf 130857454583974) (lf 130857454583974)) (lf 83572212580376)) (node (node (lf 6375596055) (lf 8265060173910305767468) (lf 6375596055) (lf 6375596055)) (node (lf 7047159889) (lf 138004279394336) (lf 7047159889) (lf 7047159889)) (node (lf 2056371) (lf 7969849208440028119066) (lf 2056371) (lf 2056371)) (lf 1116992772206690358))) (node (node (node (lf 79174032212100) (lf 8855355973274968883224) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 9150666024534118629430) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 693629111150755848) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178785) (lf 1071965570347958342) (lf 3178785) (lf 3178785))) (node (node (lf 9731940489) (lf 864776896402423836) (lf 9731940489) (lf 9731940489)) (node (lf 104465887019174) (lf 1117010363385856086) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101304989) (lf 76971182833676) (lf 15101304989) (lf 15101304989)) (lf 3490145)) (node (node (lf 48930482233353) (lf 131955086458956) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581246) (lf 1130496974890811412) (lf 1581246) (lf 1581246)) (node (lf 58830516477995) (lf 7305793440084505690132) (lf 58830516477995) (lf 58830516477995)) (lf 1116978478555529244)) (node (node (lf 87046201075363972919787536) (lf 1116987273641803820) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112163810721930) (lf 1130514568285077542) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023639) (lf 107757508788256) (lf 2023639) (lf 2023639)) (lf 112159514902604)))) (node (node (node (node (lf 1204357) (lf 131950724382826) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 918833287144243252) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465223) (lf 96764875636784) (lf 5436465223) (lf 5436465223)) (node (lf 210014640652350) (lf 7305703380186586021930) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 7822338327135587500096) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951430) (lf 7231889363602151653384) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309873)) (node (node (lf 46732801187861) (lf 11543461932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732654616) (lf 138002266234954) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1843297) (lf 7305703363693911605260) (lf 1843297) (lf 1843297)) (lf 3473785)) (node (node (lf 85232590957989897410068490) (lf 136355548954736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295802051) (lf 138003205521430) (lf 14295802051) (lf 14295802051)) (node (lf 131957436039342) (lf 891809487940616214) (lf 131957436039342) (lf 131957436039342)) (lf 16107044875))) (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 100061598400566) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510223439) (lf 1130525565414785092) (lf 6510223439) (lf 6510223439)) (node (lf 3178761) (lf 7969876242132420296752) (lf 3178761) (lf 3178761))) (node (node (lf 647215) (lf 774704904928591900) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 1080969471202246720) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973385241) (lf 7969885227341442498568) (lf 5973385241) (lf 5973385241)) (lf 3227975)) (node (node (lf 117110136283269) (lf 12214288438) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 1130514566271811592) (lf 4362575917) (lf 4362575917)) (node (lf 1605796) (lf 1071933684510752780) (lf 1605796) (lf 1605796)) (lf 3506559)) (node (node (lf 120956816408716) (lf 954857684640153644) (lf 120956816408716) (lf 120956816408716)) (node (lf 5973352519) (lf 1130531060154433562) (lf 5973352519) (lf 5973352519)) (node (lf 958563) (lf 111056043720726) (lf 958563) (lf 958563)) (lf 963869285364187188))) (node (node (node (lf 73735) (lf 9150395792063801491480) (lf 73735) (lf 73735)) (node (lf 90673421238059478307602444) (lf 7896161326730020814902) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486623812) (lf 138004682096720) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162391) (lf 8781541999571487998020) (lf 3162391) (lf 3162391))) (node (node (lf 7600842271574581133446) (lf 819740900128636956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517749035156) (lf 963886875604074580) (lf 99517749035156) (lf 99517749035156)) (node (lf 9150593986187843240088) (lf 7010429357724455305228) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3490133)) (node (node (lf 1677910037) (lf 16643981370) (lf 1677910037) (lf 1677910037)) (node (lf 105565935550638) (lf 1130511268005314572) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121098345) (lf 909808493555613716) (lf 8121098345) (lf 8121098345)) (lf 10470121500)) (node (node (lf 14966841503) (lf 954857686116761644) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1130500274499485732) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 8191327230915257237530) (lf 958549) (lf 958549)) (lf 116557561364538))) (node (node (node (lf 106507) (lf 954846691000483864) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 105560230330426) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 999873890375352328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 8560289158177139441734) (lf 3293473) (lf 3293473))) (node (node (lf 1204243) (lf 918820093004709916) (lf 1204243) (lf 1204243)) (node (lf 135252682399910) (lf 9150666042126304673878) (lf 135252682399910) (lf 135252682399910)) (node (lf 1008927826794610844) (lf 6272586616372495335436) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457387)) (node (node (lf 10268868744) (lf 14227947604) (lf 10268868744) (lf 10268868744)) (node (lf 4765294659) (lf 1130512368053829652) (lf 4765294659) (lf 4765294659)) (node (lf 7584194667) (lf 8781541973183208931348) (lf 7584194667) (lf 7584194667)) (lf 12080734260)) (node (node (lf 2885984291) (lf 7822239241346715402292) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 1130531060959739942) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147497) (lf 972886377069330464) (lf 8121147497) (lf 8121147497)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286725) (lf 117657073041494) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 864790088797077556) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 1130512369530224682) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905708339416) (lf 130849266335776) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1269899) (lf 963853890255241240) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1117009263874179130) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 882780298318970888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 999917870841004112) (lf 3227943) (lf 3227943))) (node (node (lf 5570256915) (lf 85769021243420) (lf 5570256915) (lf 5570256915)) (node (lf 4362526745) (lf 136347495776346) (lf 4362526745) (lf 4362526745)) (node (lf 6376087639) (lf 882782497342226444) (lf 6376087639) (lf 6376087639)) (lf 3408241)) (node (node (lf 118757524668552) (lf 131955757547606) (lf 118757524668552) (lf 118757524668552)) (node (lf 13356277955) (lf 137999044263958) (lf 13356277955) (lf 13356277955)) (node (lf 7315497005) (lf 104457765650454) (lf 7315497005) (lf 7315497005)) (lf 12885426187))) (node (node (node (lf 1335431) (lf 702645108646051864) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9150539922645040398388) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1130534360165761072) (lf 7449731147) (lf 7449731147)) (node (lf 3219847) (lf 7969885246033140170794) (lf 3219847) (lf 3219847))) (node (node (lf 6346382602072256233604) (lf 123155772080156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 8265096213702441074752) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 7305766411889671651336) (lf 48934106603545) (lf 48934106603545)) (lf 3359035)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115739) (lf 1130484879457419272) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315872) (lf 882782498147827724) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391869)) (node (node (lf 1286173) (lf 8264952087519248678956) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 1130493676758532122) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454063665) (lf 972881979022753814) (lf 62129454063665) (lf 62129454063665)) (lf 94567328596012))) (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 7527136373262611120182) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298487312) (lf 1130531063107223622) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178765) (lf 1071953475720052784) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 7084360458003596869660) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 9150539935839179931724) (lf 3959840787) (lf 3959840787)) (node (lf 123709622509781) (lf 1044909887320621064) (lf 123709622509781) (lf 123709622509781)) (lf 3195211)) (node (node (lf 7822230220957683957892) (lf 12214550582) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 15637995687) (lf 891794094777614356) (lf 15637995687) (lf 15637995687)) (lf 10201653272)) (node (node (lf 2214846487) (lf 7527136367765052981292) (lf 2214846487) (lf 2214846487)) (node (lf 7047012361) (lf 138000520839200) (lf 7047012361) (lf 7047012361)) (node (lf 811091) (lf 1071975465952673814) (lf 811091) (lf 811091)) (lf 1116991672963498036))) (node (node (node (lf 1368199) (lf 954846689523875864) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 9150548930943806783542) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330785989) (lf 1130534363923857512) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326231) (lf 8560262135479863541828) (lf 3326231) (lf 3326231))) (node (node (lf 5435957261) (lf 918820090991296540) (lf 5435957261) (lf 5435957261)) (node (lf 4228309015) (lf 8855446078252865290324) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 7969660049559096819724) (lf 52232909840411) (lf 52232909840411)) (lf 3440987)) (node (node (lf 48929945346057) (lf 123158187999296) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 1130531059214909452) (lf 1581121) (lf 1581121)) (node (lf 61030211084387) (lf 7305676346494193844244) (lf 61030211084387) (lf 61030211084387)) (lf 864776894657298439)) (node (node (lf 53330676293661) (lf 9150548925446248644652) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 137999715794980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 972874282441244704) (lf 8121147447) (lf 8121147447)) (lf 9329000506)))) (node (node (node (node (lf 548875) (lf 123154631229530) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 7527136372163099492404) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 1130525563669954602) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056413) (lf 7969849215037097885734) (lf 2056413) (lf 2056413))) (node (node (lf 24740152582149) (lf 8855446045267516456984) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452199) (lf 1117010363385823290) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881991) (lf 1044909887320227848) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195179) (lf 8560289168072744091736) (lf 3195179) (lf 3195179))) (node (node (lf 12013756563) (lf 98967589650476) (lf 12013756563) (lf 12013756563)) (node (lf 8120705077) (lf 137998105485324) (lf 8120705077) (lf 8120705077)) (node (lf 123710025162911) (lf 972854491231813644) (lf 123710025162911) (lf 123710025162911)) (lf 3359091)) (node (node (lf 50029725442067) (lf 16107044954) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 138000118136854) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929839) (lf 118753161642006) (lf 62129856929839) (lf 62129856929839)) (lf 14362435670))) (node (node (node (lf 1597579) (lf 9150287705672744402968) (lf 1597579) (lf 1597579)) (node (lf 1324087980348203014) (lf 9150593965840568942644) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13893198023) (lf 138001460625470) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 1071950177185169450) (lf 3285391) (lf 3285391))) (node (node (lf 7527046286980775231620) (lf 6641602571436743295004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 8265105220901695832128) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 7453367386077380771848) (lf 8120901719) (lf 8120901719)) (lf 3522875)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455804051482) (lf 1130493675550572552) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101313244) (lf 7969885229540465754124) (lf 15101313244) (lf 15101313244)) (lf 3506557)) (node (node (lf 15944730714125) (lf 819749694074175532) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036163) (lf 1130507970409906202) (lf 14430036163) (lf 14430036163)) (node (lf 13577312604388730732592) (lf 107757508788246) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 94567328858156))) (node (node (node (lf 13221568645) (lf 774702705905336344) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 864791191127326774) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1130525565817438282) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 7969885257028256448574) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 810733701947621404) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 1008918473831350348) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509721) (lf 666609712141336588) (lf 123709622509721) (lf 123709622509721)) (lf 3490125)) (node (node (lf 84023517438318590189256710) (lf 136351656640566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211759) (lf 137998104789004) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577519783) (lf 7453178241490100633620) (lf 16577519783) (lf 16577519783)) (lf 83572212318232)) (node (node (lf 4228112411) (lf 8855301941074556616748) (lf 4228112411) (lf 4228112411)) (node (lf 7047159877) (lf 138002265882656) (lf 7047159877) (lf 7047159877)) (node (lf 2023635) (lf 84667764310042) (lf 2023635) (lf 2023635)) (lf 918834388870463542))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525132824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768634421388) (lf 9150593966940080570422) (lf 96768634421388) (lf 96768634421388)) (node (lf 121510330671253) (lf 666607513118081032) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277083) (lf 972886377069412422) (lf 3277083) (lf 3277083))) (node (node (lf 3288604689) (lf 1080949679992553500) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 9150666041026793046100) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 882782497342144524) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 1677893641) (lf 13690945612) (lf 1677893641) (lf 1677893641)) (node (lf 4362477601) (lf 137998641659924) (lf 4362477601) (lf 4362477601)) (node (lf 61030076801099) (lf 7305703368091958116372) (lf 61030076801099) (lf 61030076801099)) (lf 85771235835932)) (node (node (lf 87046200935750735069642768) (lf 1008900881645305900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113813212455107) (lf 1130500274633703462) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040055) (lf 104458973855776) (lf 2040055) (lf 2040055)) (lf 105562445135936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 8265006135112823734324) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 120960037978252) (lf 1130507971886301232) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986733119) (lf 8191246172719034187814) (lf 7986733119) (lf 7986733119))) (node (node (lf 81000834017446539126980612) (lf 9150666008041444212760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1117015860944044090) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 7969741112153366380552) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3457325)) (node (node (lf 29139004497941) (lf 112161729380396) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308769138041061400) (lf 138000118751274) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 123160269275294) (lf 765688907835981836) (lf 123160269275294) (lf 123160269275294)) (lf 3408249)) (node (node (lf 85231410240267290920763402) (lf 136354475212896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5704884293) (lf 138001997414422) (lf 5704884293) (lf 5704884293)) (node (lf 13503521126143666798638) (lf 891806189405683734) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1106026))) (node (node (node (lf 7158066364012550996100) (lf 10201022488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 918834384642457654) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 1130534361105285182) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 7969849220534656024624) (lf 3482023) (lf 3482023))) (node (node (lf 385035) (lf 7822194192156302082076) (lf 385035) (lf 385035)) (node (lf 1080969475564880044) (lf 1080969471202115648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 8560172030501967134728) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 99516339626117) (lf 12080463924) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124077) (lf 1130507969201946632) (lf 4094124077) (lf 4094124077)) (node (lf 1900740) (lf 8560199054298754662412) (lf 1900740) (lf 1900740)) (lf 3408255)) (node (node (lf 121506572181645) (lf 8855256905078282829868) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973270597) (lf 137999044706330) (lf 5973270597) (lf 5973270597)) (node (lf 16175186096) (lf 972886377069330454) (lf 16175186096) (lf 16175186096)) (lf 1116987274916986924))) (node (node (node (lf 11074183301) (lf 7896017195049270280216) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 918834386655871030) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134467) (lf 138003205521488) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 891820483728162884) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 7084369465202851627036) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 9150666036628746534988) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 6124985642184786214924) (lf 136904298930329) (lf 136904298930329)) (lf 3391829)) (node (node (lf 1253401) (lf 15033172026) (lf 1253401) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 792710508083281932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135255501095078) (lf 855765297221861396) (lf 135255501095078) (lf 135255501095078)) (lf 1008889888743620632)) (node (node (lf 6375858207) (lf 918828889097732140) (lf 6375858207) (lf 6375858207)) (node (lf 5973352457) (lf 138004682096672) (lf 5973352457) (lf 5973352457)) (node (lf 1728691) (lf 891797393983979546) (lf 1728691) (lf 1728691)) (lf 105557411708939))) (node (node (node (lf 83572078723204) (lf 7896161310237346398232) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228259887) (lf 954868679756480570) (lf 4228259887) (lf 4228259887)) (node (lf 990909030104334484) (lf 74768938352648) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211553) (lf 8191327255104513048646) (lf 3211553) (lf 3211553))) (node (node (lf 11879456909) (lf 8265006121918684200988) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161190) (lf 9150593984532266614870) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 972854491231731724) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 5972959257) (lf 136353133035596) (lf 5972959257) (lf 5972959257)) (node (lf 12953567408) (lf 1130500273425743892) (lf 12953567408) (lf 12953567408)) (node (lf 13355938164705535475786) (lf 8191237155624174780436) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 1116978478823964700)) (node (node (lf 87046201075363972785569808) (lf 9150666019036560490540) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 113263322349706) (lf 137999850012710) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023607) (lf 972885277557686304) (lf 2023607) (lf 2023607)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335429) (lf 136348770959466) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 8855355988668131672116) (lf 12148121765) (lf 12148121765)) (node (lf 6376005711) (lf 138000521101360) (lf 6376005711) (lf 6376005711)) (node (lf 210014640521278) (lf 7969786166841337839658) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 95118293049477) (lf 10469457948) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 918839884214009920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 8560054936911655288840) (lf 1777753) (lf 1777753)) (lf 3326257)) (node (node (lf 86321931657363) (lf 123156845821996) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638710399019) (lf 16845283408) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690018337) (lf 792710505600253964) (lf 53332690018337) (lf 53332690018337)) (lf 3506553)) (node (node (lf 711654513434574986) (lf 810742494819418156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295867589) (lf 138003608223766) (lf 14295867589) (lf 14295867589)) (node (lf 1974385) (lf 96762392346646) (lf 1974385) (lf 1974385)) (lf 16107266160))) (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1008906378532044854) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 1130534361507938372) (lf 6510223437) (lf 6510223437)) (node (lf 3211529) (lf 891809488611885104) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 8855211860285916020764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1116998268758081600) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 8191246156226359771144) (lf 8120967257) (lf 8120967257)) (lf 3260743)) (node (node (lf 6641530511650192507012) (lf 105565330604086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575901) (lf 137997836746760) (lf 4362575901) (lf 4362575901)) (node (lf 15570862244) (lf 8781623033578455236620) (lf 15570862244) (lf 15570862244)) (lf 3539327)) (node (node (lf 990878240020267148) (lf 94564040261676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047094343) (lf 1130534358689366042) (lf 7047094343) (lf 7047094343)) (node (lf 958547) (lf 118753162035222) (lf 958547) (lf 958547)) (lf 98965106933812))) (node (node (node (lf 188423) (lf 8264961083723387158552) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 954863182601158710) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623764) (lf 1130525566756962392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211543) (lf 972885277557784644) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 8264961085922410414108) (lf 1187857) (lf 1187857)) (node (lf 12148048020) (lf 8855401042256591503444) (lf 12148048020) (lf 12148048020)) (node (lf 1117012018962530456) (lf 7231790286609372577804) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3359063)) (node (node (lf 18143619768329) (lf 112163071557696) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550622) (lf 1130512367516958732) (lf 105565935550622) (lf 105565935550622)) (node (lf 1974505) (lf 81369229426708) (lf 1974505) (lf 1974505)) (lf 774704907143184412)) (node (node (lf 122058542669978) (lf 8855392013067104190508) (lf 122058542669978) (lf 122058542669978)) (node (lf 50032947060803) (lf 1130507971080994852) (lf 50032947060803) (lf 50032947060803)) (node (lf 958517) (lf 792726996127137824) (lf 958517) (lf 958517)) (lf 9328869434))) (node (node (node (lf 221195) (lf 8855392002071987912728) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 1080969471201902650) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 1044909887320145928) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178789) (lf 8781650087062056714310) (lf 3178789) (lf 3178789))) (node (node (lf 1543675923) (lf 9150503880653881835548) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 123152416637018) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911)) (lf 3211631)) (node (node (lf 118757524668552) (lf 131955623329876) (lf 118757524668552) (lf 118757524668552)) (node (lf 5033730115) (lf 1130514567077117972) (lf 5033730115) (lf 5033730115)) (node (lf 7315742797) (lf 972858889278717972) (lf 7315742797) (lf 7315742797)) (lf 12214919222)) (node (node (lf 2886000675) (lf 819754094268170292) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 1130534359494672422) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032793) (lf 999907975236206624) (lf 8121032793) (lf 8121032793)) (lf 116557561544788))))))
set_option maxRecDepth 524288 in
private def p34698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d8c7c1c2951e4d3d8e5ff8bd71ec63da27a9cf530d053e060e6814c9ec7000411d8265184e098c60981ff00c203bc13982531ec53dfe1b7829e9ec70dbc1708ee7853e3b74114465f8e421a0a1afc06500e1000611d835f0112032c000826c86bf2da411d8f7b17ae038c145807d1efe304c136835f000203440ee81d918ca2e8c5df81ab0cbe055c0af81591dcd197e081805f1e663d0c7b180bf04f62ffc11b82e1029a197432f86230c4e19d433581ef0a060662000c23b1ef62f5c1458b6904a60d941b082e106ce3e0400081a703563dac5df400181c63d0c03e81ed0cea19dc31186270cba19240498001000a05345d14f8182ae05b40b98ee7970a2d1c02b8ee686bf08ec7bf826d18262da47bd8bd701c63d0c145807d1ef2007c0138031040a3d845ff8bbf00c209ec0d5835f1ee6055c0388173168d0d7e5b4823b17ae00c47b08bbf03563dfc609826d040a2ffc13d8061006a038c7a1807d01b207741fb8c651746314c799810309ce0d7a7bfcb6904763dec5eb80e31e860a2c03e825304be09445f5801f006200d40228f61177e06ac04986470c4619a47bf836101b207741fb8c651746314c08184e703313dfe7b08beb0476094c2ea836705b22da40228bd701c63d0c03e860f177e06f40d580931136192416a8627170a19dc09f815703d93dee135826f01120a447bd4f7d84de3dee10382509ef308ec06280c706c20ab41bc4f1f9dc610346248c3f076a31721afc199017e19ac391865284770d7c7a28c1317ae3d0c78f80c503ba07646328ba3177e3ccc0b08f371ea2040c02f80811ec602fc11d823d032e2a4c33485031eef188c33a81ee9ec7040c02f8f629eeb03bc7b84f7386c203741b384191ee307b47b6c0bf1e7619d278fcf6905c22f5c7a18f670baa17345d1805f02c20bec14a836106ce0de478f814d0cba188c33a8f6d03da037c07180e916d22d1c7b7c04900e93db60d38f6b177e3cdc0d580f716d13dae04381a09e6f3cdc0d5808516d13da61ae836505160de27b3c5d50b9a019c17d87089ecb040c05f8f638ca2194c32a86230c4e18ac33a866b0cc207bc0cc8501029d3d860ec8f1a9ebf01840af8f5d829a3d6e1148f598cc61c043444f57829a01bc7aac65d1ea71c8431e4f4581123d127a8c0f118b93c7e07e81031e3d3b2e0458eca9e9f19940ff82291e9b18cc3454f4b86c23d2614a82fa8df71cdc39486fa9e8f1a2c05f86330cb13d16148824c9e87071c5d14f4183fe08a279fc29f1e7b02fc34c8f3b8e42194279cc0f3053e1a643118651017e106c20e8f189e6f069c0d481ab170a2da479ac051014d3cce21484251e3331247718c528e130344069836486bf1c241af8f189e63031406383649e3317544928911123a1de448983050616243c41882db024204b444c81a31e313cbe03382951e5b081411b47098ac21c22779cef30c393cae0328f2a8e131734301435f86be1734301856106bd18de2d586218c6e1c221afc62106be2492795c0751e53031406380f91e4f0de41b04f25809e01d21afc55b06be127c1a38f169e4703d40394f178bc61874753cea70c0118864928c670aba16cc491435f98c20d7c63383d518b90d7e78b835f0c4227d2790c02113db00d411246219e2e18842af89f68f6b0ef462e46219e2e27b42ad83470ba617342be87b50b521c1431d87330c4213fc283849713cd3c7e78d8bbe8f6b1ed463083bd07920f5c2208445189230fc5a389db13e23b8c0278d7b1e3b03d403a4f1b810e069278bcf171e293c660c88bbe9e2f31842ff8c671746174c2e685470932312423e891a9e2b17542e682fa86bf1734302435d86be035c1ae4ef1897e11142ae8ef09e2713dc23844c989921812106c20d0bb118e631c871e9e23078c29341b3832206ca787c5e30c3d3c360968f0b85920b6a784c5f30c093b4676880369e0f17c4782c4d10c093c0e2f5861e9e03149477fc6d70e521bc277ec12f03753bee22884cb09f204bc23946d98e361b622b1c5631df317bc30146ad8dd61bdc35646e38e6a1b8a36fc4870daa1cd436f4ef785660aac06e409b89f6026c0de4ef5851e092a779c5a90e661cd43824ef18c021bce29287190e361bca777c5dd0946112c22e4eed803a00cc1d34eeb8112081c774c29104953b9e03280f900e13b9603280769dc7022c217838d07ed3b867708cc5077e32f2770cedb198e0f0c65d4edf85423b7634187210d313b6e1ea83bd19813b6603485f507653b5e35f8ed58e02198a769c0cf01aa00da768c2090bb13b3e034842f07653b360458b431d9710c41fb4ec98b6616ec1468ec788720372762c10d08b535ee27984129a9736146a5847d1af53b0e20d84469d8300cc1c5814705ae176275fc4f3082d3af60328ebb81f201d224dc06500e9125624d85cf09293ae630785328a2b2cf42738b428a23145406c85109d6f115c22c85d705b23ad6111821b006d3ace27d86109d630f842bf8eaf89d618343718ead8e6a1c92755c293049915e62bf83e10af11a5e30686970e161cb2754c4f30c213a9e38a8ea58e6a1cca751c45308aa00da74fce9f1d4316044cc4e9f9246163e10f89388b1b16342c780be9d3b161414e85ae9d37140422784ea9d333a541848e97929212ac4a24e9592c612ac4b34e9386122532300c5db0c013a46220844515a1) (ReplayFast.packedGroup 6 0x2dd4599900182b605327ffc6791fd31c4c3204fbb80c23fa203dc07b00fe02045d48bed03b23eea7f8cff100be05340a782e108f60d741b381f50a3a14442828bfa9ffb15cc5fa4ffb884e10ac7fccbf51dc62fca7fbc05f017e3e7c0aa4ff181fa040c7f84ff588f6121428d8bfa9fe703cc05f46a78e6a1a9a7f8cf6117513fbe06c83649fdb3b8c6214feb838e07345d24fe9807a01ba7f3c7230c913ab679e82a08e1f172c3068ead0e1d3f967f0861e9fc7176c7878fe18c1a3ab4399463b8c761ccc30f472b8e5618327efc053014d3f76040806103fe3f0c12286851fb71c8c3474f9d9f3a1a1a7ecc0611f853f5e5fa8b3d1f8603ac76f4fd5838a06ac05f80951fa7194439086469fa3021402480a69f9f183c024804b037d196e213842b188118d605f86350cb53f3632a80be9f971c4c35e4fc980c2018c5f94fc78862146a7e2c1f904a13f0e0ff822a9f83055c039423b8baa173417d823a9f7f0e047dec48507553eee78d82911f7300c41284fb7852209427d9c42708561a3660d8ee3183118be7718c448c4f18bc7bd8f450002189c3468b549f3719840a64f8381fa040c7b08baa8d1b3004072807d04f20a541bc8bc506c2070c0ee81d9171e303c3468baa8c4f00043178f7b052a019c307808104fe3e0c1bc835d06c20b8406281c303ba07640de8fb304b23edc21680e504b2189c5c48b8706de3e6a7dbcbd317763e947cdc1ab1169189e02f827f010202fc32a862b0cc23e6c0a6862702062eea7cdc15702ba05845b78fa71f35189e02f814d02a6004408184850c4e3ed65d98ee317693ece5a78b4b16ca2d34077805f02c210b47d8c1031f313ebe4cc823f12b5188e02f80eb02ca02fc32886550c4618ac31e86611f5b01bc002814c9f57013424d469d8d3a02fa7d4c04d00e93e567ca8421167d3e0e000862f1f062d627d3c04b00e13e0e13f8081052a0de45e3836101c6070c0ee81d91722308c5d6868d82c210b40d58f3a8c5f1a3414a80010e0a3e0c0e181dd03b20de41ae82e10c5d3e8e7cf80be9f37017c5d28b2d020603ac0b28f999f3602fa7c8c7130cc118be1bc80850c5e014c0338f991f22151c2af85d30b9a12747d08fa31f4a3e9c242836f17113e9e1b78bcc9f4b0dbc5e94fa3930a162c4c34f9186f217342da85511dc63e841b78bc517aa2f3c2d18f909f4325a42c5896a9f3f19847cec7130ca93e6e32b8ed502993e667b28bc7175a30045c88c2304fe017c0818161085a0534330862b0caa02fc0748f9780ea2cd27cac2791ec62cfc05f85a50d3b1964151c2a30c6718cc34e4f918ae626627c2cf85177607545c34f85839a07445cf4f7f8ae62e627b2c07f01022eaa7b1c0f301d62cfa346c2950d1a3c9a5eecbad039a2e425b8c315029a1a844f5c7210cb91a3614a80850c5e09a400080c5038607740ec89eb010209fc3468bdd17162e9c5e08be901de10b45b881611e752dc604281a70352029c0288b708d1b000414a80850c5e27ac13f808103b207740e180c504d21a345e38bad1722308c2168be1166a012405381a702c23cec0788c1e9e77017c7b24be180be00fc074815f0f5301bc05f8f3b0c791a360008295010a18bc4f581fd03b207740e1826904aa1ea41bc835d05c21a323d4c0ef01e62f42346c27f01021a345d28b8917a6040c02f842d0c4e02fc5e786551dc618ac5e68661090a0552346c27f01022f8434c86230ca21a34122836f0f523d0e2c980be97c309fc7bf49eb83b207740e18c0117562e3c6078bc504f201fc081805f085a03bc05f86550c5619841bc8f8506b919be380866e8c4f09fc04084270ae627ac122868f0c4e194c05f80ef174a139c5e94705818a3c9a175cbe1165e0eec5f1423b86f20d72000c23b000202147b18f79052a0bac134862f84160942175cf79052a019c7b18001010a08ec2ea85cd068e0a6c1308c1305b218bc1ae8365055e03640ee81d9046e31945d18bbf006a0fdc62984e7128e2634499898f05d615b4182861d13221ccc301863b0ab61c142d5462f98ba0b847bc8ba300be2f5c7a181611f220534330862b0caa08ec00082611826020414a860f01e218bc1b3836103ba31942978f330a4202fc4c9824112ad18be5eb8f4317460584170805f1f22053432e86230cea03c4331862f0d7e07d428e852118ca077428b8511086a10c420c847b1892314c7c9c38107553e4607e81031ec22efa7c7c3950a793de67bc8f4317ad3e3617083671dcd3de67b18beb17fe07ec0308001010a3de411d8f8d184e0a2c1308c13010209ec7a88f8f06ca0b8411486870e263d9c32a80dd083202fa7c7c23b00020984609827b010201840ee8c6517463ccc05f86550c561a1c1748f409ea33d445eb4f8d9ec62fac5ff81fb0002021411d8253053609a4148825100623d845df807f1f1a3e2c0778bd69f1b0a44000808504a2009c7bc84191e6603740ee8c649f1709d403080bf1e7e19541b3862b06ba1a1c7c3c2e104513d8e000823b04a6098c1328c13184e02041398f63038607746328ba317ae3ccc02f80ef017e195431586871f0e2ffc79f8f411f130d9c170835c9f0f3d8c0e180010476098c609808104ca309c13981dd18ca3ccc5d1805f17ae03bc05f86550c5619840ec8bbf0206035c0688205046e3e16170816102993d8e000823b04ca)) (q (ReplayFast.packedGroup 6 0x4122320c06b1eba1904829c0e91ec62f1a320c16b03b6070c02e864105023d5c829815f16de2f4c8188b4f00fa42a434586ef20b542a606b80cb1e8208a47e28bc49eaf01747d686ef0d1608a400880071ead3d760b581db0386035c065805d0c820a047ae90a917a6057c7d686ef0d163d041148fc5181d3eb602e86450cca3eb27aec641050205ac0e180d700ba03a40708b4f206242445b78bc502b603fc7ae50a98c820a040b5805d21521c04344822ea16710b479950a98c8205ac85490ab01b2035c30c8bd70b3a42c41ec8bd0a15305ac0ec85d50b9a089c17f89468c8305ac0ec81db0386032c02e9033179230cc074815f00de18f432087210e26197433c814d02a603f428290a8a1632f542d88bd6a15f0d3451e50ad979e3b8c5e650ab8cf6198c0e180cb00ba057c0a6815301fa1404854c1a3034e07ba851c6570faf1c04359463f8386032c02e815f029a07b407e90a282d718fc0ec805d17122e4c074828102d60ddc84e836d20920d4c3eb5049971207645c9836d03b62e7c84f81c301ae02fc32887210d320a942cf904882d7076c5cf909f03b22e4c1408b8901d2070c06c80d70196017485280bf0ca21c84323816b169600ec854905316d604240d181a7012a0fe41f98b9907fe2e6a854c16b169600ec0ed8b9f213e07645c98281171203a40e1805d01ae42943d450a784a60ad20b5c1db173e427c0ec8b9305022e2407481c300ba035c85280bf0ca21c8431e903116d600f40b5806ea14b020403e8b8f21222d2a84fc42508522e647718b968c7f076406b80cb00ba0bbc8198bc901d2057c037863d0c7e1c8439186510cba192484f80b704ea09ec60b8c03206a4244128825316b600c404990a3834e068a84fc1d91792057c07481db1866070c02e909f16f203fc0a7848518563b8c61680832143109405f509f83b22f2407481db1866070c02e903116b601f405f8425083e10a47f68c2ca13b305c1778b90a137071c04381a501fa09ec7aec1ff1eb942661459036a12f40f453e5095a12a2efa83dc20720f542561948c12a1271adc3615091810a0984126508f88323fec5ff828d0b621672846cfd3017d422e0298263040e0892844c28d0b65421e0748bc2a10b03fc5c6508383863dac7f5508198020ca460b507f8112412a83ec0f7056941ee044825f049d414e0ad90529fff3ffc0f6507980ae41de1028224a0eb0ca40cb507381d203845e38bc10da62d3a838c0c5056941be7f4864aa0db040c0a6506b8652090a834c44f0a0213b2833c06716e1419614583609e973d2c05f50638b3216ca0d0c0870c1e0a2415a80c501ee0684830cf1b0212070282fc28704a141762ea85cd02fa407417c505b8cb202fc20f842508523fb45e746a98e521aa282cc05d01d2071c0f6814d20af3e4433c50559e3604248168b6b20a705ac5c450518ac2180a827c06500963aea826c47b0a222eea7efc5d50b9a0bda369c08501ee09947ef46358c6a1b4a825c20b051e0942824c0d903b616745cf86191745411e1448236a08b183438b87290e4d3e9e00e80490382068a7b6cf6d03e53d2e380865682eb3d2c5c4817516513d2e0b3816316593c8e06280d11f4d18e631c86dc96e30a2479647978e6e1b9639486e48e373e4434847198e361c6239fc659017d0b1e4ac82c7068e0d3482242c792b21e6430785d50e7e0b1c5d2901d03b23d840d08b8916de00740e08797208e0b6c39b89370e520cd416186a9065d1e5e3cb88431e46056c59642c78e7e3d2c42182c712b2175482387370e521aa45b8811505b63c1449b4f4b858e1cfc0b68b71970e40745b549858dc21bdc39e42c7858e058442146d78e521b5a163c73f058e0d9c1ae85d50b9a3d2c4c6860f03b207744c28bba858f071c4ac85d502c2210c82387370e521aa41638339066a22a449b8795825a0b6a163c9590f2a40bc19782c705862dc2823c98d0c1e411c4cd8f0f09fe2616281850713262614267852ca08f173430284d109ae261481d89928e7f2f2439f904586ea25a2782c33505860cba39fc9590baa1734199873f205e0be44a5473f972626342ea85cd0d5e1ae439f816105f2210c4a58f030612141c4cd8f051309410e1fb8c2ca07f0944601503d86ce40fc81e504194fa40fe1a9834d149d40f61a88a40a07717a4282861ea07330b42138c36a06b021c81a503783b20d9281ac24f049a00c406b8f1aa063021c8185033810e00ec01e8b5b16f240c608481b5034540be1628353065d40b60af815b16dd1c96392860c8e671cd43998f0e92370a6c2e6891b0002189c490858b0aa6157c491502b975615cc5da45158a2a2caa814c44307c2312a284c1930a122eea48dc29912360d847d2c29b06f1246e14d85cd0ba607741bc823b0a9a127448a8fa5123a141c48d502782063fda812c27304ea2fb2811c04b1dc9408621484251ff1407e07a8fd0a03b04247b04f35818a032c79a4b6da03a2db45a481a916992db60d881ab16d940765b78ba5035e2d3a80dc0ef169d40665e781c717313fae7f58b87038a2e2280bcbc5038e2e3a80ac04d1dc9404e2158427084201947f68b612023012478e500f98123b8c603500d80c209e4315c0bf0caa18ac3438fc29f170224148824d04a2094c0fc8f8aa01701841175009817e401e7ce8f40a00b1c4c3435003971e) (ReplayFast.packedGroup 6 0x42ba113ca4b06a629e203dc16b0386036406b80cb00ba183c074815f17b2077431f8ba917f6408411d822705c20d748558bff00f62fb41289091006a2d4c0de83f703562fd427388a480f701ec13f80bf0ca2195439087130cea19847f850ab97f6036406b80cb0c1e1674157824d17ee14bc5f68521123e255c11f8992844f089c5ec863f03ba2fec0b58ba902be03a40e1805d20da1974390867503ea14845fb423b84762f6231fc2e90c7d3fa602e904897b3423c0e18fe917b2057c07482811ead2f667f4816b03be089c0af80e90386035c02e8ba917e2040c83690ab20b219845a981a703521c4c5b986b11e6a2f645f6827d20630ca41ab4fe985d240c25ecc25300ba42441318bef17b209dc01f829f00de3fa434d50ab82d62ea403f822702be03a40e180d7019601740d581ed206619ec194870117da193412682530076024a819c10300fe42140cb422786ce089c170835d20660bbc847503f81ae032c0fc81ff207d423e0b581df185e0f041eb908f1856123c618508f81b203441e083cd185630a41c383b2a10f30ac1e08c2ea10b19b433587130e46198433b814f20a707bc23d851d0a2140ce1b3822705c20d74818c2e717e1089e0af80e902d6070c02e82270c7e2ea403f906d0cba198c39087010c7a195c81880bf20662f64824c03f00dd40ce07480c501960174037803900762d4c36980a717de098c8124f2d80763cb2818c5d50b9a40845fd81dd05fe2fc4857836d207a0f8c5f78bf5211e3b8c2ab463f82be03a40b581c3206218fc5d69033174e41ec5d5827b1ead40ce0af80e9038601740fd8fad0dde1a2c116503182be03a413a8f568c7f01740af81c30c7d3cb60d580929013304c83d8bea8c97198c3808689069f07fc13d8230844f089c307816b037a01740af81c3069e18fe836865d0e4218f433187010d12057c074805d00de001c116434f82be03a40b581c301ae3d5c13a827b175a42445d5422782d6069c0af80e9038601745d4807f020641b433186610e021c4c32b866d032e06641138bf51dc62fcc1a5c3c117ed089e03f81c30baa17342738bfb03ba0bfc5f8903d06960f8c05f416b8386036406b80cb0baa17340ec81db02d6089c1a7863f05fe421c5f88bfb17863ccc8248bed206a09441298031006a068c1fb81a717ea020c325836d215e2fbc85590910e022d4c32680928c97057c799908703da416433d90850e022dcc326903101262d4a31fc22703b641fc85a86491e5a18fa324c60f0b9a174c0408083178a30248078ee3090a12742978c0b0a42202231fd0b520fe0d3c11381db03b2070c02e864918062f14074815f0c9602fc32a863f0e2600147cd464ba0fe2f1430785cd0ba60a14609854d0a5e302c24e8c070a4212141aa8a8a8c7f089c83f8bc502be03a40ec8c03216a0d3c0e180c501ae032c02e86510caa1c8438986470cea19840a6863f01fa0d9c1b681a31802069c15a90bb04a6024a324c22702ca42e41a7822703b2070c02e8649000a40cc0a6827d1f45192685c90b5069e089c0ec81c301b2032c02e8649034600cc07e83f7029a198c38086570d7e02fc13e827f185a30dc2a68fbf18551926035864b20a6076432590c1034e42d41a782270386017405f86510caa42ec39087130c9219d4330825902a642f45e350c184fa09cc60b464b834e42d41138189058e076c0ec81c300ba183c2e685d30c9642e485d80bf04fa09fc1208bc9186e15342978c2f093a30ac85fc521090a2a2a85dc34f044e070c02e86510caa1c8438986750cc205340a980ff217642f628281eea1772d3c8188b6ea17303a40768bd08c97069c0ec864904a60dd40d0464981c242d41a7822703b2070c02e80930c96192438987230cc2194c0a980bf090a42de13e827f1856153461b50b5a0fe0d3c11381db03b2070c02e8c3317a6303c074808104fa42d405f86510caa1c8438986750cc20dac31f50b583b6036406590a5189e3b8c61ec3f7188a0e241dd8c3c869f089c0ed81d9069e0b9c61950a58846109c622854d18c91aee2b98c4e869f089c0b581d90386036406b80cb00ba1aec8438bf11786057c8108f3320922fb481a825104a600c401a81a307ee069c5fa8083069e1c8c324809316a642445f7836d04ee3cfa1a7c6530cee02fc1a781eca09305ac7999021044e2f0c0af81d917e2421c0e1805d010209f43d44f33807600f45a9903116e51aee35d8f2d885a107c2148f331743153462146bb844e076402e8ba10d761c8431e8f2d007e41245e480e902be01ba82dc2851825412617382269e5b089c0ec8f2d05ce2f7a796c2e101ae03447964fc5a0fe167c2da854d180e30645e68c2b04fa03ac7dec36d05492e8611381d900ba2e841738fbc85d70364065806b17ca3b8c1fb838905d53ef606c80cb185a3b8c1fb8c2b06f63ef25d0d07f044e062416381d9174215cc7aec2e718052e8611381d900ba3efc5ca854d05ce30aa5cac2e7186d089e0b58189058e2e3483f8b8f172a2e642b9822717452e5606c80cb1dc60fdc5cb864187120eec5ca42278a9a150c5cb83c7174105ae0ed81d90386035c02e816b0c822e245c98b9f01d20a0484f8227214a02fc32a87130d0e1f3606b80cb1e8208a47e28b8e844f07643208b9305022e24074816b0baa173411382ff00ba0ddc5c8836d0f9a))) (q (q (ReplayFast.packedGroup 6 0x29a5aecbc503522dd212dcb6f034e05ac036907f1eca438c0e1805d21ba416c05f86530e461a3c33580c5019643dc19490f1033a096c0088b5d0486094c05383c116c543de03690f3a0fe2f061e08c0a96df2dbc28e8bc121fa063c0b5806d20fe3d9487181c300ba437482d80bf0caa1c4c33081a921ee2dac22790f297832dbc28e806d20fe05ac7b290dd20b6438c0e1805d017e194c391868f0322195438990f104b6063c0d3866121f22f0424090f321fb0f045e850f382d601b483f8f6521c6070c02e90dd20b602fc32a87130cc219443908675035a057c83681f505c20f0481e8c5d18162c7c2b5857105d92dbe036907f02d63d9486e905b21c6070c02e80bf0ca61c8c34781910caa1c4c878825b031e069c33090f30a2211ec5e090f717122dbc87dc15b029d43de0d490f516d52f060b5806d20fe3d940e190f921ea2d3c5e290f7178143e65c78b4b171643de79a8ff183fa3fc287ac05d02be053a12dc1ab178a2f040fe825b048543ce0b5834703bd2d7602c805107762d72878c06d068e035c06885d50b9a081417c8236a1df080c10090ed8b0e1c3a875c06d20fe05ac874c2c720562efa1f6c57307d9439e19383210e1d40ce0b5806d20fe2eac0e1805d171e057c8369033069207b282dc27d20b543961dd8c04a1c74374215841d18b943860af9032a1bf09f45e250dd80da43662a183c70782316a612c165029d16464b78bd285e301b41788591182e3094313459180da0bc42c88fb3184e30962a1854d184a0f1c60c4bd5868a1c3a341c27d0652004c00a819d07ca09222c8c16b00da41fc7b282f1180209f40e1805d017e1954389866102d60bc45d681c300ba2f1c5c8815f02060b9c0a642f185e201b42a685430b222f541e38bcc85e31644036862717921a0c036907f0c4e16440b58bd7174a2f141bb832914fa15cc178468380da1644313836917910bc606c80cb179e3b8c1fb8bcd07121a0a176c2f105da1c3a86acee3189d410e2428ff69f4301b483f8c0302d63d9406c80cb00ba00fc0fe8017048a0dec2b990428b230dbc86a806d01b2035c2ce862706ee43647d0907f219a05ac7b281c300ba164479c8c5ca1b7057c0818f9b8e263e6a2c8c16b00da41fc7b281c300ba164479f4fa181b2035c2ce829d21b63e8461b50db853a254414e80d901ae16740b5806d20fe3e8484a50d980da036406b90d50b3a189c1bb907f02d643641b78ab714fe2af411f8bab180606540c88353171e41660af9058a1b301b483f80d901ae43542ce8627219a0ddc0b581c300ba0dbc7b2869d14fe2af42c99095186d435686a85b6a1af057c836465b8cb631242118c52a1ab433c03650d38ca202fa868c36d065226ea867c5430b75433686082771805432e05f86510e421a64864c36f0549431e7b2862b17553ed621284291f6942ee2128c4aa15b30942a08c18a1530ca4548509f835614844534f479e8e0a0c1428bf09e8f2ffc1408c369e5b0eec61f462f8c5e313a527c38909070eec5d8447f890611fc387498b84a21f360fc822a8d070eec5e5458d878230aa03dc573152501b6036816b170e01ec5cf80cb01b2035c2c68b8f04a200d41fb8b9909ce183c5c48b9b0a5e14844c5464b9e8e08aa2c6c06d00f62e7c84f8b8d0b1a05ac5c3807f0386017413d822b0d161bbc32c80bf01da2e6a31fc6ef0d1608aa03dc06d03ba2e4c5c4836b00da2e342c681dd17260a0402e807b0455163606b80cb03f207fc1288b8e80f7017403681dd172605ac5c38b8d171203a403d807f050217542e682ff0386036406b868b0d061bbc39086590d3218fc84e8377054a41042cf858d0b3a2e8a31fc06d171203a40b58b8700fe2e340ee8b930502070c02e868b0dde196405f86870e261a4432780d901ae173431f8b8f03fe0ca41248593174616742d8855717363b8c20d8b988c7f05ac5c3807f171203a406b80cb049a42441298f2d169501ee03f82810386036406b80cb0f9a1a2c34386ef0e26196435880bf06ae0ca45c78251006a0fdc5cc841b173501b60e180d700ba17542e6807b0c7e192c036834705020bbc17f90bb215a038452790a9169e1a1c8488713178a1ac481850ad85de0a040e181651ead2f66213842b2159293e17790bb068e0ddc1138bd9149d4316194893ca147428c05f50c384a6093285ec0d901ae16742cf86318c6208ba85dc16b174901b6036807b179141ce13a80d901ae16742cf822b0c633b74152406d81ae01ec4b78bd30c7e05ac06c8ba50c6201b413a827b05062f1c5e28bd71e8a0abc2ce406d82d62e94174806c8c9701ec0b590bb12de192c5d2496f83ba2f22325c07b21762f4c1b38bc90c63040c31f807b01ae0174307835d05c2192c5e784e700da09d413d8bc7178a42445a78bd108260ffc4b7406d80ba040c3258bcf09ce109403f81c301b2034403590a90d161bbc32c86310cca19c405f906d02aa06647b1806d08f612140d38bcd20e607ec1d9837b002d192e0e180d901ae032c77183f7179a00d4242825102aa192c5e250bb8c7e17542e6834705de0bfc85750b582ca41b2857c34d12792f66177828117b142ae0ff83291fe3094c1214bd980fe3fc45e68bd103860174076841d17b13fc603f81c300ba3b8c5e783e317a203b45ecc0bf0caa1c4c34390a88c7f01ec5e1423b86a2) (ReplayFast.packedGroup 6 0x5ac036907f1eca070c02e80bf0caa1c4c33086530e461b1c0d68bdf17122f3c0b283ed029e11ec7f84bdf9dc6069c0b5806d20fe3d940e1805d017e195438986610ca61c8c36386510e4218f40d682f103562f7c87a847b1fe20fb45b086d317c22f927f8c0d901a20dec1d94641834e0634178816b00da41fc7b281c3179a2e5c0d586409f43069c0b5806d20fe3d940e18bc5171e06ac5aa86d317c22f6a7bfc6530e461b1c347866b1eca070c7d0819b0332004c7bf8329185630dc77183ed18593e860e180c50196069c7bf8f371f4230ac5e48ee3035206ac6168b7916b615cc02883eb07f202a27d0c329184a2a4c77186bb8c321aea79bcbd7186e3cdc1948253033a00441214f7f980630a66078b238c32304a4b7c3290ae6139c2748683048e09241f48b210c2a0d1487742eb973e139c5cc41ad831a01b40e182eb03ba06b45bd8b23185218a4771854d20720ca47ae8f3b12dd3d765d1842717313cee02e90e08c5307740c6816b00da41fc7b281c300ba2f345cb86290206057c8424c29a0fe301c2a6857096f742dc83f8c03180e153482d4b23835a0bac0ee818d02d601b483f8f650386017405f86530e4619ac34786291dc6153458e8b23032e004408182491efe2e8a591c2eb035a2c7432a87130cc21944390867503ba070c0ca832920a52c7632a87130cc21944390867503ba01b483f8c0320662f12314cb97180e30ac0819074835b06b42c8862912df2f645eb462980da41fc0c68571017a063c0c881a705e205ac7b281c301b2034402e81a9035625bc21084271fda2e645bf8b6118821b4c79a8be504a600fc0fe82430d221c4c3148661002e43d41bd847b076525be78c841b18b915c68078427182506b617581dd00da41fc5bd81ad05db416c87841ad85d607745bd8191034e0634178816b00da41fc7b281c3018a032c02e80bf0ca2194c32a87210e461c4c33a866b0d1e1b1c3308be9184a3b8c0d68bd712de2f3c341857307d2091c1fc809104a602b45a741ad831e06440d381dd031a0bc40b5806d20fe3d940e1805d035a06a40d58c2902be43d4836847b089e0b84288851d03ea2c8c79d856b0ae215cc6168b1d05d93cee81e908e96470b845918c371e3240f42ba856d05d930a65b58b4b0da643e2612c1a7179a06a40d58b7d16be1b4c79a8ff117c52fa60b5806d20fe3d940e1805d017e19543898661178a2e3c0af8f5d20d92dee0d3818d05e205ac036907f1eca070c2a68bcd172e301c61581ab04fa19065af86d317c22f8a175c18d02d601b483f8f65038601740f78b6f03be1644000827f017e194432a87210e2619d433082eb0c822e7c8248bd28c830bac036907f031a07bc0b581df0b22000413f8b6f1eca070c2738b7b1dc62f3c3208b9896f706340b5806d20fe3d940e18bcd172e19060af8f3a85d705ac036907f1eca06345b781c300ba07bc0ef8591000209fc05f86530e461a3c0d3819105d6190462242eb8322069c0b5806d20fe3d94178818d16de070c02e81ef03be1644000827f017e195438986610ca61c8c34784e716f63b8c5e781a903562dfc5b086d31e6a094c1754b7b831e070c5e68b970a0e43d25b7ca4f2166311485290d4949f1534622841f188519065e98ee3035206ac6278b8316ca15cc79a8253048d16460c6806d0a86153462383d91885096e6158c331dc6139c61641efa01e139c607418d949e096c86e806d20fe06342c88a9303de07746018c37185215cc61641ef8b22438c86e816b00da41fc7b281c300ba309405f81ef16de3e822c8c18d04b6070c02e8b7b0b2207744b790e11725164687190dd02d601b483f8f65038601742c890e5017d16465bd8591020619025bdd0dd031e2dec0ee90e517d106360c6825b21c643740b5806d20fe3d940e1805d21fa07bc05f90f7184b0ea42e685d3093a077c612800083df096c0b5806d20fe3d940e186510ca61c8439186750cd606640818b93171207745cf817303de14845cd50fd831a096c87190dd02d601b483f8f65038601740ca8591017e439487bc1dd21e3300c13f8c36a1cb01b483f816b01b2032c0ef800104fe303c2738c0907ee0e24872459184b6070c32886550e421c4c33a86610b220774829c96f1726057c82990f48b23195438986610ca21c8433a825b02d6070c02e81df0b221904824c15f1f1307b47c4906c8c8303640658b9f09ce2e6432083f69853096c06c80cb07ee0eec1c48c28831b06440c68fa196f6077486e8b7b00020ea4036907f0b9a174c24e8be9184b09fc5c78c0f090a16545784be985e201b40d3825b21c605ac83f8f650386017405f86510caa1c84389863d0cc216440d58bdf21ea12145b286d317c22fa25efc05d169605cc3699049171516460e1805d0b222e242428c2496f7069c12d90e321ba0bc40b5806d20fe3d940e1805d180630dc5e4827f035206ac05f8b7916b6194c3698f350e462f7c12986250d1e3e8212dc25b149d0bae0b5806d20fe3d94121824703fa2fac2b982ea949f43740b580d9019643ac52783f684b743dc12d816b00da41fc7b290e30386017486e905b017e194c391866b0652065c5b7c10307822e6a12dc16b00da41fc7b290e30386017486e905b017e194c391868f0cd6031406581a716de096c5b68b5d06520eec0ce80110202090c5bd825300aa)) (q (ReplayFast.packedGroup 6 0x924008819687bf062c0f78c65084e01fc0e7805d050a02fc32987230d1e2fec1ef8c0f0ae60ca40ff824887bf07bc5fd818b18ca109c03f81cf00ba0a1405f83df18463e842d28c58a0a715bc3874fa181120a1478fcead187b094c1278bdf83f2192a1efc0890ca61c8c31286510e42191c0f7807f00ba0a1c848824d04a22d9412981f90076095e78f809307be063e0c7801683df42e40c582571f4230f40f7862717bd07be0c590b300fe07440f782571f4230f461b827f00ba02fc32a87130cc21944390867500da0a248298c2f06ca2f44170908582e641b45cd50758c323172829cee300da140c1e08c2b06c20d9c5e6904982e607d2819c1ff1f0e0d9261ec61918793fc61c480f7082d3d9e0768c5c987b3b8c6248a8d878231720f7c2571dc6062c85981d100fe01b42e685d3187a30dc7d0907f03de300c14a836506c23d9c1708367171e12745e28103090a41647fb81910b2a2a327d0c18b04ae3e262e68f7f9dc6156261bc001186d30f661e80db1efd3e0e07580ed183d3dfe0c582571dc6022c1fb83890c323cb67968c48987b3d9c61e907f21e607ba7b3c0eb01c203b46058c1f21222d8a61ec18b068e3d1c12b90b303a201fc02e80bf0ca21c84323861918793c7e01d8096987b022c03f8c13049a09441298035040e0fd45f583f91e3e00fc04b8b6884af062c2738c532166074403f8c4b01da30f47b38c0904ae30b414a828b17ea403460d4f6798a60a4430c8c2c987b139c62580ed0316314c85981d100fe01b402e8c3d181209fc05f86550e2619840ca8c2d06ca0b8417590d7179d30f602e8089209609445fa81f90506192a12bc4e7032b1864629419385ca2fd20c5c1950316022c77184331879062e0ca8c4f00fe017462c80ed0836062c138829705320a4c5fd8c33181e07fc0e7864a831706546278c590836095c0c58c0f03263b760e28bd285e30a9476e8f4083270654627841b01da01fc02e83c1188a15345fd827b0c55062e2ce859f032a3164076819300fe01b402e8089209609341288bfb04a6009c10380dd0562308c13782751d5a02640c5889e84af065462c8437078231120d6c2570e1d06560ca829704e2036c06684e703a201fc0d682f117d33b8c1fb838917d20f04612c3cd18712fa662183bb18750bc602e8c4b17ea03b420f862a835b065414984e703590656036860f184a16740ca808b07e60bc41fb4195984a16740c9819517d2139c0e8806d0c1e30b4625836105d6040c7af8f3b0a5e2f3c29087e29ebf01b41b282e10b76306c2a1827317ea07fc7af8bce9e773d9c77b4c258326139c30785cd0ba610dc2198c41093a0bac24285030a5e2a2a5f4c4e703a201fc5f4859d184a190479bcc0b0782403a612c06d185a312c604836101da107c044904b049a2fd41578f8b18352fa603f81890c1e033c20c8433185a312c60480ed20962fd47c58c1b21222d845e781bd0356227a5edc3c718210656036860f032a022c21983f307ee1674178c02907120bc406e4195832a09f427381d100fe01741758c4b01da107c05f86550e261a1c1e08c410a9a2fd458ec2ef1e811b165b0826b0c53096486842f197b6105a0cac4e703a201fc0ca8641035b06b4807419598120224825825103f218a20c9c193032206541788b1d05321b146194b1d973e01b43628c3306ca0d84170836720b22f4a178c2f1163a0a645efcc2f0782096a58ecb1d011610cc1f9860f07ee0e2420b802900da167406e8bdb81ee2e562af85ba96df095448d4b1d85e2139c0ca819100da0bac616829906ca0d84170836720b22f3a311c2730c451b1603f8329181e022482582930c8209445fd8c4f03f20a0462c805d01da106c32542f189ce064c03f832905e207bc044904b052609440fc86290c8302241498251006a10cc1fb462980ba312c5fa80ed083e1646140864a85e30ca40d6c4e7031a022c21983f7006a0f04605829304a106361e08c4a82d731942428ba280db42e4036816b031a06b45d98ee30a9a43aa0d6c1ad031a05ac036907f1eca070c02e864103ba2dec2c882f10c523b8c3628b1d0cd61c8c32980bf1eba40e41948a931e76164c5eb4b1d8332066c081832917251b16036818d03ba2dec0b5907f1eca070c02e8571163a02fa178c5910c8207740d6818d02d601b483f8f650386017436282f116de3b8c7ae903902060ca4549819d0b2619b45eb871302be19845ca906c96df312432d8b5d88423fb2178c6c50b2201b40c6864103ba2dec0d682f102d641fc7b281c3018a017405f86530e4619ac34786c71e6e2d747718b6f02060674194908e96df2e4c5cc868307d92d76615832918491b162c8806d031a19040ee8b7b20fe15c45f44641835a06340b5806d20fe3d940e1805d0b2219045bd800104fe2f145c78f8302be1b140cc866d0cd61c4c39186610cee3e22362c06d20fe19042c8818d16f6000413f8bc5171e057c178900f16de06b40b58f65018a032c02e81a716ba06ac5aa86d300a22f6c054803f07f201bc31e87210d8a16541f546418b2201b4178818d16de06b40b5907f1eca070c02e80bf0ca61c8c33586c71efe000432081990026040c5cb8b8f1dc63fc2320c16b00da41fc7b281c300ba02fc32987230d8e06b41788fa10c823b8c5ef801302063fc61f68b9897bf190477182f11f42) (q (ReplayFast.packedGroup 6 0xf1c62d50f98752063c101818b00fe01745ef8c3708560f0487c87cd0d7a1c4c32a80bf038a2f423e6c7cd06f60e040c690fd81160fda87cc28317ed1f36215806d0a3611ec3e6418f80da036c101818b086a063c615836505c210e461b841900fe01745e681c502e643f483f8c0721f22e5a87ec18b086a063c1018c2b179a071406d806d06ca0b8421c8c37083201fc02e8bf305063e7605f8f9d2015063e101818b087210d42e683c1185e063c3138558831f01b406d820303160f04617836505c210e461b841900fe01745e881c502e6063c83f8c0b173643e613f8fb0831f0f040c5820317a2071421c8c370862106403f805d17ee0a0c0c7864b03fe302a87bc27905062fba877c2ef219f15cc5205091886a310a101d0b904053f16033828901b92fa65e283df169d2f7e2e68bde840319ac34786c704012d762108be31e31080e0c582030862022c5f4421781160fdc1c4802907e60a2406e80f71d7d080e0c5806d04062d7410b8f37a1e2310210bc18b042e080c5ae8329084e106c1f18f371742317279bc06d08320d1c2ea85cd1e6e40245d18bff05de0bfc5204f37868e17542e682ff207a0ddc53e4c4d86da29f25aec4230319080e10b827d039e062c03f806d00ba02fc32986550e461c4c335868f0d8e19841018b5d0402310421a8b990a36040c23d848f029e059c6264b5d8406085c13e807f039e017405f86550e26198432887210d320d1c0c58b0f1dba2d74796c2970b3a311c2a18fc49dbb01b4587851b08f601746248ba3091e040c0a7816718c1311e1448ba10a9a16742d88c2187b2311a5aec18b042e09f403f81cf00ba02fc32a87130cc207bc1504b15839e01fc76e4b0f886a10e46244203842e09f403f81cf00ba02fc32987230cd61a3c3638b5d031a0806194827d039e01fc27486830ae60fa412487e7048e0fe42c3801103fa080c10082530c2a065c0d3834501221c3c5878b1500a602ba5fcc43917c70a5c867859c96bb2d740c64bdf851a16742d8855696bb085c13e807f039e017405f86550e261af432987230d1e19ac0c5868307822a36036805d0696146c23d83aa869710e462e4217839e062c03f821707ba022c21883f707120d2c12b8641151a2d7478c4a8d9dc610ac796434b80da10c428d847b01160fdc1c4837b006a3b8c1a3805d04ae412c32082511e8e0a1c05f86550e261af479687cd06962fca3e6c05d0755095e1ee8f36842f062c0368bdb042e43c432d4217951a0a140e7818b00fe01b402e80bf0caa1c4c330821720fe43cc6038435171e146c081847b091e053c0b38c0c842f2a3414281cf031642440c782570316073c142807f00ba02fc32a87130cc2085c150c06d00ba2fcc21a8b8d0a36040c23d848f029e059c5fc421781120a1402e80bf0caa1c4c33086510e421a641a3806d0baa173410b80db0a3611ec1a5848f05fe19fc3e6824f04a60a7c150858b20791f3632a87130d0e01743e6467f80ba42746108b9102ce054a1a5c0890caa1c4c34386510e421a64142805d18320d2c129824f03f208a41778b9686970a1414f836d1799085e044806d0c1e0934128825303f2081c87786510e4219fc5f1803f042d095e142807f039e017405f86550e261a1c12b8bf5045e0bbc5cc425780fe0d2c1c0808900ba02fc32a87130d7a01b41d5847b0a36036c5ef8250831f022403f805d017e062c036828720f60f7c126825104a607e40c790f104ae3102878c60f21df10d45a8c51b1f42145a12bc6530e46189432887210c8e01fc02e8be316be00fc12b418f80fe017405f86530e46189432887210c8e2d4401f90eb17ea2d4c1c0818ea1d701743254b518ca61c8c31286510e42191c03f805d17ca2d441c0803b031f063c0495091850a01fc0e7806d17da2f04603843521222e3a546c18b17b60d1c2ea85cd1826314c044904b17fe2a341f182ff174640f408182ef17ae29040c89058951b304c044904b17fe0d1c7a381cf00fe01b45468c49086a2e8c848c51b02060bbc23d8ff6901319543898687182602248258bff068e3d1c02e880903f608a41778ba297b7424483f854d180e150c5ed509180da10e428d81cf211e42dc84890e1091e42945f68c0d171e43960b390e385de3d5a870d0d11882437620d8c42a1a3108c20e8c4aa16f09dc1408beea12301b484781cf00fe017405f86550e261af43439091131610e428d847b039e01fc8528bed1dba2e3a852c2930b3a15042dd498b80ba2fcc60380890526262a848c06d0872146c23d805d1f260632847c4392013146c28b860f0b9a0a342ce85b10aae3e8624785329dbb040c1778ff68c57319413f842b00fe01b402e80bf0caa1c4c330862b17f60a541b282e112df2f4c86b8b9e8c5709fc215807f03df0174315418b83de062c284cee3188a0f0462c418b83de062c0748bd287bf0a1c848418b831607bc6328c4f084e01fc0c4806d00ba0f7c619896f181e09fc2b9850917f60a541b282e117a605cc7c28fb105d514260c581ef18ca25bc607827f00fe062476e8c23201a14244ac4edd80fe01b402e828b06ca2f4c17081c5201125be03f806d00ba0224825829117f609441b2828303f20b84114868b0dde196476e80be87bf062c0f78c65084e01fc02e81cf050a02fc32987230cd61a3c36383df20fe303c2b9832912de) (ReplayFast.packedGroup 6 0xd841b2910506ce0b841e090a9000205d4847827f017e19543898661054210d45cb90d717990a8602e896e82eb01fc02e82a104fe02fc32886550e421c4c33a8661216a05d2150c05d05422f145c790db0cf142a602e8439086e31145cb8bcd02ca14848369049a0ae07d21f6c38107d918ae3158c0e82eb05d45c4461395fe141457843fd95221414544438587820e140e78f5d086a30aa1c2c3c1001241fc82482ed031601fc02e80bf0ca61c8c36390a91632300c6158c371dc610d46168c33070715cc8878a9307d60e0c1c2832b0646184c1fe870ea153002483f904905da01fc02e80bf0782062c8558619211e0ca454985730b162a542d98547188a10c4620508f981e10d46035049801241fc0c5807f00ba10e421984371eba0f046158b1b180e31146208bd5865209f454980bf0ada15d430b86530e4619ac347819b033a0044083810517aa090a7aec1cf03a230ca452c60f0a4214bc4524c61a1be2f22452ca9115fe09041aa8c02801301b42ea85cd221200223e6c06d06c216743c88f3a8d8706ac45242a1978a05d62909048801300246178009031601b42ea85cd039e0a8420c86c30a36145c847851d0f9a310c771848f05fe3d7411d81751ff60bbc2c98a6a82eb01ac76e8c610cba05d45eb872121591f362158c5c8d871b0c8598c650856109c86a90a88d8710645ef8ee321763162150c1cf001201fc036805d0d8643fc8478f47017e195438986bd0cc231743e682a10d86002487f806d211e3d1c28d847b162a2e6a87fc5cd086a10e42ac46c3839e01fc00486c3187201b45ef828d0b3a01a488a8bf718160a040f746c380121b0c61cd07518b11b0e0e7800900fe01742198437189631645fb8c43050202fc32a87130d7a16467df8b9a801316440048419083a108420d86c31e310026004859100fe01b402e8c390a361b0c23d8f47078243fa61cc4350b192d7e39186c6801316440368009083a108420d908f1e3100262c8806d0c1e002428d8517211e3d1c7d08b5e97fb022414380dc96bf01b428d847b07822fcc58a8b968d3f022c1f940098b2210d421c8f4700120f045f9400980fe073c02e80bf0ca61c8c363868f0ca21c843238431086a036c067818b07822c3c620869f07d60f9c2b9800916bd16460c5807f00ba0f0461c88090b2230cc5f88c2b03a23b8c6168bfd1e8e30dc05f86530e461b1c88780150c952ff6146859d0b620f6461a4809883e106c317459198720f042c88f472152440c771807f039e017405f86530e461b1c0c58bfd1012444c10148098ca61c8c363818b00fe44444044bfd80fe073c02e80bf0caa1c4c343801516cf0b94118459180da2f7c146859d00d23b8c2d891150b222ff40e7818b00fe01b402e8281017e194c39186c707b2314460883e707fe0ca45b387df222f03dc06e45918b222ff61ec8bfca22b022412690ed856203722c8c015039e01fc02e859098730f040c5807f00ba033c06d8419187230cc58c8c2b03a23b8c21b8c2d1e8e30dc05f86510ca61c8439186470cd61a3c363910f0012004c00a8383070a06740cc8339222a300c1958573048a0fac30990eca22b0f7c1268b5b04a60ffc04b510f87da0f9c60183ff07be2d6a61cc4190782062c03f805d039e30e47a380bf0ca61c8c36390a91dc642ac887911122270fb430c8c4ea22318646278c0f07ce0f7c1ff8b64a21f0f0402e818b1872106403f81cf1e8e02fc88186550e261a1c00a822aa157194c391868f0cd6073c03f8f1910121a0c855510397f618645ff50ab8ca61c8c363866b039e106406480cf031601fc78c880907ce0ca41fc83fb07fe066c61f8b69034e015405450a9988a18646244c39839e106406d80cf00fe10cc21b8c4117e60a0405f86510ca61c8439186470cd61a3c363869f07ce00243418b5f980e0f7c1268b5f04a6025a34fc2810192033c03f83f907f60ffc61c8b5f07be015460390ab0155080e307852f031631945eb88090a4242a20c7cb5b07be300a0c5d0b904061a7c0c5806d031e145c28d860f1f42310a856c67503e93c9e61b8c3b853201b479342038d3e080c8568c21186e108461d8627182e09e48814c3b8406063c0c5806d0a36145c34f90ad184230dc210907f08f601fc307828918760d941709105204f14cc2478c07172e09fc8134c218a9a150c61050ad831601b40c785170a36183c8568fa1221b17342ac510b8baa1734884c28b220f0bec1b251038d3e062c036818f0a3611ec101807f00ba43fe615848f172630c408181cd02ce43e605f8f9f029d42b634f818f03161b0c87c82710b3a16ec2ad8541215a09d45f950f98316063c361869f187618c6036805d05320d841b2859d06ce0b842cf85bb0ab61504856863117e530ee34f818b00da063c28d82031856123c1eb8c308d8701b4804469f831e080c87c83c10d3e2f8c3138c2e8d3f0ea42e68559078243e40c786c30d3e108c1dd818d01160fdc1c48c3a8d872fdc13a8c1e8d3f0f0487c818b00da063c28d847b04060174617829906c216741b3859f21fe307c1d586c3054a1adc34f50ff86f60e0487e8c4aa1f30ea40c5806d031e145c28d820300fe017487c8217078243fc61b865b220209fc88280bf2206312a882c1891fd5440e1c0847b00ba195438986bd0755440683f8c0aa1ff0a2462dc59d0b62))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc1b9823b14f105d6083807b17ee302c617828101120a4c128824d039e07e412981ee820f01ec0048c1e80f700240c585d50b9a01ec20c80bd083a108420d88091e322d7431881751dc630b45fa810717b505d620e841b0832310404583f707123092083c2ff1732041619482ef147901ee004818b020a16dc03d86271ef21424004810500f6189c7bc910d040616dc03f818900ba2fbc0838bdd017d041e036805d0ca6195439187130d8e1a1c0838c0101120a44128836503f23e1a083cee31836062c03f857307d61104582407b801204142db83c1031601fc036805d020e06b40e8907f05da08a40e780bf0caa1c4c33081750b4a186454a807b06520e0c28d4175820a074483f82ed00fe01740c583c1001216dc0838229039e02fc32987230d8e1a3c335818902e907464c581051e8e041c00485b70782062c03f805d03a230dc5f882290b4a022478f41d1820a3d1c03f805d017e19443908699020e00242db818b03a2169454a834d054907460828f47221a01a40d68bff079a30fc1c383b308f62c545d141ad820e002408285b70782062c0e8907f05da08a40e781ac845330dc6158c030b4a3b8c54641ad80fe017405f86530e461b1c347866b20fe002408285b70782062c0c48229086a06b2114cc49180e16941948a9483a3041488684351eba062c08280090b6e041c8868ee31e8e036c067807f00ba074461b8c2d0b4a2c14756857304a6093460141d1820a443421a80db019e0744128824d03f2094c88181ef80fe017405f86550e261a1c79f83510451074603f805d017e194c39186c70d1e19ac00481050b6e0f040c58189035b01ec30c81759e32304c84a8683152a11041f34107801204142db83c1031601fc02e8c171832309c3e681cf050a022482580bf17de1954389866102ea041c036851b08f6123c33f4175801210d4083c619184504161e0800900fe0624036810505320d94170810702ea41fc5f18439086e3e145cb8623180d05d6004810702ea18c48128275214a2fca0bac06d05320d94170807f00ba10e421b8bf3188a09d40e88f8b017e401c6034107983210dc852854d0c6205d46004105878200240c5807f00ba2bc40f7907f17c6433421c8433086e3d7458d8c41188a30ac60380bf0652194c54987230ada15d430b866b0d1e06740088107020a06b412141ef83de262e0e781cd172507be1e08af1163e002403f898b18562fc4852827503de300a4c5c3c115e200240c5807f00ba09dc05f86530e4619ac5bd85bb13160ca40ce80110a8243ac5f9498b80122dec2dd807f00ba0f045788277017e19543898687163e262c2a08c06931742944c54b7b80fe01741e08af104ee02fc32987230d8e19ac0c58b7b0652067454a80130022110487583e71ff12dee1e08b1f0b3a0a4c03f805d017e19543898687131615045afc3d918212c7e03f805d087210dc7ae8bf318560a0405f86550e261a1c5f9805d1f86262a578c00900fe305c60c81cf086e42942a68c0117de42dc0f74a8d985a15cc58247cda102309c549862b8b162a52284c5a5131d080e7a390f71ef105d613d8bee801301b4004907f02ea10641018595174242cc3158c37084e1422315d0b3031601b403d90f1188516561018419084610a4284cc591896085c28b420388321074210841b10123c6428b854d042e31020bad10502ea0024144907f00fe01b402e82030a120d941708ba10002302c13f80bf0caa1c4c330805d210a2f42284c20302ea002483f818b00fe01742848ba116f602fc32a87130cc230bc83a8c0c8a1342442848595185e186403d459598ba142621b8c42840705d4004828920fe062c03f806d04060d9417085090f9a000457881030b2a18ac28d910108f609fc7fb450984060024036828906ca0b840ba907f031601fc02e850900022bc42ca862b0862302c625827f151916561d485cd0ba613fc24e859495e305d45cd4a8d817e0fb45af86528b2b01fc081848515e216547fb4509875201fc30785cd0ba610e41c2852f093a302c5cd83fd0206121457882411fed080e0ba8009051241fc0c5807f00da01741018c5b05da02fc32986550e461c4c36386bd185e2c7c2848517042e43cc0c6838107da2a3258fc009051205d41018c5b20e9080e0ba800920fe01fc02e8203070a0bb405f86530e461b1c0ba8385001241fc0c5807f21e61424218834b07da312a1c2c43918b1080e0ba800920fe062c02e8203185e05d483a42a18ade15a4387420380fe10cc6258c2f163e2f546054175a20a0e14004828920fe01fc036860f04060d9417083c102ea308400082a10a36145c23d9026854301fc02e8c0f054209fc7d141758782080c004806d05120d94170836106ce0d1c1c2907f0316183c27f81750a5e30dc2a6859d179a3cec290880e84070e14004807f00da01741e08b7b017e194432a87210e261a6433082031e5a303461990f11855303683f818b00da01ec28d85171dba085c1c18329152615cc79b438388f60174603848f171e30340818167029d01ee6228c0f18ca3b8c194807b189d080e03f805d00120f045bd80bf0ca61c8c363907f0316311c1018b19180630dc6158ee3070630b2623c385188e0022284c18b00fe3194607850907da313a101c4ff0c32080a4b7c3ff0fe90e16004828920fe01fc036805d070a) (ReplayFast.packedGroup 6 0x2fb45ba8b8f02b60bbc0a686630e02195c05f80e91789120e0ba808700da069408480fd00ba304c632867f010242cc33187010cae3d9c05f443b801201b45d98bbf21e218645dd416b853e0024036843b053e01b40b5851b08f604047a38009058e120c31182870c7e0f040c68573181518fe036905500ba2e8c6098bff17ae0bbc84d44838752196c004805d17522ed4341838120f60eac5d386c103f618fa0b5c29f001201b40b5843b81160fdc01983891e36120a0b5c10107523d1c14f8009058e01b432d83c10876188c1438c2901021aec043806d034a03f40ba8ba302d62ffc1778f671fed188e30786228d070024874462b971e41645e2443b80122eda14fc29f0876036c0678009058e01b41a58431176e312c0d2857300620944605443b820230e414fc41901aa033c080806d00ba03b41e0829f02ea1a0c83f905b0c56069401880fd021210ec1ee8ee3201e2e5c5be808102b602fc823865505c23e6a21dd07f00120b1c21d854716be1f342b9862f8c3218ba3e6c3d918cd1a0e1e0829f02ea04047a38682853f036c0678009058e01b458790f108620a7c2b98c408d0703b420c80db019e01b402e862b034a00c407e810904a21a0c1ee8ee3201e2fcc5cb8b7d01020bbc0ad8f988d07106400482c700ba075c04080bf0caa1c4c330867f0ae62fd45cc82f116fd19fe02e8ba3170a0bc45ff41d78832036c067805d00d6075c5f68b8f01060bbc05f8f9f200518ae076841901b6033c00482c700ba2ecc5df8ee320562ed483d83df049a020c5d38b4d04a602fc01f83ff1fa6025a2c6c1d317462e641aac573171d0bc6177900082030024036860f051a0bc4146800900da183c1aa862b06aa0404004857107821634146859d001201b4033854d1f8a3bdc5d982b10341163614683550b3a040403685d50b9a2f7c0348ef705fe089a2b8c60f010e02140458b4d082625bc5da4355820242e4004806d0b9a174c0678419086610e421b81750ae20f045db8385189606940418b9b093a03f42428a8906aa16322b8c009087205d421b841901aa033c85c828d00da017414f8bb3010209f40d280bf172e03f4084865516fa1c4c0ad8661029a15c41778bf28b1b0d4c7fb450985022fb2080c28d001201b4307810105e32ebc61780871ed6069401281090a1210dc2c64101a1720a34004806d0c1e0bc4080862b976e188e0438f6b034a009408485098a120372080d0b905e20024036860f078204042a68bb3010e3dac0d28fc502121422080d0b905e22f7c77183c1051a16742d8810104fa0204036805d201205d440480bf0ca21c84368862307b23142311c5b10b3e42e42c48009058e0f8476183d918c6148485842f1801210e40ba843708320354067810104fa0204036805d017e1954389866105e215c41e08bb7070a06945cd80fd0212164624290fb170115c6004806d00ba2ecc0d28b97006203f40848b7d02b60534170904685e30404040827d087205d420c805d017e194c3918625086e10cc067857107820bc4625457181020024163806d00ba2ecc5f98c41034a07fc1f280fd0212005c01e8b7c84070bbc8214101851a0024036860f020241fc6058bab010e3dac0d2810904063f14284c0f70381080e0048bab010e10dc1e0829e831700240368baf1806021c0c54101851a01b40808bdf0b3a01a42a0911516be302a080c101051a033c2198439086e080c14f81d702ea0a04178c0830832017405f86550e261af41e0859107090a7e004806d1766062c6034203801201b45d4818b17d9075e004806d176a30240c5cfb9034905d60e981d7173d002685c8008820303840748be880130024101407b80ba0bc2004c00918760404004818b02ea0a7c0e8807b06522a4c2c9837717ae0fae1b68a7880f7040414f807b207230dc771842b18850f9e7ef838386e6089a14fc1750202106403d8009031617542e68c2f17c60ca45fb8b9b05de0bfc51e42278476089a0bac10100f600240c585d50b9a05d40e882570856109c2b880892096310c1bb8bd91dc60bfc616836d044d095e2ea85cd186e304c044904b06ee2f5c114c36d05ee089a101c10100f63174215842718863b8c62541d19f66309a0bac1010012041c6018175201e0f742128bdb181d05d612b90d0820f106432090a521c10406004818b020e04040e880010c4e080c0ba805d00d617344aa898d047e15cc2c58f7f1fad05d6080810700f6302c148817483a3002461d810082eb01b41b282e106c20d9c02e8c0b0112412c7a2825117ee094c0fc82751dcd040603d8c2f02ea040403d800903160ca40e841ef88f6146a0e8ca930b6e18ac62e41758202262c03f805d020e00240ba907f219a02fc32887210d32062c6098c03219a0dcc1b48ab50b160a92080c07b131601fc02e8107001205d483f90cd017e194c391868f0cd64404617807b0012062c03f83290fbe06740cd80110202069c121825304b209545c08b6317ce2f8c02b80c9014d05d603d898b00fe01740ba8f47017e1954389868703a207bc617818b00f63d1c1948a931fda08a47fe8bfe845301747e141ef80f630bc03d8bf700f6262c03f805d02ea3d1c083818b1816022405f86510e421a647ce864b05c207e411d824f04a60a7a0e8c175035b17341d4855882eb05d4004807b031617542e68c2f0652)) (q (ReplayFast.packedGroup 6 0x108c7af8b9882eb056c07581750522062c04080831811062e00482c7020203ac0ad817505220a641c1800100ba02fc32887210c7a0fcc2b9900d17e905d6043806d034a03f40188f6b034e03ac02e836106ca09441b382e120aa18ac04080bf0ca2195439087130cea19840f6814d1711056e08080eb068e00245d68bb51752056c2138f2682b700245da808301d601b402e80bf1f1619543418bab0e260a643439032820303ac036910a81d70024036805d020203ac5d78b93010e06947c18031006603f4084815b185a3b8c1fb8c2b01b610642198431031609441768c330102075411780be82b700240758b93175e021c03681a502122de40ad80fd004a00c40808f83058e020c0ba8bf120fe300c21d8573186e0a5c131823b00ba095c05f426388461534615425780ba19543898661090605320bac0eb172605d411dc1c7179105d608080eb182e00245c98baf010e01b40d2810916f2056c7c18fbb0c7a1c8432e865104ea020c07e805d017e053c20c842508f6146c61940eb820205d4075907f087606b44048ee301160f74004806d04763c645d981a500660fdc218862e8477022c036805d053e06947c1803301fa04241fb8419086208bc05f8081171e1924607422f80ba1954389866107822e6c2c88c58835b10cc5f140eb9012040485b81751dc6022c1ee800900da06b43468bb317e603ac0d28109151106b60ba818d011601b414f81a500660fdc1e0843118710636771800900da10cc87e803307123c6c5d883bb176505d600482c702ea06b483f858d02ea06b483f8683010e01b40d2810901fa00cc01881011f060024163905b031a01741178f1918822e645bf8c0902b602047a1806700ba19543898661029e053423d82e1047508be0ba81ad20fe1a0c043806d034a042407e8033006204047c18009058e0e0c82d818d00ba01ac0418355045e02fc20c865b084a109c1f18b8518ca056c28d848f06ee2f5c0bf836d10e108be00482c720fe0d54033805d00d619543898661045e15cc6038b752006056c170814f08f608ee11b80db076508be32887210c7a01745c2803d047506b6404810102ea3d1c0d6808700da06940848f83152a05d47a38101035a17542e682ff00120b1c3128239045e074421383e304ad08be81a8083010e01b40d2810901fa3e0c02e80bf0ca2195439087130c7a1984178822f1e662e345b9823b82b601ba117c08300ba02fc32a87130d0e1944390864704a600241638f3f0476192c11783e1000e07ec17780971716098c5a542f180ba2e445bb82f117dd1896043806d034a042407e863f0cfd06b60048bbf175a2ed45d48083084e1aec075800900ba2e1c1778f9c831b05d40808009058e06b483f8f830706163434183a90cb6063482d805d010602fc32887210cea00241638355010e01b40d281091ed6069c5e08573205a2f5c1b681ec86ab0d545d14383983630042b98c26835b05d40d641d785ca3e720bac10103ae2f8c404810103ae18940ba808700da3e0c0d2810915e20a4c07e90b700ba2a3428d847b0f9a2fb45c68b7317ea02040ad814f0cc61c0432b8383017d1f360eb806d151a146c23d81010c4a05d40438f83034a0424578829301fa42dc02e87cd1f8602040ff868b21d61bbc332838317322c161778154870717542e682ff0202002416383e307052a3608081d70c4a05d4043806d1f0606940848af1052642dc02e8a8d17da3ccc5c68b7317f602040ad90210f512a3608081d70c4a05d4043806d1f0606940848af1052642dc3e68a8d03fe020402e90eb1f8610943458b9f17061bbc177815b1f592bc685b859d0b7615045f9880915132e5c5448b7c8f9b2dd45448b8e82eb42dc004806d175a2ed45d98ba901d605d428d848f170e2ee40e990e482eb00245d990a5175607fc0418bad01d605d45dd8fb521d51396272870e8c4b075c0808be303ae0a7c40481011f06021c03681a5021242dc3e682930c4a2a565fa8a8d97322dfc544c2ef02b63d5a404c1d303922e22312c3810846020c85b808700da069408480fd00ba02fc32886530caa1c8439187130c7a1894330868707e620245c68b731fea43ea404c08700da069408480fd00ba07fc00b803d163a2daa1f9c08700da06940848b75171e0fcc5f647cd875217342ce855f0aad1aee0e48ba4853f00241e08bb683af0404036805d019e035406d8419087210dc85c8175053e069401880fd0212094421d81d718822e5c5be808302b602fc32886550e421c4c31e86611f7605345f9848385c208da0ebd0d903ad10ee86090cd1801075e06d80cf00da040414f81a50062094408480fd087205d485c841900ba42dc0eb8081017e1944390863d078242e45fb8b9b17020fce0ad8fba853f00240b5c43702a32edc1e08bb282030024163810102a230dc0b58573185a3b8c843416b82a2062c1438c0282a30404036860f053e054483f82890c461a0c04583f307ee3fc47e24151853e0024036816b02a2022c77183f7176600cc0d2415182d604047a3829f00120b1c036805d0876021c0d2862301fa042414384830a3611ec33f86bb0ae62fd45cc8b7f03fe0bbc0ad8f5b02a11aee6048b8f03a618fa33fc05d1746304c5ff81d305de07fc7ad867e89070a1c0ba84830c5e18fe043806d034a042407e8009058e017404184270ae6) (q (ReplayFast.packedGroup 6 0xbc47b78b3085e30b940ff80610386183c0c68a41147a08c420883e30d1601543778659017e3af4075429f818a03440048f6f1665096e3078413037a0a7c194818d05420bbc5fb8bc304b62d4a150cb891736096c5a5429f98162f145f68b55171e0ffc0d582ef11b1096e0d583ff11cd095e307852f001214545a18b3f165a1484548418d948228f41f08a3680730ca486740178012005c044828704a2007c01380391d762caa01cc01701120a1c1288027003e002401c8ebb166d00e603f8039002e02241438251049a094c1ef907b039e063411cc0f9048106360048b3d00122d1c2138b3100c20632101c32706421854387418f91aa0d3446b4039802e0f7c30785d50b9a174c2098203087210dc01c8bbb17662ebc5da8ba9176e2d341ff82ff170e1274177848514a500e600b8203086e10e430783df082608e42e685d3007230b4617818f186630ac1ff84e7172612742428ac8840702241438251004e44542ce403980fe00e400b8089050e093412983df20f63f24870820317be0324044828704a20906013823d803e01d2101c009167a06360048b31167e2cbc5928281008a0ffc0738105a11a025a00bc0170073262c35d8bae802f3d9400485d50b9a0bfc08290e9031a08f400b8b37185a2fc461b8b9301f215cc1748038811f002459b83a900d2096c03a804b00923f3c5b689068073002459b8069148229ac0c888e11f9e01d200bc07b002e2fd45cc8c5300c207fc08182ef0c32313c11884350a361a2c23d86ef0cca055200bc5d50b9a0bfc03d83a90652080c07c801705ca08ea00bc3290f921f2c51e8a4107c6139c1aa857307ca040c5ff8c65161e07fc28d847b162a055433186610e021c4c31686930cda005c12181970072023c12981a7014e2da211ec105221908ee1738b8c840700245988b2921de2d1a0c6c10521d201ec0048b33180630245f68b8f1826019407c8427221a063421a851b08f62c540d6cbc501c63dbc5aa418d8c32303a0bac327064213a430a82a0820b17542e682ff0012183c1468105058e2ebc5da8b2b17522eac5c38bb700ca03e41778175086e037404281ad0ae105d65d48b8705de0b1c2ba856d162217342e98175176612745dd84851476299430b831f064a1392082c60f031a080c03483a9086e2d44082422f9f42146a082c28d0baa173417f860f020a03e406e8085082608bc616825b185e25bc5ad422f86521f2c3ef87e70fb60bac1f082ef17e9080e2ea85cd05fe01ec7b285d302ea12741018c2d17e230ac6198b93090a139c1748a64840705d45ef83290ba6173424e84191f92183c297823b05d608bc0818bf51882313c0a88202847728f41fe8bfb05de2e7a117c41909ce0bac5fd8bd3070a040c17780f1147e02fc32986550e461c4c3358661032e078c0a641058baa173417f800916622ca459b85150209063614685d50b9a0bfc004860f1666300c6048bed171e019407c82ef031a10dc06e80850fa61f440d6c41307c21f3a0c6cb8f0b9a174c0ba8c07093a303c24284e714c905ae6198bc90c1e14bc617852115fd056e632860f0a5e31741948619152214845eb4151989603c45e74101985e03c45e440eb80122cb40788b3e80f701ec13e827b17e101ee2848c0280db30bc61583bf1869002603680eb02b6002414a836106ca0d9c170807b02023fac0b584310c45040603d8009035a03aa03dc0eb001201b414a836106f201ec075800900da0a541b282e106c20d9c83f8623031a05ac21c800080f73fac0ad400981d601b403d808b0012069401983f701b610c41b0836506ce0b840b54009801201ec771815080f703ac036807b010e06940188fb701d60404000818d82b6002416390170ae64062080c0eb020230ea0b5c08700da069407e8f6b034e056c0b5905903aa2f4a0b5cb8903962e7a03dc10102b602c405c80eb001201b402e8ba9175a01ec0448f4505220944129836106ca07e47c6407b8012056c05880b901d601b43418bab05320d841b2836705c201ec2cf816b0b3905d621c8bde82b703ac0ad8175031a06b60d68626831b03ac0ad90b902ea01b414a836505c20d841b3907f011606347b581a5045e188c0d380fd086618ac13f8000831b056c771800902a105d60ad8ee30b9a06342ac415ba17203ac0ad806d052a0d8483f817506f208ec043806d034a03f47b581a701d640741b282e106c20d9c00482c700d6183c311905520ba18ac0e0827f048208f40008869109210e405282af0a5e2194436902910d508ee075806d06c200241638683175609cc120823d175a08ec2ce8f3b055e1e9a11dcbb7174a2e1c30785cd0ba610e421b8bbb093a14bc85f8bb282eb03ac0ad806d052a0d840ba8379045f021c03681a501fa00c47b581a701d60a541b282e106c20d9c83f806700ba188c82a862b019210640408f73017e095c5c4417581d6056c14a907f00122ed47b28b8702ca01b4075836505c20d841b3800900ba2e945db841b017e194432a87210e2619d433081f502a61474290904c82b703ac2ea85cd02b605d47c1818b85f642620bac0e900122e920adc0eb00da17542e6815b04e2441a0adc0eb00da056c04381a500623edc0ba80eb00120b1c0c585930001062e0ba841902b6021c03681a501fa3dac0d380eb02020a642ce836106ca0d9c170862b0c62) (ReplayFast.packedGroup 6 0x41041f1823904062e3402f858b0d3908e65ff820380c23cfa0e8c22709d2080c82040398baa173417f8377216e074411c8bc3178a2f5c5c482ef007108e611384e9039e01fc1b680ef20820f8c1aa805f017e195c38086b3047215cc2b78569162e2fb41778b15146a17a48734239839e2ffc60982ef206107461c19081212d041e53c8a7d09ce15cc63240e5802e0ddc03990b7039e01fc00480e5167a2fd460d8c53179e01841b680ef020e065462781d1011a08e428b83270cf61c0432b9013017d08e620c83e683a3306c5e780ef00fe183c5b081bd047206ac06d88f90a2e164c28e8f6c820f306c5e7836d18a60ddc604832914fa162c2db8a7e81cb005c1bb8073020e074414f80e5064a0da45eb8b13178617542e682ff1712089c82082ef09d2080e2b78569040628d2192d0b7039e01fc004836d01de0c945ff8b311ff60d2c28b83270cf61c0432b80bf00be2e321a5c5cd086a1562192c0ef06da073c03f8061064a109c05f86510e4219d41a583e7064e145a1f3c0610112036c12682531e7d0d2e0e7807f01de0184213836d00120d2c28d847b162a2ca21a5c0890012036c12682531f290c9603080ef06da073c03f8009168e0c9428b851b08f60c9c33c87130cc22e8c0818b04864f147407a804900ca3f040fa432580c2022406d834b049a094c79c40e5a16e183c0de823901b6145c28d851d08f60c945e18bd717b22d3c0728b1517110c960e7807f06da03bc1928b5303561d9c1f34325839e01fc03083e703562da42138b1516950a7e00b8073053e090c0048b47054318645a1429f86ee183c0de829f064e2f4a14fc36d053e0c9c5908b65035623d4472817511f10a7e6328b6909ce06ac47a41d1a16e002459a8bef178e07440328327184640445ac80e30472036c28d847b162a2e4211cc0891efa0932083c01706ee01cc083819b0472090e07a83ea833700245a38b33165a15cc1948c4c820f17542e68383210229f417f903c80e701cc1498089049a094c00b90b7039e01fc0cd8bf518362f3c030836d01de041c79f419b802e01cc044829304a207e4013801f0336031411d807500122cc45968f6300c20db4839423b804e007c0048f9683370224149824d04a2081c13781f9004e094c85b81cf00fe0024083819b0872037407a82431669066e1bb90b7039e01fc307819b048603d406e84370a5e3f2414f8bf7178608ec5fd429f80fe073c85b83250caa1c4c3438b66848700245988b2d1ec601841b68f3e8337183c5e38c2309ce14bc60f852115660d345484073802e01cc0cd8009167a03140688377179e3dbc1f9419b80e6031406880170baa17341bb82ff03360a7c1948f6f00122cc459a8b2d16520db41778a348337005c1bb85d50b9a01cc17f8227216e073c03f860f04d606f40cd83290542090c5e1862916a5090e0308fc303fe018434586870dde1c4c32c86910492090c1f18259203602fa150c5d50b9a0bfc5f78bc7213a0a845ac419ba16e30045f68bc5171e01841b680ef05de42f20c9cf6f033501ce00b85d50b9a01cc60d8c0906520bdc1b9819306d228d21f9cc090d8a306a1f5c04909350f9e0f988f911ea19ec1f18f4a87cb195c05f419b8c1e09ac0de819b06520f941f384e717a618a45b243e794f226fc1b68259169d0f965e38b59184606ac27388ea833730045aa8bc5181e06ac1b684e711e906360048b33166a2cb428a832907d501ce0cd8bed0652005c5f7818d00ca183c1bb8239178603d4024836d14f2139c0398bfa870b106c7f9432789ce0f9a0cdc017031a019485b860f06ee08e407a8049033601ce21c85170a3614cc2678072833703d403081cf00fe096c19481ff064a194c391866b0d1e090c1298fd1034e066c0cb810305d50c961908c1f17a2316407790a08643106c05f80f301e22f1a12dc60f0a5e30045e28c0f181608ee1b684e70a422aca11cc5d50b9a0bfc12d418da16e073c03f800916622cfc5998b3500c203cc20d80bf0cae1c0435981cf00122cb41b6903105de2ca200bc017031a2ebc5d4828100c22ed404181c301ae032c5db841b04760f7c1288b4d03f208e211dcbb5176e106c5d480091656070c19080e704762d32190c28100c2431a18fc2e911c10bc66178c2d0c1e2d6c20981bd07fe06ac47e418d831a002459b8017018a035c06880cb05e208f412842f180f6063400b8c2f17e230b40048b3705e22d6c11dc04904750bc620d903f00c201fc0e1823981ce192a0c6c01701ae032c00485d50b9a06347a382f1167a2fd417f8b9905de0c7c604823904a10c7e5fa806118a601fc0e1832903fe29042c982310d161bbc0a8873e85e306347a3801701ae032c30785d50b9a0bfc178907b07be09440de823900fe00245988b29168e2cb45978b2500c20bbc21380450356038c4708fd507c22372150c1ab11a908ee06280d100e9056e273861902b5063603f80170386036406b80cb0baa17342ce818d17ea018414082ff1732040c177823b065207fc118868b0d0e1bbc3898bcf0cca19c4358814d032e0784818423b98120934157818fa15e24fa0c6c01701b2035c2ce80cb0c1e17542e682ff05e20f7c1268413055e06f40c6823b05de2e245a582a103560d24450418d844e06340c8818e85e317542e682ff002e01fc06280d1001201ec12d829f0652)))) (q (q (ReplayFast.packedGroup 6 0x41fc0338017031217542e6837505f206841638b71208e09b4039801f01ee01d2039c07120fe002459e8b3300e615cc5a340738a9a150c0394071802e03946168009166e056c07c806517922fc45c985d50b9a0bfc043860f0ba601c403d83df050e09440188f1b0346076c0e08c3306ea05ec61886050a5a125c1748e990a3e29ba03dc009166e056c03280f900e2055c0418bc91726071c5f8810700f630bc080841b017e195438986610d0e0ba4008814c81cb005c0728ebd02b7012c043860f1f4d05460268ebc820f017c0308b8c80230184008823081cb0624163808700122cc459e8b2d16520a040e482ef011e2d1c2b98b33050e09440188f1b03b60a82047c08300c200241468b3f01d6106c05f86550e261a1c11881f903fe0944599403985ce24fa00bc039002e41fc874854d1766150c5db83bf177901de16a893a80db10e47e2403980da30b400b907f18063d9401c8077186e15cc5e48c1706ee16dc61785a506de2af203bc2631792071460b80ef20fe10ec2a68c2b00c602fc32b87010dda300c58c860f185e2f8c21c852f1866139c290816b1522142c2b6857506460cac23f406d80720ddc00b907f00ce00240368b3d179e40441f9406d802e00e41bb806d20fe023c0a8832901ca041c03380750c1e0314064851b0a2e14cc267807682a316dc6008c13162e2f14605836d0b4a2af455b817514fd041e12d815b0652308c5e9836d020d0396307804b00923f3c0278b6d082a23ac47683e111cd023e00b803906ee01b483f806717c6032421c819280db41fc0048b35031a2fe40cd403980da30b400b907f180600e461b857300122cdc07c8bc900ce3dbc178406d80da06540048b3d01f2005c01c8c5320fe30240e782ed1eca312c0a88421017e0394047419580be2e62047c0f90512194c32b87230e021a3c359906b011e429a072d07f1812002459e806703fa3ea45f2406d8072005c83f8f6500da06540cb8329016a41fc17680e50b3e3d442b98a9304021c8c37f8596832f03e483f80670359065600b907f1eca00e403681cf05da065419480e50b66065c2a3865b017e018c3f285731891065e19480f90512019c32986570e461c0434786b3011e0ad4129824720d607f403a804d0ae62faa047c0f9039e019c1b3808e832b41fc6058195180e03942a385b2832b03e483f8067076a089a072c0f905120dd415d406d839e41fc1768009168e2ccc213857306522a4c3f282010e46194c07580be807300e400b8289087215342ce85b100da005c1448039087216742d8854d01ca312c62083bf18a1039600b8289007210e42ce85b10a9a162483f8f6500e603e41ba82b50406065c072819504722f420cac0f900ce3dbc0e840e5865209f41298195039e02fc32987230cd61a3c123906b0022001c0fe819d07c2041411480e504732f341df90b084532f9c1328b62832f153402f8063172d0396194827d032a073c2cf80e5017e194432987210e461b44335868f048e41ac008819d032e0f840f38ec2840741fc1018c0a844f3c9460241d783a22f440738b4e83a303c40718b62832b108c86e40e584fa03e40e78067017e195c38086b3011f40c4170823d208d01ce0048b3f16760efc5a24039802e41fc7b2806700123d7401c8b37185a300c5e48c3301f210942738073186e0bb42b98811011e30ac1f686c70e46194c05f80e31ede2d6a039cc33084a2f2483f854d185e040461588a50a42018c05f86570e021bb42858485172500e600b907f0072313c6048329032a313c5e7860f0b9a174c2a6852f189614845488507093a2a2a01cc01720fe00e41ba807317a6303c194836b020d01ce59183290c32041c1b58bd680733d7400b828920fe3d9401c80f90a9a01cc07281d106ea0ad415d82530b62089c0eb80f1178a2f4c19484e712a9089e5e88c591816139c194836b14f1075e05f86530e461a3c33581d717a6303c194836b12a1075e27381d70407301c1df8c1083af0ca483580110339074613e8c61181e302c27388a481cb108c52740738c1e14bc0318c07188a310c5e683290a421f8201cc00916660ca412b401780722ea40308bb50106005c5d790b7175a0ddc5d281c906da03bc072807321d22efc0448427187a3cfa039cbaf17520b1c2ea85cd00e60f8c114407381de07240308083017e195438986bd03a201cc5db41d181de0724030836d0d3a094c0e88bab01123aaa0e8c0091656019412c9011169901ce21c859f0b4e16745de80d70a82146c0398bb281cb005c01c8bad174a03bc5d781c9175201845da8083216e2eec7da81d6807300e45f88017182e09d40308c2d00fe2f240e280ef01ca30dc81c80bf0ca21c8434c836f054a169461740e5982e2f2407781c506ee2fc413a806100fe0dbc0e88c33185e305c5e480ef0642194432a87210e261a6435e80e50549074603f842509ce3cfc3f78a79156a094c11f8eab1805039620d84390b3e169c2ce8c3501ae150428d8c2b00e711ec7c9403980e6005c85b81cf00fe17542e6837701ca032c06b803917ea306c6298bcf00c20db407782ff173241041778a350652164c2c58c0921861a7201cc0e5018a035c065801706ee01cc2ea85cd05fe00e4126825104062f0c5898bc717ae2e24177836903a1080e12985d50b9a0bfc11390b7039e01fc11d836d01de) (ReplayFast.packedGroup 6 0x13c429947d189ea18423e7c8e9067e29da39cc2e71b21128622584a108b91b6622584a12076117436c87388f9b13c430847cb89e211c2368c5f30da10526084819e8287052400e81428f93162c30e4767843e0b6239ac3210c4216ba398c389074d1cbe2b286088e5b0f8c19247298be21812393c44b0dae10ea391c21f05b91c8605281c08e27087c16f4711873e11da387c5f909391c2e16486f88e0b114423a470386420ecc2bd47018a7214dc02d838b074d1bfe22884728dfb0e7c29e46f98bf20be2355c6d90d551bde36b85050deb1bc429246ef8bf2132c24b46e78dce1bb636c845c8dd70a441b0438387061c92370c2a921d91b7615783788da3159430146cf855e0dda366d0450c011b2e15785b68d930b0c19846c180c21b047e58f4d1f9a003411546c78106109c1f946c5803a089204dc4fb0136037404281bc8d8707b432b80928d7b015405446bb8d3e43f41c48ebe8a13017c24285091dae055235cc04300be038c35a80730d6f27ac32346b58362024a1abc27706da0d5a05fc27706da1cfc05f83568d6713d40e046b18d6239041e88e388d630eec1e28e3c8d5f012405446a585ce0532351c10f033d1a4e07c80e7809e126a04bc0e7008e101404b468f81f201e2346c68d083e10a4735468d9d061074736468b821604342a485d88d0f13e4308468389f602aa1c7c38f0bb11a0630983a68cff051433dc4f9037919ce22884708ce30a2c15a466d85920b62335c41f07e519a600d849a8cc7012c24d466181c200ec037465d89ee1842329c1dd0ca5196e0a0814902160b6232cc05b074d195e7f386768c7f18fc1964655870e08f2329c2991d8d194617482eb0c973d6480546258c4a0bb2324c2e905d518fe35387248c630e1c317c48f047918b61c383a68c5709d42d18edf045518a61708ff68c4b1a241a583148c470ba41768f5905d5185e4f582ea8c2b05bc037461387161762306c06f1eaa0baa2e5cfe10c351646192858d87da14922bac44d072e10ea17ec04d06bd0bd617a85d105f9041603e81048ae30184325456f80c23e722b6c0e31fa915a602c8ec08a2b071c5f0450b84ee3ef2284c4251f7d13a62ad8ee080e7071c039407580d201d2272c1c721e9132613d8fdc8907002428a447f818e1c12231c3d71db501be02e806e812f01f404b4245810209120ccc07f0331024e03e809287d3020c1f443ab80c60eaa116c061045908c6030823084570184115415580be05520a7c05f029d054e02f8152829b017c0a6409580fa0252230c5dd08c5117e2ee846088bb177422f42498102092221dc5dd08b90c8e394832287fb1ca436543f78e5219ca1fac7130d450fce39090d287e31ae435743ed8dee1bd21f5c6f70dd50f9e37b86e087c71bdc36e43df8dee1b3a1d9c70b0df90e1638586cc87071cd437c43558dde1c0a1a7c6ef0d010d2e38086a486571c0433d43278e621832192c72f0c190c8e393860c86431cb4306431f8e22172a0acc0e900ba0562178c329039e09f41ab42ed80c20d3a175c10300be3e0216ac4f91df90a860339046853f17c4264426381123bd212dc0891dd102be04280ae81570214055423780ce08da12bc08b07e1094604583f4849f0224128424b8112092a126c0890499091e044824e80f3019403c40a9810a02a2053c085014d02b604280ac833f021c0cf41a3810e068a11ec069076501161ee80448477022482f4239871a3b3a114c009168d089e0048b42840700245a0420180122cfa0e8c009167906b60048b3a834b002459c41a180122cd20cec0091665066e0048b30832f0024597419580122cb20c9c009165106360048b2683170024592417580122caa0b5c009166d056e0048b4482b33ffc0374107820e06ac0d48ce2820f342c0d78d5c8203415c0f640bf8dde1ad2038c28100c2073c81880711e81023e1748f5680e31a1c38986b0808b005c2ea85cd0316005c78a8f310e120a2c1b280711e8a032c82f801f0106070c0ee907b07be094c03a8009008a2ca2038cf1500e2023c05f801714d604040048b2905d22cc205fc071058e005c1458f1506ca041c0ee81c305d6139c5e98bfb181e058413d82e91e9e41b2047c071058e005c1458f1506ca077430785cd0ba606f404780bf120e2db40ad8f2302f6125c2968612817f005c1b281dd05d6139c5fd815b063d023e0048515011d01c600b8f1505160d9406581c300e202fc080c0490e123cc403a40bf802e0a2c78a8365020e07740e180bf17522e945dd8bab169a09ec7da80e3218d02fe78a860f002e06f4080828b06ca032c0e1807103ba03641ae80bf0ae63de42ce852f055e0564475823f117105662e685d316da056c791815902f6125a05fc0bf1789056e5e981ab16c905661fe823f13d214144f14101802e0a2c1b281dd0c1e0f8417584e717a62fec5b282e90356104c46c407180122ca459882e900e1039635b86c8817f1b0c5aa408f80122cb4163860f037a2c940d58906808b00245958b2d0a2a2cbc5928103008a06ac07180930332191c390866880e300245988b3304f615cc0478b46802f01c405f801702b6019407280c500e9039600b815b00ca021c3078f6b034a042478e81c0817f17542e682f900730dcc0048b37166a2ca41b4803880f703bc04183850a463ddc328407381fe05640a6407180e2)) (q (ReplayFast.packedGroup 6 0x232419f8a109743031c062824f0062067a504c33506860cec47248c5867e0ccc46248cf94120ce446746e989ea1ba259cc2771671202607988088a13075428441b3867206ca5c2c3c717091ad65d08ba2857b162c15e430d86260c3210ac03f0429010e02186b48a1703bc2854bb783b6067a5aeca9316b92eb60218bb696fb13ec5be407380be01ca03ac0f900e911fe07b847e971b0024766464180fe020c5da8ee301022eac83f8641221918a60d180331ed6036487e81d9002d009e01380d3049e00940688f1b1eca01940c98175020601a40d6802901aa43f40e88423171a019c0cd8275175a089c28d847b039a005c7b1862906c92f4e0ed8bd2956b161c55a4bf18b8e13ba318c4350c612fbe1a3837697db110c2924beb9f4a16ba1efc3df0e191856174816501fe00f430a814d017202c48058f5300dd185601e86651daa3d34321900b016618525f4c5d705f52f9e026907697cb07ec1184be188722f760ee851697b7015c0a347cf8f9e0ccc19c88f297b327742c28aea93170d0c1a289ac835306a44c58dd097af05bc63d815d18e505c6278847282d305bc0b4817118dd2e7e1e08bb8970f17dc2a844e9970e13a2231cb87198e118c6654b87973e2e1a049c03b01252f567ac81528203058408181ab01c60402357c0f50d5d098e2f18ea70c350386105826281270384049806e97a7044478d46a582e603a40374101838e0dac08086a4979f10c428b4bc980aa029a259c4a7095a12cc5744bc7804208f2341c0c300321a0c0534bc589f607025e1c4f708ed2f06226843a968b07ec5a2487190e214a25dfc1c701de21925dec2250a791b0e07186c2835306c40d48d0296bb01a45ae849497770754242814e9763138427c8bb097732ee41e683d31ce52ee672b83d91cb52ede0d880e301292ece27c86fe9763114423b4baf990e322c1da8c88975309d45d44b85877e2e125d6c4ff01aa03440348065005200942e985cd032643f478d849d090a120c4024ba984f6326a31ac0250032051c269813e888f18d42234ba78bae174424e4ba587860f3c6564ba3974639641ed8e5a97470f441e98e7897430eec1e383c51ccd2e7e1e283c1078e3a225ccc1ff0ae12e5e13d8fd8972733041db8cb697230edc6514b8d80ca2e340d04b8f82c6071c0fa4b6f96de06725c6c0d500ce019401490fd171701140e84b899be60f046fa4b87970e0f5c1ec8e78970f39bc1ed8e728d7f1afc7e58ed51f9a002c0a74b85877232c22b6c07f0ad92e0e00783aa970327ac0a6471188a213dc3884b7f8bc6186a5bec0a5082d23a60e688e896f73bfc2304b79822a05f25bbc06900ca2dd473e83d9197d2dd61e083bf19992dce2f8860296e3112c21d4b6d80d2114424c4b6b80d201946648c7d08fa32fa5b4c5ef0c092d9e0b48c7696cb05846374b6398ee0574638416f82e605bc0b28d4096bf08c47ac815496bb0354068851696b7158477c4b5980d2019c6dc82e91c2d2d4e30f858d8b1a1cf25a8c5f30c052d3e10f853c969b019c16482fa969701a40338556968f007c11b435783920d5a5a2c2750ae1023e0b2808e968707ec141822a9683013c7724b3f804200a401780351d4611d259ec38904ad2cee0e4836b1ee10836106823696730da41524b378216007c165813e861b0c3449d46e9837a1acc0848f1a87670ecc3744b3588a21bee2fc85d88aef13d429742bd8afa140c15e85c70b8615dc37d861a857b140c2be82bd16552cce2f1860096630d1459847318a7214dc02d87309663161c048832186420e142054b2f8bf2124a596c2cd02520b72595c50309d52ca602a80ae964f0214044821f04d92c9626a86049647021404381b89643175c16c4b1f8bba2c7616283530c7d2c6e22085a888070ae41b943ff87fe33d41fd8cee87ff0ffc2018dae963336a41748e10962f1414283880e962b00b411b4b1388861642588c2b906f12c3e438852689731cb425c4729899a1ca2582c4f314c92bfe3e6880e95e313ec2094a8b8b0e2a2a564c5890c392ad62bf87b2952b021404482af04d52a4e27884c70dfd2a462ed863e94cb022c0428412835f02245328a91035606bc6aa4a9194ca02140448cd903523412546c0cd0196022c1b28016951716043fc44b989722a26226845c8cff0214015801b010e19fc0dc4a7d8aca181a53cc3210c4216a231bc637064129960428089010e33f46e481b11a99294e7f0861c8c7f0cdc31f45ad864218842d64a4f8afa160c3fc4a41819603341b28374947b1e04182877c94770b7c51bc15106f127a66ea8df10356348a4f1c085010e13d40de46398c721172376c6ed0e5526fe396843a931706bc687496f9eaa0532483c055015518fe2c0823f0c7d23e610785d891eb0204139873e91d70e2c22883a691d3040c43248e7810610941f9421583f60852470c03310223a8c0a047338e661c5246ec3ff07f6337a46cc5ab1173188438e416799ce059c66747978f2e13b2452c3d7079a36c2337c05702890fa62b983e88c9b19bc3268094812741bc049487187da0c92436c08905220372434c0ff02063342432c05f21f1212602d8036902317dc2ec409d855a027413548098b4a0a922e0c1c71f46054a15ec3eb0e7a1ba41d9858b0aee170430d42b7857a031c15b472189f61c823f2c28b06c91f8624d81848fa7) (q (ReplayFast.packedGroup 6 0x25b418688469eff0c344194f7d92da253c18388469ef30c4c7bbc30910693dce1a8834d14893dc655c85031575042e085810d0bb13d2e2f18f4a9edf0c3c2ae896a9edb260425189889ecf13ec20a4f5b9e3606e2514ca2912692a8e5518ab91dc22aaa755c3111d5530fe61f89669d9f10fc7674c1d983a1cd27acc0d106c20bd27aac50f09393b0675d8ec09d9f0e5c25a8e5e9d833b0449d4ebb9d763b3a570cf5b1eb112f657084bd1ea93d966bd86bb07de3b2a425c4bb098a212a7afc4bb098a21f243bc4bb098a21da56ec4bb095e2b727aec4af15492b6625d84af15b13d6e25e84a3110d3d6656e84b110f92b8657084b111013d562518888957f0c0c4234a31957e28c27a9c5d10c092b262f187170e6e2b243004f518bee154a46cc58b11b22cca7a7c0c9189d3c0678087249e9717a42f58a669e8f3e942d54f438192146a7a0c4d70c093cfe226844f15c128ae27c8472930b12bc51545c9873211da244c985091113b62e484ec988325941848946984b25841848942942f17e417d4a15988228ba2deca15061e16f250aca1714291e5e1d485508c3f17a422785070f2e187a5e2c3e1184902860508bc495e7140c2828af29e7704bc26a84729e73140c2828882955b140c5564f378862144a203c3e1080d3cce24b8499086a145a796c441080d3c9e0dd81bd00a20512792c2970419287650e85369e47115c75a45ad853a0cf42d64f1f8e6e317278ec4310d3d3c6622b85d89e2b157c5774f018dc613b277fc4a3097a221277ec4a9098221da777c13704460b7237bc4b50dee3bba77ac11505b53ba630186090be2136a773c5031dc30e5c21f84b51e022f0262ec5e90a0a3172386c3ed0e192fae191870717d525c622089708c37162c2f5861a9dbf02ac07b837895870e5c7774a1d80b608924e9c44d07c212d41cb843f0876101c1c286da935326a42c3857f13b926a6561858113a5268e4d18a1d13513b762c585a89db7007c01a83a6959f170c4df49d5959e15fc2c089d4959f2b3c2c389ee9daf0e6c29e4c7d98fa286c19e89ac97b312f475349df97b215f42c089de9d9f249c184892a89273b8c2494ecd896a29ba763c30512913b0e25f8aa69447288c51784b5144d288e25f84bb14453b064a7830112d93aee1878305127d05a60b48bd69d570c3c41c4ea7912212d44404e9d889626fa741c065030939e674184b5097e39e274dc55d108912ce74184b5097e22042598ae09d073a6c25d8e829d372b6c2578ae89d07128c57b4e7989522b82514c5050a0628a2736c43f0b5139ae495833d121d396e1438e1781ee0ae2708c55d127128762c38a1c9ba313142578884837f021c04281be9b73111474e4da9850e092a6c8c31110c12cf61cf8b3c90bf0c1442f49d98196145a37ac5010dea3a6a4ebc9d70afe16042be89d89ac7017c7d84d5d887e12fc2924c9b993616042be89f68c0f15843034d558b0215f44db4b7f8a0a12ac2c68b7e97df0a6c5f74d539fc22dfa6a6c12f03812ab62828aac949b3104182830f149935061198d0f8aae154c681c4370479217e188885e984b113c6124bf3897e2fca65fc55b0a75326e586858513e92fce2ae8bf295a7141478849f3887e2cc24ebc9d715a6161c4f94c8b871209424ebc5830b0a275a644c5031fc9321e1a088c098fb0cec1a089d09883310455d4c7380a203dc0534c718a0e140c57b46cd8bb61b32637c4d30fa5319e2af853698cb17d42ec46f38de62cca631c44d188f112c57a48af988e22bc19e88c698c30cec1a1834111693176626861a98b711344df4bbd872e26fa365c69f04a210cc3658bbc98b32d1466b4c538a0a186a243d0890b750f9e1f683e707c617a42258505090d31462fb82fa96e715945b94a7d8be229f24dfc5dd137d313e77b8378989b16242d940af80a602ba625c55f187215542dc8b8720cd2ef601a80211779268e2c0857f13452b262ad8ac90b65311e1a2833f13412ef61c48bbc988b0e9c29e4c2d80a602a2525c8cf144e30b455548cf9496233a621c30f12c131061808a6e987f0c3c4cb4c3d861e25a261dcd531ac606ac6764c398abe14e261bc08d04dd1cb63968460986b10fc4384c338bea1542617c505161d30b61808a6298570a642db410182ea05ac0ca818b0202064a611c0c70192308a614c5f50ab1309e182894a984b141c2754c1f8bd2141c7f24c0b81b243f2356c6ad066129fe19a8a7e957f302c55f46f58dca1bd25fac33b066a2a025f8c0311e35292e18783051491285e1828a4a93ff115c01b49fd8bd60d4430e48cf94220c244fe45bf983e285a2dec30913fd15ee5fa88ce87672fc42de85bf0af60ecc2774bf18e4a1c0c3718bf09847093c01a90fc984315743004c1f8612280260dc343067623ea60cc8d3067e286a608c4330b391b9e608844d096e1b9a2f7c5610bdd305e2b085369827111443845ef8bde1542608c44d1655121e21d8487076a1492607c521088d13a622c85d888c713a42314c0d88b21c3a58cc5071631302e187899a980f10cc2db46c9866a1b22602c3111085300e1f1871f166530062c58f1697ff0e8c5fdc2210a792fe62ed85dd144d170602f85c097ef079c4384bf5866a0d0c4764bf386461c5c5994a0791a20ce450548c5918a281c19c88c697470c4441a48f397460d0c19d88f29747) (ReplayFast.packedGroup 6 0x157c633839b15e2418c87e488b8cde319c0db888b1a83212c308488b89ea30fc4458fb5061e310c499893713a624b25ecc05902892c0e1688f1a95eb31c457a8b029697115c1c949ed8bf23c6248dc11f02250aa6136826f0552093a014c66f13da00a46338c390abe0e741d2891b027606fc16d8e7d0ba22d2a48dcec1061a08942fb8efb1a810c4e184877e861b0c4c18648378a0a1642189cfbb1d563dfa014c9ed0cde06dc633900112360c4c014839b1ffa3f3c7be40299872319c02d855f074e1c040178029070e3ecc16d87951faa408c7be8bd904062042189c1b70cde400463389ed1ebe0c4c1cd8ffd1f9e3de2189cf5f062606dc3379001123630e4633805b0abe0e9c380802f00520e1c7d982db0f2a3f5408a8837108220f47f9834d0db220fa7d9c5d51f653d7e0db866f2002319c4f6900707363ff47af50078cde06dc800891b1e7230e4633805b0abe1c047af8f0d0592204427190039dca080a7d9c5d11f66166c2a850019872319c02d855f1d823ffe10482251ddf17dc11982fa9547088c73e491b8fa217540138eef05b60b643ca8ee5024a086c0c5891b002e2a8c3658ebe9ffb034c336821b05923bbc5f84f5f9ebe24527fdc7951ff317543084fb59f6a30fa7fac225040a285a5f8c1c1037a04945f84ff38bea30e4633805b0abe0e9c7f8c7011fdb0ebc24c4feb8592204248dc671123606827aec4bb1eb93f7e25f89349fbb068448d818a95471a7c6058aa29fb30e7422984769faf161c2c08a9e89d317d42744bf1810e00da125cbf1049530d62c38c349fab1e5427146cb81161b2a7e7c12d03813eb61a6832e9ebf25a44b08951163e24fa5b7c1a1002e2dbc0cb42b58182033415a4287850e09327add0610379302e06d8c0a9e9f08fc19649ed93da2e5276fc05b0a6d27b627d84f509f219bc0db89ed1872311476f84e304460544633855f181d3b7e3ca812d059a3d6a622c0d720e127b627d84f91872319c02d89ed074d19c674686709817032415a466f836e19bc27a8c0a8cdf06dc33784f91815246e7a2891b04b20672337c1b70cde302a103c207048d302e0de81c1203a0dd2104c209143919be36e866e971b0de4435c151030919be27d860f187206dc337837506f20aac5c682d7181621aa607cfa3074d302e2af8701102121ae0db866f1872088c4358ee506ea0de415584e314820d940688e7d0abe3e8c29b4b8d83723c2c81b486b8f2a04b4166886a8cdf13ec61c86c5171a19bc0958225006a0e9c6334b8d98721b140db886b83723c6c0ec83748d8b00c436248678c2214f4425c027037a07040438fcf0212407402c80170d970e2401b448797b212fc243468384a20e2429e4487897625ea23fc01f006a31120dbc085090e11fc34181b70fa2175401387950aee3ae426f850f0a1a313a341c4f9027618442e985d508ee3bbc16e8535073e087c7d680aa836f11fc2438243036e086c10f80530d0618442ea8195048e1e540ce84e304062f644258f5f047e05dc43584b710cd1a0e04284fb0d0602ac0628f4e836f11fc0db86110baa0b620dbc1b705bd1a36212868c88ff121c605847f0dfa1b2c24384f90c22005c29e80550dfa3f5223fc487181613e4308824306ea11fc845819d0102014c2cf81950dba0de411280ab006a08147e783f903362e2c0ba806104f643f45c681c5040203ac20c8c0e981730e42438053181613ec36e8ede9817014c24382430c22302c36e8379044a00d410285771d962e2a605c4870c22014c60586cb002e3f5623f86dd0155302e243861100a6090c0528225006200d41028fcf181606147934c0b8baa136450b837506f23da46058b8a9fa70a441274fd18bc61b325b7cf4516dd09162b982449f9f00d40188f1b1ec203647e5d0fd002d3f261c882569f87175c16d4f238df63e9c7914fc1876a06b27dfc4f50a653d0e0628f4297f3177c5fc4fbd825a060a7ddceab12553ee627182029f6f127c24a8e788df70b2437d4f3f8976250a770c7950baa3aca71dc2031d6532966528e3b077638fa623c3b91979301e22c811295c73cfc6238ae29547301c34f488b987e2a8c621896512be222c7704fb5930228c44c889d312ed3ec64cb843f12ed222e4458966890f30e42af8fb1090d3ece2e882c91f4208341c385569cfb3ad47d08e7c9f6309942dd4f958bee3d642ec4f739ee63e52243c5bb090e41f27d6c0f70b753e761c38fa0831f3e740c74dd1897e37427cdcf9b12c5310e621892e9f5338dc70582551c453a3606380c506c139f609282da96eb39f45ba8e8c9f4f17e42744fa5921e0c3c48a4fa185960b3401b4f59859e3e82069c06701a63d62425c84b17b13e8e1c384629f430b4401b4f9f98fe12146604f9d86a20d4c4a841b5836a061a7cdc30f12613e5e10186109f2b2a041a98a509d4f10fc2944af58a0a2bd25eccbd91d4e13045744b2d965a0b741658036987f30fc49a49d38afe274a7c9c5f908b20b442ec4f8d928e140c4a44f8b89f23a8c01b812708e5288e511830f1e712a8e5518aba9f0f3ce4511830f1446260425a8c3e9f0702945784f71825a0b7a766c70f09b1298e7668a629e733b0c55584b515753b0e25d8ec295473dc45514de786d20dac6f3488b8a062592442cf391116141c4424efd896a3bf27c0c059074e05141648612861b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3b887250e061b8c2e38b2a8e9702240458b270ebe1dcc3b2823f18121f32163c08b010e0b1c48b87b30e961e9c1f08191176a37340f187cd0f610b1e04580850eaa1dbc04882c70e9e1f9c1f08d0b16c2078c3e687e2858f02140438191047e0b1c67d875903c61f3440c476f8fb608fc3fc47558112021c3a287db0ea206445d58dc903c61f343fb47458116021404480870122345467e83e103221f9a0d7c08501121d543b787f50f5e02448138d0516aa078c57f41078eba2ee4015801b02821d8c59381070ede1ebc81381ae820f1d7400d802b0282022c04481070e8a1d943b687730ebe0f8411f8d6902da3782083c085010e06bc0838cff0f761ffc3fc87e70f660464048819119a11eee81283e1122d1d8e3e087630f761f0c1f08106960b0d1419c8b270f4d1d761b18b050eae17ec58280850056006c0438e7d0282138c3ae81a983522eb267fc7550ea20f843ac41078116021404381071a9e37340d88cfe9a9f022c0428087020e353a73ec4f7073e39f25dccbb906c540a62fd830c97730c443a44ab5844a30e2545ca8b156a245a58cc3630aba1e7a58ac5d10aa11d6e2ad83c717710d8e3d2875b2052156c30185f10196033c28d80cd06c6008c0608b150f121e043c187910f1e0d2458c50298ab62d4452050278fbe08fc4095025847e1f7c1f087da8cd3030433450218246132c0c1501f8afe0c8a5fdc3a517f54076136901b81ee02a280cc2190df9405e1a28322a027090c0be501184c2407a807c049030d4036481811b11a5166e2cd85b4901703cc40542ff8bee0bfa106c559041a402e17985d8a00f123c11c420d852a08327fec10b006d3f5616582d89f77087c29c4f4789ee0e7c2384de79bce00da63bc26916dd07160e681c518ed3cf62288f058bf21262328c4d308f1067e27a819e81eb13e43284049809203d2765cfcb0712005a377c4510ddd39de54984f1098e016423846df96e2112c36f4e1b88722dda6c9c4f908ed3546140900a9a970a5411b4cb58526093a5d6cce71aa206ac6b0465781c606c45d6865703ed2c5658a80dc96ef0a642ce417782c205cc0bb8c7a96d707647b54b658c5205d25acc2c5065d291e0c68610941f05b40b78b6493f7016c1ce803690af020403f8cfc902b10842158d2c901709e479e8808900b03e41bc47e9838e1fa2400c1c702c21fa6824814c8fab134c29947c584e60a923dfc8590a0a215a3dec20b051e08da00ac2c900ae0b6a007c00f002a15c23dcc42d084214923c9c793148e0c3c4fd479386120c14507478d8ea63d6450b4775846608923b0cfa1006e048416d475b8ab62d423a9c3af0aad1d3609d8f0a8e77175c2e884968db32fbc3e446b786b20dca328cea308e118561ad83708987162c2f18375068e1f2439d86211e8d124e76584928913016c365415982b22664240c58312e505662be857f12e90516102823680332eb435b8072800f1e3400c80070bc21dec3c983050efe141424f806900ce0bd41a387330ab6155a00cc78d000e00640ab80b396b6138200cc00701aa034428c879300ce056400c811501662d6c3e281450faa0bd41a3903b0db21fa439b88010d5204bc7828775032220520a2c5e9022a127c0328b59028a20042368d9316a60f041da8cb4828b364c36c40b38a0a1e4a00cd00902b1001e06a80d10a3217843c98065000e060c00c80b3028a05665ad875a828b12b45eb40b38c0a202a00cc065030600643a984c317ad0066032818300d2019c2558bd71faa2dac70d8dc30c2a352a003c0250032001c7418144800f2d6c00387bd1016019418881850ea5001e4028b5b01aa034428c879300ca2dac0038b77095a05946e1400796d617a43c980d100d2019c0128019095639dc70d8dc3090212240ac81a7027e067c0ab8ddd05d619947a68651045a02cc003860c82b31d342f487930956019c70d8dc300d239dc240848916d61d840af81c7061e416400281588ec31e4c2558e088e9b2dac5ad87930f8a12ac6e187b90ec204bc3a647b98f7e034401281a7033e37740c887b896ef06143ad45e1a01a3eec7fe877b1f9e0c1406a80d10a321e4c3bf85e1200e0d1c399855b16ee2d4a806c793097e3f3a804c06502f9401e03382f4a00306448344ffd9f7620123a6c1650e9912266c98f0f05d212227f9c3bb1cc1201640287929fab14143a94fcf96b61e8a402c5050a0620126c9c06705ce0b946c94fbb8be21e8c3bd85f91ecf0c143bf4b4d8bf22d3231cc6390c01306e2fb8b4c9833306c60c480984f22022346c4ff0d193cee0528f6698c313e479d48af98c222ba021c0e300853d062f98f40989331240008ee3002d238601a88e09f33017c7cc40bf839202fa35fc05f0d7d3ed6344864300de001c11548e980fe23a27d9c2ad054e03727d3c0591dda05027bfc059074d05c626981708a4f079c2934ae5897612fc57247338e662cca7afc26f04da0a9c127483d907a0c444974f198a063c0a755c0d701b2167273ec08501161052623c6b51966311c6654de79eb23e9a619c3b10b3230ca07ac0f50155298e1ce8536949b379c71b836f1be116fe52685be8eaf12fc26287569117113422f466f83ba0d820dbcf3f14c500a60db80290cde087c16c82cb055119be44584f90cde06dc6a6830c88ab115478d4af1843214e2445c1b71116) (ReplayFast.packedGroup 6 0x44634822d03b2212466e422d80da335c0088c690caa09d466d815119aa07ec66882e90c9219947a6822c8cab334403f886919ca107c507806d19ae070c1748f988023339450783b919c201b466b80d907ae0f341ec8ce719be33ac32a86310a8211ec6748ced199e1ebc28a8283002223a466e81d919a10dae1b587e8909301b466b8ce5141e0a041dc8ce1002211ec42440b799ca283c1dc8ce100da335c06c808300fe02dc6718cd1071a07646678cdd002211ec11e4a0f81e2334a1dccce5077225be1e08c688f5f10a4670842d0a8233b2195c8f9049d03a620f8ce480db03a44b78ceb0f5e0b84669832b19da333c0e1827d19b603bc13c85a302c201b41b78153054a18cc332496f8a8e0ee467040e9999e31a466980e919ce0f6c1e28ceb0a8e3382325c16518d109063d68cce81d303a41958cec81d331a40af80e903860b9c120864b0006001401f8f9919aa09e413f8cdb20f63362325c15f048203a40e1864b00de002c4b7464b8a2a01740e180e9048218343d48cd1050a076466e406d88f603144248ce1090a33a40ee8cdd00da192a424c0d9018a2f1c24d47af818a035c3d743b9818a039c66f83b519c90cae2a1854d19c233ac1958ceb018a039c1dc451582e6334a173c42b085a109c6708ce9200e338a120c2e1018a035c11b87bd040a336466a808104fe0b9c28a824118d10b9e1738cdc90332e0c2e0481387b2339228ac1dd19a61454674425584fe0954676432b878e31a213ec0f909360134027853a84631a4c3ec406d99ca018c66981c702c21074078823119ae0b9c1b5832b00da3e4413e8807a0fe3362036ccd3038e018c0a9814d090a002c4348ce907ca021c0ed8277050a336c67680f900d90cae66980f102c2071c76a832b02a605340f6848501fa21a40d38bb719d108c617381fb050208c43ffc689200a3b547e6800b02991fde1738cce8c973eac66a462b8c96054a079cced0b4a1084079827108f6333c02f81d30022335c1478cd911ea0d54315401183a6017c177800d1f9a3fdc8028010801b002c0068b5e8ae333b421584270ae233823fac3d718d10956040854d19c2018c2a18ceb01be032406280c701821fbc63487ed19ca334c66d841d0b4e09cc12a877d1d591fbe2a687ee8fe707f413d822a8edb1db463447ef99c2150c1e38cea80f72f4c03481dd086a21b406f8b4900f6336c07c8c690fde1fc60478cd68fdf1ef42fb900a80f710d40ee886d00f6308c671407b886a0774436829100f6339c247823d006a093a03dc05f02c601ec0d38ba08fdb019407c80dc84fb020413e8fcc8fcf19543efc3cd19bd1f7630988488fb7018c20d808301e20ed466f869319b61f0c3be83f30cea1a643ed87bb088a43223edc41b0106405466a87dd0fb633823eec54718b11f6e5a087d9876a337a3e0c083077e33ac1da8cdf0d26336c3e18cd301e2107403181cb07e61f023e1c27504f2335c2a18cec8f83334c29081cb076a337c3498cdb009e03c433a8ee50f77055c3d9c36f03e91ec63478cda8f5f2d1c24d43b98772337a3d6c16119a51e9e0408b98849b03bc0e5824c8f331074672479181de334a315c62b0b2d1e0e669877d838e333a315c5730ae33b8c671424d8b4615c4040800d19b218ac1488253049915c613a80610ae23ab40fc81ff04a6096c66c477999d2072c6694167999e059c87147738f7a33623b7c2a506de334a3b6c3c119c91da62c3833d0641026604c81c08ecb1d9465983c11cbd1d961da83bb19891d8e16c8f0b00ae0502248c491091a17620bcc179191a05946c7417982f22d9a3afcaab11f6047450d475d9eb21be23acc5f9092d1d5619d8341066a26ea3a8c4fb0821198e33181808e9f071c23e81528e8b03fc7cc45c780b2051a28ac42d0a2914a619f8bf683c3078429441eb86a62d4a0f0c1e103d6078c45041e192ce07844534529908220e40f3882286c7177c598416f82de283c5b142c787820ed465b40238f06008c3c48023058e0d8c3c88337019a032c0458089010e1e642c0823f06c20d347108dd309ce3f8a163c36300461de43a2878880472c6454a877916322a5452080230e9e3c3416381350a5204543c883630bb61e643c58581089a171a3a7cb190e972a5400d802d15691d165938703861e1df2373c45118c906fe09d81be8b8f17fc37645798b3a2e1a0d7c1af0f5506fe27c81be8a532c143b283370ebd12e658b880688bb110c2944383823a30ea011c0231631041e226811908b9008e1c1881306c6041c00d8085005a008c01785c717e213d41c1881909f6021c0dc813b022a176c59387e70ffe1d6454587b3066e12e21c1c107003602140168023005e171c5f884fb09ea021c0dc813b022a0d8c1c187dd0fbe1f8c2bc87da8707041c00d8085005a008c01785c717e213ec59384f5010e06e409d811506c60e0c3d789170f621eb42bcc3e10dcd0e0e083801b010a00b4011802f0b8e2fc427d8b27151613d404381b9027604541b185db066e1e441c187510fe612e43fb4383847e0cdc083801b010a00b4011802f0b8e2fc427d8b2715160d8c2ed83830ab631342bc45c78cfe041a163cf0b148106be3b487f10fde1fb43ec823f0e89041e3ae8bb90056006c083813f0ec5041e083875d06c6176c5938a8b035e0b1c3b2876d0ee61d7c11f83e1066e)) (q (ReplayFast.packedGroup 6 0x1ec032801101f22ff466c82810f4d07a6216800f19d6008c6698011049a336c14587ec80db1e0c0078ceb004601ec0368cdb0f22168c009807180c2003c675802300ca003434d8699200a1b1c1158b4319c607e466a838d009a00da036c00f19d6008c03d8065002203e45fe87ed19b20a2c66e82e500e22e5c3428fdb03fe334c1a682490b261e9c0f4806c80e3003400880710049004e3c8876e801f07bc676800f19a6333c0b081ef19da339466987db19c610cc667800d0022004c23d848519d208b403f8cd1176e1acc289422d80263394507841d199e017c66981c7045a336c3e183f30cea1214674847b03de33b43ed8ce3086600441da8cdf16821eec28e85188027334c6678ce5141e08b466d87c3083a071c35f8231177e004c1d54231845a336c3e18ccf19ca107466981c7141e1afc5c141ef846207bc670423199ca08b466d8cd3199e071c0b0836f00da33a429082310cfa18cc404422d99a619a46728a0f199e071c02f822d19da10840a8816119aa07bc670854719ae0ba414187ff17c907be0f78ce4845b3394669801100ea08b467087db19c508c63c887b2845b10cc14687ec83df0ea41188cdb0fb2039c0648ce1077e33ac66987db19c6022c2d2827900ca10740318a0f002207bc3198ccf038e0dbc39f879d189e1e1a0f7ccd306de20220b3c3d919d5043e66781d302cd02fe05f83bb19c102fe2a38ceb04fa02d64098c68804b3c6c668401d8116008c6718ceb0846003e2a08ce0801b02d46708799016a338400e8cd705020034667822d0386003a006c281199e070c667801d19ae0ba423d80bf003a335c116856f001a33a4012802b0022020c67184311e86037205fc00d19d2004406d851a803b334c05f800d19d20a3c66c8081045a0a2466d8791199e017c14a8cdd03a63f347c880db01fa007400881ef10ca13940ab8ee518d102fe05f8cd1022200cc00e8025005600c45a48f95046d0036018800d19ae043c14a824105c208da120c00d19ae333c0ea80b519c2121411680fd05023fdc0a6c081100d043e1408cdd016a338407e8ccf0fee0754242822d1fee05341ab400d821e02d46708ccf03aa121411680fd050200347fb414d8062020465a8cd8801f1b0400783aa817f02d46708799029a33741208cdb017e004417e824119b61e44173424185da33b41208cd7199e0734116802b00220a3414082770fda023c634427785da33b405a8276817f1e441768ced0482335c66780b519c20a641498cdd19b20bbc3cc80be85db0a04667824119ae0ba405a8ce108560b9a120c189016a3384012802b006200441208295050208dc17082d1022611641738419085203747a18ce885cf333c0e6807f045a03f43d68f98817f333c03f805f065202fc669424199ba053605a8ce10f320a0466781cd00fe017c11680fd07ca3b543fb814c821f0ba466740b5821e333c1dc80b5021e0b84667805f006215342a382a10f7a08dc6768ceb19b6336414a85a30f2233740e982ed11ea0d2431987c4816b090405a8c6900da053e672841f19d102d66678165016a02ec20c8ccf045a03f4019823d08f6053c76a8fb519ae15342a38ced19d60b9c1b543b985d2335a087c10f086a33a4667841903aa339450780fd045a10bc67180831f32055c064801d06be192a087cce5006608f4667810f19d2123c67387f500da058c669435599d2123c1eb8ce6821f283c019823d08b211ec667822d01fa2d240ea841f1fee01fc0068cd119ae043c12242ed8102333c11680fd005600440e9835519b60bb466b828908361fb46348cd302be1fdc1dc8f98887b153467642ed999e0bbc0ff835519b6074c040805f045a0bb43488fcd0492164c676807518d2334c0af8f56883710d421b8ce906af186467642eda00a0bb21aacccf06aa335c17782ed0d121f5c1ab8cd286ab08b466781d300be0ee447a83550a9a33b42a38ee319d6338c2d185730b2d0ee62a6857086d70f6c67342fd85c20d92140ca0f19c909162a785d8829b1eb40a6422d845a0914676827f100d0916122843704ef10e42198ce519c233a467183c10f8231a2138c3bf19d509161168271005600c4008824f19b209cc66d87ed0fde31a2116ccd704f633641388031049d070e0e38cd281df017c667400b83a6017c507863d00160fcc140827719ae336c0e18c690a9a03ba0e1c54304f903be1e08ce08007074c02f8a0f000600140a68f91078233842a68ced08420a147e64075886e004414687ed003601d205bc27f048901b603680b719d6008403a8cdb071a338c0418ce508361f0c66980ef0efa15042a38ced19ae169403090ca816f01b41c38cdf07963392036c435047a123c673806d19ae151c67583d519c901ee008827104f201ea036ccd319ca02dc0e18ceb0a8233b4141806c838702dc672843519a60044011806d04e209d403dc7ed19b501b621a823d08f6333c0e3806d19ba283c3d388e919b201ec66840b799a610d411e8ccf038e11ec05e82e90c5501b61778bd51aa100460e1806d19ae33945078cd3016e33a40ee81db199e3374668886905020bbc03f80111f3210f41b54011816e33a4667801118d2334c1dc8ce101b203140ab816306be339c010862e816f00446348ce5141e01b466b81c3018a107c116815705fa335405b8b450f6108b66678ce5083e) (q (ReplayFast.packedGroup 6 0x15c41c384708a53111429446338a1e1d62317c361051630aa315c29906c118662be857f143d17860198021028d0a5605d829507d517260668f590b91173e77685c68b9317e47a4875c8b7f11443e545ad8dae2a2208cc5ad201a046408b8a268b5b2204417811d10b9169e4af830f1259168e2f08b6c865717442ea85d7065516865038335068623ba2cbc4bf140115d61a98f028ae3048c099803687cf128c1f3416382c61d3a2b7c5e918a50b1e1df82c68a9f098472d415f8bea057a2a5c4f70b9114867bd8fdc8a2b0abc134451389963cf2285c5f50ea5140603e885689db114473b44eb8b9a155c21b8ee316ee005a272cf1b021218a43078027010e00cc7e581c10516445a266c02f11c112f67768f80891f0b4417d44478b0a16b221ec3331f5910e62fc8f5485db0bb425e4433860a2afa217c0571da110a60e3816103e9092e2798532813303140638f610496042404c43eb8b9e2fa205ac0b50eca0f141de83b7196102d605a83eb07a20f2465d43eb9cae0f5c65640b5816a3962116c44d064a316c1f5822d09d5109e56781e888470f743a8441f8a0a2d4a20dc7250d4e2d62206c5831cd910062ab8551052e0ee2108c23304210fee2ee86ec87d304bc0c343e583223c021dcc4390b3903c62ee80f0875312ec2ba437f899a29f21b5c5fb00510d5e279852e86ab0e7c63340b5816a39ba1a7c56116a10cbe2be88d8865b28c461e8936865317d424c42fd8ec204c4785425d868a024434b825c85df161c80b42ed895e21da173cefd1dfe21ec2588ada85bb1b145ed42a59ea60b62149c04902f90a3e1648f2285070d4c4e2414f9e42053c7ac8ff4850308fc3644277895214042c842758e6e1aa437284ed065d09c613888b5066622ca138c33d066e239212fc3450672271207dc43101f5096e0348f9c84ab1774396400b884e002a126c3ff1b5909261c7823c8483007c0188140846310a424283aa845b0fec2008590845704344ff420b843e2cb20fdc0510151010610f80410a7907e62df8a1483df111421f8acc83d312dc3664199808e038c0d5864d0331070e15785ba82f33e8416e417787422f0a00ac0150cd9059e22b8fec82bf0ebc2a8414f80ae01340c1414d8592285a08dc2c91e4630e2087c5db0c6d03ee1c490fc81e7160c5de40f182321bb2077c033004204fa074c0e90232046c46840e99202045c51240c38232046c46540bf83b63cda05dc5cf0bae0be205ac765079a32f2047ce1b000101d6033807480df05dc0bc406d88a23d1a02ec4cb0dfd01061ce83a508de2cb2012c23f058a0d4c19b832c802708fc7184011881a322a007c0f10cd500361449067040a0ae4633805b1e160892005c37f07d1000e00182e1004a335c02e801300da419c66a82550ee5000e007801301f6009466b805d0026030c060800f18d200345a4800319ba002c66c825504fe335467690670a960bcc047400b800633740128cd7199e003c6348cd302be004c06f800d0022082c78d8cd10c1a00fc66a825f04b5000e0098ce5004a335c667800f18d2334c0af805d017a02e406f8285000633b4037863d00162e02012c00d0022009466782e9002633940078c6919a6057c06f860d008200fc66f8cd50a6a059a02ec05d0176333c00980df001e31a467287f10f323384210843c811f01d405f8cde80bb333c0078c6902ca333c0e1808f19ae0534667801301be003c634805d0f52001401f8f9919aa0b8405a408f999e004c06f800f18d2334c0e3808e816b0814009807b818e08da03ac2050fb901b6009800f01f5007625584b71549004e03d8ce10026007421a8778803b0074672807b19c2003c3f38c68803b004c672807b19c2003c6348ccf03aa0d52009cce5001e31a43ef807b19c20e1c00e8cd90112339403d8ce100d2004c008806d10da037411e8cdd052603ca036c00f18d20174009879100da335c13a807b19c210bc671843519d2239c34c8ce5086e33b42d282a506ce007466c801100ea1bac66e4075802601b466b82750f22003c634805d00f633842178ce3086a33a4473869919ca10dc67685a51671007600e801300da335c13a87910f4d00762b880e919d2004c0368cd704ea1e440078c6900ea043c66e807b19c201a400e865280eb053c03d8ce10c6201d2036cce5001e31a40b3854700d9004e0098ceb016a03bc2a38cd681df03bc66a8ce5002633ac0078c690a6a1f7a077cce519b602d4034801101de18f432f87f316863364676843717f903be0078c69141e14547f440b599c201ee007876c80eb337c672800f079a31a2038c34f0c8901b6670800f12dd004e05a800f99ca01c40078ceb00da33b403a8cdb19ca008c032800d0a9a335c13a80130d36401411581f903f633540268037070e0f2c66f401380da33b403a8cdb001e33ac2a68cd704ea33942d3801280db3394036807199c2003c138406d80da01c466d80c9001e0544073853a80e301b42178ce30106334c21a8ce903963394290800f19d6168450784190192162414d82790b721e6c22380e711b901b60078ceb004600440368cd700e2336c07c8fc480e3003c67585a3053616246698ce50b721df407784210f3a0dbc405406d801e33ac011807b19a601b467481cb03d233740f78cdb0f22168c038850a83df01b46748cd3039610b40078ceb0046) (ReplayFast.packedGroup 6 0x6428e851f0a3239c200cc04d0936003c73a80650182081403d8043093e1bfc06480c5003210b428d8e708033013424d9015040a01ec021800f1b6a37ec0e382431a5a01f402f80b902ae0b8406f81510b820fcc7cc807f0cea03f46eb8b8f1ec20db2007c04d040a01ec5c38043048614d400783c91a49003e026820500f62e1c0218535001e0f246d5400f80860134102807b170e14d400783c91be5003e02f807d0086127c0268243040a01ec80a8151093617dc5c385350172055c17080df038e148c00c80730ea61a2472e86bf1afa011c085836f0d862e3c08186770cea37647f3800f012a1a6473f4073809a126c06f80b90086148c0e3805f00fa10841f986470cea2e3c026820500f605445c3853500e60384129809706de38e2039c04d048608140a8807304d60892039c04d093608141bd807a808702e4026849b202a037c0a882430086017c03980bd017e05ec6978e411bfa39ec03e81c706de1bb4210869d04a609640708e26817f02f40398043009a090c102807b202a054424d8b870a6a02e40ab82e101be319c05f8d091a66347400181c7102a169407f879d1f3102fe05e8073008602e4026849b00ca4054060820500f6055c17080df00fa02fc6ad8e01179a03fc2108f9903a607546f681b11bfd02fe05e80730086017c0268243040a01ec80a815109362e1c29a80b902ae0b8406f81c7003235f46ba8d6f08421014023810504a609640708d668033071c03e80ff00323e642108750817b01cc021804d202a081403d82e102a2090c71f8d2d1cde37ec0bd8d790d72094c12c80e11c4901ce026849b202a081403d8b870486054406f82e10bee02e429a8043017a07b40ab807302a62f4415140739a3e349c6868d3d00060df40e3842b06de03fc039807f1f321fa43338d01010614748498d35075608c423d80bf1a750a8e026849b00ca4054060820500f62e1c121815101be0b842fb80b90a6a010c05e81ed02ae01f40a98d5f1c0e03fc2158f9903aa1d9470281b185e61b047a1415380fa40540ab8205009a01ec170849b01be05440e381531c8e35c4215874482a701f480a8157040a013403d82e10936037c06480c5048606c4215815304a609640708e2e8363071c02f85c107e63e6423d84850cea03fc0d88d8083db017c0ab817b1c8a315c7458e031a72042c215836f038e01f41f9807f0b8219d46ed848503da1a6474340bd876a0a8c1028243009a01ec80a81510936037c05c8043017a055c17080c9018a34a46958d0702f61694633879d0c950a8e1028243009a01ec80a81510936037c05c8043017a107406085f702ae0b8406480c500fa0ed4151817b0c962f2c6ac80ff1f32074c0ea8deb1bf208342458f428c97107402f81c70b820fcc7cc847b090a19d407f81b11aed0a8e20e805f02ae0b8403286ff1bee071c2e083f3090a19d473281b18a3214741b78428817b02f40bd83b51c7902f60ab82e1017a0ed468d40bd883a01f41da8de51ada071c3a24043809a081403d8b8702a2010c05e8d9f0a6a0ed46cd40bd809a081403d8b87008614d405e8dc1076a36ca05ec065009a126c80a80c1040a01ec5c380b9008602f40bd85610a6a018c2fb815701be0324121842b05462e6c6c68cf51a9201f40d8836f16763694179820d0d823a8c26c851d1d7e195c7e4824c8547010c215804d09364054102807b170e02e405e817b0a6a018c0ab80df04860a8c1da8cef00fa36246778da30d0a3512151c04d1e5502f6031804d0936081403d85f701be030480a8243173a33dc6e38dbf1b1e01f421585a50302192c1b780bd05e6184c1da8db0817b1a6c6d382250392094c34e404382a23674121804304a6038467882591b2d010e05c804d0936037c80a82431b6e36ec6c58cf11b6a05ec2d28d4700860dbc151864e8173054405c876d017a038205cc04d040a126c03d80b917ce0dee794869a82a73a2c7038d3d02f61ae46c140bd84861a5a05cd07f04a6013480a820500f60b840a88243017202f40a9827f04f2377c6888e1f0d7205ec6b2415382a609cc7198d191bc605ec35c8d6a82a739246908de902f61ae46b940bd82a202f205cc04d0936081403d901502ae03240a880b9017b02f46cc82731b4102f60a8827f04f2365205cc0bd01720b8423e81530cce424c1d5837b07020ef487e8e8504fe38aa3b6c76d1c8609fc70e476d84e609e47144765838e074c6f7407f80fe358a3a9c751077a39a42028d3e8ea339742028d328e9f064430f473f81960d82396c30912211b0e1b7880087f3011c0d586c280170fe400546ff8bf212642e985d70d811bb673785a51c811b2675184768d8327b46f346bf8f6a3122354c94512c60c244c4469b8bee0b2417c4699834e2eda34bd07f04d51a4619f833912a10ffe44e88ad061222821c8c3911fd509361ff824d19e610146de4689877a390a1b6c68908fa0db471f46899b4a11f4726429d933a249414e896c8d0b06c459d408f811e005a33ec4691d8919ae5ed85c70a7917ce2f98b248cd3103c35e466586720cd4469465f9f3e33320e2c1c51902071c63a465581c23d1417b464d83b21a8a03dc07b0935192e032804b1ff91926074882d023a216a0dccf610371191627985bb082603dc31ec413179210422d6c5ad0e2d18de2bf825480bb114402e84cb0a26)))) (q (q (ReplayFast.packedGroup 6 0x1de63bc82fa8f5b079c75346598a6e196429c47a988ca17623d3cc2d04d51e8e3368f0b02520c4a3cec5ff04051e6e16e81808f33156c29c4791a02a2d0429f478d873614da3c3c2090a711e1626c81868f0705442dd42fd84360bf23bfc057030d1df62ad80b88ef7132c0364751883a00dc31a84590d95078603e8a16801b17ec01480230ab617dc6338c3900b61d440f0856909c237440068a631a1e08cc00782030dd900363a885fb0052319c61c81e10ad23744270800d00b6156c3808ee504063fac186456980b617dc011855b0ad2298c687841d04661bb401b82a30ae21b2e31481128ad3016c2fb855b074e136473c83870aae003c1018569030507863a885fb001a319c61c805b0bee00a4011855b073e0e6c26c8e791a1e107400782030a2220443bd86cb03c238223bdcc671872016c1cd80230bee156c3a88d0f046600dc2fd839f1cf213643bcc00f0ee7080c08581828ea317ec0068c671872016c2fb80230ab615443a887730202298c22882570a3e3b2c74685bb06be41945c585b303ba153438747738ab617dc6338c3900b6008c3b98a6308a2132c377841d1e66077437c47738bf61d442ad800d18ce30e402d8029074e1c0428583af046a003c1948ecd0cde1c2c3b7c5cf02f91d460118c671872016c1cd841d0ab617dc2a8800d0df218bc7c980750b4918be30790fd0c5e16ec209826518891b062fb80230ab63e4c24880750aad00366338c3900b617dc17080230ab60034360875114c6343c119800f0dda00dc2888c8b20c6074407e8227047a06b428481928ea31b046338c3900b617dc2ad83a70e02136473c83870aae003c10188111fd60bcc36782088d83319c61c805b0bee008c2ad839f0736136473c8d0f0466003c01b820302163c2c0e18224801b319c61c805b0bee00a4011855b0aa21dbc006810114c6114428f8ecb06b60dec2dd4101874e1c04271850b0d82057a006cc671872016c2fb80230ab61694119800f001a298c8108036801b30e42fb802318ce016c2ad85a5001e15441d38701075e1c3c2dd81c30ea20acc369800d06b6076c08085688edf156c2fb855118ce30e402d839b0046107437c835b0ea11db61cb8587137d1d961a1811d07f51b961a28b0e8d8740043728f1e84e309c43618339068a26ea3b0c7451b091d76228849c8e4f1c9c1a0833512251d4e1ad83748ea3008c1f945518b320ec42a847478046156c1bd859b01b91d16442831114511c9e4948337121d1c2606280c90a2d11ce2ec860f08e51bfe5c585208ddb0a8c28f46e18e4e1cda365cec517ae22121dec02107791b2625784c5107d1ace09e86b2873313dc364847308e20e642b846c989ee114c1518571074211e2361c33f04e11b062a683288d7f13ac03246b98212068a120c2410c8d09762c3825c8d6704a401b40f1889603c2356c2650dd11aae20e86348d33115c63246978b16103213ac33906a63c64281819104e916fe26385be8d13029427d81bc8d0b064439286a7205d19de359824302fd13be11f84ee817b04bc05e44ef87c2113c0c886ad09dd195e27c81c082cb332c0b28dc484cf0aec133465389f21f52327c13b1f8502b60ec81ba80ff03dc0564007800e01fa325c0070d91191e00386fe8c6b001c360405d800e0172217c007085d15c600385708b93001c2e4414f800e053a17ec00705f9082e003820a8083001c020411b800e046a0bcc00702f108ae003822a8b4b001c3c645a3800e1f72244c0070911148e003875c8a3f001c7ca4519800e27ea07ac00701e913f60038fb2899b001c3b0448b800e1b2a23ec00715450a3e003828e885b001c7c54421800e3e8220ec0071eb10fce0038c4e877b001c26643b7800e1b8204dc00701350df6003865286f7001c77b436d800e3b22189c0071d690b1e0038eb681bb001c06e4037800e00da151c0071d4507de13f83f2820f04b40dd40d585920922069c4d70a6503460c881070d562d62034c3371e9d019e1cc8f1280cb08cc7a840279842157445c8094800f2d6c00387a30e8e035401380070e8e01940688b4d09c201ba013c0070e8e1e8c03280d106161dfc5a6806f03ee13c426f40078f463a0c0698375000e306c3844007804e001c80487d10c69001e00384d900ce3d9c3bd400780d2001a068c0d10f450356185877e81a31d1c188877a80d3132c0348b5c80cf0354068851700cd07de013861083e31f941ba40b183ee02c40f84293877637ea148c4fd0c2108c609d809680d304d42d1406780d2019c1f5870e83db04ec7e18d9281a71e1406983131f9d07562528b7083a722fc1a189aa817f02fc6638ff31ce506c609a82df02a7054c1bc4163826a1c4a0a9c15102f904162e885d50bae155c7928b1481ff0a4419540bf973e0b1c66040bd8526070205cc39f0a6d025e27c8478812b160c58d407f821611a4217407d840a14e203dcaf514520c3c5564073961612ec573404d8c4e005a021c4cb030100662a38539001f01940268205093601ec06080c9001e151c29b8387047a3ca43ae400f809a126c007815101922f8a007c205009a01ec24d9015170e02e429a8043001e0ef400c83b71be900660ab82e101be006423e81630cce424c039842b103101ce1db8e6280330edc6d7400f80ca0134102807b09360304021849f0dfe0324062800f1bf6) (ReplayFast.packedGroup 6 0x319c1ca835d040e1d1c26c86a9089607544df86d51d4a063c30e8e23207615ac4c9461d831e18723a3c00d18721e64633805b072a18c43a3875912961e762c089108f331b040068eba8d831b7400686c10bb6250c4be8919163a254a360c6dd0d811cc618289a28d8312ec3cc8c3918ce0e54006855b0d82086c2cd85690ba20dd41a382db022a118436b8ac88b37419c2cd82368d83003463383950e621b023ccc6dd0ab617d42a88c3918ce016c1ca85fb0052003436087470f3218c43bc8681074e3b2c797850a8ef30e6c3bc47999e4219643bcd0fd0c891d1e61c8c6700b60e542fd8029001a1cc4318874713262564454827513191d1e3a387610eb2160444c891f04ea24723b0c339066e22623accef504a91d1e489889f12aa16041a28c5a8e630c1449b890f163e24a2360c94b122224f42c0833718b6251a35fc7950d5717543e845558b320ec42aa46318046156c08283af08410fae1ce842c8383008c2ad8a6307d5012602481c08c33042c0a0460d866a25422bcc619126d15a62ab83871a1d146645089510322259221bcfd7122e15fc4e64413873a15e2105c2a308e1077e169834103a5070e449858110a104461a2825480cb0d0419a89c2807b0e1c323400d801a00f4088806503be17dc011855b0a72298c29b87911a1e08cc2bc81c31f76104a0efc0230ab6298c398820b03be068e151874680cb13c40118451098e2a4c2768f470f960e7428f8c8b002e0194811879c80cb008c2ad805d0dde386c03241118bee068c2ad85390592008c29b81111f7600342fd87910386204414786131d8a137c0b48e9a8387081c0ce855d1f5e248a088c55d0ab614dc1ca81a30cda3c347dd82d3001a248c455898f12fe0d1422681111d3e26fa0d1c00d1c22070c3cc855b0a6e016c2fb843715e2068c1d383870aae003c006803d02fa38442e78f6f09ea18441bc82651095068e2ff802300b60e6c20e85f7006e00f4006855b0ef213cc2fb81a2886f14dc02d8ffe8347068c29744139c22070e1888e9a8223157425d897e81db133c0c240ad81ae01f606282b880eb3a84491403d8bee008c2ad807515e23eec29c853700fa00f45318d0f0af2003c28882270e8a15c40be403d80fa156c29b85fb09b202b43c88fa30bf601f426c8e790ab601d40568791040614e41108fbb15e217dc1708023006e147c08581110a2205a43b088851bba370c6648e87007a03b430640ad8bf601f426c855b0a7214dc2fb80ad070e155c080c00f030902b62fd807d09b239e42ad80750a72088457885f70046070a03ec0750ab614e411085370bee0034011807d08a2298c1cf851f04a2005c05687b10eb102b62ad85390442008c53184510a3e14dc1cf8251002e2bc401b860f083a17dc23681a30ea2044c38780ad076213945bb86270aa501f603a855b0a72088429b8af10bf6008c03e879109c6121c080820307361aaa03ec5ff00ea156c29c822115e217dc011807d0c8e0ebc0e1c037083a1de203ec0750ab614e411085370bee003401185a500fa174c2ea860f0df2068c38783b11dc615343138265075e104c0e141a38c62100203ec55b00ea14e42fb8023044214dc0068af11f261b0401b85d7086d01d62fd8023034601d42708dd100fa0b2428c8799202a086c11182030546204228cc07500fa156c2fd81a30cda0b246e884e1202a080c408800d0ad2156c7858ec5075a118a1f5cd0f046615e429b407d80ea17dc2ad87991e42343c1198a1c80eb068c2fd80230ab601d403e8a630f4501f601184e3090e19b480a8203051d01d600680230ab61e643628f2100ea11441f9805b0a32147c03e86be80eb068c3cc90150bf6138c24382031e421b142fb80230ab60fcc02d82090a3e01d41f5463395e626522b4c5f704163c8406a85688af30e943764569970e155c11a859c886f0e1c17ec4010e1d082e2fb8d0f047a08d42bc41a38bee0034011855b0a7214dc02d81a301b6032415c8fab03be08941648f0d05fa184c05383890a42005a0efc5f700fa019421b85568347156c29c853700b617dc00685fb0346077c2b48f0d044a3c8431941df8046156c0e18f2102be2ddc38541c380b610741d386f917ba1bba0d1c55b0a7214dc02d85f70bf6008c1cf839b083a068c73c8d0f09b208cc3bc80368347008c2ad85390a6e016c1cd841d03461b1422c8f0d02421eba0d1c0230ab614dc29c805b073610742fb803700fa0bea039c4bf00e5003600685fb0046156c0d18a630e62077c57882a30e8e082c0e1830c84171acc10547478ae205c20efc55b0046068c53187a3001a068c27885fb03be14cc269830c83bf156c2d985bb0566077a398c3a507e5077e2ad8a630bee319c61c85990e8e016c0ef82250c6701f468743f38ab614da0efc451098e18ca0d1c5fb005200342ad83f30c5e156c3808c671dda196439885bb0ab6319c1c38b870b3230e42fb8557001e008c15883b703460bcc1be88110c1e14ba0d1c0170c22068c231852b03bd18be2dd82af0b66319c61c859907363aa43178fca87e700342fd80290046156c2fb8c6718721ecc1cd838b070e0e247908b290aae2e1c7f5800f0b32005c290867106b60fca3d9cc390ab619642d985bb0c8a166436986ba8f630774799417f971616ea08fc11f02fd007600e8aaf094a2a9a3d7c6cb0a3d)) (q (ReplayFast.packedGroup 6 0x77e38a8ea503be186a2dec4bb14950cc60f6801d0b7e0e7412887cd06ba005a0f6c3090b7a19243f881ed04e212fc47b89cb0bb60c9c1f883308fe30c240f68551003a3bec76145bd861216f40f685fb1e72058c2a845bd83da17ec25f81f883db0c242f3817f0b7a19240f682710d991c8e2dc86cc83db16f4324801d0bce15440bf8efb03d916f62a88ebb02c616f42f3817f0bb6180439187168b7b15443898551003a1fc42fd81f90f26274c2de47f19df6233a3f7c57f0d990076184801c8f9f0b34165853d07360e8c01b47ab897612bc5104707895e2b7a33ec2430d2609ba0b8ce7d20320e6204ac58b012900760b885511d763d7400e85e702fe19f20b8cebb0e0e05c42a84707803a179c2a8817f1d761c1c74a867d8bb6180438b867d0e471b5c593821f169e0b6416f8395059a0b2c08a8131006e11841cd87cf203e2a72383cebb003a179c2a8817f026a010439182710e0d1c8e02085810c921eac0bb404180822c9c5a787231fb20e94210401d8aa2007427a8ffb1d751fb63c683130a71009e2c58026803b179c2a8817f0bf61fb400e89670c021c5c36b87f10fde25840f485811d820b7c10f89148fe3179c3f685510bf61fc47608713825a1c4a3f8c60b02fe07b23f7c115025a0c1450884a114251fb62fd81bf1d8105de0bb82da8fd3108416c47e789c612620f6c96712c224544a8833703d106fe0f681bf073a11f23efc26d047609ba33ec5db114219f448a47dd8afe245a158c0c705621f6e19582688fb30cfc19d88c28faf16042be89ce8c9316042bf89c681d31924074887e8fab110420547c58afe2a82198cab3066229ea3e1c57f14b11f062c0857f13651eee19f833311a91ed619f833d116119f62c0901687d3134c1f4438b871619f201fc03f0d4912de307884a884f12dc21345a58bf216923b1c2c90ec51ece2ed8bf280832c9c020447d88fa04da3d8c0590cb51ebe3d78345066e23b23d7c9c1067222f23d3c13b17651e8e3d189c9066e29da3d1c33d066626f2327c13b0c9e28aa3ccc8d7068a26c23cbca350672235a208c2390821152e2fa854b08411cfe2e885d7072630442ac47079d321b32039c5fb00e51b66066873e8c5718ac2ac454b875e156207dcee301f612720b8c1351f8605c20bbc5d70a960b2c3598177084116ae2c587070e6e1b642d5478388a61aca3bcc939066a256a3b0c761113e0d14489475b8b121e5a032c06514160cdc4d547598eb229fc50c475986660cec5054755826a2a4a3a3c1dd0fc90f96227850707c912062be84808e63162c5bf46e59412231228ac7a70a291b0e4548921012225ca360c5a3127915ae2b5865986860d0444c4657914615fc454456b8ad6226a0a4c14905b5025e04b89070cad18c61ba81dd093918762eb8498826f0b6416f8137084112560ee84948bfb17f419e8333135d17f651a8337136116e63aa8e6a8b470c244a8456b868a0ce44cf455d8b0225ca198c2c5047e064419845558aaa0cf419d89aa8aab273c1a08a1883a73d0c297417f82fe1574006855b03a63eec2d141d383a605fc2ae800d0cb1074e0e9817f0aba00344a6830b1d350a061ce82cb0d65074e2aa81b102fe156c2aa80b90aba00340e980bd89f202f20e9c9d70bb6074c39286a70502176c39286a7060a24dc4d5802514150a0653889b71406238c5218281032229b21e1c3c3194d05fe0bf800d0ab63eec2b58eba8b371d6c5c28cad079632ea2b5c6dd02fd15462a88f79061624fa2a8cf77107105fe2aa817f001a1544278855b14c630e46338023043618442cd86b30b9a2a4c2b445518aaa31bc2a843778a420dda2a8c00d086f18c4182830b106505fe2fd817f0aaa319c1ca855b14c602e4014800d0bb609c42a8856b0bc617f42dc823d1896162400685db0612187421b8fe08b73166460585b88bfb2524488889d13e625022a8c17f0bf600a463383950ab6155405c800d0bb6154418281f906121e4c4d089f3118d1546006817f124e0c3c49f417f98ce0e542ad8555017217ec01485db0bfa05fc26283d5097e21344398b31114d05fe361855518ce0e942ad8a631872008c0bf821b0413108435982da82ff156c2aa80b90e621b042aa8c67187200342ad85f508a216ec2a8906702a22cf4104817f18c91b0e2fe85fb005200342ed89491296244444e8f8d106a078c2c086e48c632e8c49345fd98ce0e542aa855b017217ec014800d0bb606c42fe83d5097e229c3188305126918c64da8b3114a917f631885550362156c05c87310bfa1b062d985890e4e176c1828a291aa518c62aa81b10ab615542fd8029001a17f44a4889d128e24f436189448bfb30e4633855b0bea114426585fd041211ca2fec55b14c6008c0038783040515562aa86310ab63eec2fe46318c6215542ae897e8cb33a4c4b546318aaa15740068923129a266458f895a8bff3aac1b241df89fe14c20e9c1d303be0d1446845fd801a15742d1c94d060a38422aac00d0ab61b042aa8fbb1d7515563608555001a30922aac5ff0aa915ae61c821b18ce016c011855b0bea18c42a8835d1d96176422c85a28aab1e643608c67072a17ec014800d0ab617f41ff87470ad6155435485b303aa162436a8ea50c3915562ad8c390436166c633850b0aaa1de432c4747868a0cfc48a456b801a1b042fd8c390bfa) (q (ReplayFast.packedGroup 6 0x5fc4cd43b391261614427414980b20ecc10f824902222b8410185bd0ab61ebc0a48169112a224c443887d111a218442785ed0b0a07a20a4c535044605221d9c24902223c243524249830a044608884df049211fc088856109bd092613c8111822219b403e811105b20b2c2e885d5081d0446124821f07660e5424f80590a8a0de41ba828b02fa0ae409080c10fda275c0be8115022205fc28c411192162bb464d811113e9151610f83b308ff2d4403e43b38a6a092623f83b306f20dd4145817d05ae087c15c80c902fe056c05f82490bee01f21f2c33907c90ece24f8059043e15144858afb15da326c4fa844b068a0ecc0be45459df211fe24f80590ab611fc2fd84d9169e0de43698ebf13ae14663d78fd088ff016410f8c17161a242c57684d913ea0de43698ebf15aa11041cb80911a4d0fd620b869e86e7419c797837280b30fd430d8058881f14f43088f5f00aa103c334901b0d02031c3ed405980b20fd413c85fb09be0bb410185bd00f90c5e51b831687eb0fd423f831785be04c418b447f946e0fd2144c2df02620b64165866d051110a618a86250d4231e430b8c8287eb11fc0c2821f00b20dd40be812106f20a2c15c80c107ea1fb44eb849f02fe178c10f87610d990fd610f80590bf613641bc86d30a6a3afc4eb849f02fe1d847e8405987ea016429c43f596b60fd426f861b00de211a1facb5b00b23eec51b817d022a061424f899d1302262428c88ac81bf0b24628405980b2037c025c2df00960c5e402849a81bf28dc02cc0df05be016406f847e851314f41cd8a410999037e06f837884bf1514126c38f1da6092206fcb5b043e088c29a80df09be0bb410185bd09be09340b4888110de214c58f8862849b137c17682030293050408585450169037e5ad80df043e05f416b8c5100f9037e0ab86d30446086c10f853506ce0b4c2a3828920ce0ae41708f0b0182031406480df062e04540a484cd0d420fd47a189eb0cf21a9c28e8ebf0d7614c41c9849f0892097c126842905d633ec6e784051b95097e64d8ac704be23fa353c4d901691a9613c807c8bff086c24440598cb6016429e447f85b219b42ea837908fe01f214cc2990bfd1a8e17581928b3732841da8ca2817f166c05f4691993a32e42b98cae8cef0c741a586430d4a198433b468580b2016c16f43c787b20f1c69646779a1a0f04684464b8d6a2e4a324c2011f82069231bc58b1de512c625884c109522222258c89109622bda30dd023202a0b7a306c0db01922c422fed06705420b6459b82de8b7b3c2c3b185f70215052e0a589888b4725dc1f089908a33112c2be825f84be0fea23fcb4f043e05e415686110cd23b6c7af42a586f2135c43582a488bb10fc56b443b8ab208348338b20884f036c7f743ff9c3608321d9c11503620fec57643a992162bb42ee827919361ebc54c8685160d0aa65a7846d008109e65a7821f03f31ec416f407d86f20dd43f2828b00f9077e20e8b3482c7179425586cc81531834495401d803a252c00e80a90aa205fc75d83ff03be05e413c8d5502c5077e1ff801d015205fc20681df04f2058e7e88163003a3cfa0efc01d015210341ff8ebb02c6176c10f8b4f05be0b641ca83a9022a0afc39286a7076612ec12a40a98bf615440fc82a90052058c00e817f0152077c13c87c112860ac625d8fd08153154475d85fb0052058c10f817908fe0b7c16c813101510aa600e82a90f3a0ffc13c851902fe17ec21342a99d7614641ff8163003a15440bf85db043e05e45a782df05b20e5476d811502620ea4054840d064a1b341f18ad9111612bc52e40a9856202a415443ff9d7607e435f855082c707e400e855102fe17ec32983ff1d7605dc0b187550f82178c213c6cd095e1aa2206c57d0f850ece52488db1472297c0c8843c83f307e400e85510bf63aec0bb81b70aa207e475d8179003a10340bf879d1fa10cc6198853c83f300742fd83b3036e11741d9801d02fe176c0fc87c1064a1b341f185c3084e298452a85a30875109e00e83b308ba07e43e084271282168e00e8397128507e60bf801d076611740fc821f169e0b7c1ca81150b46298431b8a548b472d3c1ca801d084e15fc4a04427803a05fc213894283f317ec0fc8793149615fc1cb842688bb00742a88ebb081b0ea438985fc876700742a8817f081a11740b181bf0f82168c25f88df14aa26d45348a3f07c2064411f83b28b4700742a8817f081a11740b187c1026a1b3428c84cb0e0a0e741d282db0f02108228cc5e50bf61aa222ec5fb03f21e4c2bf84bf1fa1103600e85510bf60ffc09785fd00823b021ffc27902c61f644fc834311ad0ea63dd879684f31ed43cc41779cfa04d40bb401d861200744b441cb8886160c206845d17da16bc3dc827903963dd2198c2210c950076184801c83db0224042826c803b176c00e8915163a168a00ec551003a3aec0bccb27043e05e40988b4f07361fa20bcc21f1dae087c5938bff02f10526351814883bf133c125401d861200740f6855106620ea40ef83ff0afe257a1ffc5db064e0fc43608519205d0ea626783a88663077c19885e702fe17ec525879309761fba0efc1df0bf61a441ff41df803a15440f684cf03be0ea6096867683bf07b4198801d0bce15440bf85fb0052077c2de860083bf133c38b86d703be2aa455083a9156d) (ReplayFast.packedGroup 6 0x54785805903620a4202cc1d9028200ac0f840418082001414f82908083010400285f500b20b7c16d85d7059a0b2c0be828a80b30de402c800503a6015c16b821b043e02fc11c41d38082001416c81d30a76096c7bf41d3800a17d41bc82d9008201640e9813104ae0ebc520842084af001402c82d90bae085610a837483a70b2c27184870cb609e430e802100a2036c6d4854104ae07e47458d391c5a3a042b986c280830de40d885fd00b20a9416d82df000a010411180bf03a60dd2152c379000a016415282d70dcd0a9616c82cb000a0a941d78a410d650a9600285f5036217f422884990ab20aa414680db0b390a2e00284e309320ebc1118a41006d074e0e9842084b70ebc082405980b209065b9800480b3001402c8015059217e40ec868118cd07c6271824083b30b2459a40d985be0b6c166831280b30a441bc805901b207c202cc379000a11441598a410556037402c82db0ba218c463380718d0a096a02cc37506f20abc15582b3148203740d885fd000a114403f836703ba076434f82a51e8a0a2c16984971db20e1c02c80b300e10a96002828b0929016602c83a8851711ac30841c7838e064a140c7a7090e080a104c46d1f4d036e06d80c90571004e231862d0412004c1ed83cf07aa32c213dcc470d6a2e94325425f8922155a124c21b047313a434c803684630f341e08e38842b17d41ff849c81a320c448e8919113224443b080d112250826009820907a20f246634209996e0f5c73041f983f210fc222897483f325c44ca41d38ba2152c1d78be10eb902ce0598847097e2102059c4c50982265a002c005147602ca002c0b3000a04b481141298cda0d92059c005041202cc27a837906ea0a2c094821f03a60ae2094c6ab05b102ce00281f9016606fc26d40b3841200147de80b30c0a3efc2e685d105b604ec1738eb300de04a2059c005042a02cc27d839b14ca11f2059c215000a193c0598685181d02ce10a8005016613ec29a839b14ca04da059c2150d0a0014104864f074e0e1c7de85350cda3efc0cf806f01fe36fc73780b3106a2114420883f0bce12147784215842a00141188fbd05da004a10ac00504623ef41768203042a19b478580150592086c092825f016908565a7820900f9004e009821507960f346654215998a0f4c7444209800a07e41048565037e180c77485cd0fa10826014800483f304b40be414b8aca00a2059c8470296253a002c0050362186c05941c58d0a022c1c482088253144407f88851d0d03fe0fc888f088221ca059c005016603fc16c84f11ff103fe0948a41000a08e407f4129800a02cc2788f0b0252071407fcc67000a03fc02d824914820852124c0ff000a02cc2788f0b0252071629a839d06261844011815a81ff14dc00280b301fe13c403e861101be06660d28201076a151c0d641038da60de2059c005016619b416c82df14820a04059853c80e301bc18a8070816700140d8827b09c2067c10180b300b6184410d839d08de0922059cc67016501c66428c7b198631ac6598cc900e2071464684e70206066213dc0b30e5e001413d86030ba20b6c236853684f7159405942499e16290410440b386f203fc00280bf016608e602d821584360e7410440b3816614da05fc0c1019a0ae2059c0b3000a02fc09e821b05ae04a410a80b504722e2c12f42158a8e02d2059c005036202ca07fc005043e0b641658f5f042a09a407f8370842b0b7c09e86fd203507e621f844510e9067e6e884b0817f3f0c23a4071996631ac2028cc480b3016464a83d11c2501661eb83c9192100ee03882148027399c72f83d919650016009800503f214f2009c005202a00ec00280590dba05bc1bc837505b61b4c07f864d0ba202fc30184df05da06a4417882b104e20940bf8012817f00ec16d85d1057e3c2c02c83750c9a0d1c1bc86d3000a05bc36e80bf033e1d1c298419f8aca137a05fc4db05ce18140d4882f1056209c548882480770164002855f007602fc1258fa718cd02fe77c84de8077016400280570282157c26d82e7040616cc3458462800b0c5c124853902fa061402c824902421b741bc837505d20c7416b85b3000a08e4681854917160e3a002c05906f21b4c1ba86dd1dd60ba4152812104920c742d9819f0a0216642c4849f068e055c1b382d3017e2f7c2ff8ea90c2214ac01d817f000a09ec3b08429131222b4492895d1322266c4bb82e309dd00ee5ba868d00763c5c002431d8566419c1ad8c670bfe19147bf9063005e3f12174c40309b109ee64983bf192900ee64c8c9f191e31b463f865f04f6038c17485c0800b19dc18e800500761a844f583c716ea33e45dd8d308807092477c4315862a0ba44528dbe87530ea464b419f86ea06140cf84d8875338541e68e18862b189418a834b0c86198468983cd1a2d067e31481d9033e1842124c55f00b1059624f86b117221a420a4c14905d20b946d341498e72383a025ca370095016602c804b146e0162088cadd15f6128c576405982220164336824903f20b7c13c865b004202d411e80db0192109c201405980b209245708111029218242078165108505260a4811100b20924570855b0a8a087c1018ea913ae16f428c83a914e515160888f0908ff087c03e414980b2092457081110292182410f840f0c121ebc0b28895110e22341d98162881f))))) (q (q (q (ReplayFast.packedGroup 6 0x25e04b813901e9083e6458b6f0826083c108424789e214bc29984c71e8508461678210841f3d140708247041e0bfa165c451099617e479942b1a0fe3f4c17b4291899e0602118c4670c2106ee24f81ba8417127c24381838b9e060a0ddc185090d06de25d883c818720f459987170dae2f0423080c3046104ce1208ebb036e0a44099824103760b8c10541b784823aec14885fb037606dc105c2410bf604cc01481bb05222524155894b128205fc16541bb852217ec0998029041609040bf84f506f20dd47df87d1053642643f2849f0d060aac0dd81dd05b20ac40bd8482852304cc120817f0bf6179c1828291126e00a42bc82ab126a24b4494844306a618da148c305026609040bf8291003a24dc1ba8fbf068e127c60082aa85c7165c74b8efb097e217a158c2b1065e364216cc4c314d5082e206820b14e107be30589370faa0cd4541416d80e605b4204840b05b20f840f78b0085b310fc58442d797f60faa158c4c3126d0a461b5813282db05b456641e993ba27bc4e0833503d104ce09982910562250a165c5e30c0222e434b42b1852209040bf889d1296250449383430afe0ac2148c291048205fc18282cb055624dc24084c2859704cc1208305125e226c496829105960d1436e890e85970c1425d8241126e15fc0bf8fd0855312bc4bc420b8afa160c52b414189760aa2099c29102821b74099814104820ae4163820b129a249c4a0889d0b060d0c3d9420b8a7a0e54120817f0bce0c14300892d127207e438b871d0b060ff4310840b041616ba163cec712690506099824102820ae67ef8305057105060bf82c7060a19644a0814112210b1e120890f048205fc4d1889b068a3f4215fc657057e1f7449042bf85de157215cc4bf129104ce1208c6f086d01e627880f900f2039c24d84d302650aae4a68305127104ce099847885530aa41a18341116d0aa64d2834511910a9625f82a511760d0446642a5868a0d0c4d34293897e2612148c2411d750a367ae830f0f5507ee03881fb018e093a145c4bb135109063368240851312b45694281958e02444f041d59806075213cc905151e09d453341c3838615f41d942678112021406080cd04cd095e015802f08b509262a88f7c848b048409880368483001400e41cb905a1d0c0e58828847f1cb448a416f82de1d22118c88303aa21e20f9c1f313b6160c4fb4207840e23ec19c8a808253088c1b7812884473294118859a84170a6c61b4207867e0ccc47841f38b0e161456b41f18456125a0b6cbc1158905761ce86b2827b003436641378cde1be2068c4bb0e0d012e02589d100960342094cbaf17120f3414940e3912a162c44b40d981c6036208dc49f0ce6067a081c10302da05846a141039aae05746c340ed827a082a071c337067a2a0206cc9c506662742068c33f118101c680e826880970d1419e88fa808f394c71185731ca9011663183fa8083279c4f889b90bda107a00ac3ef072500160258005002a010402289e309ea0de41ba835b06b23d6c07b80dd0a1a15da022c041000a0054786874d008e0d3c02240478082005402386d10051011e020866d043e0364020404589c60a02020c015000a010410f8b4f164e0b1c16c8137070e17440384041802a001403e8b730051005600a85d505b2087c02280150baa0b643078041000a1ca40238103040e062c1bb819d01b60344771801706b643c429740d18c5219045b2851d035a018c1b3819506ea071c07181ab16ee07cc1148675085607da022c0150baa0b642e685d3000a040c0228ee300e30dd43188f68802b01c4020800500b203b42fc801480e30de4020800501da010408d8129044600145208ea904920abc0028041148201641638375068e1ca42e882d70fca05bc28786310e7601c424f85370ab603443b0884703a720ec0a0c5871fa104a661c811b88fe0de4020807d05b20014153837500b209e45a78b27099e01c424a812880b3131c3e940418082173482880590082175416c811b043e011e2ea82d902060ddc2ea82d9040e0674081818b16ca06540d580470a6a056c006890b118208fc478404783162d940d5860f034a14dc02385b10402105c11484050ed623f42c9827f0ad9046e02c80410baa0b6410f81030c1a062c100810506b6145c1138195213e2d92082c60f002e3b2c1fa40598082175416c800500b2040c54685cd0ba60114771849d086204141bb40598082175423f82d8808b005c0e8852120ce0112020c00500823c1c2f8829f00b2005678580150c310166020824100820014783829f0d49010602c866d043e01640028041028219741ba834706b6046c2af80cf004616cc28b814d0b1215347db8b7503a6205c281881a83a7008c78b414180b2036616480150cda001412480bf06f101665208059000a0ebc06c8059000a050416c80710a790416318837a80b3290400285f500b2041416c83731852155c2d88378820b00142fa810506f20dd42d8843a80b3001402c804103a607c416d814180ae086c0a041f1808201640e980050bae0b3418981f1000a17d4122820d06e1091614c837083e3041429a906718520a3439f41d3800a17d416c85d705121f9a0a0c2d70456319202cc65d008300140208f0b002a17e402c8f07053e186202cc0050082005402c81d905920534122848d0a8e004a02cc041000a) (ReplayFast.packedGroup 6 0x50c19f40b3869e24ec1d9834f133a24944c88029115a02cc186896d0366079c28183410bbe149c61a86f112ee1b5c1aa8981023a2a22059c029115a264428182e106ce02cc0ab831b0d42045c0d9c4b5095207244c041179322045c4c0844d03661d9208bc991022e07264c481011871045e1a087a10bbe045c0d9c5811335045e22785e90a0630bc7f285cb1d5e07240f282850d8d02ce05988471e22078c08b86f107ee06cc4ae43b387660d3c61f8997126a247c1888585068221041e08983078f24d448f8341001a3f4424f84bb029e25ec37e8010878300342578fd087670ecc2dc83c11f4a16143d943c1869e0ecc492893b0bbe25b42228447077f162c19643b38b3e01d41d987270f650ed63a286f287670d3c49d89250b0a0d042ef8445076a260425a83b2876b24941a085850bbe111413b89890b3e0ed41c482ca876b177c22280b307671644281899084ef12a441b4139888a04e45588277157104e622281390e690ea63eb89cd0b0a2af21d2c4fb1eb50e862ef83e480eb01d42c2857d12410e3e1cd83a3083903c607889808513211c4cb88ad051226221c4c0ad0c290dee4c58c8686ef0dd41bc86e906b2385a1b9c63b0da90cee19a8254815302a4199833b12510dae2228bea86cb0ccc19a8a1a868b220457481e312050cfe57a8d848673144457a82ef033e138474342a997163b8c6088c28848f18542978247055104e61b78c1280cf019c21683a1027211e219bc4a31d390cbe3328a0d068623c2195ca27066a2a1a18ec31d135a0cdc506431d86820cd44e243178e1a16a218ac6e10add0c4e5558ae90a52240a17fc43f0ded0bbe748845d16150ba625587e3101e0f943b84159801a0562173c90f062220c215dc7bf10b22fb442a42b3825e404c05e413d8bc604f2157c2cf0466285a154cfc70c790a9625d82a885270c3c49c8db9121d0126278812f00920fa2125c24b06c10a4603984bb04150a363318184851717dc20e82f8850f090c20b426d89da13c42d2823300b904063778513086a132c5ee810105e9099e16486d905f109862fb82c90ec6043462882f9046a150c2a3820d0c4e3a3415d424f81ba13f435b424b818a1f82120c845062224e209bc1371819035e06b832b05f508ee1b080ba845f029427d8721045e06f2118c23d086a15da117c10917b1028609580a083b7076c2bb420f984e24da105cb330e2a3a942f187c917de0cba0fec4df0495014602887de83f716b4599416382c63e6a0f7c35b0a4507a604883e11a6d077e148837880cf114c03341d59dc6005c21a8bdd0c1e0774117407b80f630fa0cbc583162503c625380f082670abc28a410f8b4e25da04cc5e9083d025604c8b6a809f0d0c19a889e804f09040088c39004e169c2fd830d04ce14e429e813302fe178c0278bfb073a1074196810f01ea3e6c2578b330e3a188404a87590d9903d62898547142d013e0088027048217ec186853d072a05fc62184bb16661c5c33e86d716f2118201ecf050e1e133c384402784820044099802702da30e44eb85fb061a0adc0bf803d097e12bc61f8f9b0a2616fc27683af032e148a01ec5b91fa1009e00882410bf60c340998011048217ec19685a71872275c0bf8027007a14f2013c5e30d9a009c2aa403d851a03d476d84cf030a06040278f7f005e00f20e5c5f908b23cca0dbce95061e0a4a0b6c7030f11050652787fa80a301440fd410f8af20c3c08787c51579043e2c1857d153d03d62fd8a2281cf310c0ea8f9a812f1d040e54073980a24da008c011093e04cc2fd8379012e3efc03982ad0a7a039c0dd83a5073a05b4042826101e901ce008849f06f2025c2fd80291f7e04cc0bf89d7050e01cc27c81ef0eae046c1d2839d01eb0844216407380e6130c572409786f2025c156853d0d7a04cc0b68379012e093c29e40d1874a0e740ef40978022025c07a8241054a0de414d817f187207a408784bf1329025e04b84f10022127c2994097802209040db8241002205041458379053605fc2fd80d115ca043c03982b3012d0346008837905222b74145817f1872130c068410f8b16043a0f7c12f201e02f20f4c4bf1325065e1078f2901cd03d625f89d4817f15f426140978a7a039c105401181ea0de409985fb005200441738097055a14f407383a5073a02fc0b6808504c210740cb8031085a13843738201032603fc0b08194832f084401b416d8a7a0ab40738230817f04bc0be40978bf603d4173801106f2025c09940bd89f2353204bc029017e02f40b680f7120e02ac00f81391762025a0b6c029015a036c33d84551606139440841598aee13fc13640118bf603d40148379053604cc170824102fe07a4156853d01ce0e5476d8eed00223d7c04681591fa22ccc38b83fd0dae05b419781ee8023094c27a87d10a72065c25b823b0022067400b81d1171607f47b085431e4e05d4114819302ae02dc38d82ea83d317ec07a802913ae0de414d824102fe0b9c7e88065065e178c49b834103d10b9e07a857709fe05fc136c2d906e903d61bc813301ea0ab429e86bd01ce0b9c118c26d0a7a17dc7af907f0d062e2c11888f885cf03d429e8379049f0ab435e826d054e3b6c12742e38a26114402e83af0a7a183c1d2851e81eb05fc1208c3913ae03d2148c291099e413c0c242d9868e1cca07ac56b1fa1)) (q (ReplayFast.packedGroup 6 0xc27180770a7a08840b3875080ef138c24385f900063bb403b82210a6a3fc401b4055844201547af403d809e0054001834f01660abc0ab809d17fe14f40618457075e178401e80ff893605f2061c53717fe10742918a170472150c307862704ca105a04ecbff0bf211ec170839b071e00dc2918239056211641ad80fb1e56074404e8b650326093c17584190762199c0d6909307020eaa059c00317fe121c2718ee5040602cc05dc2cf1ddd02ce7c98239006e175c1d7832880bf3b6c0f1404f809e0d3c2fb80151cf2136402f80970bc2060204bc1811efe19ac085853d091e003c1014077804e0bbc6bf80771c19017e26c8e7906ce050c0d1805f001a20f41208b330e3a1c7c31083ed012e0c441f38930812f03fc15d8097023a35fa027c003002a0d3c73c84d9009e07242fb848f0ee6003c33e853c809f0d3c26c8e7900062ffc77280b303461e342ad8511029e013c08b8cc9079a0ed2059c34f09b239e40018bff1dca080c28f80bb0a22053c1a38117001a1cca056c977133a160c05640a395e200dc1108538803f007c11080a31ebd017e0d1898903961b5c3788288809f12cc26e8511022e00340614015800600545fd804f0a260b2c1d781ee809f2fec22885f900be147c20e804f092611cc00b80b3027d017e22880ef075e3f643078214809f0a7c5fd8ee508a217e423d82e10a3e1074314864116ca013c236813f0a7a078c29b80fd00b20ac437c81930a86189c2a3819d06b6017c0e68155045209940d685951f2209fc0eb8fcc809f1c4414980370402086401382ee802b074c0018015009e2e3429e404f82e22fec645804f054611a410c867d030d013e5fd839d083a17dc239851f0ae2086411983790cfa2e2a00ac0030bee14441a7801504320b3c80c81e3004e19f423285d915ea089a00ac34f03a6000c28881e102a611b4235817b0ae20fcc00a83790536013c1138610809f2bd451486330bb6013c0fc84810e6900560f283ad0029054e0f08bfb03fa0e740a9853c83fb107437686cb006d07961ba837906b613f20f1c2190a7907865fd82a283a70d3c0018511029e17dc270819f18be070474781d30dfa009c19c41d397f614d410c86ed01de2cfa0d1c1e5132d053e3a28af4827b2fe439a813d10e20dbc3af413d84aa0c4c5774065852a08ea02cc5f9091d01261b28bf51419000e032800300920164267814f01e2009a02cc1e100b2000c006813c82b325941878932827b3e6c2578fa5036616142f28722812313c426981a305460e742384059809201940ef81e100ca0e241bb80650092000c63782a500ea000c2b5813c8093000c814800300ca01247df849f02b101260018059012215ac173800d03c201242f186cd03a6161c4964091800601942b585e3001a17ec048804903c61b32048c1fd09e60a14123405980060b9c12085850bc600342b586cd0d92012600180650976016441e40038122000c03280490e5231f418689250052133c0a78efb133a26440c08bf9130216142268115064a0f8c7c7845e809302440018065042e3d040148c7d124a26244ce8585044601240878bf913020c941f18ac28447000c03282171e82262404882231302128c0148bf9124a26742c28c7d1322112c2838c5b1d5e0e54211422389ea04bc1cf8650842f000c03f40af8b460cb2048c003115e019403f8f41124a22b405784cf029e30e415b829d133a0244078c53d0a720e8c1c78a170466151c32340af83c2000c032807f1e8222b449288af056e0a744ce80f10123043c04885850882347c60e8b29015e32fa078c00300ca01fc7a08925133a161414e82b7131222bc27980f1050e104411140f1872a0e7c19b898081bb3114605851a80ff0d3c186400380ca000c1bc83750ea60d642bb807f01b7143437480f701b901fe0328003069e15dc1bc87530052036c28d400380ca000c0ef8065000631bc03f837901e214f40a882dd02f903c62e7869302f902b649d88ad0eca260203fc065000631bc1bc807f0a7a1b4c75f407f83c2036c1c483a300fe3af40be407f8bee171c639848f042e35ea001c0ad069e019402c81190286000c61c8c671e42016c1d384f301e1000e03280ad00b2050c1a78119124a0de4159807f00050ace06d84f301e214f479086d321fa1052078cb41148d02b60f08065069e0c7407884f1015a0de2001c003115a02444bb429385a2301a078cc9b108e262407888ac850b0e7c75f86d30df902b605680db0a3614ba036c4c700d90976481825d158d0176278805c83a70c441a081d280e7082c03941cb89ba12cc0a1811909420d146b040b386b6072a032c34f0166019461f81e5050a247c4c98581078d0a161d9806503c226520f2c935062221020d9c96b061e24e2032c0b3001a12fc599871703ca176c1a780290ad60c8c15f806503660796059800d097e2ccc38b85db0e4e01d4191406583c201920f1c2e70b0201ca032c0b3001a0ecc0f284bf0bc6180438f806503c61b320f2c3b30166003425f85e30c021c74310829312d6090438f83ed0c6635744ba8633001a178c30087151d4a0acc37e84f7073e3c3c1a384170da60dc20f1c1e313be0f9c4f241e38b022bac1f38af8816702cc1a7899683c317dc633855f187215a402d8774839319ac0c041b398ce30e41d1838f0a6a078411241178232) (q (ReplayFast.packedGroup 6 0x640a1803100a2078c29e8221202a1d4422b83af00ce2cbc28681e480cf050c394830d093e017c0c680e900e6046202fc6110a561c3a028cbf90ab60c341ca8535004e26744bb8119065e160c192832307c6260422f85c3089a16ac583403182860c34279801f0c223b940c680e902320a4441e401980da16fc54984ed0a6a04fc01880508003004c001800116a20c3429c801900b30de43a986ac8033004c0008b510bee000c29b85690a7208841868791002a0bb426f805f04061a041798374802b14e4110853715e213c43e68a63017207842ea8629006e044c1048532800317dc00980030ac20c342af80151f7e0de41ba87d10ea61ba426f8079003206542ea826505f6064c0b080270a86038c00040158ac20c3400180130abe016417684df0286017c033853d044214f480a830d06ea0de41ad901b1ed60052033c535004e2b8c056405f89e6007c801861080b3156c2fb82e109e21f345fd85d30baa18a4772817500b2017c038819d0a6a1f2c23b849f01de04fc628825101fa151c2a181d1002e064c0d68001009a0d1c284857320360654399890b0356062a02fc5d520fe0bea02cc5d50bee1bf41cf8c51082e150c132862705f100560b481a91045004e02f80150052004c001805900ce005429c82210b4a003c57885f902fa024c11583af05f9016603b853d00be000c00a801300ce078c11080591df602cc5be807e80b317e404983af0ea60162049c41d006e285c31a84591236003c82e407780260054033805f000614d433e807680ff043c61f8ee7013901de29a83950abe3bec2fc817d03760454095807711d60e9c01383af05de127427f807f15a22a5c5858ae9145e160c19d407f97f2149437886d708c23c541958197158d01de05284fb1a81019e001806715e2017c18686dd002617e400a87910a6e01fc0fc820101a212f403b407f8a6e02e411740678006017c00980150052019c0f1853d044240545be81f900fe08042718f93006e0ebc05a407f8006005400980670a7a08845be901503c613e41988127006e0ebc5a5864904723c745d3406780be005401480130a6a2d04033802705de08047c980d117b23b6c03b406789f61bf427184871f2d017e00985f920a1016622b8b4b179e1272009c00300ce14dc1ca853904422bc4009834f00aa30fc2fb8059002a017c2b4800f00fe043c04982d705fe02ca049c5390a6e17dc2b4800f09b211b40be407f81721364101809680cf004c1a78c3f00b20054001806700fe043c04980b309b23b3a049c1e309f204bc198407f80060d3c2af8067002630fc027844500be015400a8f3b07ba1bd404e406780260d3c61f855f009e111402f805902ae000c00a81a704a60e5429a867d00ce043c2c1820100fe3154662809301520c8203fc68709b1019e29a867d014a1bf41cd83a3096e136428f811f08b5016603f801380260de434981510a79004e1a7805909b206141a7805909b200540018067017614e43c88221002502ee0018015069e01640338e790ab600a41ba814f05b20ce2033ce7909b2007c7728e3a80b3005400184f917f6016409780bd05aa3f6412181b520ba147c376846503c5016600a834f000600a40d1819f09c2053c288805906723a1c222824080b313e480c8066807b0cd41b54019814a0e9200ac003002a00f4368830d017630e4633855f0432088402c85a5001e1dbc05d8015007a1b4418680031872086463380fb003102ee00a803d0da2015461f805f017602cc2fb8c670abe0e5428285e9062a1d6c36f40bb802a00f4368830d000630e4633821904420e740f0857103f901567cd8988807b02ec2fb803d002a000c02a80c30c0e30fc00c8059021e039c080c5cf0301016608082e280330e645ff81810c8e19ac02c80190309030e00a8055007a1344061810f187e013c22284cb17f2127c00181170a7a14dc110813708ae047209bc037083a172402c8547026d045e2c18bf9022e14e43808221074e04761d7870f0dca13fc0cb4117872a156c29a8027183204f2061c003002a015401e84d1009e30fc07d853d0186115c1d7839307ba027415e832c81f7000c5ff84d10bee0e6c1c78751006e0a2c2e48239045604240bd80fb013a19bc24140e79d9e02ce6218980813b05644c84097873600dc085818080ab01542fb80b30c0e005402f8c3f007a045c0878097004202742ad85390a6e15a40078012813b013c2c1844501ce02741cb88f2822f00542fb80b30c0e017c02a803d0006045c29c85370ad21e3400787730145045e61f804f088a2fe42ad832d0afa162c53c8c190e623e6a073c0e713121bdc4c040b380aa0d3c26c407b8b3a17ba02ac5f7007a005400185f3187e013c222805502e2043c2c1805f18ae31540e086e502c604e202fcc3f036e12a44c44055800600f40f08bfb00be14dc2ad849f002a17cc61f804f088a01540878583013a306403d86f2813b013c22287b3131220dc2ef893a80bf0e7423681fc80ab17cc00a8c3f0efa01ec19685250afa162c18b404f8366267201ec07f002b000c36e8003002a00f402f803d009e0054001809d00aa14f40598243001e05441358fd305e902ce05985e102f902ce1108537006e01640cc8f9280ab173c02a85f9074e115c1d7870f016614d420040b38cfa05f204ec01502860d3c01e804f0bf2) (ReplayFast.packedGroup 6 0x7c3688014803f003400080cf019a00bc00a823d00f500560b687a4801b004c1a7801f03be00545fc80010e96021c01180cf019a032c060801b093600ac04d81bb001a0dd41bc8347053600c45998f170e3a18843cf80230b1616bc22087f88063008c3f587c7104200f440d402b8002006c060849b03be0054015814702f9005600a8000803f0004009874b008a278c6378031069e008c025878f003e3f44252878a8097033c066859d0056006c0a38085010e1f1c40f88210eee200c2c58382808b004c1a780450bee000406780cd005e16740258b231d8a0dd411e820c8097004c1a78001008a00ac00d81470182006c24d8784808b000401180851cfa02f400680450bb61e3c2f28b1705d21b3413185a10b1615ea022c7eb0f8e20343bb83a1102d00c6754800c803f168405f857a802b032c16540138002004c00185f704cd004e0028002801b293c0a0857f1039000e000867f0182006c1af802b027e05ba000c0010006007c00a8005001a319c2af8c33006100360008003003e183c2e985f905920b6c022866d0436012c0268057000a414400a8013056e068414e800d02b6098423e83af0872013c31582f6809f000416480030bf2007c33685d305b6015c02280130c1e086c025804d000a414400a82b703420a74006815b04c2049423e83af08723c6c0ba8f63035a018c32a819d04e6020417082350a860d84114816b08560da40e790a305e101360ae84c701d9012e0008003003e174c2fc82c905b619b402b804520a2004c02584871f71012e0008003003e174c2fc82c905b619b402b80450436001482880150026183c3a6815d02360fcc1388c67032a0adc0d0829d06de0ea47e84045800a1c2c0a68235046619bc12283af0e1d007e0018001051e19b2009c35f001e3ca417b40038002000c009801518ce157c00f906300633b2c33885ba803f0004164801318ce20441c582da8027000c0008015056e17dc00990510cda037c00781a1053a00340ad82b70a86189c34d40138bee0004164801f0026000c4088045026204841268031170e3aac032404585923bba018c55b000600042fb8013003e048409a82c920a204c47868115002a091412686130722011417b8559068e162401882a51e2d00c60258f6d193600c2022c66d0426156c1648811026a04c47868115002a0adc11a854301c2003c138804d049601142f182a5149a0ea4366404584e20adc14e8c9b008a05940884045949a0114555404d9e1a09c409a8115056e127c26c80651e6a35ec4eb8fd1053a013a00fc0010026000c00a82b720460d3c026801f02b60684006829c803f17dc00082c900263144119804d0cda015c00f90231022042c126838b04f5013600f80010592004c6288233069e408c0018015056e150c02885d30c1e080c02682ed038a11c2028c0010592004c628855b003e08cc1a78003102211243c182ed2046045400a806f038601442f18fd10c721e8a028c0d90061007e00180010592004c6288233069e408c00a82b7093e137c3a686b302ba0ef429b81a10ab60a742f1801e809f07cc02580451206278412e828116ad00c602289808033012c00c401f8c021c642ed876100ea1caa00ccf6d12ee26044c4892508961db200ac21f0cd9004e785800080070014000c0030026000401884f5002a133c0c2828d048603e406281bd04d62c0c04a86f8802b004c0008f41002a000c0188029009e01542f480190166128c00f810f1586160c1cb86db07c60e1438f8f2d184202ba00fc0a501422df425b801e806300c4001801300020054028805f0abe00040098031099e000c00a8f4100a2017c02c80b30ab6043c04e804f00ba306425d81fb022a060202fc4cf04da040429b405d8882160c00980011e8200542ad805917f20efc53c405980ba0b3c07a4051899e17dc0368bff01e208640c085e103e2172433785228063004c0008f41002a000c02a80311872157c10c82210c5e024408780b315861b5419686e3178a0272018c01300023d0400a8055009e0064059844b094600c4028810f0dca03ca028c01300023d0400a8537072a17a42fb838f013a0be42838bc1068e0dca018c015002600047a0804f00aa006405984a308961b94079810f09e600c414385f71d5217540cc82fa8063004c0008f41002a015400c80b309460e54196809d0afa316a00fc39b0516147c7468ec501fd00660098001002a17dc0018bfb01220864167823304220bdc06b86ea802b004c000837506b60d9c0ab851d05c200540d386e90fa2090c0ca905d016205d433c8f910d450056001801300020dd41ad837918de3dac00a80190a7214dc0a8876e8033000c009800106ea0d6c7b5801506f20ab4637836704a6006429e822102a209940ab817d0bc219ac086851f16ca06540d2818b21060fe200cc5351db61af43ef401583ca10641bc82ad0dba0d9c0ab851d09e6007c308849b0a5e19040ca80eb086207540478f65038e07d40d6854f0cea018c0fb819c8003004c00180010e520c3400c853900b2004c00087290006006429c8221061a1b743c88af1002a050c3a88457075e142c0af823500620ee4597403182861ca402f8067031a003408c4019800600040098729061a157c00c83790fa21d4c153868f0552174c06d85470e1d006600980010e52157c2ad830d0006)))) (q (q (ReplayFast.packedGroup 6 0x1862fd8003006212bc15c803503be007201ccb5b1322018401c8005126501860008c411321017e54d858b153100f60138fbb008d00be7dd80278aca1b7401e802703da017c01740478dba00c2017c6dd008d009e00080270aca1b7400380311f6200b47b9835d005e37ba02fc7cf0ecd00e60008305128d00d601a803880bb13d40de81db0dd1016e2e684eb0aa501662be832280a70a7c01d4033853e3bec01d402f92da22b40f38996805b052c7dd401d96b600ea00bc0171339006e010802d00022534010893900360c0c42284d516d1006e010801b0059005e0108016803725fc00e89870896006c01089390bbe26542f483e70e7a15bc4cc877912b60c941618567063d00767838845000200744a6402180022534002896b00a6256c00d8995004222ac002896b000225341a482c5005e045409a897f0bba01644ba81790065016625a87ad072e2dea017c02f133a0b7c16d85d1164a25fc2ee8001129a0b14002896b06920b4c2c78033924618fc4cc4021800a25ac000894d005e2674010813b05b60c1c2eb8c611089008600d8995000a25ac000894d12fe177425a8021108a1e540968f71059a256c1998349006625d40fc839700b20dbc10f896b12460adc3b48e35011a06e202cc01b12ea265461a821f124500ce0108ee1108900860028020805f00bc002896a8037006c000896b129a00cc184899c80a70c1c42240338066256a026c0171465012e2bf84068067263c01988ab032200044a68729001e261a019c033108a006c010c96b060e0082019c4f501a6267400d896b005f0004749401b8036211401784d716d100be002802d802e267200dc01b004300044a6401b8606006a00ec307060625ac00dc0051271006600082c6801f0d4c30f400d8b16013a003c55f0066000400384d300b2135c26785390a6e00441d3800d003a00a40188fbb0031003600286dd1e41001e0068007004214b4278800f00b2006c29f8f7f030d006e006800f0efd004676f8538801b0164003852d09e213d400785370c12060c0068003800a000a006c059000e14b4278800f09ea14dc0c18005074e0e1c000818706ba3dcc025800c801f157c02b40078abe001c008800f16b6006c0ee86cf1f7600c200dc01b000e03745ca401b80360dd42db80010e8d006e00380111e860df41ba400f9e860db2003c01100b23c7400d85f518ce30e42af850f00b20db42dd80f7001e00b45498a63000d00b602d83a70e023b6c79086fb0099006e286850f076e2e52008c05900ba0dfc008801b164e00c200dc0591e3a01741bf801100520214017801b005a157c61c8c67001e014c11283a703b20072008c02901820224099801b005a001411280110f49017606780cb0a3501662b1802918720d5c7b286d31729014e01187b70eee207c3fe81e9102d012e02583db078a3942025c3c31955011e2b28030807f00044a7403b8026001401f40339df200ec0098005006500fe0008437009500ee01f8ef9000200ec21b894e8077001401d403f9df200ec181830b000a24ea01dcef9002500ce000843710ba10cc431401780020aaa007c55f1872015c00b400d831e0d740068ca9001e37c40b98033025a052441a400d831e0d740078149001a20d4096803386ba003c0c78e0f006632a402381491b4e227435c8dd513d2188c8088e2280670d74007803300d600ec0c285508077063c1ae82d3001e383c6f8803b1a461984321834b02920c6201dc6d318e6382c129803b007d011e1ae800f006729340a4893e801f2da43de8ec100260d740c78059028a081400780cd052e32a4029821d099a00744cd8033008e12241c68e4b0776393a029c7bd06ba063c02c90671c6e05140638e231862017412c8d2300a6029c75980aa80b33b043de835d031e01647d4826900bb08fc49240599faa0a8202bc27d0b75005e00b86ff00023cba02ac05700aa14d45be405789f60294433405580aa022c7c140558f1a028c39081090d1101462f583531911013e282858d0add00e60008944806b2624182893080170dec4c588d280130084019802f006a002402780390b3e01440cd806100aa005c0e88b8b06ba3cc47e98f61010606841b38005033a2ea463b81ff1e42094c005837d044e3e147b184250d39002e129819d045216d405b85350aca1a540d2802901ca002c0994055804200cc01a8ee309161922028c2a1046e0a5c2db40398042013c01a80511a960a8401c40518042013c0cd805100aa3e245c540558042013c0cd8051045200d47c4801703a20d747e98005033a31dc2b98f2104a61322028c033006a0a6465a8eab02d6067478d82e5218a05d2027c243093603247988104809b00bc12d82388097253c55f893a808b088410c8036807b087c018c0011d8100ae14189b8803f0d4c04c401592da0d344ae401380020922006c1572046040a001c01d0003000404580cb019a003400b8361000a000406580cd001a022c00b83610c1e02140438013000606f401540138002032c006860f019e146c2978001001a030400d849b019e032c28d808b010e089c24184b8801b0004006801500261b643854013801a0b2400088110bee033c06a8257001a000400d80c10936005459382b500263c34164813502ee061c0d787a902510056002800d8026003400f80011e0e005200fc00d0002) (ReplayFast.packedGroup 5 0xcf401a85dd007e0d44011832707e201ac16280690039008e0118043005e0b4c023402f8086017401780228087010c00d40458b3e01540048026808715f400e4033800201c2013c0790b060232011c0610b02007200cc5810031004649a84450099001e003804300a5001e14f803b004e01bc14f877b024600441ca839d000e00cc0228023014a028c00e80390882012a019c02700de004429a813508a2001c3c3907900b63192003c29f00661b743bd800680670a7c0594027853e02540298539004e1bf4003c00700de00441ca8033026a01d204ac6fd053e025400980b3826a00c204ac29f0076132c0c2829f007601bc01986af09960a7c29980ad00220e54002869304de02f203ac0b5017901be235846f0a7a13c430784510bea0ca405c8497021610bc1d889d8804313ec010806e805b01d42c180728043019c2c3858300620084016806080df01bc27c84f500720324063809517f202cc0608c3e812b01bc27d810e80df13ec033803909ea13e406380c900de02541a680ca812b258404a85dd00a202ec041406f8192031c01c84f909f601d403785dd018a02ec05440cb818a177401a40c59fca170c06240c989ea00e42818080818f01ac1998056818b3ac400e40c3800a017203fc07b088a01fa060cf87045902ee786803a8097012c1ef80ba817f31bc01d40bd80ce018402e83630115013e254804e817715f476e403d8ac600f205cc5f502cd011e2b1804680bf0b0c16080708007000c02f40b7800609e201fc003007d00ae001802a802b000c00a40b580063ec2024c003009102c6001831c8017000c00540af8006081a056c00305dd010600180408157000c14e40a980063dca053c00318e1029600187fc8147000c41040a180062bf204fc00314cd02760018a8e8137000c57b4097800628b204ac0031575024e0018ac08123000c52d408f80062b2a046c00315a1022e00188ac8113000c484408780062432042c0031409020e0018a508103000c4cb407f800627da03dc00313e101e60018b0a80ef000c537407580062a12039c003153501c60018a4480df000c543406d800629d2035c00312b9019e001897680cb000c4f3406380062622030c00312490176001893a80af000c4b640378006253a01ac003130100764cd80038002000a004c01d0ca613d4308805500ba027c121800100120e9c75c8649099e08c200cceaf20a6172a008c4cb0ce5000e0bf8003041e000c51e85fb00620184008820b0035004600180610bf6178c0bf86010e2a3a9402380070052006400e8c390abe00443c3805702b600dc62e8034806f3c843628037040a1b9c2fa825f0f35)) (q (ReplayFast.packedGroup 4 0x47a5800b001200442ef8335002e003403c807706a615d43a7873701120114191400d8952003c0368445001a0072007c4a904ea01441a9800f002602640c484450d12021a008c935010a004425481ea802f000400480b1000600e400585df002e01e403b807b0b0a0d4c60f401780be177c2278005000e029c7a584a9002e006400e4017800a001c015807f0081000e0028007001601cc4ab809d088a000c0274013800a001c0568027005a005c2c180a1002601b200bc005000e023c04880138952007a005c00506aa1b74004802900160014003805d00c2018c0338081016a177c2c38276801300140d8803a800b004c0618009000a0d0c04540058002177c01183230e6e004c0028375006e0d1c2f587c90039002600b80090bbe008c040806b066a000401b80510071005e00980050b3e000403e4005800a2fe4009801b0dba008c02e8061068201ac19383f1000200dc012801c800b0014009c02f002e015c009808b006a00742ee858b002602bc02c873713fa00cc011832707e20d3452985c5087a064401c4013800202a4017801305a601242ef80230042024c04185eb14a6162c00e402180260c0401b401380d6015c01b805d06ba02a4017802300421c4c00940218666008405582b7182a106c0c48107002500be02b803d00c2) (q (ReplayFast.packedGroup 1 0x18c3a7808a8003001405f8009000a001c00580010072000c00680970136028404f80b70bbe0cd402880130b0a0154032400d800600140038039014e) (ReplayFast.packedGroup 0 0x5ad8003000200c2001c003037e0012001c00100d6005401c8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34698 : (runProg 6 (evenMask 217) (s34698,get4 s34698 0) p34698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h115 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u115 (R u114 Z2535 114) 115) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z828 1),Z5320,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1930,Z6452,Z1930,Z1930⟩,⟨(R Z3092 u64 64),(R Z7473 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5519 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R Z6764 u80 80),Z2204,Z2204⟩,⟨Z3495,(R Z7833 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z392 1),Z5018,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1395 28),(R Z5820 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2402,(R Z6927 u104 104),Z2402,Z2402⟩,Z3823⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R (R Z5155 u20 20) u84 84),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R Z6152 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),(R Z7164 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z909 114),Z5373,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1987 7),Z6520,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7654,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4908 u20 20) u84 84),Z291,Z291⟩,⟨(R Z1205 u20 20),Z5605,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2243,Z6831,Z2243,Z2243⟩,Z3581⟩,⟨⟨Z469,(R (R (R Z5069 u20 20) u84 84) u117 117),Z469,Z469⟩,⟨Z1450,Z5942,Z1450,Z1450⟩,⟨Z2463,Z6991,Z2463,Z2463⟩,Z3866⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5195,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1756,(R Z6228 u75 75),Z1756,Z1756⟩,⟨Z2884,(R Z7247 u75 75),Z2884,Z2884⟩,(R (R Z4181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4761 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5427 u93 93) u117 117),Z1038,Z1038⟩,⟨(R u36 Z2042 36),Z6632,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3353,Z7714,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),Z5650,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2260 36),Z6867,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3649⟩,⟨⟨Z488,(R (R Z5091 u20 20) u84 84),Z488,Z488⟩,⟨(R u62 Z1518 62),Z6016,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u115 Z2645 115),(R (R Z7038 u75 75) u80 80),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3973⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5231 u93 93) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1825 36),(R Z6296 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2939 57),(R (R Z7286 u75 75) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5466,Z1105,Z1105⟩,⟨(R Z2161 u46 46),Z6700,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3425,(R Z7810 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R Z4962 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5759,Z1341,Z1341⟩,⟨(R Z2293 u100 100),Z6894,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3722⟩,⟨⟨(R u28 Z552 28),(R (R Z5117 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6080,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u115 (R u114 Z2694 114) 115),(R Z7078 u80 80),(R u115 (R u114 Z2694 114) 115),(R u115 (R u114 Z2694 114) 115)⟩,Z4058⟩,⟨⟨Z770,Z5275,Z770,Z770⟩,⟨Z1879,Z6372,Z1879,Z1879⟩,⟨Z3018,(R Z7428 u80 80),Z3018,Z3018⟩,(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4595,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5336 u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),Z6472,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7483 u80 80),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5551 u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R Z6786 u80 80),Z2212,Z2212⟩,⟨Z3503,(R Z7844 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z418 65),Z5040,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1401 28),(R Z5847 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u63 Z2417 63),(R Z6939 u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3829⟩,⟨⟨Z599,(R (R Z5163 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R Z6176 u75 75) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R (R Z7194 u75 75) u80 80),Z2825,Z2825⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4740,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5382 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z6572,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,Z7672,Z3321,Z3321⟩⟩,⟨⟨Z295,(R (R (R Z4917 u20 20) u84 84) u117 117),Z295,Z295⟩,⟨Z1212,Z5614,Z1212,Z1212⟩,⟨(R u36 Z2247 36),Z6852,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3591⟩,⟨⟨Z476,(R (R (R Z5074 u20 20) u84 84) u93 93),Z476,Z476⟩,⟨Z1461,(R Z5964 u75 75),Z1461,Z1461⟩,⟨(R (R Z2480 u46 46) u64 64),Z7012,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3875⟩,⟨⟨Z653,(R Z5204 u117 117),Z653,Z653⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R Z2899 u64 64),(R Z7262 u75 75),(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4201⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4770 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z5433,Z1049,Z1049⟩,⟨Z2083,Z6652,Z2083,Z2083⟩,⟨Z3373,Z7729,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),Z4942,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R Z5717 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2271,Z6878,Z2271,Z2271⟩,Z3670⟩,⟨⟨Z492,(R (R Z5095 u20 20) u84 84),Z492,Z492⟩,⟨Z1554,Z6032,Z1554,Z1554⟩,⟨(R u115 Z2656 115),(R (R Z7048 u75 75) u104 104),(R u115 Z2656 115),(R u115 Z2656 115)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),Z5237,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1829 36),(R Z6316 u80 80),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u57 Z2947 57),(R Z7295 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4818 u93 93) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5481 u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,⟨Z3441,Z7814,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z339 7),(R Z4969 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1349 28),Z5772,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z6898,Z2313,Z2313⟩,Z3738⟩,⟨⟨(R u28 Z556 28),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1611 28),Z6100,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2722,Z7112,Z2722,Z2722⟩,Z4072⟩,⟨⟨Z775,(R Z5285 u109 109),Z775,Z775⟩,⟨Z1894,Z6392,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7443 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4633 u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z859 u113 113),Z5342,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6488,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7602,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z267,Z4887,Z267,Z267⟩,⟨(R u71 Z1169 71),(R (R Z5559 u93 93) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,Z6810,Z2223,Z2223⟩,Z3521⟩,⟨⟨(R u65 Z431 65),(R (R Z5058 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1410 28),Z5890,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6971,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3840⟩,⟨⟨Z609,(R (R (R Z5170 u20 20) u84 84) u109 109),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z6192 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2833 63),(R Z7223 u75 75),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4751 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u51 51),(R Z5413 u117 117),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2018 71),Z6588,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,Z7683,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z304 7),Z4922,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,Z5623,Z1224,Z1224⟩,⟨(R u36 Z2251 36),(R Z6858 u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3609⟩,⟨⟨Z480,(R (R Z5079 u20 20) u84 84),Z480,Z480⟩,⟨(R Z1472 u61 61),Z5980,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7020,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3879⟩,⟨⟨Z663,Z5209,Z663,Z663⟩,⟨(R u115 Z1808 115),Z6264,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2911,(R Z7268 u75 75),Z2911,Z2911⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4781,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5441,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z6668,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7780,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),Z4949,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5736,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2278,Z6885,Z2278,Z2278⟩,Z3689⟩,⟨⟨Z517,(R (R (R Z5102 u20 20) u84 84) u93 93),Z517,Z517⟩,⟨(R u63 Z1560 63),Z6048,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u115 (R Z2660 u113 113) 115),Z7064,(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z4008⟩,⟨⟨(R u7 Z720 7),Z5245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1833 36),(R (R Z6332 u80 80) u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2957 121),(R Z7303 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4830 u109 109),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1129,(R Z5503 u117 117),Z1129,Z1129⟩,⟨(R Z2183 u122 122),(R Z6733 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3447,(R Z7824 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z343 7),(R Z4977 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1360,(R (R Z5792 u109 109) u117 117),Z1360,Z1360⟩,⟨(R u126 Z2386 126),(R Z6910 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3759⟩,⟨⟨(R u28 Z562 28),(R (R Z5141 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6116,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2732,(R Z7123 u104 104),Z2732,Z2732⟩,Z4096⟩,⟨⟨Z781,Z5296,Z781,Z781⟩,⟨(R Z1920 u117 117),Z6416,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3047 121),(R Z7457 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4660 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z897 114),Z5349,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1977,Z6508,Z1977,Z1977⟩,⟨(R u63 Z3231 63),(R Z7623 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z287,(R (R Z4904 u20 20) u84 84),Z287,Z287⟩,⟨(R u71 Z1175 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u75 75),Z6816,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3545⟩,⟨⟨Z453,(R (R Z5063 u20 20) u84 84),Z453,Z453⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5918,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R Z2452 u127 127),Z6981,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3860⟩,⟨⟨Z621,(R (R (R Z5187 u20 20) u84 84) u117 117),Z621,Z621⟩,⟨Z1743,(R Z6212 u75 75),Z1743,Z1743⟩,⟨(R u115 Z2857 115),(R Z7237 u75 75),(R u115 Z2857 115),(R u115 Z2857 115)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4755 u20 20) u84 84),Z35,Z35⟩,⟨Z1023,(R Z5421 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6604,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,Z7705,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z314 7),(R Z4929 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R Z5630 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2255,Z6862,Z2255,Z2255⟩,Z3620⟩,⟨⟨Z484,(R (R Z5085 u20 20) u84 84),Z484,Z484⟩,⟨(R u62 Z1510 62),Z6000,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7027 u104 104),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3883⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5220,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1821 36),Z6280,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7275 u75 75),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R Z4258 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4792,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5461,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z6680 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z7799,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),Z4955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5753 u109 109),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2289 u100 100),Z6889,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3710⟩,⟨⟨Z547,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z547,Z547⟩,⟨Z1584,Z6060,Z1584,Z1584⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7074 u80 80),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,(R Z4036 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5265,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1837 36),Z6352,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R u121 (R Z2964 u113 113) 121) u122 122),Z7382,(R (R u121 (R Z2964 u113 113) 121) u122 122),(R (R u121 (R Z2964 u113 113) 121) u122 122)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4860 u109 109),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u122 122),(R Z6752 u75 75),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3471,Z7828,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z366 71),(R Z4987 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5811 u117 117),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u126 Z2393 126),(R Z6915 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3801⟩,⟨⟨(R u28 Z566 28),(R (R Z5148 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6136,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2743 u61 61),(R Z7153 u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z811,Z5314,Z811,Z811⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R u121 Z3060 121),(R Z7465 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4584,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z830 1),Z5324,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,Z6460,Z1931,Z1931⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z7479 u80 80) u104 104),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4868 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2206,Z6767,Z2206,Z2206⟩,⟨Z3498,(R Z7834 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z398 1),Z5019,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1397 28),(R Z5821 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u63 Z2404 63),Z6928,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3824⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5158 u20 20) u84 84),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u1 Z1677 1),Z6160,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2786 62),(R Z7166 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4733 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z910 114),Z5375,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u7 Z1990 7),Z6524,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,Z7656,Z3318,Z3318⟩⟩,⟨⟨Z292,(R (R Z4910 u20 20) u84 84),Z292,Z292⟩,⟨Z1206,Z5606,Z1206,Z1206⟩,⟨(R u36 Z2244 36),Z6832,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3583⟩,⟨⟨Z470,(R (R Z5070 u20 20) u84 84),Z470,Z470⟩,⟨Z1455,Z5950,Z1455,Z1455⟩,⟨Z2472,Z7005,Z2472,Z2472⟩,Z3868⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5197,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u114 Z1757 114),(R Z6232 u75 75),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2885,(R Z7257 u75 75),Z2885,Z2885⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5428 u93 93),Z1044,Z1044⟩,⟨Z2044,(R Z6636 u104 104),Z2044,Z2044⟩,⟨Z3355,Z7717,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),Z4937,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R Z5713 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z6870,Z2261,Z2261⟩,Z3651⟩,⟨⟨Z489,(R (R Z5092 u20 20) u84 84),Z489,Z489⟩,⟨(R u62 Z1519 62),Z6020,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u115 Z2646 115),(R Z7044 u75 75),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3975⟩,⟨⟨Z705,(R Z5232 u93 93),Z705,Z705⟩,⟨(R u36 Z1826 36),(R Z6300 u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u57 Z2940 57),(R Z7287 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨(R Z2162 u46 46),Z6704,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3427,(R Z7811 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),Z4963,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1343 28),(R Z5766 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2294 u100 100),Z6895,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3733⟩,⟨⟨Z553,(R (R Z5118 u20 20) u84 84),Z553,Z553⟩,⟨(R Z1604 u127 127),(R Z6084 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u115 Z2697 115),(R Z7081 u80 80),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z4060⟩,⟨⟨Z771,(R Z5277 u109 109),Z771,Z771⟩,⟨Z1885,Z6376,Z1885,Z1885⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7433 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5337 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u46 46),(R Z6476 u104 104),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z3192 62),Z7535,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4876 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5552 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2216,(R (R Z6788 u80 80) u104 104),Z2216,Z2216⟩,⟨Z3505,(R Z7845 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z421 65),(R Z5052 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1404 28),Z5850,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2423,(R Z6940 u80 80),Z2423,Z2423⟩,Z3830⟩,⟨⟨Z603,(R (R (R Z5165 u20 20) u84 84) u109 109),Z603,Z603⟩,⟨(R u65 Z1694 65),(R Z6180 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2827 63),(R (R Z7195 u75 75) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4747 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5383,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u7 Z1996 7),Z6576,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,(R Z7673 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z296,(R (R Z4918 u20 20) u84 84),Z296,Z296⟩,⟨Z1217,Z5615,Z1217,Z1217⟩,⟨Z2248,Z6854,Z2248,Z2248⟩,Z3593⟩,⟨⟨Z477,(R (R Z5075 u20 20) u84 84),Z477,Z477⟩,⟨Z1464,Z5968,Z1464,Z1464⟩,⟨Z2481,Z7015,Z2481,Z2481⟩,Z3876⟩,⟨⟨Z654,Z5205,Z654,Z654⟩,⟨(R Z1791 u51 51),Z6248,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R Z2900 u64 64),(R Z7265 u75 75),(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5435 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R Z6656 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),(R Z4944 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z5723,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2272,Z6879,Z2272,Z2272⟩,Z3672⟩,⟨⟨Z503,(R (R (R Z5098 u20 20) u84 84) u117 117),Z503,Z503⟩,⟨Z1555,(R Z6036 u75 75),Z1555,Z1555⟩,⟨(R u115 Z2657 115),(R Z7050 u75 75),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3984⟩,⟨⟨(R u7 Z714 7),Z5240,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1830 36),(R Z6320 u80 80),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7299 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4819 u93 93),Z141,Z141⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5484 u109 109) u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨Z3443,(R Z7818 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4971 u93 93) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1351 28),(R Z5783 u117 117),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6899,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3739⟩,⟨⟨Z557,(R (R Z5124 u20 20) u84 84),Z557,Z557⟩,⟨(R u28 Z1612 28),(R Z6104 u75 75),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2723,Z7117,Z2723,Z2723⟩,Z4077⟩,⟨⟨Z777,(R (R Z5288 u109 109) u117 117),Z777,Z777⟩,⟨Z1895,Z6400,Z1895,Z1895⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7453 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4636 u109 109) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5343,Z864,Z864⟩,⟨(R (R Z1974 u104 104) u118 118),Z6492,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z3228 63),(R Z7607 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z268,(R Z4898 u117 117),Z268,Z268⟩,⟨(R u71 Z1171 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,Z3522⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1413 28),(R Z5894 u80 80),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2449 u109 109),Z6974,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3854⟩,⟨⟨Z615,(R (R (R Z5174 u20 20) u84 84) u117 117),Z615,Z615⟩,⟨(R Z1706 u113 113),(R Z6200 u75 75),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u63 Z2839 63),(R Z7224 u75 75),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4752 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z958 115),Z5415,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u71 Z2019 71),Z6592,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z7684,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R Z4923 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,(R Z5625 u109 109),Z1228,Z1228⟩,⟨Z2252,Z6859,Z2252,Z2252⟩,Z3610⟩,⟨⟨Z481,(R (R (R Z5080 u20 20) u84 84) u109 109),Z481,Z481⟩,⟨(R u62 Z1504 62),Z5984,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7021,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3880⟩,⟨⟨(R Z675 u46 46),Z5211,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1813 u100 100),Z6268,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),(R Z7271 u75 75),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5455,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6672,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7783,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),Z4950,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z5747 u117 117),Z1288,Z1288⟩,⟨Z2281,(R Z6886 u80 80),Z2281,Z2281⟩,Z3696⟩,⟨⟨Z518,(R (R (R Z5105 u20 20) u84 84) u93 93),Z518,Z518⟩,⟨(R u63 Z1566 63),Z6052,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u115 (R Z2661 u113 113) 115),Z7067,(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z4014⟩,⟨⟨(R u7 Z722 7),Z5258,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1834 36),(R Z6340 u80 80),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u121 Z2959 121),Z7334,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4852,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1132 7),(R Z5504 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u122 122),Z6744,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3452,(R Z7825 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z344 7),Z4981,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R Z5793 u109 109),Z1378,Z1378⟩,⟨(R u126 Z2388 126),(R Z6911 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3760⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6120,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2735,Z7127,Z2735,Z2735⟩,(R Z4108 u117 117)⟩,⟨⟨Z782,(R Z5307 u117 117),Z782,Z782⟩,⟨(R (R Z1921 u109 109) u117 117),Z6424,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z3048 121),(R Z7461 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z899 114),Z5350,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1981 7),Z6512,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7627,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4905 u20 20) u84 84),Z288,Z288⟩,⟨Z1182,(R Z5584 u93 93),Z1182,Z1182⟩,⟨(R Z2240 u75 75),Z6818,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3547⟩,⟨⟨Z456,(R (R Z5064 u20 20) u84 84),Z456,Z456⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5926,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6984,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3861⟩,⟨⟨Z623,(R (R (R Z5188 u20 20) u84 84) u117 117),Z623,Z623⟩,⟨(R u114 Z1744 114),(R (R Z6216 u75 75) u104 104),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u115 Z2858 115),(R Z7240 u75 75),(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R (R Z4177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4757 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5422 u93 93),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z6612 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3341,(R Z7707 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z315 7),Z4930,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),Z5636,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2256 36),(R Z6864 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3642⟩,⟨⟨Z485,(R (R Z5086 u20 20) u84 84),Z485,Z485⟩,⟨(R u62 Z1513 62),Z6004,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7028 u104 104),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3884⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5222 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1822 36),Z6284,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z7277 u75 75),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5462,Z1082,Z1082⟩,⟨(R Z2131 u109 109),(R Z6684 u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3390,Z7801,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),Z4956,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5754,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2290 u100 100),Z6890,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3712⟩,⟨⟨Z548,(R (R (R Z5112 u20 20) u84 84) u93 93),Z548,Z548⟩,⟨Z1585,Z6068,Z1585,Z1585⟩,⟨Z2666,(R Z7075 u80 80),Z2666,Z2666⟩,Z4042⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1838 36),Z6356,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7388 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z194,Z4861,Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5514 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z6760 u75 75),Z2189,Z2189⟩,⟨Z3472,Z7829,Z3472,Z3472⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4989,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5812 u117 117),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u126 Z2394 126),(R Z6917 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3803⟩,⟨⟨Z587,(R (R Z5150 u20 20) u84 84),Z587,Z587⟩,⟨Z1659,Z6140,Z1659,Z1659⟩,⟨(R Z2744 u61 61),Z7155,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z5316,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z6440,Z1925,Z1925⟩,⟨Z3071,(R (R Z7469 u80 80) u104 104),Z3071,Z3071⟩,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4590 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z5325,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z6464,Z1937,Z1937⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z7480 u80 80) u104 104),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4869,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5540 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6775,Z2207,Z2207⟩,⟨Z3500,(R Z7836 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z404 1),Z5027,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1398 28),(R (R Z5832 u109 109) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2407 63),(R Z6934 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3826⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨(R u1 Z1678 1),Z6168,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2787 62),Z7167,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4734,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u84 84),Z5379,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1992 7),Z6528,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,(R Z7668 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z293,(R (R (R Z4913 u20 20) u84 84) u109 109),Z293,Z293⟩,⟨(R Z1207 u20 20),Z5608,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2245,(R Z6834 u104 104),Z2245,Z2245⟩,Z3585⟩,⟨⟨Z472,(R (R Z5071 u20 20) u84 84),Z472,Z472⟩,⟨Z1458,Z5956,Z1458,Z1458⟩,⟨(R (R Z2475 u46 46) u64 64),Z7009,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3873⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5198,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u114 Z1758 114),(R Z6236 u80 80),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2888,(R (R Z7260 u75 75) u104 104),Z2888,Z2888⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4765 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5429 u93 93),Z1046,Z1046⟩,⟨(R u36 Z2047 36),Z6644,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3357,(R Z7723 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R Z4938 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5714,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2262 36),(R Z6874 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3661⟩,⟨⟨Z490,(R (R Z5093 u20 20) u84 84),Z490,Z490⟩,⟨(R u62 Z1520 62),Z6024,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u115 Z2647 115),(R Z7045 u75 75),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3976⟩,⟨⟨(R u7 Z707 7),(R Z5233 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1827 36),(R Z6304 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2941 57),(R Z7288 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4815 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5473 u109 109),Z1114,Z1114⟩,⟨Z2164,Z6708,Z2164,Z2164⟩,⟨Z3428,Z7812,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z337 7),(R Z4966 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1346 28),(R Z5770 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2306,(R Z6896 u104 104),Z2306,Z2306⟩,Z3735⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6092,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u114 Z2703 114),Z7107,(R u114 Z2703 114),(R u114 Z2703 114)⟩,(R Z4068 u93 93)⟩,⟨⟨Z773,Z5282,Z773,Z773⟩,⟨Z1888,Z6380,Z1888,Z1888⟩,⟨(R u57 Z3021 57),(R Z7436 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5338 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z6480,Z1957,Z1957⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z7557 u104 104),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z247,(R Z4885 u117 117),Z247,Z247⟩,⟨(R u71 Z1165 71),(R (R Z5555 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2217,(R Z6789 u80 80),Z2217,Z2217⟩,⟨Z3517,(R Z7846 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z422 65),Z5054,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1406 28),(R Z5869 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2432,(R (R Z6941 u80 80) u104 104),Z2432,Z2432⟩,Z3831⟩,⟨⟨Z605,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z605,Z605⟩,⟨(R u65 Z1698 65),(R Z6184 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2828,(R (R (R Z7197 u75 75) u80 80) u104 104),Z2828,Z2828⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4748,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z941 u20 20) u51 51),Z5388,(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R u7 Z1997 7),Z6580,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3323,(R Z7678 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z297,(R (R Z4919 u20 20) u84 84),Z297,Z297⟩,⟨Z1222,(R Z5617 u109 109),Z1222,Z1222⟩,⟨Z2249,Z6856,Z2249,Z2249⟩,Z3595⟩,⟨⟨Z478,(R (R Z5077 u20 20) u84 84),Z478,Z478⟩,⟨(R Z1469 u61 61),(R Z5972 u80 80),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7017 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3877⟩,⟨⟨Z655,Z5206,Z655,Z655⟩,⟨(R u115 Z1803 115),Z6252,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R Z2902 u64 64),(R Z7266 u75 75),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4777,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5436,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6660,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,(R Z7777 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z325 71),Z4945,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R Z5729 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z6881,Z2274,Z2274⟩,Z3675⟩,⟨⟨Z514,(R (R Z5099 u20 20) u84 84),Z514,Z514⟩,⟨(R u63 Z1557 63),Z6040,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u115 Z2658 115),Z7056,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3986⟩,⟨⟨(R u7 Z716 7),(R Z5243 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1831 36),(R Z6324 u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2954 121),(R Z7301 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4319⟩⟩,⟨⟨⟨Z152,(R Z4823 u93 93),Z152,Z152⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5485 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2177,Z6729,Z2177,Z2177⟩,⟨Z3445,Z7820,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4975 u93 93) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1353,(R Z5784 u117 117),Z1353,Z1353⟩,⟨(R (R Z2318 u46 46) u61 61),Z6900,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3754⟩,⟨⟨(R u28 Z558 28),(R (R Z5125 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1614,Z6108,Z1614,Z1614⟩,⟨Z2729,Z7120,Z2729,Z2729⟩,Z4080⟩,⟨⟨Z779,(R Z5290 u109 109),Z779,Z779⟩,⟨Z1897,Z6404,Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R Z7454 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4642 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z5344 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1975 u118 118),Z6497,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z3229 63),Z7608,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z269,(R Z4899 u117 117),Z269,Z269⟩,⟨(R u71 Z1172 71),(R (R Z5563 u93 93) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u75 75),(R Z6813 u104 104),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3525⟩,⟨⟨Z440,(R (R Z5060 u20 20) u84 84),Z440,Z440⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5898,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6976,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3858⟩,⟨⟨Z618,(R (R Z5175 u20 20) u84 84),Z618,Z618⟩,⟨Z1712,(R Z6204 u75 75),Z1712,Z1712⟩,⟨(R u63 Z2840 63),(R Z7227 u75 75),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4753 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z961 115),(R Z5418 u93 93),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u71 Z2021 71),Z6596,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,(R Z7700 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z306 7),Z4924,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R (R Z5628 u109 109) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2253 36),Z6860,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3611⟩,⟨⟨Z482,(R (R Z5081 u20 20) u84 84),Z482,Z482⟩,⟨(R u62 Z1507 62),Z5988,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u114 Z2602 114),(R Z7022 u104 104),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3881⟩,⟨⟨Z683,Z5215,Z683,Z683⟩,⟨(R u36 Z1819 36),Z6272,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7273 u75 75) u104 104),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4788,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5457,Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z6673 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z7793,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),(R Z4952 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1302 28),(R Z5748 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2284,Z6887,Z2284,Z2284⟩,Z3707⟩,⟨⟨Z519,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z519,Z519⟩,⟨(R u63 Z1568 63),Z6056,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u115 (R Z2662 u113 113) 115),(R Z7070 u80 80),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,(R Z4020 u109 109)⟩,⟨⟨(R u7 Z723 7),Z5261,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1835 36),(R Z6344 u80 80),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u121 Z2960 121),Z7366,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4856,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),Z5506,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),(R Z6748 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3469,(R Z7826 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z361 71),(R Z4983 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5794 u109 109),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u126 Z2390 126),(R (R Z6912 u75 75) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3762⟩,⟨⟨Z564,(R (R Z5145 u20 20) u84 84),Z564,Z564⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6124,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2738,Z7145,Z2738,Z2738⟩,Z4114⟩,⟨⟨Z783,(R Z5308 u117 117),Z783,Z783⟩,⟨(R (R Z1922 u109 109) u117 117),Z6428,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 (R u115 Z3058 115) 121),(R (R Z7463 u80 80) u104 104),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩,(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4712 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z5369 u117 117),Z907,Z907⟩,⟨(R u7 Z1984 7),(R Z6513 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7636,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4906 u20 20) u84 84),Z289,Z289⟩,⟨Z1197,Z5598,Z1197,Z1197⟩,⟨(R Z2241 u75 75),Z6821,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3550⟩,⟨⟨Z459,(R (R (R Z5065 u20 20) u84 84) u109 109),Z459,Z459⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5930,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2454,Z6985,Z2454,Z2454⟩,Z3862⟩,⟨⟨Z625,(R (R Z5190 u20 20) u84 84),Z625,Z625⟩,⟨(R u114 Z1746 114),(R Z6220 u75 75),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7241 u75 75),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4758 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R Z5423 u93 93) u109 109),Z1027,Z1027⟩,⟨(R u36 Z2035 36),Z6620,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3351,Z7708,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z316 7),(R Z4933 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u84 84),(R Z5647 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u36 Z2257 36),Z6865,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3645⟩,⟨⟨Z486,(R (R (R Z5088 u20 20) u84 84) u93 93),Z486,Z486⟩,⟨(R u62 Z1515 62),Z6008,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7030 u104 104),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3885⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5225 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1823 36),Z6288,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u57 Z2935 57),(R (R Z7278 u75 75) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,Z5464,Z1102,Z1102⟩,⟨(R Z2157 u46 46),(R Z6688 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3422,Z7802,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z333 71),(R Z4958 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5757 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2291,Z6892,Z2291,Z2291⟩,Z3713⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6072,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u36 Z2683 36),(R Z7076 u80 80),(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5273 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z6360,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7392,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z6761 u75 75),Z2198,Z2198⟩,⟨Z3473,Z7830,Z3473,Z3473⟩⟩,⟨⟨Z387,(R Z5008 u117 117),Z387,Z387⟩,⟨(R (R Z1392 u75 75) u92 92),Z5814,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2396 u109 109),Z6920,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3806⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨(R u1 Z1663 1),Z6144,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2774 62),Z7157,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z5317,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,Z6444,Z1927,Z1927⟩,⟨(R u28 Z3080 28),(R Z7470 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4592 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5327 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),Z6468,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z3121 u92 92) u122 122),(R (R Z7482 u80 80) u104 104),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4872 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5549 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z6785 u80 80),Z2210,Z2210⟩,⟨Z3501,(R Z7843 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5032 u109 109) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1400 28),(R (R Z5833 u109 109) u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u63 Z2413 63),(R Z6938 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3827⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5162 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),(R Z6172 u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2792 62),(R (R Z7193 u75 75) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4737 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5380,Z917,Z917⟩,⟨(R u7 Z1993 7),Z6532,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3320,Z7669,Z3320,Z3320⟩⟩,⟨⟨Z294,(R (R Z4914 u20 20) u84 84),Z294,Z294⟩,⟨Z1210,Z5610,Z1210,Z1210⟩,⟨Z2246,Z6849,Z2246,Z2246⟩,Z3589⟩,⟨⟨Z473,(R (R Z5073 u20 20) u84 84),Z473,Z473⟩,⟨Z1459,Z5960,Z1459,Z1459⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7011 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3874⟩,⟨⟨Z652,Z5201,Z652,Z652⟩,⟨(R Z1760 u100 100),Z6240,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2897,(R Z7261 u75 75),Z2897,Z2897⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4766 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,Z5432,Z1047,Z1047⟩,⟨Z2054,Z6648,Z2054,Z2054⟩,⟨Z3372,(R Z7726 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),Z4939,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),Z5715,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2269,(R Z6876 u104 104),Z2269,Z2269⟩,Z3663⟩,⟨⟨Z491,(R (R (R Z5094 u20 20) u84 84) u109 109),Z491,Z491⟩,⟨Z1553,Z6028,Z1553,Z1553⟩,⟨(R u115 Z2649 115),(R Z7046 u75 75),(R u115 Z2649 115),(R u115 Z2649 115)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),Z5236,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1828 36),(R Z6308 u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u57 Z2945 57),(R Z7289 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4816 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),Z5479,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2167,Z6712,Z2167,Z2167⟩,⟨Z3430,Z7813,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z338 7),(R Z4968 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1347 28),Z5771,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z6897,Z2310,Z2310⟩,Z3737⟩,⟨⟨Z555,(R (R Z5120 u20 20) u84 84),Z555,Z555⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨Z2720,Z7111,Z2720,Z2720⟩,Z4069⟩,⟨⟨Z774,Z5283,Z774,Z774⟩,⟨Z1893,(R Z6384 u104 104),Z1893,Z1893⟩,⟨(R u57 Z3022 57),(R Z7440 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4624 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z5341,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,Z6484,Z1968,Z1968⟩,⟨(R u126 Z3198 126),Z7601,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z259,Z4886,Z259,Z259⟩,⟨(R u71 Z1167 71),(R Z5557 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2220,(R Z6791 u80 80),Z2220,Z2220⟩,⟨Z3519,Z7849,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5057 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1407 28),Z5878,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2434,(R Z6942 u80 80),Z2434,Z2434⟩,Z3833⟩,⟨⟨Z606,(R (R (R Z5169 u20 20) u84 84) u109 109),Z606,Z606⟩,⟨(R u65 Z1700 65),(R Z6188 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2829,(R (R Z7198 u75 75) u80 80),Z2829,Z2829⟩,(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z5401,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u71 Z2016 71),(R Z6584 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,(R Z7681 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z298,Z4921,Z298,Z298⟩,⟨Z1223,Z5618,Z1223,Z1223⟩,⟨(R u36 Z2250 36),Z6857,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3596⟩,⟨⟨Z479,(R (R Z5078 u20 20) u84 84),Z479,Z479⟩,⟨(R Z1470 u61 61),Z5976,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7018,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3878⟩,⟨⟨Z657,(R Z5208 u93 93),Z657,Z657⟩,⟨(R u115 Z1805 115),Z6260,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R Z2904 u64 64),(R (R Z7267 u75 75) u104 104),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4780 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5439 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z6664,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R Z4948 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5734 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2275,(R Z6884 u75 75),Z2275,Z2275⟩,Z3677⟩,⟨⟨Z515,(R (R Z5100 u20 20) u84 84),Z515,Z515⟩,⟨Z1558,(R Z6044 u80 80),Z1558,Z1558⟩,⟨(R u115 Z2659 115),Z7062,(R u115 Z2659 115),(R u115 Z2659 115)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u7 Z719 7),Z5244,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1832 36),(R Z6328 u80 80),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u121 Z2956 121),(R (R Z7302 u80 80) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4328⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4824 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5492,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2180,(R Z6731 u75 75),Z2180,Z2180⟩,⟨Z3446,(R Z7823 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z342 7),(R Z4976 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5786,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6909 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1623 28),(R Z6112 u80 80),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2731,Z7121,Z2731,Z2731⟩,(R Z4092 u109 109)⟩,⟨⟨Z780,(R Z5294 u117 117),Z780,Z780⟩,⟨Z1898,Z6408,Z1898,Z1898⟩,⟨(R u121 (R u115 Z3046 115) 121),(R (R Z7456 u80 80) u104 104),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩,(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4644 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5345,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6500,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z3230 63),Z7615,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z270,Z4901,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5570 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u75 75),Z6814,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3531⟩,⟨⟨Z452,(R (R Z5062 u20 20) u84 84),Z452,Z452⟩,⟨(R u28 Z1417 28),Z5906,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6977 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3859⟩,⟨⟨Z620,(R (R Z5176 u20 20) u84 84),Z620,Z620⟩,⟨(R u36 Z1723 36),(R Z6208 u75 75),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2848 u51 51),(R Z7231 u75 75),(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z5420 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z6600,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,Z7701,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z309 7),Z4927,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1230 u84 84),(R Z5629 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,Z6861,Z2254,Z2254⟩,Z3613⟩,⟨⟨Z483,(R (R (R Z5084 u20 20) u84 84) u117 117),Z483,Z483⟩,⟨(R u62 Z1509 62),Z5996,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7025,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3882⟩,⟨⟨Z696,Z5219,Z696,Z696⟩,⟨(R u36 Z1820 36),(R Z6276 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7274 u75 75),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4790,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1078,(R Z5460 u117 117),Z1078,Z1078⟩,⟨(R u121 Z2123 121),(R Z6676 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z7798 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),Z4953,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,Z5750,Z1322,Z1322⟩,⟨Z2287,Z6888,Z2287,Z2287⟩,Z3708⟩,⟨⟨Z546,(R (R (R Z5108 u20 20) u84 84) u93 93),Z546,Z546⟩,⟨Z1574,Z6057,Z1574,Z1574⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7073 u80 80),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z4024⟩,⟨⟨(R u7 Z725 7),(R Z5264 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1836 36),(R Z6348 u80 80),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2963 121),(R Z7378 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4859,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R Z5511 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2187 u122 122),(R (R Z6749 u75 75) u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3470,Z7827,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z363 71),Z4984,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u92 92),Z5800,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2391 126),(R Z6913 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3763⟩,⟨⟨(R u28 Z565 28),(R (R Z5146 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6128,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2740 u61 61),Z7149,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4116⟩,⟨⟨Z784,Z5310,Z784,Z784⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6432 u104 104),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7464 u80 80),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z908 114),Z5370,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u7 Z1986 7),(R Z6516 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7639,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z290,(R (R (R Z4907 u20 20) u84 84) u93 93),Z290,Z290⟩,⟨(R Z1203 u20 20),(R Z5604 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,Z6827,Z2242,Z2242⟩,Z3551⟩,⟨⟨Z467,(R (R Z5066 u20 20) u84 84),Z467,Z467⟩,⟨Z1449,(R Z5934 u104 104),Z1449,Z1449⟩,⟨Z2461,(R Z6987 u104 104),Z2461,Z2461⟩,Z3863⟩,⟨⟨(R Z646 u93 93),(R Z5194 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u114 Z1755 114),(R Z6224 u75 75),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2878,(R (R Z7243 u75 75) u104 104),Z2878,Z2878⟩,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4759 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5424 u93 93),Z1032,Z1032⟩,⟨(R u36 Z2041 36),Z6628,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3352,(R Z7713 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),Z4934,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5648 u117 117),Z1235,Z1235⟩,⟨(R u36 Z2259 36),Z6866,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3647⟩,⟨⟨Z487,(R (R Z5089 u20 20) u84 84),Z487,Z487⟩,⟨(R u62 Z1516 62),(R Z6012 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7033,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3886⟩,⟨⟨(R Z703 u94 94),(R (R Z5227 u93 93) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1824 36),Z6292,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u57 Z2936 57),(R (R Z7283 u75 75) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5465 u109 109),Z1103,Z1103⟩,⟨(R Z2159 u46 46),Z6692,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3424,(R Z7808 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z334,Z4959,Z334,Z334⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5758,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2292 u100 100),Z6893,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3716⟩,⟨⟨Z551,(R (R Z5116 u20 20) u84 84),Z551,Z551⟩,⟨(R (R Z1602 u93 93) u127 127),Z6076,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u115 (R u114 Z2693 114) 115),(R (R Z7077 u80 80) u104 104),(R u115 (R u114 Z2693 114) 115),(R u115 (R u114 Z2693 114) 115)⟩,Z4056⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5274,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1876,Z6368,Z1876,Z1876⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7423 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4865,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5518 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,(R Z6762 u75 75),Z2200,Z2200⟩,⟨Z3488,Z7831,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z389 1),Z5010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u75 75),(R (R Z5819 u109 109) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,Z3820⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R (R Z5154 u20 20) u84 84),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u1 Z1666 1),Z6148,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2780 62),(R Z7163 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5319 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6448,Z1928,Z1928⟩,⟨(R u28 Z3091 28),(R Z7471 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4576 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34698 ok34698)
