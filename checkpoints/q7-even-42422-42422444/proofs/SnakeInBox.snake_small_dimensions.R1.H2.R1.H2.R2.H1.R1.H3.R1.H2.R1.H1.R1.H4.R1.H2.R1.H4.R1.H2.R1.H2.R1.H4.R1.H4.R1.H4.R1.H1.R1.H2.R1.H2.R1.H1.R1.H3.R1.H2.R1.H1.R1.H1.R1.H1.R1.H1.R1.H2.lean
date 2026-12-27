import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s43409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 125358687682646) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1044957169273520148) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 999907976310145094) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 12214951990) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 122053643321438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 972886381498515482) (lf 114912724082885) (lf 114912724082885)) (lf 62129856716849)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1044946173351772168) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 118760543928356) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 50031738740763) (lf 9371999930721760002100) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532077) (lf 7674701295563557027852) (lf 1532077) (lf 1532077)) (node (lf 53332690034775) (lf 7453340386469849055280) (lf 53332690034775) (lf 53332690034775)) (lf 3506491))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 972870988067061782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13208364209366475784230)) (node (node (lf 7526974222789667537028) (lf 14630469643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 7453178234893030866952) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 7453277327278972731424) (lf 7449731143) (lf 7449731143)) (lf 974931)) (node (node (lf 10182836931262867980292) (lf 112161460944936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 7305577262904345001996) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 7305703377987562766374) (lf 118761551708356) (lf 118761551708356)) (lf 3277079)) (node (node (lf 18143888236557) (lf 9371927874227233570870) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 972891878117212172) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658223678075989245982) (lf 972891880533131312) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 792710508083281932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 180325276237832) (lf 1044946174291296278) (lf 180325276237832) (lf 180325276237832)) (lf 131957033582820)) (node (node (lf 1695889) (lf 15436177510) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 7305658325498614562824) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 891800694532128800) (lf 62128917192781) (lf 62128917192781)) (lf 7986798679)) (node (node (lf 7822230220957683957892) (lf 112161729380396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 7453178237092054122508) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 972888581327110182) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 2214846491) (lf 123157785346106) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 6272613642368306118676) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1044943977952362558) (lf 1843297) (lf 1843297)) (lf 3473749))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 936845487368699952) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314800843) (lf 7453232287984164061210) (lf 129207314800843) (lf 129207314800843)) (lf 129207784521898)) (node (node (lf 5436088337) (lf 7527082315773431414812) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 7674701293364533772296) (lf 3288703017) (lf 3288703017)) (node (lf 8855446076609906966672) (lf 909820588183601188) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162371)) (node (node (lf 14563860617) (lf 8855355988668131672116) (lf 14563860617) (lf 14563860617)) (node (lf 34638576050203) (lf 127552744357900) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 7453367404769078444074) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 6509830161) (lf 126457528238156) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 7674701299961603538964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 972886384317087812) (lf 6913040483) (lf 6913040483)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 9372026971011221946454) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839618) (lf 7453178242589612261398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604253569890156580) (lf 999917878088810570) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 42334217805837) (lf 1035940073810214988) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 7453115184498247565320) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260804) (lf 1044946174559731738) (lf 114362968260804) (lf 114362968260804)) (lf 202317723467824)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 999917873659625480) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 118760812396580) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 85232590957989897477251082) (lf 8043618185729653817398) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1417373) (lf 855760902396821516) (lf 1417373) (lf 1417373)) (node (lf 53332690001951) (lf 7453367408067613327408) (lf 53332690001951) (lf 53332690001951)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 128658162139236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 7305766419586253045782) (lf 127008023109831) (lf 127008023109831)) (lf 128108608643239)) (node (node (lf 139275) (lf 15033491552) (lf 139275) (lf 139275)) (node (lf 1351106279510458380) (lf 7231844327605877866504) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 7674701306558673305632) (lf 14966989007) (lf 14966989007)) (lf 679987)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 8191020978444014092300) (lf 1482805) (lf 1482805)) (node (lf 118761551593620) (lf 792724801264680998) (lf 118761551593620) (lf 118761551593620)) (lf 3195163)) (node (node (lf 1279039888305635340) (lf 9371972910223507357750) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551833775) (lf 7453160227091591118868) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025162959) (lf 127555160883248) (lf 123710025162959) (lf 123710025162959)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 76973666582540) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 6125039693076896153626) (lf 58829979623499) (lf 58829979623499)) (lf 131957033566376)) (node (node (lf 1695879) (lf 16107044871) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 7453250292487068925960) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 1044946174962384928) (lf 62128917192721) (lf 62128917192721)) (lf 2089087)) (node (node (lf 10256777044239291965446) (lf 119858310889516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 6272613637970259607564) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176198) (lf 7010555475006696325162) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162407)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 7305631310497920057364) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 8191264200311683235902) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 11275395112) (lf 92918464454789) (lf 92918464454789)) (node (lf 127555161366694) (lf 999903578733396030) (lf 127555161366694) (lf 127555161366694)) (node (lf 8634058124478226456714) (lf 7453277323980437848090) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856929871)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 7583703081) (lf 855758703373565960) (lf 7583703081) (lf 7583703081)) (node (lf 5839167571) (lf 891809487940616228) (lf 5839167571) (lf 5839167571)) (lf 3252619)) (node (node (lf 14563942537) (lf 116560312827956) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814563866) (lf 7010528436916257636364) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 7453376411968333201450) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337)) (node (node (lf 123705863938193) (lf 117661971955796) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128323) (lf 7453367392674450538516) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 972888583340376132) (lf 6913024067) (lf 6913024067)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 126458467762266) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 7010483406417541988374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15571132642) (lf 999917878491463760) (lf 15571132642) (lf 15571132642))) (node (node (lf 81000834017453136196747268) (lf 14228185172) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167022243) (lf 7453151213295266594824) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 127557845598234) (lf 1695823) (lf 1695823)) (lf 132506722107568)) (node (node (lf 12013756563) (lf 94569274638376) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 5682263784414951669772) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685304900) (lf 118761215098916) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3326223)) (node (node (lf 120409073868947) (lf 112162400469046) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 7453376395475658784780) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 7674737344151785357360) (lf 69825364451415) (lf 69825364451415)) (lf 3457347))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 131956831289446) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575865442438) (lf 8191210135125922136086) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 127558852821158)) (node (node (lf 253963) (lf 15301927012) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 972865489569316872) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480378728646) (lf 7453367399271520305184) (lf 999913480378728646) (lf 999913480378728646)) (lf 1728691)) (node (node (lf 10537312389) (lf 126455112319016) (lf 10537312389) (lf 10537312389)) (node (lf 11363716796102272647188) (lf 7453160222693544607756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104422856248672278) (lf 7674701309857208188966) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391773)) (node (node (lf 88521223397517) (lf 139650191573046) (lf 88521223397517) (lf 88521223397517)) (node (lf 139650796011694) (lf 6272586620770541846548) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699612375) (lf 972885284402790462) (lf 140202699612375) (lf 140202699612375)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 891797396467007514) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385855918090) (lf 7231844337501482516506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1630363545429098570)) (node (node (lf 1140957193) (lf 17046757502) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 7453277314084833198088) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 127557845647392) (lf 132506252353743) (lf 132506252353743)) (lf 1720444884563640382)) (node (node (lf 14429905047) (lf 126455380754476) (lf 14429905047) (lf 14429905047)) (node (lf 104465886920854) (lf 7305631306099873546252) (lf 104465886920854) (lf 104465886920854)) (node (lf 999917328870719638) (lf 1044931881982099498) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309863)) (node (node (lf 6375596055) (lf 8634031101774372962380) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 909808493555646484) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 8191291221909447508030) (lf 123710025113761) (lf 123710025113761)) (lf 3359067))) (node (node (node (lf 1138699) (lf 11543863340) (lf 1138699) (lf 1138699)) (node (lf 127555161366664) (lf 999907976779907142) (lf 127555161366664) (lf 127555161366664)) (node (lf 44535388921925) (lf 7453340374375221149722) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574799)) (node (node (lf 14026940553) (lf 112160655638556) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1044942874816839688) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 127555160375332) (lf 6107619411) (lf 6107619411)) (lf 3482023)) (node (node (lf 118757994446984) (lf 8412697181293080428596) (lf 118757994446984) (lf 118757994446984)) (node (lf 12819325083) (lf 1044928581433901068) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 7674755355251759988778) (lf 122610245001371) (lf 122610245001371)) (lf 3522869)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 7674755343157132083220) (lf 6778691653) (lf 6778691653)) (node (lf 15369789635) (lf 127557845942340) (lf 15369789635) (lf 15369789635)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 139652607492186) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 118757322424342) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 122060287098974) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 14362435670) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 7010438362724686807048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 7453232291282698944544) (lf 5302214727) (lf 5302214727)) (lf 958563)) (node (node (lf 46732801122323) (lf 9371765736944066543656) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 6272559594774731063308) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 127558247759908) (lf 119311307530437) (lf 119311307530437)) (lf 3293461)) (node (node (lf 8043618171440365453450) (lf 9371900852629469298742) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 972888579582279692) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 7674755358550294872112) (lf 69825364418591) (lf 69825364418591)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 139654083887216) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436399625) (lf 7453376400973216923670) (lf 5436399625) (lf 5436399625)) (lf 132506789404901)) (node (node (lf 81605370723245044590002182) (lf 1080990363735162982) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 909801896485879816) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 7453376406470775062560) (lf 7583965263) (lf 7583965263)) (lf 958517)) (node (node (lf 14295408773) (lf 8412526040109193527340) (lf 14295408773) (lf 14295408773)) (node (lf 4228309031) (lf 6272586616372495335436) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748167) (lf 7674728331454972461094) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 88521223348365) (lf 116560715481146) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 7453178241490100633620) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465621479638) (lf 7453376422963449479230) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227987))) (node (node (node (lf 319495) (lf 1138695) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 999892583617118250) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 855768595756777498) (lf 129206509478091) (lf 129206509478091)) (lf 129207851638955)) (node (node (lf 2214731785) (lf 7527046286976412385308) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 1044931879700398088) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 127554489204772) (lf 132506252353681) (lf 132506252353681)) (lf 2089150)) (node (node (lf 10134659209) (lf 100067638165556) (lf 10134659209) (lf 10134659209)) (node (lf 450601) (lf 855760899175383052) (lf 450601) (lf 450601)) (node (lf 15101272277) (lf 972881984525680682) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 6509830175) (lf 8412724216084984234060) (lf 6509830175) (lf 6509830175)) (node (lf 14161600707) (lf 7453277320681902964756) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 127557845893182) (lf 123709957996704) (lf 123709957996704)) (lf 3490139))) (node (node (node (lf 614411) (lf 12080734260) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 118761215402064) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 7453367395972985421850) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252833928) (lf 119857237147676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 891787500392595464) (lf 132503030833297) (lf 132503030833297)) (node (lf 102157552558725185994768402) (lf 127556100014116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227913)) (node (node (lf 50029859676187) (lf 125356405981236) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276699) (lf 972874285930905612) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 999917875941326890) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 1044949472692011028) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 972891882009526342) (lf 15504007331) (lf 15504007331)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 1017911383730471075) (lf 126458199326806) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 117111747289221) (lf 127553281835028) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 127556637278278) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 1053944576715079738) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 5460866824533992112136) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082829) (lf 1044943975536443418) (lf 114912724082829) (lf 114912724082829)) (lf 202317723713616)) (node (node (lf 10134659219) (lf 128653330300956) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 909801898902110216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 999907975236206628) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 50031738707987) (lf 131953475846196) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532061) (lf 972881982512414732) (lf 1532061) (lf 1532061)) (node (lf 53332690034767) (lf 972881984928333872) (lf 53332690034767) (lf 53332690034767)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 9372026976508780085344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 7453277321781414592534) (lf 118211393151171) (lf 118211393151171)) (lf 13208400238163494748198)) (node (node (lf 7527046280383705464964) (lf 14630871130) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 972862191034384392) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 972874287273082912) (lf 7449862223) (lf 7449862223)) (lf 974899)) (node (node (lf 10182981046450943836164) (lf 8265096200508301541416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 7453151215494289850380) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 7453277330577507614758) (lf 118761551708308) (lf 118761551708308)) (lf 3293463)) (node (node (lf 15944730714125) (lf 123157516910646) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 999917873928060940) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195735) (lf 1044949474571059248) (lf 123710025195735) (lf 123710025195735)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 909804098395127820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 180325276221448) (lf 999917874599149590) (lf 180325276221448) (lf 180325276221448)) (lf 1080992019110461608)) (node (node (lf 1433739) (lf 1144040758518464614) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 7453232278088559411208) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 7674755349754201849888) (lf 7584096337) (lf 7584096337)) (lf 7986798647)) (node (node (lf 1237015) (lf 8412670155297269645356) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 972862191302819852) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 1044946175365038118) (lf 122609976631495) (lf 122609976631495)) (lf 3195173)) (node (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 6493974571253223391252) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 891817187206545470) (lf 53332689952801) (lf 53332689952801)) (lf 3490133))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 118759067918384) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314768067) (lf 972868789312208922) (lf 129207314768067) (lf 129207314768067)) (lf 129207784521898)) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 972881982243979272) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670224) (lf 118758664650788) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3187075)) (node (node (lf 10805747849) (lf 112162266251316) (lf 10805747849) (lf 10805747849)) (node (lf 32439015923739) (lf 7305658327697637818380) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 7674728333653995716650) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 10625756950164884652048) (lf 128656551526476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 972881983049285652) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1044943978355015748) (lf 7181475939) (lf 7181475939)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 7674539171474529533974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603345245796859940) (lf 127557845991498) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 80999653353768227677749252) (lf 13691314252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 972854494452875272) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260748) (lf 972891879056736282) (lf 114362968260748) (lf 114362968260748)) (lf 132506789224625)) (node (node (lf 10403111059) (lf 7527046293573482151976) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 127557845450760) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 999910174259494948) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 85232590957989897410068490) (lf 8264979114614571089974) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102266662387868) (lf 7453367388276404027404) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825498701903) (lf 7674728336952530599984) (lf 69825498701903) (lf 69825498701903)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 131956697071716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 7453340372176197894166) (lf 963883583311200390) (lf 963883583311200390)) (lf 128108608413863)) (node (node (lf 253969) (lf 15033524320) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 7305631303900850290696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 972881983854592032) (lf 13893198023) (lf 13893198023)) (lf 13651122103079349665842)) (node (node (lf 14295408787) (lf 119858042454056) (lf 14295408787) (lf 14295408787)) (node (lf 3557187621) (lf 1044916486805815308) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 7231979452087373643814) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 1279038238836817932) (lf 126456051843126) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844192430) (lf 972859992816402452) (lf 105015844192430) (lf 105015844192430)) (node (lf 140202833862871) (lf 7305793463174249873470) (lf 140202833862871) (lf 140202833862871)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 936831193717538838) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 6272613645666841002010) (lf 58829979639883) (lf 58829979639883)) (lf 1925227)) (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1044928581165465608) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 909815093041643552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 69826975227999)) (node (node (lf 84023517546408279781031942) (lf 8634085127377715462188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465887019174) (lf 6493974566855176880140) (lf 104465887019174) (lf 104465887019174)) (node (lf 999917878962176150) (lf 7305703380186586021930) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211559)) (node (node (lf 4228112411) (lf 131953878499386) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 7453205263087864905748) (lf 6644359235) (lf 6644359235)) (node (lf 193520556703776) (lf 1044946176975650878) (lf 193520556703776) (lf 193520556703776)) (lf 3424599))) (node (node (node (lf 11342520453) (lf 11274616843) (lf 11342520453) (lf 11342520453)) (node (lf 1044931881915957384) (lf 127556100464702) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8634058123378647646346) (lf 972874286870429722) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856929839)) (node (node (lf 14026940557) (lf 7822239228152575868956) (lf 14026940557) (lf 14026940557)) (node (lf 7583703057) (lf 7453367386077380771848) (lf 7583703057) (lf 7583703057)) (node (lf 6107603027) (lf 909823886718533668) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 87970997764232) (lf 8412679166894570913844) (lf 87970997764232) (lf 87970997764232)) (node (lf 1414162721943142426) (lf 7305676342096147333132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 972886382572257322) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 15100813457) (lf 8265123246295321624660) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021443) (lf 7453376399873705295892) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024035) (lf 1044946177378304068) (lf 6913024035) (lf 6913024035)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 128657491050586) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839556) (lf 7453205264187376533526) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718603460) (lf 127557846040656) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 112709673787525) (lf 14227767307) (lf 112709673787525) (lf 112709673787525)) (node (lf 6862972516324592599178) (lf 972858892499451912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 909815090625413152) (lf 5436465223) (lf 5436465223)) (lf 16174940336)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 5903624713299868942348) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685304852) (lf 999913472794427428) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3178773)) (node (node (lf 837755303000948874) (lf 8043735279319965663286) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228341791) (lf 972886380558991372) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938719) (lf 972886382974910512) (lf 52232909938719) (lf 52232909938719)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 139653412798566) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1044939577221431318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1044962122311188646)) (node (node (lf 385055) (lf 15301640203) (lf 385055) (lf 385055)) (node (lf 11611234445) (lf 8191075019440519381000) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 7674728328156437577760) (lf 1712209) (lf 1712209)) (lf 15168323762)) (node (node (lf 12147990677) (lf 128654135607336) (lf 12147990677) (lf 12147990677)) (node (lf 12148170901) (lf 972859992279531532) (lf 12148170901) (lf 12148170901)) (node (lf 12618104419007622332438) (lf 1044939578295173158) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440925)) (node (node (lf 10805813403) (lf 112162668904506) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196298414) (lf 7010456383720266088468) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612367) (lf 8191237178713918963774) (lf 140202699612367) (lf 140202699612367)) (lf 3457357))) (node (node (node (lf 882786900221427845) (lf 3473791) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786663433) (lf 792721503199559712) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 7305631313796454940698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630363545429098538)) (node (node (lf 2214731789) (lf 17046790270) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 7674638242969750470664) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 127554087141408) (lf 132506252353741) (lf 132506252353741)) (lf 1720444884563509310)) (node (node (lf 118209782145171) (lf 128654404042796) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 7453205258689818394636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 7231979454286396899370) (lf 123709622509781) (lf 123709622509781)) (lf 3326247)) (node (node (lf 6375858207) (lf 116561923440716) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7453232284685629177876) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 1044949475510583358) (lf 123709622460577) (lf 123709622460577)) (lf 3391835))) (node (node (node (lf 106507) (lf 12080021511) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 108859503788102) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 972881983451938842) (lf 44535388921869) (lf 44535388921869)) (lf 69826572574767)) (node (node (lf 11879587985) (lf 8265096193911231774748) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 7453376393276635529224) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839151171) (lf 882809985133166628) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 118757994430600) (lf 119858847760436) (lf 118757994430600) (lf 118757994430600)) (node (lf 12550824107) (lf 7010555458514021908492) (lf 12550824107) (lf 12550824107)) (node (lf 120410684874907) (lf 972888581595545642) (lf 120410684874907) (lf 120410684874907)) (lf 3211577)) (node (node (lf 2885984291) (lf 8634112170965712289876) (lf 2885984291) (lf 2885984291)) (node (lf 5704818693) (lf 909808495971876884) (lf 5704818693) (lf 5704818693)) (node (lf 15369789603) (lf 127556503060548) (lf 15369789603) (lf 15369789603)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 125359358771296) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6912925767) (lf 7453232285785140805654) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 15571026030) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 1035947770391609434) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 7453160220494521352200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 972868789714862112) (lf 6375989323) (lf 6375989323)) (lf 958547)) (node (node (lf 29139004465157) (lf 8264979106917989695528) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 6493920523659648335884) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 15570157604) (lf 119311307530389) (lf 119311307530389)) (lf 3162391)) (node (node (lf 981886983751221386) (lf 117659958689846) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341855) (lf 8191264172823892541452) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 972888581998198832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 909801899371872264) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436383241) (lf 8191246163922941165590) (lf 5436383241) (lf 5436383241)) (lf 128108608659625)) (node (node (lf 1187979) (lf 15435874311) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 118756382900232) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 7674737335355692335136) (lf 62128917192783) (lf 62128917192783)) (lf 8523800679)) (node (node (lf 14295670933) (lf 98967589650476) (lf 14295670933) (lf 14295670933)) (node (lf 4228309015) (lf 7010456379322219577356) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748119) (lf 8191246172719034187814) (lf 119311441748119) (lf 119311441748119)) (lf 3211553)) (node (node (lf 10805813389) (lf 9371900854828492554298) (lf 10805813389) (lf 10805813389)) (node (lf 401441) (lf 972862191839690772) (lf 401441) (lf 401441)) (node (lf 1144037465621479630) (lf 7674737351848366751806) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375445))) (node (node (node (lf 581639) (lf 756690508633669660) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 93466340999210) (lf 2751766537) (lf 2751766537)) (node (lf 120410282221763) (lf 909811792090529818) (lf 120410282221763) (lf 120410282221763)) (lf 15772434634)) (node (node (lf 3288473609) (lf 7822194192156302082076) (lf 3288473609) (lf 3288473609)) (node (lf 855780697969082534) (lf 7231979435594699227144) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1080987069898670284) (lf 855777391849848868) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114579134)) (node (node (lf 14563860629) (lf 8264979113515059462196) (lf 14563860629) (lf 14563860629)) (node (lf 434217) (lf 891789696731217932) (lf 434217) (lf 434217)) (node (lf 123159866687700) (lf 1044939578563608618) (lf 123159866687700) (lf 123159866687700)) (lf 3260715)) (node (node (lf 2214830097) (lf 8634085144969901506636) (lf 2214830097) (lf 2214830097)) (node (lf 15235342531) (lf 972874286467776532) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 118760007385150) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162463))) (node (node (node (lf 1155211) (lf 12214255623) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 999913474338046032) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 7674728324857902694426) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 110621361578709332299202606)) (node (node (lf 1204243) (lf 8634085118581622439964) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 7674755336560062316552) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 104460987121700) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 32437539397651) (lf 9371972909123995729972) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 1044931879968833548) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 127557845729322) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 12013854883) (lf 139652204838996) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 999917874464931860) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 1044949476047454278) (lf 15772442819) (lf 15772442819)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 128657222615126) (lf 55528088969251) (lf 55528088969251)) (node (lf 125907840311429) (lf 5903651740395191353366) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603345245797105732) (lf 972891882277961802) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 24740957921293) (lf 12483354682) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204361732267) (lf 5682227753418909384712) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 7674755346455666966554) (lf 112713566560397) (lf 112713566560397)) (lf 202317723713584)) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 972891877848776712) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 108859033698340) (lf 14430134467) (lf 14430134467)) (lf 3293453)) (node (node (lf 85231410240267290920763402) (lf 139650057355316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482925) (lf 8191210129628363997196) (lf 1482925) (lf 1482925)) (node (lf 69825498701915) (lf 855780693606121520) (lf 69825498701915) (lf 69825498701915)) (lf 3277119))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 139653010145376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 972874286601994262) (lf 127007486173379) (lf 127007486173379)) (lf 13208400242012120989734)) (node (node (lf 7527046286980976582794) (lf 1026943869671735392) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 720650709586149384) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 7231979448788838760480) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 10182981059645083369476) (lf 116559507521576) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 7674512144379207122956) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 972874287675736102) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326231)) (node (node (lf 18143888187405) (lf 8634103147273783115830) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 127557845483532) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195727) (lf 999917876343980080) (lf 123710025195727) (lf 123710025195727)) (lf 3490121))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447494) (lf 936825696159399948) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 127557845565462) (lf 1663051) (lf 1663051)) (lf 128108541542568)) (node (node (lf 1695883) (lf 15704580202) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 972868788104249352) (lf 4228243499) (lf 4228243499)) (node (lf 6510223377) (lf 972888580924456992) (lf 6510223377) (lf 6510223377)) (lf 7986667575)) (node (node (lf 10256632915856606773254) (lf 116559775957036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 720652908609404940) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 909818391576526886) (lf 118211661586583) (lf 118211661586583)) (lf 3227941)) (node (node (lf 4228128799) (lf 9371972912422530613306) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 7010483405318030360596) (lf 5570601027) (lf 5570601027)) (node (lf 193520556818512) (lf 7674755366246876266558) (lf 193520556818512) (lf 193520556818512)) (lf 3539285))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 127555160940592) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043708269824413548682) (lf 6494019610548032061466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856929895)) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 3288702993) (lf 8191210127429340741640) (lf 3288702993) (lf 3288702993)) (node (lf 1080987069898653840) (lf 127554757672996) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195139)) (node (node (lf 14563942549) (lf 8265096207105371308084) (lf 14563942549) (lf 14563942549)) (node (lf 1414164371814629418) (lf 7453232280287582666764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 972885283060613162) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 10805813393) (lf 131955086458956) (lf 10805813393) (lf 10805813393)) (node (lf 5704818755) (lf 8191210134026410508308) (lf 5704818755) (lf 5704818755)) (node (lf 6778806339) (lf 891820485741428804) (lf 6778806339) (lf 6778806339)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 123159932829786) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 972862191973908502) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425541) (lf 118760812691530) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81000833945388945089052676) (lf 13691347020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 5682263782215928414216) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713499443340) (lf 8191291202118238208026) (lf 112713499443340) (lf 112713499443340)) (lf 16175136976)) (node (node (lf 12013723795) (lf 7822194198753371848744) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 127552476528648) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 127556905418788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 120407060603027) (lf 8412553067204515938358) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 972885281047347212) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 972885283463266352) (lf 69825498701855) (lf 69825498701855)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035941177349128326) (lf 7674701301061115166742) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 127008828350631)) (node (node (lf 385041) (lf 1080989264223535204) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 7453205256490795139080) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 855771897513099296) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 666609718046916620) (lf 3557187605) (lf 3557187605)) (node (lf 52232641372183) (lf 7305766428382346068006) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 1279039888305586188) (lf 128655075131446) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 139650796044470) (lf 693635708891643924) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862863) (lf 7453367415764194721854) (lf 140202833862863) (lf 140202833862863)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 720660610626617370) (lf 2751782949) (lf 2751782949)) (node (lf 58829979607107) (lf 6493974574551758274586) (lf 58829979607107) (lf 58829979607107)) (lf 61030076801099)) (node (node (lf 927837190414745734) (lf 16107044875) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449600047) (lf 7231916385199915925512) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 972891879459389472) (lf 123709085573325) (lf 123709085573325)) (lf 69826438225983)) (node (node (lf 12282159251) (lf 123156845821996) (lf 12282159251) (lf 12282159251)) (node (lf 104465887019158) (lf 7010483400919983849484) (lf 104465887019158) (lf 104465887019158)) (node (lf 972895731106496662) (lf 7453277332776530870314) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227943)) (node (node (lf 6375596059) (lf 9372026955618059157562) (lf 6375596059) (lf 6375596059)) (node (lf 97322144410151951708749891) (lf 7674566191972782178324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025179345) (lf 909831585716060222) (lf 123710025179345) (lf 123710025179345)) (lf 3473751))) (node (node (node (lf 11342585993) (lf 11275427880) (lf 11342585993) (lf 11342585993)) (node (lf 127554691580040) (lf 104461457276990) (lf 127554691580040) (lf 127554691580040)) (node (lf 8634058124478159274122) (lf 1044931880908357658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826572574823)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 972885280778911752) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933443) (lf 936845484885409828) (lf 5704933443) (lf 5704933443)) (lf 3293443)) (node (node (lf 118757994446996) (lf 8634040095779488186420) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819325107) (lf 7453250294686092181516) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 1044943976610185258) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 123156108116112) (lf 119860995244116) (lf 123156108116112) (lf 123156108116112)) (node (lf 5704884293) (lf 972886381095862292) (lf 5704884293) (lf 5704884293)) (node (lf 15504023779) (lf 972891881875308612) (lf 15504023779) (lf 15504023779)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 131956025983066) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 972865490508840982) (lf 1630279) (lf 1630279)) (node (lf 15369781444) (lf 1044957173300052048) (lf 15369781444) (lf 15369781444))) (node (node (lf 112710479126669) (lf 14228217940) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 5682272789415183171592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 118757993512992) (lf 6376005711) (lf 6376005711)) (lf 132506722107568)) (node (node (lf 7748434236364146507923) (lf 6863008542915004121128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 666609713080860684) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 122060286967844) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195157)) (node (node (lf 981870491076804746) (lf 8265096208204882935862) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523341883) (lf 8191246158425383026700) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 8191246178216592326704) (lf 69825364451407) (lf 69825364451407)) (lf 3211591))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 131957099724906) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436399685) (lf 7453367393773962166294) (lf 5436399685) (lf 5436399685)) (lf 127558852591782)) (node (node (lf 647199) (lf 15301959780) (lf 647199) (lf 647199)) (node (lf 11879686285) (lf 792708304429416456) (lf 11879686285) (lf 11879686285)) (node (lf 53331750412365) (lf 972885282389524512) (lf 53331750412365) (lf 53331750412365)) (lf 958565)) (node (node (lf 14295474325) (lf 131952670539816) (lf 14295474325) (lf 14295474325)) (node (lf 12148162708) (lf 693631310845132812) (lf 12148162708) (lf 12148162708)) (node (lf 103367511432038389123694614) (lf 855775196047982630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3473693)) (node (node (lf 10537361557) (lf 8265096210403906191418) (lf 10537361557) (lf 10537361557)) (node (lf 516145) (lf 7231817312605183361044) (lf 516145) (lf 516145)) (node (lf 140202699579599) (lf 1044942878440718398) (lf 140202699579599) (lf 140202699579599)) (lf 3490125))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 855777395541000234) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455107) (lf 7453205266386399789082) (lf 113813212455107) (lf 113813212455107)) (lf 1630363545428901930)) (node (node (lf 3288473613) (lf 92369446043676) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 972874285662470152) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 891803990382395428) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884026638398)) (node (node (lf 963870385950048390) (lf 131952938975276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 450613) (lf 7674566187574735667212) (lf 450613) (lf 450613)) (node (lf 14564384981) (lf 7453340383171314171946) (lf 14564384981) (lf 14564384981)) (lf 3162411)) (node (node (lf 1318945) (lf 117661435084876) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 7305676346494193844244) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 936853183480332350) (lf 123709958062288) (lf 123709958062288)) (lf 3440987))) (node (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 936859781019861066) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 8191210137324945391642) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324327)) (node (node (lf 14027071633) (lf 116558702215196) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 972886380290555912) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839151123) (lf 909831583300042788) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 1269787) (lf 8412724202890844700724) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 7305703363693911605260) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244874) (lf 1044946175633473578) (lf 122060489244874) (lf 122060489244874)) (lf 3277113)) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (node (lf 6778560517) (lf 972891878654083092) (lf 6778560517) (lf 6778560517)) (node (lf 15772475619) (lf 1044946177512521798) (lf 15772475619) (lf 15772475619)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 8191102048734865047574) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219142) (lf 127558247891038) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552966797) (lf 14630469639) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 972859992011096072) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7453250305681208459296) (lf 7449731147) (lf 7449731147)) (lf 958515)) (node (node (lf 46732801187861) (lf 102265856147496) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 7010429357724455305228) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 7453250308979743342630) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 1286173) (lf 8634058111277509328950) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 1044946173620207628) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 8191264192615101841456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 936823497136144392) (lf 127005875364007) (lf 127005875364007)) (node (lf 180325276237892) (lf 7674755344256643710998) (lf 180325276237892) (lf 180325276237892)) (lf 132506789404841)) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 127552475922440) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 972886381901168672) (lf 6510223437) (lf 6510223437)) (lf 8523800663)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 7231817308207136849932) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 891803993067012134) (lf 122610110881991) (lf 122610110881991)) (lf 3244321)) (node (node (lf 10537312397) (lf 117660227125306) (lf 10537312397) (lf 10537312397)) (node (lf 175926021586976) (lf 720657306655916052) (lf 175926021586976) (lf 175926021586976)) (node (lf 1144037465621446862) (lf 972886383914434622) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3391829))) (node (node (node (lf 1122439) (lf 1053928084040663068) (lf 1122439) (lf 1122439)) (node (lf 3288670217) (lf 855780694075883568) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 118757590859802) (lf 129206375243971) (lf 129206375243971)) (lf 15772434602)) (node (node (lf 5435957257) (lf 8412490002516081475612) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 7305766411889671651336) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 882798990016725028) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114579134)) (node (node (lf 10805764233) (lf 102266661453876) (lf 10805764233) (lf 10805764233)) (node (lf 171527438237736) (lf 909804095509135372) (lf 171527438237736) (lf 171527438237736)) (node (lf 1794139) (lf 855777395071238186) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 53328528777233) (lf 123158993305676) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 7231979442191768993812) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 999903578263633982) (lf 123709555343520) (lf 123709555343520)) (lf 3211615))) (node (node (node (lf 1269899) (lf 12214919222) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 114357061926992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1044942876024799258) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 110621361574202983892762670)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 972888579313844232) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698586323) (lf 909834881834975268) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 7231979437793722482700) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 127554758230058) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440955)) (node (node (lf 15235080355) (lf 119861129461846) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 127557845549076) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 999917877820375110) (lf 15772442787) (lf 15772442787)) (lf 3539301))))) (node (node (node (node (node (lf 155659) (lf 3506535) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 131955757547606) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 7010456384819777716246) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603345245797105700) (lf 1044949476315889738) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 42333143965709) (lf 12483387450) (lf 42333143965709) (lf 42333143965709)) (node (lf 102815948431523) (lf 5903588682303826657288) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 972888580521803802) (lf 114912724033677) (lf 114912724033677)) (lf 1657386792661942320)) (node (node (lf 12013707411) (lf 9372026939125384740892) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1044949471886704648) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 936859778536783908) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 7822257256844736544822) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482909) (lf 1044939576550342668) (lf 1482909) (lf 1482909)) (node (lf 69825498701911) (lf 7305793455477668479024) (lf 69825498701911) (lf 69825498701911)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 126459138850916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 7231979443291280621590) (lf 127008023044291) (lf 127008023044291)) (lf 128108608643271)) (node (node (lf 7527046286980775231620) (lf 1035951068926492768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 6493974564656153624584) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 7453340377673756033056) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 10537312403) (lf 8486466136592473571368) (lf 10537312403) (lf 10537312403)) (node (lf 6863008549520194945170) (lf 972858892767887372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112082825364) (lf 1044931881713664038) (lf 117112082825364) (lf 117112082825364)) (lf 3162395)) (node (node (lf 1279039888305635348) (lf 125356540198966) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866543) (lf 5682272796012252938260) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 127557845778480) (lf 140202833862875) (lf 140202833862875)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 999876090942701580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 720660605190799386) (lf 58829174317131) (lf 58829174317131)) (lf 131957033582760)) (node (node (lf 1433735) (lf 15704612970) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1044926382142177288) (lf 7449468971) (lf 7449468971)) (node (lf 7583965201) (lf 8191264183819008819232) (lf 7583965201) (lf 7583965201)) (lf 3113076)) (node (node (lf 10256777031044682629126) (lf 117659287601196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 6125039685380314759180) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 999917875672891430) (lf 122609976533143) (lf 122609976533143)) (lf 3309861)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 7231844334202947633172) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818464) (lf 972888582937722942) (lf 193520556818464) (lf 193520556818464)) (lf 3359063))) (node (node (node (lf 9740061023700435124228) (lf 774711504212951080) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768366002312) (lf 909831586185822270) (lf 96768366002312) (lf 96768366002312)) (node (lf 8634004080183119200394) (lf 7453250302382673575962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574827)) (node (node (lf 10805715085) (lf 8633886960198017777692) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 1044939576281907208) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 855780690384781348) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 14563844233) (lf 8412670159695316156468) (lf 14563844233) (lf 14563844233)) (node (lf 1414164371814629402) (lf 972868788372684812) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 1044942877098541098) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 15100813469) (lf 139651667968076) (lf 15100813469) (lf 15100813469)) (node (lf 6778560579) (lf 855765300443332628) (lf 6778560579) (lf 6778560579)) (node (lf 7181492323) (lf 7674755369545411149892) (lf 7181492323) (lf 7181492323)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 125358956118106) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 8191048005539336503318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127558718603460) (lf 999910175333400650) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 81000834017446539126980612) (lf 14227767303) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 5903624711100845686792) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968211596) (lf 999917874867585050) (lf 114362968211596) (lf 114362968211596)) (lf 16175136944)) (node (node (lf 14161207443) (lf 8043555127638289121320) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 5534689831825006821388) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 111058056986660) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 1044942875085275148) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 7453376415266868084784) (lf 52232909938767) (lf 52232909938767)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 128658296356966) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575395639430) (lf 972881983183503382) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 127558852821190)) (node (node (lf 647185) (lf 15301640199) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 7674566185375712411656) (lf 11879686315) (lf 11879686315)) (node (lf 14966972615) (lf 7305793446681575456800) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 5682272791614206427148) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248672326) (lf 7453340380972290916390) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375389)) (node (node (lf 88521223397525) (lf 131953610063926) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650796044462) (lf 6125012668180596998164) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245099727) (lf 7674728344649111994430) (lf 122610245099727) (lf 122610245099727)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 855768599447978010) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 7010483408616565243930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076604459)) (node (node (lf 1187857) (lf 16107266160) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 7305703361494888349704) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 8191291205416773091360) (lf 132505178595533) (lf 132505178595533)) (lf 1720444884563640414)) (node (node (lf 14429642899) (lf 125355869110316) (lf 14429642899) (lf 14429642899)) (node (lf 100617260679318) (lf 7231844329804901122060) (lf 100617260679318) (lf 100617260679318)) (node (lf 999917878962077846) (lf 972874287944171562) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260711)) (node (node (lf 4228112407) (lf 139650460008506) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 972865490374623252) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 972891881472655422) (lf 123710025179297) (lf 123710025179297)) (lf 3490135))) (node (node (node (lf 756683911430455428) (lf 11543830572) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 936857581996605510) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679437) (lf 7231979445490303877146) (lf 1679437) (lf 1679437)) (lf 62129856897071)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 8191237149027105013768) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933395) (lf 118759067353124) (lf 5704933395) (lf 5704933395)) (lf 3318163)) (node (node (lf 118757323341960) (lf 117659824472116) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819325099) (lf 972870987395973132) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 891806192090267690) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (node (lf 6778626117) (lf 1044943975133790228) (lf 6778626117) (lf 6778626117)) (node (lf 15772459235) (lf 1044949475913236548) (lf 15772459235) (lf 15772459235)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 9372026973210245202010) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912794691) (lf 909809593067274262) (lf 6912794691) (lf 6912794691)) (node (lf 15571132612) (lf 127558248759390) (lf 15571132612) (lf 15571132612))) (node (node (lf 112711552868493) (lf 14362402902) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 5903633718300100444168) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 7010510433512864399392) (lf 7449747535) (lf 7449747535)) (lf 974965)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 6124985642184786214924) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685190164) (lf 15571025956) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227925)) (node (node (lf 981886983818403978) (lf 116560447045686) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341879) (lf 7674755338759085572108) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418639) (lf 891809490625151024) (lf 69825364418639) (lf 69825364418639)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 139653681234026) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294601) (lf 7674728322658879438870) (lf 4765294601) (lf 4765294601)) (lf 127008761233574)) (node (node (lf 647215) (lf 1053968765970890854) (lf 647215) (lf 647215)) (node (lf 96768634470540) (lf 891787497707962376) (lf 96768634470540) (lf 96768634470540)) (node (lf 6510223439) (lf 1044942876427452448) (lf 6510223439) (lf 6510223439)) (lf 958549)) (node (node (lf 12147925125) (lf 139649252048936) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 6125012663782550487052) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 7453367402570055188518) (lf 122610110882003) (lf 122610110882003)) (lf 3490077)) (node (node (lf 10537361549) (lf 8412670162993851039802) (lf 10537361549) (lf 10537361549)) (node (lf 516129) (lf 7305604288900155785236) (lf 516129) (lf 516129)) (node (lf 1008928926708973774) (lf 882809987951788094) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178833))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 909820591069544490) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 972865490777276442) (lf 120410416455883) (lf 120410416455883)) (lf 1630361895557480490)) (node (node (lf 5435957261) (lf 6641602571436743295004) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8191147077034557440008) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 909818389160312868) (lf 132505178579089) (lf 132505178579089)) (lf 2089182)) (node (node (lf 10805764245) (lf 139649520484396) (lf 10805764245) (lf 10805764245)) (node (lf 3691421737) (lf 972865489837752332) (lf 3691421737) (lf 3691421737)) (node (lf 15101272279) (lf 7674701312056231444522) (lf 15101272279) (lf 15101272279)) (lf 3195179)) (node (node (lf 53328528793629) (lf 119860458373196) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624729795) (lf 7453250299084138692628) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 999917877283504190) (lf 123709958062240) (lf 123709958062240)) (lf 3473755))) (node (node (node (lf 352267) (lf 12080021515) (lf 352267) (lf 352267)) (node (lf 58826892337187) (lf 111058527043658) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388872717) (lf 855768598978215962) (lf 44535388872717) (lf 44535388872717)) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 117658213859356) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1044943974328483848) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 118760006991908) (lf 6107586627) (lf 6107586627)) (lf 3211529)) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 7453277316283856453644) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244826) (lf 972891880130478122) (lf 122060489244826) (lf 122060489244826)) (lf 3309881)) (node (node (lf 6644129827) (lf 128657088397396) (lf 6644129827) (lf 6644129827)) (node (lf 55531042086981) (lf 8191291198819703324692) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 909835983762571334) (lf 15504007363) (lf 15504007363)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 128657893703776) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 7453250300183650320406) (lf 56630687948871) (lf 56630687948871)) (lf 13208400242012121219110)) (node (node (lf 6346382602072256233604) (lf 14630838362) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 5903651732698609958920) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 972870988738150432) (lf 6375989319) (lf 6375989319)) (lf 974947)) (node (node (lf 46732801122309) (lf 9371783751342576058408) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 7231790286609372577804) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 1044928583178731558) (lf 119311307415701) (lf 119311307415701)) (lf 3227927)) (node (node (lf 18143888236565) (lf 119858981978166) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705567) (lf 909804097925365772) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424395685918) (lf 909823889134665776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408201))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 720652914045222924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 180324605132808) (lf 972888580253368342) (lf 180324605132808) (lf 180324605132808)) (lf 132506789388457)) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 7010510420318724866056) (lf 4228259887) (lf 4228259887)) (node (lf 7583965261) (lf 8191246169420499304480) (lf 7583965261) (lf 7583965261)) (lf 8523800631)) (node (node (lf 117110136283269) (lf 102266124582956) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986405415) (lf 7305604284502109274124) (lf 7986405415) (lf 7986405415)) (node (lf 122610110881943) (lf 7674755353052736733222) (lf 122610110881943) (lf 122610110881943)) (lf 3277089)) (node (node (lf 720662262378037388) (lf 119859250413626) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 6125039689778361270292) (lf 1597507) (lf 1597507)) (node (lf 1144036915530088654) (lf 8191246185913173721150) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424597))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 909823889604427824) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 7010510430214329516058) (lf 129207314784459) (lf 129207314784459)) (lf 15772237994)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 7583703087) (lf 7453340364479616499720) (lf 7583703087) (lf 7583703087)) (node (lf 1080978823360118928) (lf 891806189405683748) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114579134)) (node (node (lf 14563942551) (lf 8412634130898297126964) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 118756651335692) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 7305793452179133595690) (lf 52232909905947) (lf 52232909905947)) (lf 3391789)) (node (node (lf 6509830173) (lf 125358016593996) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 7453340371076686266388) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 127556100407358) (lf 1859683) (lf 1859683)) (lf 3244383))) (node (node (node (lf 1400971) (lf 12214255627) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 127558247948382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 7453376403172240179226) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1974385)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 8191264170624869285896) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916739) (lf 909835981346619428) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 32437673615379) (lf 128654940913716) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532085) (lf 7453340366678639755276) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 7231979457584931782704) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 12013887651) (lf 123159664394326) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 118757188812820) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 127557845958726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p43409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b8421986f50c3220e43a44ee180ce00ec7708dac9f37007c016842c8f0b01dc140858f83e6335a1d0c5910b1e1e141d04f998ba6138a7cbc06308653e3e1298f8e9f2b1cb41404f938b7616f47a0c5030af51cb67a0872c9f2303d426f4f8f81b61d424d0c25113413e360e48f8b867a1d427c4c3b51a99268612a8ad0933b0ed41db8ca093133e1c4ce857913420e544c4837d0d5e19827c3c3390676306a4cec57913391eb63c387ac8e4f20e43934f8581fa05127c1c07d1ee53e060168019081d01be02e806e9eff04140184f7d82b215323abc14d02291c363ab82808ac7158c72140b98e1a02e2395c0590e553dee07b8f79894e03327bbc4f11c913dce07b8f0d89520332385cf0d011d1c1e02a80b900aa1c1c3858839106a1bd438f80671ee605127bac5cf0a993dce1248337047d3dc61e38f569de73bcc05c4f6f85863b2a7b6c0f71ed51e563ca87a790761e9a7b5c07f059e0332234c08108d13da617c80cc9ecf1b342d04ef581723bd40a34f6586920eca236c08108d93d8e03082d101993d7e0e580751ebd3d8625485be9ebf04041a08f1a9ebb0a0400681849eb703041824f59806a023a79dc055007207cc79d82808e231c4405c4f578c9e114a7aac70701713b3e76782248f0b1e1405c482b908220ac3554915872a24527a9c68b06093bfe02a824f0072019a770c3cf08551d4602a8eff0fc61d44111800d000a3b8277fc0550dfa1c8c77f4ef39de608a23c2c70d102e1e127a8c29d05f91cae08081c900ee0d841a081851e963bdc3954ee3802602e477186e48ebb1f8c3ae479d8f0e1e72786cf0d01711c2638480b89e9f03a417e4f4d8df21c0a7a5c101028909f61b0827c9e9313c42c085669e8f0b4c1d74f4580ee09f27a1c84f0ef721043bd4f41902e1d6a79fc2d9075d3cf63ae87e30e093cee3ae80130fc61bb279cc2d1047d3cde42787d390821f4a79acef70eb11c3e38780b89e671f3c3f788548f7b21043de4f3184660d2a3c4c23706951de63c487789e5f134c3494f2d8d7a161c3694f2b86260e741b34ec781ce3b1a794c9490b22251a793c32f04293c260728f089e4b09fc3abc0b91dc61d5a791c8390ea93c860fa861b04553c7e41a874c9e3b1cf437cc8350df13c5e02c82531e2d3c6e02b80b91dea052a78cc84d0ef13bf63ab8efd05d93c5e01b80668e0320ec38047658eca0bb2721c6ab0d8e390c4144f158da6212e3638e4310951bce3f986f310961b4a789ce350fe53b6e3558edb0fe53c0e03b805903ea3c0c13f874b1e2320ec3ab4ef39de61d32787c0591e053c3638388390dfd3c2e06a82a505d93c2603d8047013d3c1e38580b88f2f20d43cb47498e923c0a377c6ef05d93c1625685be9e0707d41124f01878e14b421046e982023bc2371c05701b6097405c87070e161b8c37486f50e3e3bfe033800302893bf641d87669df7020425280cc9df33bd405c4ef19de202e277bc8350e3d3bd638f8ef3906a1c2a778c70d0ed739d40a246ef8dde1daa763c07b03723b1a38dc8390e353bbe02b803901b23b2603380b91d921bd2776c8170e593b7676e87489dd707240a24ee990721d22773c83b0e511e4e41c87929dcb02e43948ee390761c220cbc07d032d1c8639088170e9d3b860a280671dbf1c6c76ec8390de91c5641d87149db721344144ecd80fe3b32732c0811cc93b660f98ed7865e010c10a4ed58dde1d42769c2d9069d3b46427880b9082202a767c75101721bbc3874ecd85ae0a5a0cdc07d03353b2e0fa82228337042c0cd476581721d94764c8390e0d3b1e026809e9d8b214c411c6850de31bc44114ec38afe1762760c04b1ca13afe25984889d7b01f40cd4ebb895e175275cc1fb03fa1aca75bc151069d3ad604a848e9d6705f40d3476d90821db2758c45f09153abe07a81ec9d5b1b04755c41b0a5d3aa61d780cb0b793a7e36385c91d3e20fa3c4c6f30f113a9e2e386b709d21fac3df85129d4b1afc3694ea38b8a3a863de8e9f90821fa274ec4fb0aaa3a6e09a8522905b20b43554e9989ae1a4a74bc7330f7f20dc3df4e958fb21fbc3c04e938f761f4642687d09d2303cc17e4e8f8a5e1eec3e3c84d0f8d1dbe41b876e9d1b00ac01685fe9d170b5c1494e8985aa0a52743c40109113a1622f848889cb1b3c341884b109a207226dc4db01821392741c6b709d21442740c019005a102a73fc5470a86045272bc3d71cad39f604084ab07ae11b273dc74910721d9273cc4af0a8e16da73bc7991ceb205c3904e7380c612ac738c42d1cdf189c3594e6d818a03240184e6b8d6a182c734c6c70fee20dc4214e6780c612ac2154e65895a11b2731c9550702272a730c1090a191f6e356854a8f6f251c1c089bc89971254265859f0f6e20e43ed4e5f817a07b272ec5d11cb712a42714e5981e60c0a72bc08109561192726c08107a2393272ac4a71ca7018c1e7842c9ca30174078806e9c9f0174253842c9c9b120425284649c97129c2154e498892391e2b28e458d8e1f44721c84d107939060fc82928feb21043fa4e3f854e38f63638761104a211271dc6b11c7308dc1a74e37889215a271ac84d109538ce08981949c6313fc28080309c5f0b9c3444e2d86260e3c1b24e2b83f20b541234e298b02389e27885649c4b12f470f4e2385ce0a9a710c4bf0986277270fc41b0879) (q (ReplayFast.packedGroup 6 0x3f543c74fdd9e3220c27edc3cf0a7a10aa7ecc02f08193f5e296814a9fab125c6cf4fd38f061aaa009c3bb1ede09440094fd1853a028a7e7c6f51f9b07d47e64fc18a8e3e5a009cfc100263d9c6494fcd9dd23c8c7e5c2231f4e0a027e4c29d1f8706f404f472d830a1cb41404fc180263dbc7b38faf9f66305c0af8d089dd73bac3ac4f958dae0eb2009cf6f002603547d78b5301aa2d747e28f5715d7055c591441f8cf22c0a009cf6f03ea0aec7d7801316a62ab4150827f0eba1c147e18b531f3e3f045e5401383ea016415d80771f2a2a24150881b04fe18643ac875d1dee1c147e481571536072408081470e1e14ac20f849115e63e5c1df83cf002601045754fc995121dac7e08a909f8f1e343634fc59f662cc27cec03d0346022a7cac1f51f2a3bf40ae81f505760b9c13f87590e8a3c7c1118fb306aa305c7ce8b309f8300f40454c419f6631027d7cf6f1f5e3f045568fc382b23ef27e0c1631f7f055c7d98a9a9f5f3ebc7df4efd85763bf413f4fbf97963d5c6494fbd9f66304a7d7cfaf15223d5c55c4fbb8376027a7d7cfaf1f730a740dd8f089f6f39a43044fb597523ece19e8fb19dc21c847454faf9ede07d415d827f0eb23c7c111833d1f5a3d5c0ae8c169f5b05745d44fab8f9e1ee27d4c0e500dd3e9e19b835f07553e961e7840c9f4703ac7c4c48701453d7e0f980391ebd3dbe7b78f889f4300fc0f9808b1e7a09fa7c4c3bb19313e160b28d409ef70f541e986b29ee3019c76f8e8a9edf1d34561825d0e9a2b0c66b8f6781b60aec01c829f03e63d7e13f87591ebb1be40334f598b561b5a7abc2bb053e3d560218f4b83e60cbc13f82150e8a1d6279dc84b0d9d3ce60d18ece9e4320f478bc7ed0b893c0e07a84dc9e0311e4779c7b510793bbe2af8e429dd73c7c7704ecf81fe210a383c0610e0d0e860e983a08e1701cc3854e7380b23b3a738c0591de521360318e70909301dc79d484783863bba422c3d71ce5210e1628f5c84fb01dc13e484180f23d5a41fc0791ee120ee2518f6690730b247af483780b63c8241ac49b1e0120ce0e18f84905b018c7bd482580e63d6240dc2c31e05019e02a80668c131ad4304418580ea0612111c0590445023e039808e812301cc048427f80ee09fa0c3c075030d062e03a818a811701cc045444f80f2113a210c05b0841062603a8188844f0164113422b80b208aa112c059044908a602c82288297015c0a5414780ae051a0a4c0570291051602b814488a301e4228408d80e6023240cc4c108f10cc635c83308a2f1adc28b45158d6e1452289c6b70a250a0603b828088a701e422945118d6e1442305c6b50c15181635a86048c0f1ad43034817906e20b2401c83710051f2e41b87ca8f4320dc3d047f7906e1fda3f7c84110651ec642087b08ebf21043af473190821cc227cc83509f11b9e41a86e68e8b20d43a24717906a1c5a3c7c8391ea91b8641c86e08f1b1e3c3c647838f1e1e0a3b8c78f0ee11d8e3c787628e731e3c39c47ed8fde1fb23ecc7ef0fb11f3e3f787ce8f871fbc3e147b58fde1ed23d2c7ef0f491cde3f78736879b20941e6480f904a203a402c82510091ece41287b28f4720943d147f9904a1fe2376c84d0dd9202642688088fff21343ff47878f0e206a3f2c7870fc91f8e3f188188eef1f8c3bb47478fc61d1a3f0c8170fc11dd640b87748e7f205c39f46e590761b923a1c83b0e851b1e42486c6907b211c3634833907e1b1a418c83d0d8d20be42286c69053210c36346ab90661aaa3dcc8310d551e4641786aa8ddb20a435544f98f7213e21e6c7910799004e37680128dd71bac00946e78dce004a372c6e500251b8637080129dc301647b74e8b8202015c7754e8983823b82733c0611e71397603f8e889c9701fc7454e4180c6392a719c0f51cb911960408464814f01ec05340a380f6028a11fc061047d119e040846688d70204235424780c2091a121c061048509060308240848b0184122429b80fe0a6a149c07f05250a5603f8294852f01fc14b4e2b80fe390214cc07f053110b6031842c82ab017c0aa40a180f6028204fc07b013d029603d80a49b0301f4719419580fa06520c9c07d0325066603e8198885f018c217443180c610c2215c063085526761eb8e668eab0184715474d82d2350238fc71f0e9a34bc6c08f4b18e2055c5ef8d5503ea01d46c082bd02ba2b7c06d8f170dea20e43aa827f053e33d23b5ca9103462a223a6c99d0ed631a46918d4d00ea0d8416481f50e993b8603a80ff033e06123b5c76b1f113b2e2fd80308ec320943b0476b933a3b2c3b58ee103ea01dc15f83610e9b0a043ac88350e993b2e03b82bf133a1c7c7d081f502ae3e9441a875905020d845508bb91f463b747654fa5857e1d363a68ecb80b20ce44d08eca9f47036c78b4fa1857e267438f8ac318c2015406d836102ae2f4c12e803700ce1bd441c87550f09267638f815d13393e7e7cf81a1033e2c8a7cfcb5303462f2a7cec03f04293e56150829f16b93d7603b81cb06c23e540c2476b87723262394c0770e7e1cec40b883b0eb61ca47ae471f8e3e34bc6c08c711aaa1dac6154f4b8776329a3b5c10103920af402c833d04a23b2c3b5874e8e3f0ed46348d231a9a308c03a8361059207d41408759106a1c7c3a44ee1877231523a4c1cb00b20d047a5443380b2) (ReplayFast.packedGroup 6 0x212616181f51092067416181f51e120a7413f87591dee2e7c653819f17be31860ac8838973f0674784829d008e01bc0fa82c304fe1d6478f824917370ce477043a18742067413a82c303ea01dc02c898915be2a241b081cb00f60a043ac8f111dee1c243a4849115362b4602f80cc931309d416181f513122dfc1b082810eb23bdc3a48ac382ba2cc24c4c2c303ea3c2414e827f0eb23bdc78f815d10721d247c38c17049a3b8241ccfe718550e860ce827500260e8441c8a89056a163a41cc2c303ea20e4424cb7f1f3e0d8414087591dee1d240ac8b3090730674568470d83960704653458f833a3c2404f8aad009a067c54843a1858607d403b805903da163c2e883a115be2c0c57f83610396128c38643a1802607b42e886dd058601dc02c815d06a22b445bf8b9f17362cc41b08f871312128c1d088388b1f004c03b858f15862b4456f884916052b46784804705de01ba2c7c013172e0ad42c74ac380ee2dfc5cf884986c2072c24b870c8b1f2bec7848b9684eb34745688d1d04ea163c5b28c6110922b0a611c5e10c11212642480d1184521260d081a310923262634c2c71e0d306e06584dc97a715740c547858ba207b22c7c2751586163c12d8cd68b1f004c074807b04ea2b0c6308d1d0b1e326406c878517a634bc1698c1b0072335a60dc0d90382015403a80670dea1be438d872718d2306c0808e8b1f4e0612634c05f019a12445688f0697a72ddc37a8067000600144214b7786c20b143938f231a6e0034140478581d206740cf8bd3009a1c7e15a809e8b1f004c0748275158634746308c690b1e34bc1698cd700721c7c05680dd1a7e1e140dc8bd31e960a7417e83030d1609b23c2cb7703d91c7e03386f70e2a1e140dc8bd301fe3fc22c7c71f03722f4c07f858f108534de1b081cb030931a600980e904ea2b0c68e8c61033a335c0f6878501ba34fc5bbc5d31a811e1601c81f300aa019c3c288499f0a2f4a3c2c6f70e861c5437a807501fe0cbc37082150432049414e83eb16ed1c7e5618cd701d20b141b0871f0f0a1d643a2803903e603fc1978f4b1092086414e83e716ef027c0278d3684eb004c68e82751a9a2d946308c69193206845bb8cd69a871c0c38b835b02412dde0698b7698d32d9412480ef1a3a058c5e980ff0346362469782d3060a335c6348d4301ae1a2c69f4d898b1e3ce26a6c2750492004c3a6c0ef008e01ba13ac01318c234743a68c99076e09d46974bd9837a3c2238cc2d31ee509d666b8d8917b235340f980ff00860cbc80287130e321c9c3a38e8904ea08525ecc2d31a9a03bc0218f4b053a2f6417e4d89833e35365e981671a8135162fa8660994300f48034c69807a0a8c7fd4c239f42335a5ecc2651a852dde7d08ad1858e35124d0cfb91e951c7e5e983c9856a3b1a009c01318d201d46a68d230586016438f900915a226847d98c23079232840e080d917b22ddc01a81a100ce1bd437b86fb0f1e1c0439f8fcd092202340f180bf08de170425a84dd1b312f6606c81c100ea0b0c02c8bd91b1e40343c786f500ce362421c8d9897b303640e08075058601645ec8d991b12019c6cf86f5201e1e3a5ecc0d9038201d416180591fbe3f545ec870f02063b5477083371fde0552675c10302a90f266a68fb3184607d403a82c300b2297c67580af01ba03446cc8b771b3e40546c7861b10363c3c14e874b0ea63b1c788878717b20a0433b867d01fe00dc1b1867f0dca38cc1e583c91b3a1a2436586f10f2140566cf8d4d03ea01d41618059202a186440d8f0f053a1d2c3a98ec71e221e1c5ec82810cfa03fc01b835f0d921b941df8e4102a20eb280ac4a708623fbe2a08d9a99d707d41618fef16ee00d403386f51e4609fc1518cea9fdf07d41618059202a186480b8d9d1fde367c30d8d8ea02f01d40e690170946367a80bc7090f1e3c4437a827f00ce0a7401b8ec717b14056161881b1e1e0a7476a8ec70dfa2f64809c03700cd403e16180b5094636246ce80671fde1bd430c8ee91e1d40260098d232012004c8078d4ca0231864216500f9a4631a47d98c2302c2366a806c4a11b3d402e0f1808d0e771c0439d5009849a33aa803c2a31e9540160218ff1865e04827b3cf7b081d004e0098f67077632727e8c4871fa13dbe7ee83649ecf3dbc009825118ce0af47f880db1ece2b227f9c7231daa3fca7f8cf6f0026094463382bd1fe22b247c69001a002307a801c3cf085540060af8d729fff0d540904ffd868a1aca7e0c4af1f810f361e687909fdf12bc7f74d618bde1982019c07500b200cc026804f00ce2f5c6708d610dee03fc0f8832f0e2a1d0c372812507d608627fdc32f1ff3022c09087170e053fde19e8e8b1feb1c841144ff19ede004c1288c67057a3d9e7b38ff103923d5a7f8c16317ae03fc7f88ff3844607c46704ff18e9e39d40a28f569ecf0cf47abc15d183d004e1dd801318aa3dbc1288f5715423d9c62d4f5782c62ee41288f5718b53fbe2a384309f8701347e14f1d9e3a078a7f6c4af08553fae70684a31c113fa677b8fe7867a3a2a7d0c2a31f413f96186836488ef11dc0464f6f9ede34727f1c5470855362607582c303ea0164019803b1b12121c051829d04fe206c78886190e12395420c8d8e9fbf00dc0e080751fbd1bae73a86ea9fc3129c26e4fdf81ba0b0c02c80670dea))) (q (ReplayFast.packedGroup 6 0x2bac7e244b59dfe019c01a8b5c88670b4c1d5441d85a60b0c21986f51f9a093c20e443381d201ec1698eff083a3c9424880cd00be34fa20ec0e9058607d403b805904920bf41828d0d053a1a2c13f8d071826343a1e6c189079a09d420e8c7104aa2d0401a80670dea3ba45cd441d98e220cc63882c303ea095419c8ee10e963b5478886fd04fe019c14e80371d8e2ee220cc5ab0db50f360c4827500260f3407480f30832329c12a8fb3086630ac5ef815b1b8d106638682c303ea0d84140825508310f360c4827504aa062413a82c303ea0f340e5841d16fe00d403386f51e4609fc1518cf4883b072c38682c303ea160c7638bdf01fe00dc03386f50dee3c8c38a828102ee32621e6c01304ea06246a182c303ea01dc02c841d08320a041b0836314ce2dfc01a80670dea1bdc37d8ee90f1e1c0438a873f1dc23c3c24886c3079a2f7c0ab8ca7034202340f1846f0b8212d46e284e10d16372a1e6c72707991066161807700b21d6478886f91e3e1c240338f0f092200ec01a84190c322e2c7298b90883b09d40c48d43058633f42c1841d194e10cc7e18bde886703fc01b819f00ce1bd437b8ee90e2a3ffc770441d80be0b0c0fa807700b23b1c5ef80ff006e019c37a8ee90f1e1b847878491077e10746dc84331b9a151c2518dc899fb0b0c0fa807700b20d8414087591e221be478f87091dfe019c78784910076106430c8cfd1ca633fa1e6c0ff03461b840c3808d024617a420e84f707d20f326a1c2c303ea350c615836105021d6437c8eff182d350e1618f8c8b070a747af8cf4831309d400981890b062a8442d80ef05a60b0c0fa8d9f05fa0a7413f87591e3e3b8419b83810755216e1268c5a8b070b4c16181f500ee01642c180ef01e603dc5568afb0382350c124885b0e121c3c78887e3050209fc1af829d075e0bfc364841f8cfe107a6a1c1c11e4a216e24b8b028b070b4c16181f500ee01642c18d43155a070442d824916020bf4182829d0d1609fc5818afb18273c4424b870890b7160c6a18aad0586216c54d805f05a63ce454481a118253ce60e08ff09a87160c42d8afd95fa2a6a609cfa115712bf60af8afc90b70b4c16181f500ee01640e48fe71f661c7473a824916023c4405c827f053a0c043458b03092e2bea2c1c2d30586160c0418f3918263f547d0885b02b20b0c7d0824917a203fc01e8d431ea2022a42dcc93038201741698fad02b206fc42d82651a193f56041900698273ce41618c131f4234fc124805d1faa005c0374fd59f0a0b4c16181f500ee016406684911ff53e762f7860e9a7f3ecc60b4c13810606847cf8c13009234fa79cc15d05a60b0c0fa8f390492058c17e829d04fe1d643ae8ef70e0a3e747dacfe717513ce61618cc91f421ca460b4cc98346058c7da45838b063f546648fe90b0633245a981c100ba0b4c8038fad02b206fc79c885aa00f05647cf4cc980ba0b4c16181f500ee016403d80cd092233241248fef03823fee387875d1ea209fa664c05d05a601ec066849105863fec0e081cd198e12bc6658cb90c36206c787829d0ea61e1c33b867f060209946644ffb80ba0b4c7f8c07b1f593f567ea8fc51fd309345ae4fd59f0a3f547ef807b00ba0b4c7f44fef849a324a7f4c2c300ee016406684911fd23c1a7efc24d182d3f5603d8f8500ba0b4c7d64fcb856a0c0a7d6c0cd09223c927c2c1c10392304a2c1c15d0b053d561c183ae9e7309945ce4f25858607d403b80591e0e1c3c78f875d1f95160e16982c30b0606743948b3103722ea460b80ff049a39e68028b779f9a1c4a394c2d3058607d40e481010e5a0d7c1d583371f621ca4745458385a60b0c0b1858316622ea47848c17053a09347aa4583858607d402c81c90b063f147f3872984921c7417e8f11053a09fa2c1c05d00ee01ec78480cd053a1244792418984ea0b0c0fa807700b2004c0c480ef01d203cc07b8aa115be2ab4544870d15f60d840d087290e5a0a045bb81e300063c4437f8709096a02320c4c275031231c4550858310670edc62a4121858607d402c8833008603f438e87230e2a3c4476a812104fe082477045838586160c0ce8d9d16823e8462d4d9d9b3a05746044d9f84ca32226cec33903722ee40ce81cf01fa051438e8715200a316a2c1c2c303ea36645a08c5b0546160a6ccc2c303ea3c2462d829d0b07093413f83391dd5062613a81890b062b0c1618fa119ea0b0c7d083b719252b0e04182c303ea06847cf8aad194e0d8414087591dee1d240ac8c128b0707d46a6858315be3ce43958ac28b070b0c7d08cf503ea3ce439585829a9b020c16181f50346262456f876b06c20a043ac8ef70e92055c54d49899312058c5ef4989858607d41b082810eb23bdc3a4858382ba058c5d443a19f0e3b820c4c275058607d403b8059074226243868d4d15be2ab41b0872b0e520a0454d81e30eb63c442e08eed0e1206242ae858315fe39e457984a1160535366a68b7f076e2d4a6a6c275002636640238d4d00dd36660fa88430e5603fc6c481591b1f0edc5e54d89876e304a4c4c3a104ea07d44c48adf10861cac07f8ac39536055c5484989874209d44c48b7f0e562b0a4c4c1bb131135361328dca9a7f3ecc69bc24900dd335e07f87171933401467a484983ea210c39580ff1f590e8613a83a110922e7e56f83b71559) (q (ReplayFast.packedGroup 6 0x3c3c40d874b053a1b941e08cb1009e3e22092c2d301ba07d405680cf1f9a1c4c3a08363006e04947d782d3015a3f3401b80ff0e2601941e5819d20090f2e169807b015a033c0f685d302de2b44266874d0149049607f8d0703120cbc7a5819d024a086414e83f1013e013c6f3436385a601ec5f8882d17d62fcc21b861b17d2206c0278fd082473dec20541218066024406e80d904ea07d405480ad00b204846538bcb19860d8407f803705021d6478f86e7077e324c1278f0f082e18640bf8cb88243024413a82550066024406e80a9015a09d40908123198e057c6e34123824603fc01b83631f6630aa1b1c1f500b20d8414087591dee3c7c37387491e1e0efc20b8619187205fe253842c82472f7c1e68ba8824307d45758dc4812300cc056827500260244550812318e20b4c0908b4101ae034c6428c5506c605fc0b18bb886c7092425a8c8882430e8402380ad17720d8c1f48c5501c232140918c7118b62ee4021807b05a602b40678f4b053a3c24424819d15a2302419e812086c7316c021824d1341048e1b181231682034c0b18c5486c702b45dc81231682216c0bfcca118b5048e4198d9d1b3102460198275002605fc16980910b1e048c54480d715f60d8c048858f02462a240698fbf1559048e09181630795048e0b1815902451b2e27d85208b1f02441d08b9b009a01ec16980cf1f662a6c0ab8aad01c22bec4168b0315e6107e30d8fc910350fa60678d3687430ad45ec409185a607d405580ad07420244548876b151203fc06b872d15f60d7c1d583af066e1b2420f8f1f1dc20d8e12484b5160102460fa80a9015602b402c80911f3e2f4407f872d06c60f2c1f480d314862d7402181890e261c9c77486e1030e3b8478784f70d8617a472143e996a6328464943cb9fde034c7f441239f8a034c7de409182ba0b4c0fa80a9015a033c02c83cb04920bf414e827f0eb21d7438b8ef70e0a3ed407f858f01ae068c01e872902461b9c0488c3d07d23b0461a458f9fce2cc21e5c0ad019e3f1466487291752328460b43a185a607d405780ab015a01ec1d08a3b152203fc2c7871f155a1cb4070836315f62e6c7d98a9b00be1c644168b0315fe2bcc30d8f0f0e961d4c773879d0f0e061c33e85910abe1b2c21083cb1c85107e05780ad019e1d64409827f053a107c181458f957209347d98afc8743033c0238d37019e02b41d0807b05a607d438a8ad10e5603842c7870d105a212414e827f10361d643ad8f1f1dda3b8419b83ab06be3a244214849808e0b4c05184cf06051c3616980ad17e2341c5bb81888b1f01ec16980cf0b1e067c386829d105a206c421cbf30c362faa395c2d3179603fc64980431e960a742c78e788e2b011c067806f04ca3102386c19f01c22fc21d0c1bb14cd076e132806e82ff00cc13a817f03b60e8438a8c990e1a2a240698aac8e2b0e840ed817f04ea00cc5cf804d019e1c3469b8fb302b230aa386c72b02b236221d0c17f04ea00cc056816302ae1c520edc17f022e09d401980ad10862b0c1d081db16a50e8613a8033015a05fc1d08ab9049a2e421d0c1f5015a033c08b88430b1e0a7413f87591dee31840fa827f0eb23c7c08b8843158606740ac870d0741210e4c4871518262e420bfc27503ea00cc05480ad019e05fc56f884919ae210c5ef8ca701fe03846e28cf5049a011c0fa805900863d2c802829d0e26028c77486e1090e3c3c1df8dad0c32393c1e08db8908707d442180ff1b1d335e5e880ff108632665bf80d3194d2f465e580d31645212613a81f5006602b40bf8adf1092335c5e880ff1086326266bccc717be2dfc6508cf4998f07d45754c99849a33d2424c1f510922f7c66b87591f7209fa56fcadf1d9e2a420bfc17f19322f440cf8fee97a309345e84c9982fe06746a6870d182705745cdc24d15711c360fa87150e1a07d4784829d04fe1d6477b88390e923f7a386cb7f0e1a2cc238ac1f515be2a6c386c3610e923cd4140417f82fe07d4575871482ff2e440ce8d4d02fe05743864b9183ea2b7c575c36106723bac140470d9a7e1c347e280431e121d3614e8f4a8e3f2a440cf8aac8e2b2f7c0cf8ca68e1b2b7c54d83cd86823ec20bfc989152100ce0bf801304ea0f343868bd718ce09540198b6d006a019c37a871b1fce307c0ad8d7280671c345eb81bd04aa319c07480330e3d1c366338255006e019c37b87150e1a0624670470d84aa00dc03386f70e8606740d18b6d01d200cc04f8ce1053a07c479346f983e23bfc76e8222879b05fc13a8013079a160c1698ac901de319c3868b6d0df20bf43a6838911a91d360d181a117ae058c64e470d8e1a1d345644a67856a3c22386cac90df309946ba43cd82fe09d41e68583849a33821e6c17f1aaa2b24633827519c20ce416481f104461d3c73a8749183e0edc0ae8c9c831303fc802417f84ea004c0c4817f079912d607b8f52883b3f741b3417f84aa05fc20e82d305863f3220ec6f51dfe316a0bfc255083a07340e082c303ea01dc02c84b50b063e145a98cc7006a019c37a8ee91e463c3c140861902fe1b841df8ccb0c363f0465c45838b0612d620e81c9039a01ec25a8d3f00be342c38c8d0701d201ec1698439182e2b4468584af19fd12d616982c31f9e3bfa20ec255083a0b0c1698fcf0969160e16982c31f9a1bd40338035006e) (ReplayFast.packedGroup 6 0x2e9c60281a5165d3dbe27d8f698aaa148a7abc03500cd3b862bf86da90af3d5c7708887004a055406183ab11022194189808100fa215c3c1836702fa3d04451485790ae3dbc451817d1ed13dbe040807d0a063c8c2be88d30afe3a927b4c07d149e1b1a7abcf57110d3d7e03d807d18922ebc0d28b369eaf0e3c4404f53905e1bc43414f51901e1dfa7a5c823105d3d164178c4b8ff218125d8c07b00fe01f459c8c4b034a2ec279cc5ed0d653cd642486529e4f212c3684687905e1bc43434bb38aae2eca791c08100fa140c2d8857c9dfb020403f865e989f01ec03e8b3b989e2cea73bcbe303462e0a627ce77178a068c5a64b3b9676313a77cc4e309153bd62c285669dd7020403e8f409dc30e1c767c88106aa21e2765c08100f6122a744c4eb16b939e65a98510976716ac2eb4b3b9766069459d4e77833e068458e4e4f83462d5a6f3c2d503f209026e5c15109f614842a5854d095e394a6e4c6750fde213c6a14dc584f23dba6dcc1ff04021aca6cfc7d30fd2171a6cec07705761c3a609cc13071202823cac499078e10843ca84529b33173c2de44e181ee13826c7c49d078e186c2104d898202332a6bacca5034231ba6b8c24f03e208526a6c37b0325350e35d86d09a7f03cc0664d378d16129c26f4ad99a6e2b6412a8d269a6f094412e8ac69a5f0fc47354d0780be341a687c5e30c1134363df880c9a173cdc2b34d0780c6153a67fc0f501ce2c9267ecf4d011533d63f6883c99c301fc16b80cc99af197473e4ccb80ae3bd2664c1f305463d12663c5f70d65330e06580c10482006c0374cb982160552658c53d194f12bc2184c2b895630aa650c1c31df2052264ec37b19330b5c1d54c93811211fc396c72d035532263ec88550fae203c3338651060f1a7c36742ff860e02fc17f4c8584f2199c6ae4c7f8bc2181a63cc4e90a2531c630f87ff0fe5316e2748c5a98cf171c630c7ed10a9316e79685130f7e214262ac5030aed31060828192987b199c3684c398e621fa261ac4fd0a4130c635a882e98570f5c21644138c0a1fdc4064409881200742094c17905e1bc43444c1381d6028a607c04f090a0f442054c098d5e18525f9c5850b8d2fc627e852297d7117c1d04be98f7a1fd430286a50a2115ae2c8856a97bf13f42934bd98f621fa232ac831101219525ebc1510aa12f4618a8b7e8a4b13ec2924bcb9c7a0aaa5dcc82f101e195a5d4c6ad0c212e7e27d852297370c5419a4b9988be15ea5cbc4010c292e4626985dc96ff05441a64b778afe15da5aec51316a71f0c41e4b418cce1952598c7bf0ef92c0e2f7865a95ff117c2ba4afd8e6e20f257dc7e90b892bce1f1852095d705442aa854a95bf063c2bb4ac98be600c2561c73903552ae627587d50f7e144a556c2d7075d2a8634f860495370f8c3024a91827a149a544c5f30be200c2533c4b30b89295e27e857494870bc47b44a3b89b217620f4c1e90199268617382a8931304740d5485b87c61222424c80f105d210e25f847a90733c64397483385161972409c63f0f3717bc308479190620c3478c836a8f0b1ecc3eb476b80f201cc3acc4c108f51d360ef81a889ef13dc7c3833d1a5d1d2625484d901991d1e27585688e770b5c1bd83b28e5b1ecc39a472b80b21e6c3cb8ed51e0e0024112472980f212743c7472780f6039c066471f8c3e1c5e40287908e2b013c050471388d211b41e8848e8e0b1c4c0e487048e271c4c60381d118e91c4e0e781cb03a6303a386c0f50f091c160e681cb18611b9e07a8f0c8b5f015c29688351cee052a2c7c5f50cb5160e02380a089ef3e1c615441f8b5e105e281857487d3042c0c943cd8ade36021e5c33b02890f26045873b03c5076e077804b03b50e8628185a30ae90d8e0aa853f02e50cfe08281af032509d60c98197022615d20c4c29f03e63bf20c2c0cb09bd04962e786d6824317f476540a985a60c0a048c5ab0ba900ce1ed83d90d65004e00982750066033c056809101522b2406c80dd01a232746b88b6d18ce338409082d31aea1a2c7e54121849e07c46aa900106821d2439082228153024401980a9015602b413a80130242327409280d307422db2092cc9d18ce295c02c8bd701fe067c67081f10086062438987271dd21b84744818709ee09340f88223044a17a41898339067e3f4c1b2412182c609d4019809102422db42c18c67015602b40098bd7034604941698ce101fe07c40c487130e4e3ba40c28fa7044504960488c67006602b413a8f571aaa0d047f987488243058c13a80910b06319c5eb8ce100860cbc0dd81f102ba3c2460f829d1fce08543a38722812300cc05582750026024406c80dd01a2048462a8c85168204941e48bb8824b095403d812505a620b463f8437191231e4643868b090e174c26d412598e20494604815f190d04961a080fd1dc21c840a241218066024406880dd01b202b413a801302422d4c5cb812516fe0b4c1b18249096a2e721b1cfc502be2e62092c255198d0486019809101ba03640678275002601ec090804d04aa049416983c9198620b4665841f1971049609080330122036413a81f5015a04945758ca6824b07d4763829d04fe1d6477b8f1f1dc2055c7c38838824300cc04882750026048412a82d300f6037406c81f5015202b40678059024a2f2c66180ff006e20b46658cb90c36)))) (q (q (ReplayFast.packedGroup 6 0x214c36850fd880a185287dc905023a27e287cc6b712d143de3368d42a1eb10142474ca180ae3282879c1df19e943c678c87e6a1df0ba460b50ed87e2343a875c6b521c943a60ef81a6a1cf130c60b4c3983be172c61c81a6978b07e416a829a97872f0c1da8bc4a1cb178c5dc50718d6e04745614f1d81b23c721e4c0d30791402e069900a9f171aec8384b7384aa3e2a5accb7316b1438e25485bc9b9715546e545af83a216ba7c7c2bd1f1d420e2599082a0f300fc83c503fa07e37fa7f7c6671fdd40a60e690289ae300e46b8447781ae11da69bc0f71a6d43861698d3e8797073c1e5456b89e215aa13ec2c504f9210624e8840907f126441f483b83a620ea41bc2c7106d20d602d8834a13303a484c50df872e3a92609c0eb182520960688824a13b18a484e4fa9808e3ea2715c2d51c55437631e842ca1b711a423384fd07a2149a86cc6a50ad13f6e2578fdaa1af13042e250d58d7220ba155c2110555434e0c790aca1a338f415450cf863a0d2a866c6bd0d9d432e1058c7ea1930b44122507d81d241f27ddc0e71f75431e19e90bea18b0d4443e40b38d5e18ca01bc33d04aa03f401b90c5028a02cc0558edd84523b7403350c5806e09543918e751daa1bec11480ad00cd430e358834e99d733ac0b950c181d6029285fc1f1049a088a810c1f5204142f62d88c54a1771ef4289508787ee343a73bce7718e5393e8438e4f18ad42e636086bd146542de07b80f30bb542d65168a2912f2283c4ef8a010d7216447bb50838872420a859c5ed0c5d42c607783049e1f2c2c7878dfea15f047462d4cfd806a33f22b7c1130add236e39081488b0703942c148d991b223741fb88daa15b13f42bb470b81ae125c38550ab8d663dec854c5f9006139760fc8e5ca0ff0b2419c8e7099fb034467e8066a0ab4154129907ea14f036403350a58dae0eba851c4ad0ae216ea850c5fb08ba196a84fc03701b6019a638c5e118fe19b4638509d8d5a098475c82d10481426e0f8822304321d0c3a550998562425e027809ea06f186c81b47038e061d1410b509589d61442805c03d201532ce0f88cb2a1271d2c1114cf599ea172a848c5cd211f15742db508d8ae20652845c3371939422628686b2a10f06940cf8b42a10b07442968146a107378c21d8dfaa1030b2c1618d6ea0ff093c674507d856a0bf2805c1a5201541ee3078aaf8d5a149a555c4fb0a4d2aa65548aaf086a2aaa78ecf1d00cd41e6152808ea0ef166c3f28724a0eb07c4111507384f238b2838c66d0c3941be031805f0d5a1542836c66d072e350a001c0db04a60af43c78ccb0dea000c033503f886e37c2787c4391c25333e0fa8e72997f0b0c78746f9849e1be23b3c7430ecd32ce125903e995f32bc21c8cb28f33333c21c8cbe8f2f1e643cb8e751e0e001c0a3506b8bda1842834c6ad0a99419e0ef8860a0cb192432390638bda1852830c7a70e95417e2f08604a0bb2c4c0e18b0e98a700d47644b3f967e314c0d18b50967f06940cf8b3ea0b71aa4351852e9b13117c32d4a8f83923622546c39106c92a1e4378875042222c2542ca85151e2a0c0d08a8c950b2a1454381a3153d2a160d2819f15094166108860aa0af13a4756413382e205bc0998e5ea0ab335412c8d20a0a7077c65e504d8192018c02f85bd209a16ea828c06300be13ec2a6504f80ba2c22826c5030a99412e1158721029534ee1a8834f063a0eba61dc06300c2017c61d833d1a7541263698f179e2e2152823c06300c218d2822c06100be0e9418e8352a087018402f8315069d3eae3608fab1d59410676f8148a07f0af4739503d8d5a1ac4101503b85360e0414a503983e240de1658224a06b39b421650338bea18ba7b2c2d91ec940c61e88464a05f03fc0d181868adf15bc75e502d9d7208fa815c383013d40a62b0818aa04f0724080814aa04b1414811c3df0d654086161822aa03f0144206501d839e052a80dc457083d40662038614836b06d46205017905e203c32850158f021f642b347d7901e1f5a807c23b06954036389848aa013018412080270199401e27d86b2a00b0fc4800c5e30c093ffe0a88ffb8a0615d461585509fe70fbc3024ff189fa17442e98577067e2fc27f7c5851fde1a9435086511da21b3a7f7c58519123f3a5f4c3f117d1143e352850f0c113fa622f848c9fcf1ed43fd4fdf8bde3f56142865c9fa702247e8c82f0f6611fa209c6670bc6104c3284fcf8b0a1592779cef310313f3633285e70ca13f2e26a8fc9812a122a7e2c1ad1d2e14527e1c55917e13f0602780a69f7f020403f8d449f7b1fdc4104fb98d86179c7214fb587c612327d9c6b706260e746e24faf897e1a0a7d6c5e10d6a390a7d3c08100fa15e27d0c4c11e413e7e67a85c69f1b38d43684b49810201fc6b0807b0052005c5a447b98f723e263e185109f0f144c3e187b89f0b0e3436c4b49881e1232597cb49189e0d845974cf98aa62e7a673cbbd03422c525c3cb87054633e2561cac30d8d2cbe03d807d165e313a5b9c2a3053e2dca5accb590542339a7afc08100f6134c2454bc18bc6181a5d8c08100fa169c2bc4b4980fe2ec45a481a103462f025a4cbb100f601fc58c819f1691355622485649a3b13ac2894ba7810201f45d34c1f84f211246aa8c1f06823472602c5e304f2112432b4ba789fa15ea597cf5f0682) (q (ReplayFast.packedGroup 6 0x235a471c8d911c6480e1c091d8a3ff19d435d86ce9c8b13ac73c497b846e433a471c3811272236422291ff11c639144bd5201865a390a722c6b710621f4488f838311f925ee22286b7129247744bd48e392e639141c188e2a3ff0e0c4844e458d6e39128fec35b125547ee414876f0fee47e619886a70c0d47de2698468927324e446c897f023a1adc7448a1292730e0446c91d91272047435b88d9238e1adc7448a0e92f71adc50d8e45141d25d61f891f692e3039c04f496b803a3eea49cc6b7238e1adc46c844512720e0441887d123b225c44bd84eb223e15944ba859109a625ac2ab85d4a3b346f48ec846c92731adc222846b070246f449c51f7823a46c468751ada35a1fea8fac01b1ccd47be2c386ce91b31b5c46c510192fe451c88051e184222f02472c5e70cea443a46cc8e511b211148f086b913f627dc417880f23ae46844fa4ac98c2e18442028ac8a3c323644b4519d896633d2472c38111b225a447289f6a1db1ae48ee48d991b243b41c191e123de4674269868d0c7e45ea8f8c63f0d2944763f687cf0f861af488e51c58b0e3c528ced1ef11b243b41c191e112121adc8ce845b010211144818861107a20bc3e1880f23ae24042f686390c1e0f8c20283551d0600c447688f70646471288ec4e90b0e44728f0c8d923e2134c2ec81d523c247ba8f9c31d069d47c68f790ed0d6e47cc8f88445143e20bc40791d7234228728f9ca2523e3077c8f0c11d0d6e1b1c41e87390f8647840d351efa1da26144bf86b7088a20bc40791d7234225f28e2d1c50a06152479c8c2aa38b156c2818f391ffd39e635b8e78a1db471487691ed8706240a8e4c083055943b68e2838123920e0c47488df04221adc41787f921d947261c188fea38b23648e291c923da134c2ea8a290d6e155c4148a050f7e44228f6c11d0d6e287c0ef88290d8e1efc39c8c79034e468c5025135a26a0cc28f5c1510a95472646c91c50d6e471c8e49102a3cf134c2ec51c9a392479a8f4c3f10a29479e08e86b708ae020422288290d8e20bc3df8739101e0d6c51691d7116224bc51391e70c7a08dc2698695219e43842ec51e7943631e487491a3140147168e2897ea3cb134c2ea51e389a61a328e6c2fb05e603328e2d1c912f143964c2867512f93f9e0ef874d05420ef24afc47d1fce182246cc6d711b227dc1c091db11b20e044af50b389661a4a4afc96911cb1ae44a291dd13e123768e2882891b30e0c4af89030706257c35b9191088a236485989092396240246cc3810706257c46c844511e2421c47f48d98d6e237446c91d491c32384472908787ee1adc41e882921ca1ed43fb847d0546421a4afc38112be1adc2228953239a278a811c3dd2045257e1c091db12bd477e4ab91d712a1472e417880f23ad42ce31c90b292bf257c1c091cb0d6e20f43e1811d23be022483891e182ea15dc2738512a3bf1adc4ef91dd842245d28e5c9412396253a4afc38112be476e8de846723b3032c06084a5233e1a3431f82fca3af179c33a8650a3ab178c7a2495f8702257a8e9c08908f9257e4af85e30d6e20a43fb896323a30fdc30251cf81ee0bf24afc6b7088a24e64af8939239b022441e87b507da11f28e5c3f70bc61adc7a251c98d6e471e41487f7200947163fb8ff2a3870fdc8e0c089107a46fe3da847ca37b0f7c8ddc3d10c2946e62058614a317462c4b451b18ff61ff43b887c323620cc28dbd18711d146d61aa89a2a36745ec47451b18d5214528d7c0eb014146b63e18516a3570f7c2ff51a9896617528d3c355132146961ad8920a34705d462a51a18bda18e4308519f894a1a4a8cec50b032215da8cdc4a508cd3a9e2c38ea6a3332d4c28b5197823a2d728cac31d198d464e2c38f9ea3230f5c2558466a31f373c6de84351b6146364bc90eb12fd462e1aa8996a3130d6c496518786aa23b28c2c355133d460e489835912b146062788e42a2ff1aec513517d8d7a3c528bdc35b11a945e6474897322ef077c2c28f9ea2eb178c8b9ce690c0d45c62f19016a2df0f740898e6d08d945b64e4890302fa284a8b5c69305ee19128b4c64104d1459e2c88564a2cb16047cf51638fee343a8b0c6bd0b223c528afc46d094a123a8aec12b0ead3dfe04085210a460f447bf4a9188062a428adc6b512f1456619f85d6a223444443a51578d7221d274ace9506d52bee3e98afaa2ab0d6c49a515380563af28a5c023229545462828030a29f145c288832f0a1d453635f83970da1452e064846ca2930f7c2365147874a1b7a8a2ca430d25450e25985d8a283093430f513f8f861fea86cd0d90d321a6c32b87d70ad143664188bb90fa2436289ec3df07a2183a89dc5570a9144e63568548a26f042c0ca51358d52144a899c3e30c2944c6812846ca25f077c0d6512d8bc23d1255ccab9223d44ae5a98514a253130c67a4e459c8a447a893c81f0d0538062c88e00a24b1aec33686cea24703dc1824e0188363802890c2c916e5447e2758fcea23b144429784350b89446e01883252233141c3595117829e154288ac4eb0e8e3a4c2884ab3943228cc505841b0b0237f23ccc7991565444e1ad893299d733ac0b8511186aa21f27e3cfc70779443e20d861ca21b205c4068656a2170e544e1510987e23a0a883c3e30966123a882c42b0c6d440e1aa89a6a2030d544d650ff901e) (ReplayFast.packedGroup 6 0x184e2f68612a4b315fc36b525789d6112492ac3ed097a144423c92538f661f02928c3ed1c89493e0a88352a49b112488a524b803600bc2054ef589d63bd2924c5f30c29152673e8548a1eb026487a52478d7e1b42922c2e3182d490e0ab854aa483283427589eea3bb0d548ee523f8952115c244523d895a16f291dc2e7182d3be603d80810176031477c523989d239e291bc5e70cca194a919c1350a4d41be2dd906ea46303042db432586460c9401852258be6080a8efc5811c9147761ad8916a2bf457c24651d9859e0a528bcc0cb0b6d45de1e88466a2cf0c8c2f986b29fdf11247f7514b8b022bec71446e980ae1ba2880ce9d13f9434e11b90cd8bda18ec3184fbd889248427c5c5f30bda40d27bfc591219930e62738520958713c48b349db8cce194434f86d093031304044847a92db41647de8e2e9297106c7c548fb897a3f4a470c3d108d5235e29787cb0fa906ae026809e811f235c0d588e1011e25fc36b808f03560e0c51b86b91426240c8bb8a1e8f33077c2e341ab91ae06ac27e8577244a3dfa0d5c08f12fe0e0446b808f21a613f42bb81750f321ae422281ab13c6240c91089528357276c47d81ab12951e6604791011872023c46b90d322961e641c0897f07c628a44a988e7842239aa3ccc8d7011e434c27e85771872287c29385210aaa059c0b2899d15862604473896d03be161c3cc4ac389fa149c2478083022e05d435c8ac31205452e27e84010702149c247804d013e03a4348863f199130e646b84fd0aee023c86984810a4e045c2598175143e30e4481511385e6099a85ac23907460d42664d11312fd2a6e1088cc892d701bc0b8493985a21a3a047c8d7011e238436b808f12d611ac1ef83dd005e11a40658e7d088a2a6c4b98977130a1614908897d232a24e254dc381011e25ac46b846b237a11a406586b907a20f7425280c1088a1a3441786930a42203c17e85550c7a42d48ee91de92d71b5c1c0896b12ee023c1c1898523b2456c8bc496b811e2a6c1c1838123b2451c88186b90fde1e2c8a586dd233e0e3416e896b23ba25340ef83bc95370e0c54d522b933e0e5c50c52038bf21aca54dc8d7011e48ac1c086b9088a20bc4078a9b09fe11b406580c1099e1a3434982fd23ba18f48ef4a9b8d7220c43e888290fee1fbc3f485e324062a6c22285210a4e46148da8e29246648c291ac0e90d2548ce25985550b8a161450552038d7220a43fb85e315360c7429392032463123c349922f809a03a404f520390621f44417880f088a12cc252846d07be331c803920321e623e471488f6a4570e04915522d8b2216144ff522b8d72023c8ec8a0f145a286c8bb88fea42b1ab490a5229872e3c52913c1df1f3d487625e85c4a43704d483d5215847618da470c38111c1476e784848e91c347dc2ec921b11c13326414876f0fee0cc490c86088e6b13f490e408f811e1cd48ed484981121d3239ac08f11ae13f42bb817521a61114200852712be045c42488e912fa0e04664897721d21cd440791d724271b5c4c2484991ae023c1c086b90802257c869844510922404418880923ae463636b89089093100427e852719921ae408b857702ea11144248fe795fa43a2424c6b912be21247f351718c7e185a7f3c6d724053cf62f986109993134c2ec8ec7091d257e2f686390c1d046e19782ac811f235c869838109fa15dc8c686b9242a257c4b5844509fa15dc912846f02ea0d7c04790ed1299023e35c8829107a45c487587f70e6e0b1c3a690e9022e046c29383e321e6343c06b821119923cf4047495fa42a235c869838109fa15dc8c686b912be23c446f821110521fdc1f78d0e92bf235c27e90d30aee3dfc90a85e3070246342228fe7129a2774108808907de257a7f3c6b909fa15dc0ba9213107a1fbc87591470e6e1e2c36e838d1fce488e1aa893ca42b235c869838109fa15dc8c686b9129e488c91290d311fe1ae427e857702ea286c41e81df0e6e43a408b8523242a3e7c2c386d71459488e47f81751efe277c9108a1aa31b05d4222915b1276488c8c6922589a611f28c6c8e912f2456c4bb8829107a46340ef87f70e6e069c0d481170546149c1f18d0ea44723a40ba8f7f12c625dc910c089107a1cdc3a6521f846217e4101521d8a422fc41e8901e835720f404487370f6a06aa7bfd21b08ce00bc011801d0ab23dfa90dc4a508fb15642ea41ab88fa06ac90cc3e3022e149a909c6b9107a1fb439b88290fee077c87481170a46149c1f190f30b8e484c2c39215065e343a90ac5551401484e25e89e6a40728948eb8a1c91b32034401861e91af235c46c89f6a3c30e5c6e44ed18cea475c7688d4291b32364901921524261ae446b882f07021fe48f08944a42f0c741be521591ae27c2909c8d712d148468eb8ed123fd483e3fc90caa41b0fc47c4d0051f121fea905c4eb23db13a44fe51db8702476a8a5c46d07a2452c04086dd074e033426b869301d2123a46bc6d711ad24e631786370c7a08fa46bc8d7127247b2904c5df0c1d481e1fb8e7891c70fc428848d791b2480c46c88e323ee24e41c0920711ad47de25291f6a40f176435b81e712d548161f88e7892d7237c8ee88fe91af0e0447188d9088a235c26985d911c2032c060919f0d1a1adc4bc82fd0c7a43948b848e188da25ac38948d7870224e4222838311c2))) (q (ReplayFast.packedGroup 6 0x33ba5afcb5f053e0a945b74b5f96be0a8467153b1872a0d9a9d5d33f27554ebe05d80c305f94c060c69300a75b0b3c14b53ab8a061aca9d4d1bd08cd4e6e065939aa74f0b3c32e53a58bde0e0c58191bd2372197400d93a3859e0a4a9d0c27906c94e669cc938d16054e7e31c868ea73b0b4c17e539b81820bf223bc04108ed4e668cf8b02a72f1374349539587a200c29c9d19f08c94e468de846aa71727ec9c58a24a71f006c01791b881fb03f40a3538da37a11929c5ca3713ce495c50c532585ae0a6a98dd34f127509fe327827ea3db0f7423251018a4e247e3568614836f06dc48f86150d5a48ca7bbd22d2202161c50641b7870606da0dec6d31d4a4c6a0dbc38721f2247c4af8fa900f64cbc8c193050376185435686af0be217cc2f781b7037a4e140b5814d0062026466492f51eee4dcc222857b26493dde98890f90afe15dc8f68f7706b639e41f68920a71324c41ad897ca70f24441ad893aa64b4c9478a50f98d7243e297ad0b925e94c969ae839523da4c9473c538582a23adc9c1c34d27030b64120523da47a15ea9b3c9bd128e4d9c4b7537f8d6e2d726b5c41b1ad54df6257842ca6974d2c4ab5117939e0e3c4d8506f8d5a445c837537b88b612226c8c4631605362e5698d8b086e3642837ce6d20de00c29bbc50b031a4ddc9bcd2610af547b696f91eca6ef15d42bb8467031a39b29bad2df23da27b29b7d36f23112ace2dc8ab2a6e74cbc6649371a6e60d6c9b85373a42224c29b8d21112f94dbe9888cc926de0d6c4b1925712e54dbe49592571241247e1c1891e9f4724b425e8920923f247c31c83891f461a329b6d33f0d6513de4d88a3713ce286422484f6a6d74d3435953539382161c4de53498d6e4d5248fd349053a013c48f80e901460bf41fe82d105a60e1c027935323054d1e1e79034923f4d2414e9346923324641c7891e922b0e5c48a536986c605aa9b3c30d1b894d963d08850a6c725bc9b0c35b12514d469a889faa6bf372450f535d872a26e29adc34f26b3043c3595357817e0eba9aac3951b914d4e03d9305267e0d2a9a8d2391415466635b9198a69f257413c897ea69728dc13c89cea6930e247d1868d0712013c9a480e90146121417e82cf1ac20ff4200860d070e4cbc9a59182a69b0c6418d8030a69701ec0279305267e0f8c35984e726894cfe18f933ea60b01840639304a6930e249a3c6931f47013c7d1453b8a761aca9a2c95312a224fc49d89450bce1aec18686b90f714d0e0a7816aa683386c6ec86cd1c2d4cfe1908030a67b12a426e533b9af637641b08c90a6731b3c36a86bb072a271a001c05900054cde556834aa66b12f42e55333939219d44e35189a31225da998c58713f94cbe4c2835b126d4cb628383210d654cae27885911d594ca67188031025a148a993c15123d6153c282842c95672acc512532593720fb44d9532386aa263a990c15106a14c7e358834a8f231ae43c8531d9c5a26e298dc6bb13554c664df8e2d133d4c5e25f8e1ea62b0ed41db8ca2a6270e541b25311924a0d6c4b4530f872e0e544c7530d820e042435941e583ca0332985c39521ed4c2625f8c16a5ff12f497f530794c2305a982c05f26070ebc1a853018a1615da97fc3ed1bd9460e8ee9182a5fb260c17489128e271424233445589161c4c22a8e64a5f713ac97552f98bc63fca97bc22f20794bd635d8a029eef25bc4b989850b2225bc4b98f7712c54bce108820d12214bc61e7842ea5df178c328510f8cca443a976c9550422260a893c7f5224d4bae93c8830a5d31af435f899aa5cf03042df52e5872e212c87b52e39db631fa970c3a70db14b7e27584f113d145d633291749c6f135426680cc8faf1f5c71b52dd88b600c254dc6b515354b6e3568630a5b31acc854c5f721514b5e9018030a5ab0fec2934f339e6614c2354c6a90acd4b4608b92d0a5a70e345bf52d187c614a2967c4450ac94b364c292cb86aa26c279bc505198d3bd62c28ef51e6e3a92952d2a51c454b268da8976a58f1b5c34787190d194b168d38962a58746144b952c18b6a1b5a8bac6b50fde20c48ba881f10121a1414f92a8a57f1fe468747858f0a11e27c6cf8d10394af605c87e10b354aee22284b30915342e35e84f10b22342c36952b98d6e3c5295bc30b0d8a205a95ac57f1e294ace3d287fa98cf319c3694307860e194a958c449210d477e27891dea55f130467a52ad871a1b52504ca171e922822955c6bf1e2943fe87f92a98bc6194a952d2a517814a9e35e91c4a54b1d8c3fe52a387e23912950cbe9224d2b7e2bf8adea53f179c3618665253b087c30f529b8b66115c2bc52998e8e4a5e3eb8650a52b00bc28652938a2a44fc8005291889211e2947c7c710614a360198f96a5171ad48ba5289a27e182a7c4c3f71f1137a61f68ded1bd211cc5c65287897e11e2942c6c50a614a0e06085bca503106c6ff44e189c203dc0658302a4e349c42e24ebf888a3afa343c2e70d0d2bee57d8564a4ff12b4234527d8a0a1aca42dc44510b549ee1db8f149e970b9c7a552798fa2159a751c3ed097a3a8c84a52778faa49d63df9094a4e7161c89252718fda209a937c3ed1cf149b6333914ca4d711247e6526985ce1a12933c3e31cf149963ff881ca4c71fbc42786d4a4c312b4233525f87da3a0a92ec4b30afe171292dc3b71f3d) (q (ReplayFast.packedGroup 6 0xcec19c8c1ca7ff05040b753fd823a145a9fdc06100be4fe6357834ea7ef0c3437653f58f7a3a0a638c6bb18e13e3e19e8f8e813b0274246507981aa41e28adc6b922b53bc602b8ef08f2f015c3cb53f38e9e1bec033800504492a3e03a8a8ea7e31ad43f753ef812a11529f5c6d70db218e438c868ea7cf04ec9d953e180a2102a9eec06d01994ece2ac8522a6e70b9c1de535188ae15d295dc5a70bb1482641487bf0a2639e419683e32412390a93bc5851d4906de0278051037d06c632e8e2b0c6d03961c38389036e18fc07291e30361486e31f868ca37701ec040848ca1cb01f4040857aa07f40fc5854f8b985605fc2444ef582a615349be854a96df4cfc88c41b181ca06dc31f81b10802486a0d8c38326e606dc0728f650c7e3cf477a860f0d5a1abc2f881b11f1600c47368ab380fa02047c98fa6836306dc31f8ef50c1e17c435786ad12be0e0c79e92bb01ca3d948af807b0062049c0d88115029a053c2ad842f156616e42ad83ad27b906c609381b70c7e183c2f8915f1eca042c0d88b6f0ab605b25b7c5f10d5a257c9f58489099e05fc2dd8b6e9deb06dc0728f650c7e3cf41fe93e10d5a1abc77a8f8b20de4eca7c5c1272602063408a857b029e115c2de4ef5a7c203941fe8383036e18fc7b28ef5004a030c0628f8b075e16ec5b7855b11a603142dd93409deb4f8435786ad01ca0ff41f18383036e18fc79e92bb05322b240938ef5022a05340a7855b26a13bd6357810b27ce05d42f683ad259a46ec98793ef24ee439450f89ad1dea284a9f7cd5d17ce33ec9f6c32f269d4fae73e8e650aa14fa60a6834ea7cf0d3c9e5834ca7cb05448f5d1eb27c71ac41a653e1836e4f7e31f8610a6a316e41d6935127bb4cc49878dd6a7af10a431750e58cea43941aa89aaa6cb10043074f65880a45c2072c38901c913de2e6868c81cb06dc072863f1e7a3d949ec93cd07064dcc27b53298bda29626b4c2791ad113de761855900f64ca2072c1b70c7e3d949e693d91e7a4aec1c1937301ca2e9c9b240e5836e18fc7b292bb1e7a13dc2f6838305323a7452c85b9259a4ba40724a59846e18c2072d331261e296478a40a381ca028a9b9d305222113de0db863f1eca4aec79e8383053213dc34782fb0c2e4f5c9b94a598d724c6c52c53cd8be20ffc30744f79eca06dc31f8e9d0b7204d495d939107060eb479e86110d5a148c34782f3048e09b40b084f725d24cc49e64f65a3423d929edd06f0af54c5698a93a59b060eec6555399a74a185a7b2c1b70c7e185c0db8f650c7e4e929c5c3271ef54aee40981b69ecb06dc31f8017002a45c4025826d04e20b4417d8f650d1a13440664f65836e18fc79e9171009609c413682d1048e0bec30885ef0d5e01445d48383273205bc7b2868d267a4aec9a0938aa7334e642ad53d9880e45c29ebc40707fe06dc179863f018a032499f83af27a20ffc2038e6d029a4f5630893d38d5e0d329e8c5f3279f08bc10153cda61e29a478a53cb84660eba9e4c4eb0a294f060b3826ea74b102c2f88610a73305449c7c3af06994dce26e868ca5774aec3468575094a13720dbc389036d4dc6718936ca6df13f42808ebca6cf0c8475e5331a45a4cc45065365a6ee00c295dd33d0d1949de4fa867513ed46962f9938e9eef0c7475b41e9824e1d5a0dbd1a1070e07a40db91831eee100424691bd2466100435686b109fa457c1c1865d1bce4cda7bbc1e9036e3ddc1c18ec29eef07a49978e9d25ea04d48c48f01070646941f1852709fa49549df8f77199211249b951a5a34a1ae41ad883d126224a43d28e24a34b25f44b7895d0b0e38941ca93650da5441e25e8fb58b0e3c82761c13503ce15642eb81bf0ade148a0f4d1a1070e07a2677cdc5140907a68c1932f036e33bc1c193051d86134c245844503ce17642bf9371199207a43494ec399de43e40db91072776079c9888cc91e023ed41d0855724aa177422484b31d85441e87c939926224f042ab8f011f6b20f43e18fb506b6497c4b74fb5a4be24a2780d1a512c53b0e87c883d0f6a0fb423c4d8d89663b0a677d0f923064cbc0db9189262233bc6c6838319923ed492a883d0fda3c049b892bb0b893ed666493110b0a4dc42228fb51c893636581844508be495427585851b1a441c57d5255a3fa25ca6c6d277223d33be8c4932f21f2460c6778383199220f43f787ed109e4dbc6c68f018afe161c7ff89bd072a4d9a6c6d1ff0b8a12f44f04cefa62246248c1932f036e17bc9d2938707064c145818445237a4e649e4855b19de3c041ad82e112c60fb46c64f0192522484274925499df0f8c780938f16be0e547258ceea79311840408fff2756428c09881bf03ca3c0c9e253c7862a331a9e0c1e719c64f0458153c5a74e1a4a153c279054d4f0e2d18c54a783175c2b881bea7334e949cc53bf8bde18529dec4491da14eee9d493b9a736467a5a4c41b141507a6269848b08b2117c5a485ef274e07a42ec85dd0aae16fa9dbc3ff09fe149a9dac6a30da53c064ae89b3097a1ae478053b38af601f401853959c5618c29a2c359127946ee4a2894909d64d128a9d1530525338e2f78b691605336e25e8cf496d318540288ce296b32d646a48b69054a336a837c081272933be67b8d83054a2e0a671d1bb23712dbe35685f317ae154442b906e96bf2d7c6a78b790546) (ReplayFast.packedGroup 6 0x13ac57d499993320e3c4dd54df89e214baa6ed3a70d1d2bc621c843515e1536e0ef8eb2988f17b4623862e84d74684123826aa7ff005c9ff533583be4cd2a6cc313071e3712a6bc0bb03d9535626085ca9c9f022408e81ac96db534435690e4967320f439b81a6910709e4040807b00fe01f40448b6d167211240be8882977f393c5df5297880246ea7f7c449252e1592559c0c51565339e947852e989b0e548be4c47818a00a47ac842a977b1abc3174bb784f251d47a1914c975b08dc1374b59811211fa5a5cf191c592d1e5a581a318992d166738bac967f2d1462381a3177905de0bb817b1dc5230e0d18b469173535443648b7967e2eda453c07b00fe2d6244dc0c30755222645c88a7116e230c44d8fef111153561ad8878a9a701fc03e83a5242d5346040807f0cc1533e27d85530a99078e0d081e2a99b15f445154cb8a3e103aa64cf19280d531e017802d064d4b7627e8527027204d4a48812b25b9531611b82f70c7a09a2557c401155e2e5aa61c02d0a1253060c9857aa97f123c24583e3088a104aa5ec3fb08b61232a5dc07f01023582a5cc5f3172d52de2d886d6a96b379c84e865ca96718dc4ce865a9e9b097c0b548259e9a2092a58c4590cb552be2b885b68907120c07584a509bd52b637a8066a957121c38a54a984ca05baa53c4d929455296179823304dd528e0f585dca9430c3413c836aa93f1924318549d8d7e0e74793529d987a3c4c5e050c98d864a72816d0c90d1d0d0e31b902d06861aca952c2792549526e29e899ca05b0b64816549987ba15b423654978d6a4752a4ac3a512f5524e27e8523292331042bd548f9b720a527ecc01b1fb1523602680a6a91712fc3445489880214825b7cb6f00614fae31c93eb0d19521e256858ea90b4cfc8555483887a30ec84a4d29858e0b0c15d8d28952f07240e08a96a903015406d82bb0171457627e831d03224572a3fc4fb28fb05442a64f338d7a3ccc369547b8ab214a2051c04701452bae27d8aeaa8f333e42a9947780a21482747ce8309d23a3aa3ac39d06260d926aac4f11aa951ce0a8816ea8e3199c329546f8bea1972a36c105021215da272c66d0d761392a35c4d3091151a619c8d26966f06940cf8b369a4f0b24114484b9a4e203c32889db0d32212a693c853105e1a5c3684c51894e10c25e4cbc9049a095c6934bc999e2094466c4bc78baa03d42eb4b4f8d6e1fba59ecb3d0346067c5a74b3d967a06946284bb7976e2c825d7cbaf162d2efe5938bbb03422f3a5dacbb503422f1a5dbcbc903422eda5d7cbaf03422efaa33c92f1226084448854658412082c4bc5463916a21c410888788e0700fc152870320f1515e0668027047d4fce01c9456828f094c9f941018202051aa2fc5ef28bd5186146865ca8bf4e9c7b94bf99b720a4a5f7cbf908722fbaa2ec4ad2061516e1ea840ca8b336e4725545784b2019aa2ac0f709bd45de2529176a8a711142ba54518326513600c944ca89f0c4c1b3544d805a10329c5c02f005a4e2a696c33d1a590ac61588202a89707e416a823ea8930b44182544789560f5c7cb544581ee097c037544380160044739544187a24982a1fc4a3092e1712a0bc5ed282d50f6251867ca877169c2bb543982a205c2a1bc5810b8d50d6a19933f1d6d50ce2fb84270c6550c679e86170c220cd41ea8051025200c2a17c6ad0aee15ec1ef9260a85b1b5c2d8942b895a1192a14c6b10a951c5e38b861ca41313a490454278d6215daa12c5f50c61508e24784e308b21232a10c2731fc9507e8cf865aa83b08741a5541b900a214aa0cc5ef282f18ec308541588c615d2a09d0f71e2631faa08c7ef1001502e189874d071e1cbc78c83668a9339942a444178b62105aa02c9ab06aa25f2950ceb90485413e03f807b056e219a7ebc62b1ca53c36078805d1e193a7e03f82d50199351e07f81c1030d080614b82930402196a543c1d11fad232e07584a50906028400e8464916317bc32e488b89823a7a0d7c1af10ea225c6a386b91152018402f835506b621f4434904506a20d3c1c686b1209e2314950888b2252232a445d2a1110a1ae467a84bd11165014437838b04f204d47f285270efa0f8c20087f711622a1c687540580c20174a00c2f704cd4a8602f805d03aa502c833504fa7f6411445480c9018e02f4010904f1196197432d86d7052616dc17b845f272d413e822888527f6018402f835109860e34827877f1fca4316139865ca09f19fc031806100ba1e8c31b88bd04da387c89986409a8f21d4030805f00ba156c0b8816f03aa045c8888351071a225c030805d06b622444348c790f8a1e34a0283bc9a77130c9504c3b8f7a1e7a60ec38d1dc12bbe2fa8832835f225c0d780c90b7a22a4063806100be351c8278aef1a7621f2577c8d10d7a045c02e8c3b218a224428f8c1d209210e421a8aeea18b234460e8c5aa09f50044544d47819216f4454806100be01740b581d511a250042e387e71c6a3cb41c68c1d218906be02f805d02de234406485bd1152007c00a94110282225c2c3904f00be310c0308d4700ba05c412a833d035e06e46478ba301a200d47b85411817a017c02e813503da05c2a07c38f280d5036222865aa81704d40b5540982fa3d22a03c30d06cd501616e82669a5b0cec6965403886e37baa00c8d10b0e225a60ec06100be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4a3adcb2d0eb6427458b805902162c4403a80ad039627143878ed50672412a4e2c10d0216128c250849d16522c845918e7f288d1d6e30c8b2d02162c440e5838d213a2c5c02c8075021e043405680fb005a00ac35985f50bda40ec58c837d03ea0d843ad827d0502193c591957f0172333c776818b0aba2c54732820b16521b7c36689c4aaff0434085802d0946125c2508b29164a2c8473f8e408eb701d405680fb0eb63c4477687090316128424e855d164239f4591509d829a4272a92d52f2a4918b631686b2aaa70d7caa9556d882a549cac99532a13b043c086802b048e1acc7b8c629165502b6596959b2b320ae401582c1163602b42c78d27ab020902056c2c11636349cacd9599057200ac0568247047e098481940adab360b1c58c865905822c6c1668b1d1a4e2c84acc80ad057200ac19b832106921acc587850b02262c447b8862f213a2a0ca7f956d1649427621b8b1f1c9a55627b8c2410492097c58a8a8300723dc2693cb2d059a2c7401282b9003e427459184ab019a566cacc802d003200ac16382c11a4e2c6458d865921c255fc11f82f50526446c9ac816aaaff427459184ab2b360b1c58c8659005a0c84abf509dab3656642228b2d05822c6c32d909d16553de600f802501e23de2acdd599165a0b1c58c8bc5059a566aad0cb252b3f543c590559d870239741be5599ab322c5aacdc36f163956661658b2cab2f565c0fd81fd29ee2c9aacbc02f085d485618f92152405409e165852d0c36409aacac14302d555a61db80f31625550621d8b1f1ef610e45908b2b164e427431594f7085d54ee24b82cd1e0d037e58b81f1164240dc3a98f1f1daa1e7406f9541165214b4a9d5541962e2c840f890370e9e39d478f84a105960164a938b132b222c940708b2702c255045878f07067a55a206fc4a10596186c02c95271626540c2108b1f0016012c06f8b292b222c94070870f2a822c9a06fd5271626071c78380cf01be01bc58d8265165553fe132868b29fd564e132825f0c6909fe163827eaa1b549ca868b12ab2312a40788b270b9a138c595868b2b1554d6a9a8b169a4f0ae416095511635236e1a088db1a4d54a676a9020a18f549c5898b0f0386431a070c0dd01c254a2ac7cb252a1f10e4a878a82ab1b36e414d4bd3853611b41af8bd281b7037c06d9529aa522c4aac5d5272a6556262188b20ab0f18ac12055858942128c24e8b211652526c59143cb8dea1c6c1e5558380722c52ac0c261165532863cb8ca100ee002c58c84210c32379aabfd1190855526632e9498aafb01bc541557b84b62c52abcc0f315a155de21c8b20aaeb0d24a8c55739ca63db2ab8cb2b04c22c6aab7c263198555b60ed8435163d0b2619d81f1049a0b24111956b8e9e3c7c73a8f072ad3001c0a2550786762c3a825d0bf16293fd67fa814887730ee4589467b965a1a0424b80e30c320ae4065852b2a0e2c3c02b81cf1cf62c5c16a8b191b3a1f8c33d86cd2ac139ee0e78057068200247838f1b1e3e00341154009800e002482542ed8d02038c15c82d905ae2c5c58c9521162a32fc73d82ecaa0f109ca83556780ee32caab2c2b905a20b4c58b8b1d03ea0d04813c22b0e42409aab1cb2d0942128c59095619652557e29e8b26aabb2c3c1a48b1ca6b30d240aa810d26b1556e0778a8301ee556621c8b24aa6f14ac2969536aaaf54e458955558af616faaa9c64b0535431e29582cb2aa6431c58a55538e9e39d419e8148998718ac661842caaa3017407780ccaa9f10e459285cd164d551607b8f6d1649550e58d80cf2a850b1603b82c51e0d02deaa28a830922054405b8b2509262c84aa3d0031edb10ec58f40b7aa8a2a0c05780b709220544aa68edd866e400c628842b163e1864019803b068e2c5c12a8edc85870af41618b1b1eda2c62aa2c15102ba551c5929545163a0d14aa4954d9642552e2508b2caa9300cc7205547892e2cb2aa2c3b71625550e9f98b14aa1b10d4a868b1eaa83070c0b08b0eaa7f0b04596550faa562c4c21a950eaa7b1b242cf553baa222c3aa9cd52b19fd54de0aa8b0eaa6b18ac5955533aa162c4aa98d52b164954be1318b2aaa5b0d7c1d9552b887254a6541952782d22c9aa92c43915050bb614f824b05d947d612f91f500dd548e2569498999f01dc66754ad80ee01e458c8b23094a3382000c2291ce23ba400094acaa43092c58a5177890245daa8fc24b053e206aa8ec481163d546e2b88e7c996732cc58a4f8f9f1e2c3aa8cc3b51639545e1c18ebcaa2b096458a436382ea0d8ca89ca832a230584593550f963e2caca86c1db2a170eec58d436380ca10dc21c8b27163e2c94595815f0a7e12a42e683630b6e0064016810d021e1acc306840d090215eaa84c24d1629541e21595058a822c9aa81c61b07821284210550186de0e247254f759eea1542a7fcec120c953f609a8c40a9f7148c74d8c40a9f3033436b84a90d252bb617d869501e209c22e1c5c315da10e46f645c3886a10dc58244cb8b86132a4d4c9a9071e27124c6c397072a2632a7bc5390d65445e9879116a9eb4cfc1a654f38c8a1a32a78ce41003a5112a77c5ad0dad53b638e8f1104f953ae0a8855aa9d301340a054e780a20502a72c04b00dd33661e8840e958f336412d8ac6a9c747b423294c70d6553862dd8ab301992bee08881929377) (q (ReplayFast.packedGroup 6 0x55321d9c175015e2c84015871905b21c841d9823f066e552c33e43b387662c6c0ba871905b21c840088b0f039201d40578b2100ae02b4596956d09422a0c3c78493962a1bd49f943b380560eccac08e66876701d40088b0f039202b40ba871905b21c840578b2107662c9424980fb066e3bc21d9c1750e320b6405780110766098425a47218c3202bc5908011161e03ec00f80250056033c07080db019a2c9458d83b3095212941308e6716522c8c19b85ae8e3300440158b2b0e32036c58d82611cce0c841a64719963a2cb408586cd815e2c84250867d80222c3c03a81c901f602b477843b3977a18bc3568114815f0ecc05795348b3b004419e8b0e815f0044587833d015d12460088b0f003e009424843b3805a0ecc21644918e3203dc58e8f6306822c5a1d9c0af066e0044587802b0196091c0a3c33d162d02be05784af16520044587849103a2129c59280e101f602b42558b2300f23bc2057c011161e02b40168019085610b4295861907662c940578a832a4e3de40788b1300de070c12482351fea2c5a057c0af163600b421585070a5610b40088b0f01f6167429e8b2903a2052c73a80db0c32004458780ad028e2c5c3168111165a2c442518a8e8b3b00b421585070022557c2a540af805a10acab180ae876700b4215956101c200b421686190856141c2958011161e02b407d81d1092a3c6c03a800916222c5c088862c86c73f5c59540af80222c3c07d802d015e0b4416982cf162e2c7458c842b085a14ac30c901d06731c8481040af80222c3c05680fb005a007c01280cd019e03cc58981c31de201d45888111022602ba085c0112a0d016625784ab165215845914011965a004402c8b1b05a60b3c1688b1d16322c5c085874b06c6186419c902086c7042c3a5801100b22c6c1688b1705a62c741678b1906c62c8419c883686c700440658f9a8217042c588801100b22c6c1698b1d059e2c641b082d1162e07d41b180cb015a03ec0168f111dce0a040c5864b0c9e15742368b2280b3004402c8b1705b2546202cc011017e006402c824904a655f202cc3630022032c0858b1100ea02b401680591652128c0878b212022036c6678b1905ae41fc58e410f81b6186c65940af909a2caa02cc02d00b2125c2508b2507662c8202cc05901b60d8c008810b162201d4087810d015a00b43878ed5015e2c741b1810b162201d400880cb005a3f8c590861b20fd02be06582d7163207d481b80af16410d8e0858b1103821eaa057c547165639bc7cb401182162c44016859d00222c8405781cd1fc62ca2057c025003e167406680af162633fc59695791636125c067909d162e042c588807506c632ca057cb2d2afe02ba1d9c5471c8102be0858b1103820d8c40a8b23165a1b34012801f0b3a0334067909d162e016403a80ad01f600b401580b90e1e3bb43f180af199e19f458c864b17a50d8e0088b210b3a00b480840af82162c440e0859d00222c8401686c92022427458b805902162c4403a80ad004a007c2ce80cd019e02e4776881516461b340578b1d021e043407d802d1ce2333c19b8b1907660d7c0c5855d08da061e32c86b2802320545918b2d0d9a009400f859d019a033c0578b1d213a2c5c02c810b162201d408780ad01f600b430d84a12a722c4c0e080b90e1e0d8c738872b1ce63bb43f18b29030e0cdc008864b084219f42c886c92a5a062a40acb2d0d9a009400f859d019a033c84e8b1700b2042c5888075015a03ec015849d102a1b244e28b210c3654e458981c101721c3c1b18ccf1dda1f8c5948b192052554c33e49c58b3a00b421588150d922cb424e8025003e167406680cf213a2c5c02c810b162201d408680ad0a5639fc59481cd0ac202e43f085a0902b2cb424e8025003e167406680cf015e2c7484e8b1700b2042c5888075021a02b407d89c5164220540a98e7f07662ca41af81cd1dca40a240ac9c516422cb424e84450d9a009400f859d019a033c0578b1d213a2c5c0858b11021e02b407d802d1f2e186440a955516512716596909d162e186c3668025003e167406680cf015e2c7484e8b1702162c4405680fb0932205459483630382555a1b1c0751ce20cdc1b1481580b201d40e68e7101720cdc77683b306be40a2366c0250b3a427458b952116365544366459da13a2c5ca84859c8d9b0954541459da13a2c5c366859d163212440578b1d02162c4440a8b21095e12ac5948b23165a07343278f24902b563c366859d1632124484e8b1702162c4405684a709522c845968b290c36073466746cda13a2c5ca8486cd150603643d5cb130eb7057c59346cd965a038459284a701be2c522cec10b162216740e681c116522c4c25784a92a622c822cec59d095612945908b250872544a2cec10b162201d40568491213a2c5c02c80b91dda03ec0158b230b3a0a6c1af9029165212bc590814d06c516765918b2d092201d405680590e221eb438787e30c962c0c2ce8561165212bc2548b21164a186c1e38677097e113a2cec491005a00642298451078611bc2068b1e830f15dc23640af82162c440e5909d162e02b407d801f004a00ac596875b019e03840668b25094e12a42528b2116522c8c30d86cd0ac22c9c05788150f5650f441f864b20762c62057c0e1164a12a459484a5164615840578eed0fc2061c2ce81dd02be) (ReplayFast.packedGroup 6 0x568434580d9162e0984a2440d99656568434582d5164202bc54180d916460ecc21b8b1e8767120426f40d9ab422cac34582d5015e2a0c1d980d91626138c248c5d3164d0ece03c95a1165a0b2c59084a116561a2c16a823f015e2a0c004950909c62c9caa785d316522c4c0e38e7107660cdca9b42ed84aa32fa16acb21047e0b540658b2b015e2a0c25a955885ab032c06480c5165602bc541824904c22c5458b8039165a40e43a98ee90f3a1bd48538b1308722c947b984a516522c8c41a82c98eb62c3a11fc23f162e0b2459082cf8c362cb2164cb2b0c320b245928d371caa30ac24642c9815e2a0c11f8b170c32038416484af16522cb4165843b163e0f3c2178b270a8219f458742c9815e2a0c30c9572858b018c0668029085908fe595826105a208fc25a8b24847f1864acf82d1021d08ae75c824081bf4d6458e40af9656549c58980af04ca542a057d58b2a4e2c4c0578b2501c2544458781c300ae03bc596849700de2c5400e80df1642330c58b833d059655ac85f40df815e543459240af84562cb4a888b0f2a4e2c4c07895911652128c58a81c300ae017406d953f01be02bc1318b17067a42fc1648f1f163a52b478340af965a5444078806f003a390466180ae81bf54fc06d8b2d2a222c3ca938b132b222ca425181c31642037c296801b00961e5c58f950307822c5c21082630c32328419b824281bf2cb458a80f100de092413180de845753fc58d4187838e2c4a0a5c1d103a65572087cb2b04c2565cac3410b99622c9a057d0c7162d02b667f953281573e3c5414011aa023532005cebd162100260578b212a962cb40048b290156002c0c3810f162202bc5908011161e02b407d801f004a042c58d8f83164a052c58981c308722a0caa884ad164601e4665414b81560024594801f021e2c440858b1b1f062c94057952b1641042e0578b2102162c5c30d8009165202ac005818700222c3c056801f004a54841d981c3058a2c4a055c18702162c5c0578b2100222c3c056822b01562cb430d8e7b163a0b4c16b8b1b163254841768cbf164a1d4c3ce8d8f2a062c8c7268b1e8157032c0c3810b162e002459480af1642004458780fb0156038406d8b2516361244167814b165a2c64391861b2a5108ae596822b021e2c440048b290ae22c8c2ae818702162c5c0578b2100222c3c056861b1cf61e5458e864f05ae2c62115c0cb030e00245948011161e03ec05580e101b62c9458d8491059e052c5968b190e3a1e9c11f418782162c5c0048b29015e2c842958b27030e038406d800b164a2c6c06585cd09220b3c2db8b2d1632186c8109061047d061e0578b2100222c3c593852b00122ca40878b11003e00940c381c3162608ac162c6e72a6108ae2e780bf019616dc0c681ec830f0044587810b162e0cf4596810b162e02bc5908011161e015c056861b030e3c1c78f822a830f02bc590810b162e186c0048b29021e2c44016807700f222fc58c8b23095a15c423686590c6d042e08582d116360b6458e8187077108fe0878b11015e2c842ae8571107e2c8a0c3c10b05aa2c6403b80ad05a22c6c06d8011161e015c16c8b1d039e1c443d68b2d01960024594810f162202bc59081870a562c9c2e783390b6e2c8c2ae883e830f042c1688b1b01b6004458782d9163a073c16a8b1900ee0b12085c10b1506043c5888113005a006400f8025005654bc11f82411ee24db2085c18702150ce625694ae830f02bcabb410b80122ca4005810f1622004458780ad01f6007c012802b164a1b9c2548b13019a070c0788a83021614ac59385cd0b6e15c459180792b061c1a085c0091652043c58880af1642004458780ad01f6332c03c843716462c7c2b88e4c8017007c01280cf01c203342548b24801300ac0048b1700160b640858337047e061c06d9570830f043c588857f0016042c19b8187163201dc0088b0f03a202bc590852d058b02b407d8cca830f1b5c39d410b80122c5c00582d900222c3c0e880af164214b40878b110226044405680fb02163c6c03b807916322c8c1bd81871789042e01580db0b5e0b1458d400b80122c5c0158b1d0216002c06d8b1b05a216bc162c6191a4d002e58e80af164203ec0088b0f02162a1c392879d1dee002458b81d10a5a043c588811100ae02b40158f1b058a002c58c842105aa18641a682468013167438c8b1b015e2c84596861b0672004458781d10a5a02b407d85af00123c6a19cc0af1642004458780fb059e0b4c58c8b1d06820ce45434719965a036c0088b0f03a202bc590852d015a1b3630d9521076519f60e88b7287671caca218420821f2cb41d98b1700222c3c0e48075015e2c84250867d021e2c6a33ec67d019602bc59083b3162e186c0088b0f039203ec16782d316322c740fa956506c20d04813852b106e1b345948b270e9603847738b252122062a33ec0af16420ecc58b861b00222c3c33e833d0b5d19f60088b0f07662c5c19e86cc845708ac0f88b148b5f02bc5908011161e03ec00f8025019e03840668b250952129459485af16450ece01583b30cfa036c58d82d11a4d19f638c8011161e1e3c16c8b1d067619f23c7c07500222c3c0e480ad00ae05d41d98719017239d40578b2101f600ac1238241066e0c84a928f1b150e0454592852b1652142c59384a90e4317342db4719815e))) (q (ReplayFast.packedGroup 6 0x163a000c00b161e02bcaca800101e62c6ca9f80b5015e2a0cabd8005000e000c58b80090002033c0578a8300aa560c7644009801201dc03a8b19162207e40084003aa12001c01d8003000b00040058b0f03862c4c67f81d1165202bc541843b163e54ac5908fdb164d000e0068b1b2a12002c5878001019e03040578a8300aa3c1c76480031e3e0014295822508361864ac4403b80162c3c00080cf015e2a0c03b807501622c64588908b0ea100360058b0f0002033c0578a8301e62c4c0e18b72800f002c5878001019e02bc5418b1d000e2c5c1a0814a800f002c58780af1506000401d8b1b01e62c4c0068b1d019e2c5401c8059108e019c00383ca80b302bc541800101ee2c941248e6703f6550201dc0af150654540578a832b06002c5878b1d039e02bc54180550002033c7648b15163a02bc541800700162c3c0e78001019e0cec05b400d80162c3c58e81cf0002033c0578a83066e00ec58b800d000e02ac58f8b1500b22c9407b80b71635016600080af096602b407c8001018254e402c40b7828a3b7c9f940ad8016000405780f302d502ae00080af150602ac58d80f708762c92055c001015633fc1dc400d80162c3c0e780af15060cdc00686e3163501661b18b208077002c10e83508017000401d80f7164a002c0578a83164e1504abb403b801600ec0578a83000210e4056400b8012055402c8b1b001655d458b400b80162c84167805916360af40578a8304a600240aa8337000208a477486f52a8501660058b212ab60002006d5690001002e00080c1015e2a0c593815f2006002caa280f8801700240aa8001019e030405e80af150603dc76e8b1b1c82314416182bf0bee037c58b400180022c84006800b095e2ca40e381d105922c4a005c05900162c940008b21015e551c5414059801a00045908059161e0744ab04059800200eea828b20801b002c59280af15063db401d8b1900fe002c59280b500022c8403180d901c22c5c15e80af1506036c02a83cf001a3c1c03c8b23095633840668b1d00b219ec4ce405980022c8403c8b230956394a006c03b163201fc0058b2500022c8403180d9001a10b467080cd085619ec58e400d9e3e02d40008b2101b2038458b80db09562c8c03c800d085e1864659400d815e2a0c02a80d901b602d40708b17057a000459084ab164601e43848ee704a6032c01d8b1902162c7405b86c907622ab419b835f06f6088c588800d00b2062a05bc0d901c22c5c15e80db015e2a0c02a80b500022c842558b2300f21c443c3825300162c9459686810eca0a74065803b163219e4593864b0a72523a01dc00b164a02d40008b2101b2038458b82bd015e2a0c12980db00aa07d46678d9d0c321d743f1843b163e0f3c615842d16462cb4065864f0d020a0433c83951e4a2c72005c001164202bc54180d901c22c5c12980db0016186472a8b1f007602dc7ae87a8816f000459084a70016186421683bf18a202dc5918b2d00c6051c0878ce11632193c05a80091082113c2ae846f1fc2060459481c7039a2c4c58881b3032906062a385d120b9002e05b8b23165a000459084a700c6051c0878ce11632193c0708b1703ea02d406c82bd015e2a0c1298009197e1d2c3a98f110f4e1e1c140867706be19fc26f846f08a215740c0800a828f02dc5918079028e03640708b17057a036c05b8b2300f202bc5418055016a000459082530c32395458f803b1d91051e05a80d901c22c5c15e80af1506094c06d80551ce60014764410f963a129c0e781d3038a2c3c5948b130a8e174436c85bc816f00045908c2b0c3202dc58e80011642267405a80d901b6038458b82bd0a5639eca828b0e816f000459083d7094e02d403180d901c22c5c06d8ce11632390461586192ace2c9c2a0949b161e074459440b5964e561459640ab815e10ec54140018012000405a80ab021e14ac05b8154800300245938001047e0cdc0a38b0f02aa14fc0af81871651051e11f80e1028d08fe0708b17015e2a0c06c82bd01b6052e37c8b148003038458b82cf01b20af40578a8304a6036c00480ab021e14ac0aa83370001043e0a58499093e2c8c0878b28829703640708b17057a036c3668b2c821f543c59284a9015e2a0c21b954f2a3a1372055c0d901c22c5c05780aa81c3038416c8b1d02170ed406c40e180c203640578a8301c22c9477d8b23021e2c8412e810a821f03845928061094e03340148b2b0c5605fa085c0e1164a018406c810b165212a474f8b19165a193c08784a9015e2a0caa784e2821f2c6406d867f03122c52085c0d9164e2cb408581c703a22c4c0af8b0e82170b0406d80af15060154394849281c32cacacf80d901b602bc54180550c56042c58a8b290072096424a8b2d2b2e0b04123814b18562c8c03c8ec881b32c6c59580d901c22c5c168862b021d03860578a8304aa2c5413f8b25163608fc07086f51dd240e459640e1815e2a0c0708efe84ff2c6c06c8063047e2cac0578a830d16129c5968f6b09c62c6416382d5162e07d413f8249044a2c5477480390dea429c2488b1284ff2cac06c84a705aa2c5c0318f6b163207d43458b2d047e0c1417f82d3053a2c74176874b0e9e3c443f0827f04fa2c8c588899d0a5630ac596862728de335ca8d855d10762ca2176c0af05da2a0a16ac26105a218ac80440d99656) (q (ReplayFast.packedGroup 6 0x3c5435086a306ca0b1c05c89ef12ee465c47e40b980ea1fbc3f48f9f0f3250fc0ec81e110be23d405c8b5d1dda314a255c389095615fca5b83851e8624245128f8313093d0e1c08389095615fc0ba83851f360e547f086970d3a1b4c7a193b09fc30e544188f151e321a8c9d84f9b938223bc4ae8f8383be3e0a7aed3b527613bc655682b68957140c255838907020fa47fd855115f63bc271ecfdd1e5521161c7944e8957140c2ba838907020fa42a884ab00c61114a5b90e5070a2bec35985df1f362bfc71e897f1ff621142f68f5d22b64b3424f8667202d236e0e788da9f3746442fa8c2a9c7b140c2ba8f9b070a462c71e91829f371ae4281838107122bec35983e91ff620bc41e85ed0ff21f0c39491029f1f2d3c3f486b707da12f48cc85cb034a3f427c1c6b91f3d3de68aa89829ee324bc7b6c35b12f13d76521868e9e4b287450f91ff14493c7e30a93bf285d3c7626986949e370f8c8b84f07a646257273fc5a31cfd3bfe2d191e49cf7140c2d88e7b21793bc6316834e9d932ab45e283509c7b406c1c483811996140c87285551ede3b142908e3d0042121473f85b11d920adc0fc828327ba099a772c261178a0ada76fd44d29813b761a7834d27961e1a764c2ef05ea5382762c50321ca3af62aa8f6f20a2339274fca2103be241273fc50318aa39ee1f4854a9ce71d544584e7186b62472737cf191bc1399e25e90488a7f14fc7fd49a983264f0a29fc53f07d231524c6c98d1351394e87488391bc138f69e185a322b12dde0ba8b769bc30e54a034d9f8d625632086c10d02a9367667285229b1f04440cc4d5189e216442974d47873a3a9269dd2e90d8a26c269bc58119cd349e224914a91af13c446b8d5499ff4cc450c4ce5825604e40184cd7829a52120f1c1c103c5333e35e91ee988f18e46234ccb88b6530a661c07729012dc60158b70965b2cb436c4cb386921502650c5f928c132762aa947e98a7067c6a34be980c23a7a1b1c6c925e906e60dc836297c313eca3c4bd381d652aa3dcc6b70f712f2e35c8fc6977b0c849ad4b7180324dda5b0c6b9256d2cb682392c696570c7c90145738ae645ba01bcbe1185a00dc69840fda0ee03f20f1c0d303c52ca61688d3e820307240804b27809e0f44242840c876712941d945c38ae23992087c5c3021e3782592c6af06812c8e09d8f6e9643171475f8564963f05340b54b1d85be19bc3424b1ba566389253dc4db14f52c662c39048962f31843cc4b158986172a589c12b15112a0e2c38a82962316cc36b4b0f8b0a4122563c66d0fad2af611d82029543106c7474a878d6e3a22541c39d1e29285e2ac8e9a938b05f497549078bda2e5a411c3b510451e5e2ac879691bb30d48bb8a5691b3079c2ec479799f213ec3cb484d8d6a178446e4847809e3eea420d13f0c0920fe5a9925e90770ea436c410f821e37e241bcbc709be175241ac2e70cda3b14892482b8d620c7418f819327b51e4e08e81a68e371024207804f09151bd650b817d120d127e4c1842186aa26ba110c221146219d451a42218cce19b45174073946628e43328a36806b01cc02a80d118a5003e068803500ce1bd438d879300e601540e8849f210a14b4764800f0292088421046e7894e03c402e82d1288a53c48fa801721c21b9c8f54663819a16cc2bc857504ea1ab48a386df193a198a40ac0891c7a0ab23f1c667224e40023ebcf8d0d051eae02894ca8f3b0f8c4788401200223fa3cbd2430bad1e5614882028f1f0c341984787869a0d3c16c822a8f0b0b64123477988921f5c328476d82fa513a3b2c31d16fd08a61c682288ebb0c4c415475b8b623ffa3a9c5b10ea3140c57f473b905e3c543fc8aa08e5708443fa876d23f11ca61f8914e8e33177c32e470780b21ab45cc46f987e24662371c3951e591b360df838326dd1aae09086608d53178436086aa8d031604790467d89fa117ca4885268cf7213c33cc77b0fa61aa41b34677806610aa32cc1c31e39189e0288f668c4b039c05245af809e3d9a2cecf132001150616c83aa89df07b405f83aa89db09e491b410982124542251c5a90bb61256253854e892704ec29184918d620cd2228c6531ea20d921efc6b909860fc45f48d3b1cd639e467a8c170fd250fc103821309da13bc0f081d905be3b8a1e5c315278e4b5a1dfcafd1d650ee60828194876301348d7436381ce01340504341806610ba182c2371d6e4c840a88f770d621abc2a5854d26ae12bc21380cd26da0b4c176c06b04cd0b5698789b0859f16146cf856685930e3c716877907790b0e9988a2485832b1c12a824d15790afe01790a105310a0622f865e84ff0f7c235425985e61a3a129c4030a4d08fe18a8137066908a61398364844b0c545bf81fb86fe0eba0fac3151d6d071625f8f52831725544a684c11281061e04084ad019900160028b7b16c20a7c5b84181863a4d9a0a5c41b0c49051e8eb85e711b1043e2e1843b15e9042e2fa85ef0c81038603982bb05421d9206fc4490f0a355206dcb0328b6196a06cd4ef294e033205bc17506c215ec2228ed0816b18fca1840b189f65222057c089179502b6332868281571fd42f18bc1065620aa02cc45f0cc100ee0188e3125a90046244800d891a002e075809e80131adc97d40078d5e0d2a002c0051aa20a8c6784005854a0a84672400388b2) (ReplayFast.packedGroup 6 0x15c071c8ef12ba04744dc405782a214ac5dd8bab17ea01d40e481011dee015c7a383af17b60ae40718a8f092e2ffa02bc1511756015c5f180fb1526017499083b517b6221c59440fb81ba54ec5ff405581720e241c2838125860154783817d236d019e1aa88e880ab155c1c080b90712065c24e8c7300aa2d0c15a84aa80ab155c1c0849d01720e240cb8c7318ba0e140098c8b2306092496185d50afe177429580d7007e00248c58cf902c6055c5518c0d00ce0cec0e7904080270e0405c8389032e0e1439e801300aa155c07e870d01f63e5420c8c73261e4b3207ec5571766315c7a38b6681f705443868d070a9e50a43ed93e5094e3adc99690e10dce4ffa02ac013070202e41c481970aae17042958c6b00aa0cdc0a88c0d076a0eec6398c5703d61c346838c8f0a9e50a43ed81d11d6e041c0a482d9190e1c941d7849b0fca54f202ac55700260e0405c8389032e31ac1da83bb18e6315c3868f948027155c05c8389070a03ec5e385d71a0e004c1e4841900aa05440ae827d01fa36946c18d9b15aa074c4658efb23064b0c9668b79057209240a740fd8aae03ec02a81511a0e2f1c15781cd1df603f213ec55701f601540a8801301720e14222827d055e03f213ec3c31b4903f62ab80fb0bae01540ae81510702215c1e48419178e1cf41c282b50cbe03f489c81cd15a21344891827d1dca4d04966427d81720e1431b826d0c8218541f192c31c8a462a0e6c38511b503f61c288db105901561e480130aae03ec6838bc702ea1cf42e080b90a560e241c2829d0a9e1f6c38284a7020e073415782b527ca03f415c82ef05e209f402a8ec1091a20da13ec6eb1b8d01560ba87050fbe2d5c0f9827d0202310c5998a9d01a2015213ec71d0e4a3c443f2827d0b2a375a07ec5570a9e129c3ed8d070b8214ac0668017004a050425a94a901f912d625380cd0052009400b802728ae12d4318903481fb385c5fe8c451c16158424d80fc8793004c2ab80fb1a0e2f1c2e080b90a560e043f0854f0fb6041c0e68f591e8d07366d28d9b0b363092009c55701f6341c2eb8bc702ea170405c852b0702151c3f0854f0fb60f2425381071c1230fc67081cd020235cc39187251daa1f947ca83371eb20ebc16c8d4100263fac70690210cea167a3f0c151093b3d641d643c99a0e02e429583852852153c2538ce10fbe127462181cd0ac2126c2ca87dd0fc23b9c6618a9d02c62eac1e4902f1d6e2ccc16c8726893b14ac683854f094e33843ef82bb053a0724080871d0e4a39d43a187e50b2a12745478cc301aa2c245d18163008e01bc5fd82491db22d5a24ec49d1c311f7e6bc8c210b3707343ef45478aae03ec2eb85c1017214ac1c4854711960acc1da859a96af345460c87df8ac2126c83b81008dd735cc6848c3f03e653b4080459b9bae371c6ac81cd0ac2126c2cd87df0fc23bdc661810115c6057461745478aae03ec68385d7178e05d42e080b90a560a741da8dd7039a151c617854f0fb6040408387251b8e1f942cac5610936166a2a3cb8302ae057473b8ae304ba33f21e4cc4307871584961414f8b2a00d2083cefb1faa39f202ac0750ac2126c95e8a8f00aa2a7207dc73d0aae16ac2e883c901f6041c0a783bb16f1053e1c08f4718a5041e2ab873d0ba216a42d58389070a0e0403d82b501d62d7402e8047019a041ca74816d02a20f0a083c02d029e05b40838ab107870eb498a40fb80ea02e42958389070a0a745ab88cb05660ad45e98cc5193e32546518cb503e6095c02283c316ba151ca74815901f6305402b86eb0201151e03a816d179e151c07f8ed7197a1d0402d86e096bb05c40b9814f29d10f262e885a90b561cf42ab85c107911e5e74094e687930e241c283c902da05c402e804901e20504012802d020e03345588381075a0e143cb918295633b4ca7a43c9870a43e405c8381053a05441d688572316460c96184eb07922ac40d18b5c9563092402f829d19fa2ac407880cd0f2f0bbc98a43c989d606840e083c9007a2d7239ec55707120e141c084fb19f21e5c3658bd30e7a017c0a88857271633946dc82b71ee6236e17791828e7b155c36587970ba233e4620812b1eb213ec29581711d82092439e8c0d18ae070c6558e550c323b1463188db067a31cc76e8ff4995732741d68b67876e31ca39ec5570d9633e43cb8f590ba205c47608bd3025613ec39e8b5716662d9c64e83ad18a70edc5c14b67849214ac72a86191d8a2d9c46d8ff71dba2e0a39ec5570d963b041248cf900ba1e5c2e8812b1eb213ec2e0852b299e395430c8ec50e7a314c1a883051937030c1d7473d82021c8c77b8ed50e7a078c64d94691fee32ac76ec2b9075d3b1675c862d046e0c9a629c3ad185e0edc60a4b1781a23d5a255c3b518d502e605c8557070202e41c48e7e858f168c281854a81730e24a5b8503070a12ac2bb857f01720b1c87c8909244e2892163c381070a12ac7a085030aee02e4a5b8555209a0b1c96640b9895602e2163cc9d0a8e2fc4281852100a20f44872933f275652dc09590a91db902e605c85030aee15fc7a0838107120e147cd8395058e155429083d10fde3c5476287e90d7e1aec58b879913462cac50e4b1791da2cac48042c78d2e1ae43698977162e23a205cc5030aee0e141c083890aba15fc87c88311e323e6c7f0839524c6)))) (q (q (ReplayFast.packedGroup 6 0x1e3ca038fe51c52240c10382130306112c226827b1dc51f9627e8ccb26d91f86237886110ca130c340868911f2207c27e8ccb0fea094c293879d26da17d448147df87120e14474917b071223f4432838111de004c47b863d05ee2cb434a890909661af41ca8b188f270e2447e838511d21ae400988f7106238d43c9890510ca0d6c1db88d51e5a18f459689088f270e241c288e90d7223f447887ef103e1d1e26083bb0d1112d61c481d1870a23a4071d41722f501961c488fd070a23a41c088ef061a1ae400988f712020d541ad83b711da235403288f909e216047568fab0f96177c2f087eb11fe487407140658712004c47b841b03aa0e1447486b910c221941c088ef09fa12d40e888ff0dd60f8c8ea890308be2e64a48817507d205aca0380650efa1e8421f46eb89fa21844328c350a4e4b740ad831f045e0d3a0e8c38103a112d627e838911fa0e04477886110ca0e1447488f1109a23fc37584b50aea15ec2bf8175243a43c4a0346eb8a4e185409c8b12896b11141c4838511d21ae41f18ef3120a0bdc8f8881322ed126e2fe820283a31004a5c92dc81c72e5c47840b992020f8c200905f11fd004e1c480e303a2126c00988f506aa372c47640138712126c05c88f903a21ae427588290f7e004c47188fe80270e2424d80b911f212d424d83890dd623c405c88f9002623f49df925712051bae0e886b90712126c05c8831101220a43df80e3120223e43758905096a4efc48186651f9a1cf675f8f528dd70e2424d80b911f2074484a83e322e245ea24dc01301720744071838109362704506817d236a372c4f79241023a1bac3be87810f7e1cdc3ec851513121d1c1f184750106111424689dc8dd705f4a038de1071a0edc51286db1d6615fc93c872e8cf31f0c68e449b8172074433c91fd0dd6126c05c867903a2047435c8a13238e12ac8cc8a0f1e362852375c49b017219e444e86eb00ea077c0e8873d142a130c1ef85cb141e1fa49df87bd07c64ff239ec49b0cf207440ef80b905ee204c50783f127fa1ef43f490b30b9519e637581d103be0e040be873d0f7a1fa41aa898f0b8e2fcc33c857f139e0ea4852473d89360744399c11d1a391bae1c080b903a2077c24d811d0f261ccc3df86eb1a3a26fc7298a188dd70e0405c81d103be126c08e87930e721ccc3df872f1e321bac1c687f10db615fc3cc46eba80e34744df449b8172074435c8381093627b44dc817d0dd63f74a0347258d76161436946eb87020e349ae86d913f5126e1c480b903a2038c1c283810dd61c9424d817d2585126e27d81df0936045c729835513621554095852103321b9c2a6815718ad1c960718dca8dd70744071838106aa372c4c7467983be1e645f9857f0db6273a2b3c2f70c7e1a3a20ec17d1089074605c838507120e04474897312ba05f40e88567070a0e2400981d111d210744bb45678fa6159c34d87ee83a30e1405c8973002619e44bb40e3802602e41c280e312ee25cc0e886798afe161490941d1870a0e04071895d0dd602e44b9817d002625dc0e88679083b1fa43cc41d192ba25cc0be887910ea0e3c4ac80090e0a25a2071c38101c64c8c1c080e3110e221438281d081c7074405c80e31146227c382918481c71bac00980e303a2107445488ab06aa1c144d141d181c6004c05c86eb070a07443928a0d13de49048da918902fa505c11b8a1b26420e3439e441d83be107239ec3f1280e2cc428a472586b602e43929185113a22844f6892b282e283c1ef94c514291c9637581df03a2038c20ec6b9077d07461ad80b9070226fc4dc891d282e4a8c4e140e38d720e2405c86eb070a0e0408b811d0e4a038c0e8830d070a126c9888151046e0d441c6841c8e4b045c7b746eb80260e2447e838507121bac474835b10ca2184431885f11aa1c14a0b88f511fe0f7ca6289048e470acc30a8c0f0cc11c1627d8b2b0b351bae1c2838911d20e248c346e7879e4b04216459f89821a222cdc4fb1ede155464e8ce5079e148200fc015003e017402f8e5f02d605c42aa81408b2b18f45964547888a163a10ac743042908a636c822928dd12d61f18e448957130c879449d87c64efa24dcf6f231510660be8e3c879301ec15b43c3875e09f6169869283a7129c75d41d182fa27b408e8972839f160c15b41cd989e21920a7c381029d05261ca817d1d661cbc71a8f191eb9041e3338f52812300b400e814080af4df4834405582fa13ac023d015289d004e1c085570026024402a8057008d03ee72b91ed0a99015e0a8806100c6031c2a683af0d62493a023c0570aae004c2ea85dd012216a40f58055070202e41c48197020e03ec0a8816f0292011c2a680a1a7c60b64861404782a20e041c48047003a0f5c1e783db0cb612240378ec901420bbc15b404782a20e0407e804726fa08f41a8814f9e8e3bc20a4c15103d6155c1d780cd27c64c8403f80291eea55bc99d410782a207ac2ab8be10d96414464e83cf01fa0ebc066932100fe3f5c99d405780aa05442ab80130bba07ac2ea85a901220e0402b930501f62f843658c9d079e03f444380cc81fb030c99f8ab081f70e049828389070a03ec7a383af155a0b6475b832129d20ada07dc15107120e149e99321265a2fa40a094e9002e2ca415b405780aa02e41c08557002602442ee85d50b520e240cb838519f2) (q (ReplayFast.packedGroup 6 0x1f6e6f98d670c9e37aa02bc0570fb51fc619e8c328fcb3c5439d86bf07e2265a3f0c6930fab1b5c078933c8f3b049c0df47798422504a376c5a50af103fe07f81a31ff111f607b84e280e7088403943df89a61a5424580e901c508a61fb91ad23a1084e2b78c410a450746357863081c7122c84b8488816f13c4055c17d0ef1019e17b863d0d1d01961c480b71202074447f806711e2019447a83f10156178c481858f08be084c47c92750ef902ae1c481d111fe019447a83f1002623dc05b890101c613a41c288e9070223bc18688650f721af4484835b015502de1c481d111fe004c05b88f681c70e2400988f700ca08a435e890901c60f7c0e888fe87bf23d41f88e45082623e20e8c389002623dc11486c103a22402071c389002623dc11486c11202019447a8905070a23a442f886311fa0f7c071444ba90e16da21ece83187610f2114c38900ca23d400988f709d208a473c838900ca23d41c288e907e2038e07188fe84530e2403288f5002623dc274838511d20e04477830d0d7224047d688ff24720f8c30a85df1c8502de360806511ea13a41c288e9070223bc1868fac8157165446a40678712019447a801311ee0e1447486b9107d019603380650156156429040ab8712019c1148905015623c41c288e9070223bc18686b9002623dc27384fd09fe112c8b888ff016e11f448086c10f5e178476d40b791e223e435c8903016e20c223ed46f0b1e0abc9c94229871208a447f867f00ce02ac478801311ee0fbc25f847d1202190420d8def18a2378a23ec389045223fc05588f107de0e1447486b908fa18147ee821288fb23a435c8e6884270e041c488ef070a23a42f1821312062424a378395284108a61c480ab11e2019c1c288e9002623dc1ad88d5282e240430a93bf0d82177c48184bf221e4994056406787120e14474806722f502de3e88d550afe16448c6406787120e1447486b910620e2400988f70f3a13c405b838511d20e04477830d0d723c6403385df0bea1bb4360890080cf0e2403280ab0f3a157423e806711da004c47b84f1016e0e14474838111de0c3443088650cc209cc1448365072a242411489010faa1b047d688fe8fab0ffc203937088fb5174726847c80cf0e241c280668f3b0e2403288f90f3a3f0a3d7c5e11fe51e761c488f909fa02dc430886507020e14474805106aa23b409594c107a241bc99f8715851217f49e740b787120e1447491870712240c38a838511d20e04477830d0d72004c47b80b7005a13fc1e894c10f3902de1c489030e2a0e14474838111de0c3435c801311ee02dc3cec8f909e21e7448486bd1c851e761c480ab11e20e1400988f709e223a435c86eb8f3a1b5a05bc6eb0712240c03280b70827169c36b40b7871214641f180ab11e20e04477838511d2004c47b89090d7a02dc4809417081a23fc00c94c1298a111420989048dd70e2437589028f3b15fc72447158bc6179c47f941712011bae1c480ab11e20f8c032838511d20e04477830d0d722184432801311ee1e7437589010d82179c38a84e709fa1bb440b88f90f5e1f546aa84490afe46a423c47158f3a148c3598ce50be63f6205bc5e7061a24241ca86751da211443688449109e23e43bd84fd016e3782375c389070208dc1a586eb029e4d5c38a46eba9de1baa3cec6b1063e3672375c23706960ea406682f5017301b413340ab80ca0e244308865070a23a400988f706aa0d6c47688d50ab202ac36086bd1202242411b879d29de02e420183fb267e0d2c1d480cd1c6e528a055c065070a0e242ac88e906b623541aa88ed0dd62184432801311ee1f8405589030f3a24043f283fb0c8210bc94047e58a4214a427f8ce505124bda3cec2370bea2ef43f285210a521ac427f879d19c91f9620183fb267e00c43cec289040502ae1c480650dd623fc1c288e906b623542ac87e1120a0d54476846f070223bc18686b910c2219400988f70c96178c05582370172100c1fd879d267e1fcc1a786ed09ce335a05ccc350a4214a435686b109fe33948af82b3040502ae2f189010156200488740ab8d721fd405580b918711f8617b8f2e8fbf117c2c747938cee18da375c065096b15640ecd4890d5a2e5a032c38910c221940ec806529722e5c55785f119c9112e1c48385236501961c4838511d245ec1c4838511d21ae4363838911fe076447e838511d20e04477830d0d72004c47b878300ca24143ef82f71202178422688f909fa12d4a0391b702ea1bac5cc83e31206112c80044b591de0e341ca86d91211113627885811f55112e3fd87a52166387a032c38911fa0e1447486b900ca44a2109c385071223a41c088ef061a178c114890283b301941c488fd070a23a435c88f103b223fc3f787e906b6235410994d51209084e1c4801311ee0e04477838511d21ae43f7884f0dc62424432884d0b2a24020ecc38911e2019447e838511d20e04477830d0d72004c47b84b512021b040ec8783255e241410985df0bde390c27888f9285e05d41f49407281e0e349e988ec84270e241c288e927be45ea0ecc389070a23a435c86c683070c843ab4065871223f40f081d9070a23a41c088ef061a1ae442f886310c2219400988f700ca12d447f87930fbe24141aa83b7077623b43f08117027204ac85487e511f24584363883d12121dc43c187d90452) (ReplayFast.packedGroup 6 0x45c2924c578b5a315a73bc4450af5397e36c86d711a323443e24c398bea30e42c74e378fe620249544e3189f635e2706c3e31cd5382609d8b9a9bf7094c0184df3a2f20eaa29fc5b10a7d061605f81849bd70bbc17a80cc9bc702fc0f64dc7a14a1b722dac5b501993696548803a9b3b1cd452b4b579d9a1b7a3c9c6ad14b115be35686b10f2500867618a17026a15640f385290bba175c02784870ade0082052c0e90149005600a8b56966b005459a4b6f802a2dba594c01516512c4e00a8b12968f00545a34377802a0dda5e7c015179d166e00a859a8e0b00543824ce5802a339207ec01501f920ae00a882a9b3700548e646ab802a1aaa05ac0150169061e00a8186821300540844d81802a42a26bcc01525b10c1600a83049ae70054a1a4d67802a4daa1e5c0150795036600a80d89a83005477d403b802a00ea69fc01529e934b600a94f89a2b00549b64a89802a2a22685c01527d5342600a945e83cb00540f24d07802a41ba670c0152699335e00a8e36998b005499f4325802a0c92564c0151591330e00a90aa997b00547b54cbb802a34fa65ac01519c1290e00a8a428e4f00543934749802a1d22066c015019900c600a803099530054718428b851632a2655c80b100132a63e286d699470c741d28b7e9083077c3f494368e27169ca1d87130af1198e00a8efd08be0a044208c9f050a290c74c8662993f117c1408c430401325686092350149210600a80cb01822102647c1750af114fe29f8e7a990f12cc7174c7382ea42f2635c5e10d824b8a631c2750af1317667a83bb182d315e00a8f5f09a64512629d3af0d1d313e357831918971b64725865c988b0a6c621c2d70db130fe0718c3f013d039e26991e50bba11540738fbb01c630fe00e8e64836317d40d84c3b906220f472287d10fda0f8c5904c39933a06c25e1cbc3178130ce3b087f91c46181c38cc2730e3130be42d92ee98531c6c2444c25a196082c1708bc397861ff2610c01529de1d248a248d185ae080446894588f8b197c3e2865c95331b642fa858f1532395c468863d06852fee84a8e930ac91d663ac811703aa020c0df4ba3871a0d9a55fc02b25292a668198e570b1d23465d186d6918b17848c048bd802a2bfc22f946b1d0a2fec147865e9153029c7e0804d0a4d227e7e093be912f4e9c448c0e906050dee140837b1731221600a94bb0bde4efc02c840505220dcc594487d802a2c4ca0a803090eb1acc090c015024121be2aa8bf090d307ac95d486183da33aa420c4610cc51fc69f8881e8f8b17eca15472f84e622c22a6c7ad08a50cfe3538652835f0fec2904149847618c2099c0f71ec503262f3910e818f13a49bf40bd8d621532031c437197501861f885e11082442202fc66524d101762ae8464806f1ac42934023871e2cea010cc13037d007e2f08c4a802b018c010801f0192031c05e8023002a21f41ac886906fe0eac442838f157e2a6421b84390fe204cc01b841b112e15542ab840f115218fc1c3906709c607b4654403780c2017c02e8023117a18f431d87ab02d6308401b413380c2017c6148c2680c7410c00f4021803e410c02f805d02e20754010801f00be01740b781e7022e04ec0318d070afe168c2d5837f10c2227c46881491109018e08b801f112e218444884e90a260e143dd87c510de3c6439c81ad10fa031c1bf83ab110a0e3c71682a319ed008600f805f00ba04ca00fc8750042017c030911106a20e34861805d02de05c408b81d500c6411400f8885067e079ca1d8861113e3acc0be94c90e5d018e02f806100c64442010c05f00c244440108063a3e64c12010c01f184a225c2ac889109d24fec031806100be017431b86d7117a15fc2e78ead02d61f2408b90ba803f4114442806100be0d3c1848351071a4fec8ab80c7004206bc00f8389052621bc32e8dc511892afe031806100be2afa614c33d1a552afe6968c289533018402f805d157e0cf454c4c2580be018486180631eee2f5c2d593049843032405e8f989833179c22847f180c2017c3f88d32982b0fc427487b8981f17d431b4b43968630ba606c6b52259301e27e8d80960f16cc8564af195e22c1ca018dfa97ff317c19e8c0695ef01cc6ef4af1a1062bc457b4bfb899e135ca704be9880241ea5f1c44524212f6e0c8838a8cd319a425c8682979f459c88d4bcd8dce15325a2c3a50db106960d28b44967f2cfc0d181a117992cfe000819f16a92cd603e80cc834b2cfc0d2819f16692f0e3b182a69777545c0df4bb39be237fc21a8e1290c7218c59d4bab9b420eec66646e980ea1ba25d1c56d095a47b25bcc17d1a15212e333884a96df153483486b1168d2d9e17082e912a92d7635a86b713e12d5e7188526968f49f45b74b439bae14b46de4b3393360d644944b31862a0d32594c6b31627142c28480309613269c1ac892e956326bc1c789ca954723541ac88ec807b00f407f4a9f8db216fa54ec9af06b224d254bc93505ce244254ac25b214d2a4e28e8e60951f179c3328fee9313539c30a40f980da07ac07c48e389b21a4a46dc22f04cd070e54b8a9f03862a52450c5fd0512197244ec7550cb9218e1db838d076a2d1c5e1485f9c563b341a541158a1604521bcc37915f50dde2fd85fd19c903ee07d942b02a217ec812865d06ee538a41fce8524ba2bfa416c08f14ad))) (q (ReplayFast.packedGroup 6 0x10e45c9454d8a9a1c429b7d44b11614db651b8a29120627249b68a129e533ca44ab536d8d6a10629b5ce2113ca27e497f8a20a6cf51bc4588644a6cb2674581535b8cba197c040812095772aec68884391a014d66028840e9a4b16047564ac5958a094412a8ad4958b2b1412e8d24a69b27dc1f689e2a6832d7441e8a0513ee287c88e8a36a67f1b14550532da33227da987cdf1161640fc21d8c511c252b2e3278e1a8fb72b2c3ed84371ad9129e253847ca35b25148d6894e961b032c54f4b01806639b433b4acd959a10d45674acb96022b2c3278b0ca4e3130c9384e039252106c4984d6d9c0637d43278d6ca60b281c50a859114711f5e33387d6868718a41a149b79242112449547ff8ffe1eea4a1c9b704f2250a8d6c3f1235a401297dc27912894bde47f89c3134e01545075271a4e21a2297ac3ed1fa54a261f8928922114bbe35b882f0ff20fc4971c6050d4a39e296ec4bf25b30fb421e42298bc208a2163c55702a20b1a96bcd9b23e14b565448cc5200d40067af883b01b130be3fa880b185e4002434d4ef1076335c43480cca58f134c22a91e4a57b13f48f783d10af54ade18e8ccb1989331e6638a8d9b02345213dc27b15193c4611b86d70c7a3c42959c2e721cd4aa61da8684a52b0f8c8e052799d8e027c26a85dca4ef4a5c5578b97025604e45444c0998120cd277fc11726fd00de01b8334854f0ed415346cb8aaa1b2a61fc5571722134c77f91e503d630fc22a50e98aae43a2864c5e70cea43222a7c5a306fe153a931ca430d2549762f68b28a49f0c6c18c861507fa101401850e983ce2e425bbc79916ee43a2926cd9b0d25490e05d80c3060549063338faea3f302d48b8801700523d7c20551f5a79a41da05ac0b50d5e4f7a8f7c4fd26f242b28f6c3e3292d47ae1fe937aa3ab17b480351d1a0ca185a4b0c4bd12c147361ff8ce0a3973994047413d827a04b4544475d8bce1d724f9c63f23c527464f987af13a146de26180aca35f30ac20b49d9898627628d4c2d1048d465e65482872079463620d8d6ca0cf2e5c94b9067155d446e358911aa05f17b481751878d721fba8c2c6b927ed1b9e37392f09aa31af46a85181895a52620a4c5f902914106269848e95270f4c5494a9580722a52623cc471a152dc60168b70868b17c4820410d868a04320bbc4ff25a901d603a817690571ad4414426b8c7e09aa070c3211055035606a80e0828f19d40a346a98d6a1aa28b7d36f29f5456613094b4a2af0c549c24d09a9763422064c6c1019142ce31d90b28bcb0f9c2f28604a2a312fc71746138c76184a89ccdc115ce10dc6da4feb8d5e44e46704fdd9fba119c6208feaa28f0bbc13449cd8d622734a1d44119ef6014420851458d663dec28e93e081330264029513f818607ea89cc4270c6d3bae77585031af1449e19a91238d624b5488dc3191de2094c67051118966305a624c2311891443e3338ccea21b16ac2ed50ff89e216444e24c49850e080a5d7c58111ad2cde047857891872ebc59b88c31891315676086168a9f140c62a857507d246442a750f182fa4932870c6ad29213a561898e94a197100430b50c784b2091a85dc57f1b3927362d390ba8deb1bd44e650bb86f21b6a859c5ed26c942ae2aa84fb035e3af2759c3131d6542a613c8e790d4a3cd2084cd810211429e6c08630885310a431a509d9076156406c41cf839e09c284bc2f5212b01b4138509180622a2493e508b8d5e1e1a842d2c11076420e57680cca0ff141c77a506187fe418283dc129151141be83791fea0ef32a482e506fa3ae15fca29506982ca1752833c5f10be63bc2830c5ed080e3e6282ecce5276541462f7932ca09b379c32e493992720902825d30d02dd412628c86b2a08f49840475045880e2a22821c031151241061fe860e9593185c1fe8ac8a077409c2475039a04e1a5281bd3cd08022fa430785f319c940ce2aa80b0a05f17c402b5029895a038a813c4d7099e0332812c0c103d900861c18020a04313a4903501d872a458280bc4492395405608e937ea023366c06684d70d293a36746932ca01712a43464ff9876e171a7fbc58703be319a7facbf1215a51b40c94fef9f3e307660e8fc69fd742b42568fdc9fc7080432f4fe197be51448564fdd89fa52427eacca90d653eee27e86b29f373d0c0184f99995234527c1d3f5109d3dd60af834e9ee70ea406643a3874603327b5c5090a16119c0c985789de304fc7784f5d9eae148c29083fb19c93d5e27f8ca919ca100c2944f458bf21ab42fb8ce50a4528ee51d80cc8b5f12242d7848a9e672f847994f43a8ee148a7a0ce910bb93cce20686ca9e3735cc035826c9e2318c431a85f71fd9369609a8da49df7402c1564105820a0662778c12f00613bb611b8edd047e0f2a773c59109e20d2c1a7838d02863cca76ec32127d104560c681149db72c4c1e54ed9829a00c276ac58718cd042608486b28a0b14146bc467b873a49dc2c2817d0cf5124e2ac84929da7154c3654ed188c6196a764c57f23cd3b1613c90fe9d87161478a4ebb82763f0a759c2791d253a666dc82989be71ad47a248d191a21b623bfc6d71be61b6223ac5b70dad0aae2f1877d0efe1fdc3b0880f0c120aac23a865695331a3c54c86449d2b09e48864e93889213c40be8e950ad139ee25786768897112c36b452587c6) (q (ReplayFast.packedGroup 6 0x10141fe83870f36445c09480310bde16ec300846f075a003c0f7824919ee11f4784826517061c0c6c1447d95c6528c23e8266801f10d407a813b06fe0e141ed83b3277e10141c381170f360f8c88b81290b763be41fe80310bde0ccc0b2853b02ce528c133865b245e11f4222845f1882003a2ddc75526b5003e1d6824904c216ec5728861001e130c8cc88f2801f2b846168b811b76003c6984861875a3a7c6088ab8876703d421a8ef906fe0eb41c283870c82445c0948137024221844da82712272196c07b83b28a0b445c57b40f5886a0dfc1c28387282e141409d8b5d222e03d46de9341238e514ca1a40f5875a505c88b85f501ea2186784806d28460afc9ac40f58ab6218467580f301ea4f1c5714505a82e0ccc21a8ef9070a0e1c64286271c6604a409b85051dd600c48af82311e1248bc1334e33a82e189c09b9119194208c46ea82671e1201b42478d410919375691783031aaf03dc2474c85866638cc6424ce3824201fc9ad443586fe0eb41c2838719c60cd4358831b086a3a6488b8dd5282e355c2938f691f822384534d4c1032629a2470c8e128823f826abcd571e6510d6671833506360c6435786b106fe0eb41c2865b086a52ac88b94af0a4e341c02594b50c8246a2a5ac99d036152be2ad944ea95b05540b554ab8f3618ec9df8e73170a4fac025949ba74e099a21ac37f070a338c19a86af0d620c6c18c84db075a526c1ed93eb274e3da4a559117086952ae73982ed1709526e1bf838519c60cd435786b10cb6111426d83ad070e505c88b8f6908122d74a1d8daf1c42062c48291c113c9338e1bf83ad19c6445c6ea94172956526a6eac4db00e629b46ea88311c4238d451c914d135d52ae1bf911709b60eb41c29417190a1024799943b1c4236ba642c333070a0dfc803813f025e32146c04ce38666338ca4d94a98bde45149df549b86fe0eb409d855b222e513e204943b1b61338e26d837f075a0e14a4d944f02760f6c6718434a8430f4432d44358c82102421a43db985650841ed865aa94f099498a54a38196030432e830303f2099aa27d49b06660dfc1d68387282e38cca27549b86fe445aa47d48f1365325e4fb89fb1b9227d2608cc11067a325aa4ccd5319e60a8c5be4a23946e273c6e28956941328245114c8580fe0eb44638871110e234c46791171909523e4c8894120e6278a7d9cfb3138d35662ad8db1290235627d9c951145e28cc7d989aaa90b27dc4fa867513f552061f892faa8ff4ccc4e754799b86375421c8ae8a8ef525c51752fb93ee4bec4dc4dd38986287a2fbc5f70c5d10d66e084351ba536f64e18a2d134e253c6de89f0a8db20bc8cc8e790ff2143a22ec5fb057f0afc22e5469a332265aa30c4dd1e0601b40b9545f81e240faa2dc06d03d605c2a05c0f706050f8623183e09ba327bc4fc84c113a521862ad886095cf05f4a0549b595ce374c21c8dc091e723cc4da4ae595ca36fc21c8dd0a8af2b6c5be8d7519f9514e4fc866713f5514665683bb1b092bde3208af69baf156c2dc82c31bad513e20484db289e50eea1d943d13e1513e6d7936b1c42059474f8ca4a86b50d44fd4c75a22e31d28b1c82922c64d32a24c9c3145628b49858a2693a31ad4414928b1cd61fdc1f889d0a88b50eca4b934c933326641ca8397130d510e42289ed287f05f447a51a984e246a4136534d93ee278c8108a0498eb270c4d38a29062631d24a1cdb1128635626abc40909b638846d78d5712874d34a1d8943287b0fb41f889dea8770fbc1f889d2a86f21c413c88869b7b3ecc5144cef937a33bc4a34c75938637144a74be59b7a25125c2d3bf1a0e196a534c2c30b7229a463a8be5170a068c47b890922c223e20e6d4d7039950d69748f26a8631ab4a688ca8a85717848b94dcf946628742c38a02886b10d46da4dbd93ee37144dc4c318ff230c2571cdcf15c610e46de4c1f920623bc47c88ed11be307c47853f7817e091a18bc31719c20afc9fb51738d6a45caa10c42d1856032c7f154158c7a4e56a3785f52729036e68380daa7cb00b49f2540f95c610dc6de54038cba4ffe7158266a7f7482c9bf52f7a5ee27c29fbc6af08ba33829faca1f0b0e28129f9cccb156600c29f5c2930cb94fa647a89ed1372274c05b89e8a7cb118ca60405593f226bc4828a1500aa272a9eec8f113a6275c02a89b2a79746644f489fb11ea27b487f89b8958f1aec5634e1980e6386222ec45d0cc12ae64d88997133e2ae44d1523da47a15da20fc461083d4cc62608c169c3b4f2c5164cff9c3a0b0e99882c319fe4f6e2c08a0a9e67255451a89cb135e27e47d98a3897ff305c4e589af293a28e24f5c5531da60f3c79948f3932a27ac479817d17fd44667df9118a79723fc50789c30832269a9e3c2710c56099a9b6d36d13594ed67c78a20a6ef38844f284bd14414dc69b88ba09f3b191c7ce4e0b8952137a565ce0b159635ea542d3771509051e361821f028d36ae4db893295bb36ac56e8437087636ea6d5cdaf15b610e46d551198bea44620a3c449028d446688c850500614eae21d84391b0d38ce2fa9006892b38cc24a84dea727191c30851ad891230ac5784da1a86636046b34ad5a35a254a55dcabb04ae2b546d084391b2537c604a84e2961737c4709843b16154de606080e2a6ef069412788c295bb2b7421a8ae0a6e3) (ReplayFast.packedGroup 6 0x505434793ad222e250a37dc63f273115262a48385062e0dfc1d6840916ba445c37d810b07b61cfe63a943b003d1bee1bf8385062e152488b8409026e04a4199800f075a156c3768efd0c691bb65ae865998ea4bbc64b4635824253dc56e91390d16500a2a4c317001e0dfc1d6863d282e102424ad11707ad0c5e24983168923215ca6b816a862f04ec18b837f075a0e1c88b81cd224d0c5e007813b08e63dbc1c2838706fe0c5c7ec944d0922124c2918495066a1abc06d865b0a92012ca564549a04a36640c990ad20611256a268fc1075a238488b8a6888fb16a49264473a7be1abc19a442d866a0c648d443d7a87636d213bc4d328d630ac56e421b970e356a00fc82f003e51da10cd3a7060507e672c826683df074c218410ba81e36c207ad49928ad037665283bb1afd00d632e8e2b03de099a007c0f5001e0dfc1d68385070e0ca412483d7021601cc88b8a6d19f62bdc3008035066a2f9c35886af00863a643088d5d269607cc10c87410e8a1d0c77487690dee0374784826304ca2e2469a8d291b0a32fc83a92e51e1503760398a6d15d2404c84f80dd17fd00e620391cc806b01cc67d8385070e0dfc1948249022e01440fc803502c6377c1329450806b2bdc300807307c62ba401c84731b9a10b45e98e551712370c24c932d1bb617342e98ddd195a071c54a80350dee0ae43a182970432086c13b8d5c885b51e41e7842d26f2102a239cc2b22ee51e20fcc51f1bb5042e1c2837f08e617bc085833506320c6ca55410b88e62c0c0288473021603d4007838506fe0f44205848108b2117c0fc816308f907e62f784950cba07e41468267197a39642ee85d90aae4b9a24ac5ef1ce6526c9f54473821603d41c2837f0c821024239833508ba4d62085c0f5092a042c32094d1080e0ffc67083350a3a1aca24ac0f508e6120e09d833487af03d41bf83ad070a0c5c1eb8073222e29b46db8af70c2a492435785f105320cd46ae92fb26960fb42418dc31f1627844f292e51321120e21b8ae902ce376a1ebc0f5070a0dfc9df864108e60cd41ed83d688e70e141bf86af06324fac9d3889d04d10f5e1d691172272059c6ec41e39512185207ac00f06fe03d488b8385075a0e1ca0b88f316ba078c1f183d709060cd4358831b298211ca241c40907c62d741c3837f26b2332c239d36d292e38721ebc40916ba45dc1e88b2726b2103c19a801900961ac41848ab903260f5c4ce815502de173c5728577260a4db470e94bf14450f5e2ab89a90a91078ea0b88f316ba0dfc07a9117070a0e1c1eb81e3066a1ac4184831b29822e0a0f1c3d7282e003c4798b5d06fe03d488b8385075a0e1c0f18f0902c61234a1d8dad16fa1b1c3c1948f08e636bc0b380f11c16175a0f1d41716ba0e141bf85c1070e0924241813700161234a1d8cf315b62df43638c41162e1e3463786fb0e7e078c65283bd03d6055c2e98f910e1a0a9424a86ed1e5236ca241c117282e122456e943b278e48bc9d6949915a90f5e1bf838501ea505c47983d7066a0c2446543d7870a0e1c1eb8081088a23cca0b800f06fe03d488b83ad022e0ccc024816308fa059c25280f10252137c32c899d10c2332c01882310c6a09949d2447d82ce17721ebc081282e003c4798b5d06fe03d488b8385075a0e1c23e83350d620c2418d8ae10906014c67083d715c6206c22d8b83a6da38748e38be495c7155c89d870d02e52b8656e8e7d1352267223ec081088a23cca0b837f01ea445c1d68385070e045c199847d094a04a409b8d810cb2206c4308ccb006208c410193ad04cd21865ae936d1c3a43ac41e92fb0f86482c8f4481b96ba511463a46599dd644c223ecadd23224f1c917848e862f04ec01b40f5a83223cc1bf800f0bea3efc1d68385070e196419a831b0cb6206c18b845908be01ac07a88611c9a2ae40f580cd08fa06c255cd3690bb126d63f7879e90370dfc1c285f50cb20cd432d941911e6003c7df864b075a0e1c1248409222e2664a1d881b296526662fa899890370c6c18c86191a563fac00e881b0526032c4d48464903733cc6a9881b2a3e02946bf4659a83223cc1bf85f51f7e0eb41c28387222e196415f9359025204dc0188ca104623754133816302ce4e9232cc38706fe003ca0c88f3222e17041d68385081204dc05389b516fa36c4679803f049205940ad8167194a309c56d8659188235d240dd4991036354a4dad41928752666715865c91e7124c00748378bea52ca282c5bf106d10d64e18279129d01a6a188526801f10d477c800f066a1abc9278069001e0cd418484351df2448c479837f075a14124c6c48f091a03c46a048f386fe0e14a0b88cb96ba36f488b92ef17c901a6007833506321abc21a8ef9070a0e1c1bf831700d24fac32e93a727fd01a6784804b00d2508a430c45f08b2014c04988cb15ba033423ed3a7278d03d64c692ef1331003e1bf83ad01ea003c09d847d0ab614ee03991171bb511f609d84351df20dfc1d68385070e04a409b812108fa3c24036816302ce508c15f803126b2529c79e447d886a03d41c2800f027604dc09485bb1df2048413393a702aa39642ad8170876717bc9f541efa74e3752007c13b01ea0dfc1d68385001e01cc799911714da325c41887ef1f6638d440f8d430d0a0b9c4ab400f886a3be409d837f070a03d41ed83b3277e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28d44f289af140e25544828a151d66272a10dc38f043530b6018889b0db106e60dc83b10bb930ae35a86c7105e1e0c3fc948f1fe61ebc2f18a2e984f254ca4b894e98233b3436c4bff84f20b225f2cfc124962efc14c8b5f11bd08a64a08951128a08a44a74bdd8526392c0658a9f0dbd119632e865f0bf611925e9d15f009a002c04f8489018245225c3c6b30a1a104c77c93cf00612e0e5cd812903ea08bc0188f591df12df62bf8f3a96770ff410cc0510d664c3415f822f1d6e1cd4101850d0432426407b8eb0964f0c54a548b9a95ef0ffc7784ae58072401a571cf7b21112b8632d89cd28ba1b5a56dd4b70cb64b048184aa99a0e2c0a46dc387062a20ec960853f1d1a44c40668d9b204e122c2448f0901260fec46d8030952b0c5441d92c1296e44c42d790271517005c4a14a6d85f6038a0e6ca6d039a0bec4714a6d813e29a607488e294473d7c269883b29de3d9c24480cd204607ac95d846c93a30ebc5e849a98b56155c9934993869205c20fdcbd103ea08cc0fd43e196260f824c3c69304c21a324a1c029081e46ea15fc121057e00c2468d0690bb11d165b681210e891c1e9ad807f02423b44018420197361b6477e883b06fe0c5411f813b02524d6c3838e2b28b208040178eb711d61432465c00f0db20eac16b865d0bfa1ab496094b70dae23448508efd1b361a3c86e854104ce08c44658f7c91e716dc36e48eb9dfa11846cd88e181720332465c37f11960cd409b816702524d6c71591130525232e3578c4a913b0c541a58b9b06fe3d1c39a48618c8209c240dc22f22d21f969d68f47000e080a3b4c3a91e611d9e11993a722d11d16594822f266e080a39fc1210e0e1acc0178e608e6b0d3c0ac82668e0f048401890230cb51bf61fd902300211bde0cb87568ddf08742f0861e8ddb19b493446ab896630ba32cc5f50db226647ac86370756267416b8d448c6b264c4c388eb02fa15a22a4c8450a9238b22ddc4fd0bea3eec18d94b52981153ea5b8e5e89f315fc52b43c5878a13e22a4c27302ea1c1a252c7352925125651489df144e28b49de8a0e8923240c7f38a1e80c72aa4657843b00c511f62908f431f490f5e91b89f6862f063409042bd8bf2312213bc9f7128a26e48398996846b022486841d3a5b6148a084d36b287637b206ec8e11dbd03469b88a8a801f003c18b810923f2003c084831706fe0eb41c28387222e0344784806b00da073420480dd07ad0736269848f19b2038a06ec0d104ca098c1c283871e120dfc00783170212445c33f83ad04921024a1d823516fa33cc6958d7f17ba07c415e82a51dae1d9c78540d1801e04240e680d106fe0c5c88b83ad01ba074c89c91e30811074e628868c81bb003c08480dd09a61a4c18b800f02120734068837f075a0e1c1c2911701ba09dc0e992f107c6134c23e82f305f60cd4a3c80e30d620c6ca428193030e15dc9058e7888fb0e141bf83db15ba08c40e9c3330c4d03760e6837f070e0e140078317222e2d741d683290492102464a80dd287631d45be8adb162e1bdc380874303a635fca3b89d1109a41e20e9c261275a33cc69594991ae103761bf83ad070a003c18b8109222e073420483db02162b742e9868b28760372068c37f001e0c5c0849117075a11f420483d7070e0dfc1d68385001e042423e8317222e07342ab80d11e1210245ae826503a6153ca1d8b7d19e635fc152893d12ae24fc46f84191291074e2048557075a0f6c8c781d3066a1ac489d870d2629074e2ab83ad02c64c52068c40901a244e4585827103a6136417982c488fb155c7af82bb89a611f48f240d18cfe09242048c9502160f6c0e990dd287600bc0148b7d15b60a646cd8b1701a2354c6bf86fd05760a84377423582ce058c5c8944e839b0dfc00783170212445c31e91e3075a50ec2048db482130c5c007838506fe04242398b5d222e12546de88290fee073464b8fb307e2417a0e6c37f070a125418b800f021211cc5ae88290f7e0eb488b8dbd092218f41c381cd08e62d741c2837f066a1ac418486af06320c6c5f2910919de4f5c2528f0900d64fcc6d0900d046a409a252cd9b04e112561bf8385001e0424248941504630cd4357831906360afca68865b006211640358d9b113a099a084c37f0212059c0b19117075a529c6ec4109801e0424118863f1e7a46a2118c10906fe0e140078317222e04dc094833309220eb45ae865907b63d9c08591bb0c6a156a084c37f070e003c18b9117026e04a41998491075a18f4a0b826d04624fcc6eb862723760422248c317001e0dfc1c2854908e6445c24a86ed0a92003c248833506361254036806b06fe0e142398317222e10241d684a5092205840b483170ab60dfc1c2800f092a0f6c1c383ad0a9211cc88b8f0916ba1ac435785510cb615fc8518b3b11fe1f944844495892201ac1bf8387070a003c2a48473062e445c5ae8409075a18f4a0a868f18ea4eb412f81cd066a3564a198ce089230dfc1c3800f0a92124424a817302de40946f18eaf2af21a4a24ac387070a0dfc1d6800f062e15242398409092a445c64a855b0dda0f6c56e91391d5e1a2c9a180530b76099a24ac409075a18f424a4549862e003c1bf83ad070a04a409b86fb08122d742a4816700da1d1488b873f094b0f6c8c784dd018a032c25282010d551d1620483ad0c7a) (q (ReplayFast.packedGroup 6 0xd4236404d9e1248bc026826727ee027a3a2c0a90db11c1e35b88311012031c50189bd09da281229fc6af21fa338224ac6651e95099662188ea807f0e1c01f40f5897e276201fc37f007e003c0fd87450a7e045c132803f001e1254461943b08120e1411f80a7062a092452d822f046639741d78341069a1dcc1f4815702b250bc07a8b290d661c1c44a84e72525296e01f889d001d1d1629f8129007e003c24a823f062a1d124e8c15906a1230e11f8315066a04a40918cae90c727a420d89f48ee7277c47f894f1402289c21a808908362daa24ac03f001e1254389c3151d6e08cc4e845518d6e4bec52d44958aa200fc3b98713003e12523b9c2650a7e1dcc8b880510df51dce01f800f04ca15441c288830a7e045c3b983e30c2a08fc83d477380e64fec461932c8e27125435a87130fde0d8c40083ef13c2278c47289d48e27279c4268a328e0f28dc1ca89c8803f1ad400f46e795124f7a34ec6e31409125609784948aa300fc0078b2704ca14fc5ae811728764f2a29fc03f00850ae635a8fb684cb00fc09d8042842b164479d412fa21628b202ac22f04664faa021cb9b001d00fe1c2803f296e015401f854f1106085418a8265025e045c0218b3f1d6e08fc1178b470bbe1ad441e882f0e6e1fe47f989dd11e226cca6d89d684cb2e6c10ac03f00aa153c441869d025f11cc8b8863f27be014479e86af15ee048a02ac12f00861c1c10a803f00aa0c545cd94b711063adc11f8129045e424202ac12f042a00fc02a82b91e46099215cc055042a04bc4418265826e04a45448117194a185202ac03f296e0cd43578611007e085418c853f04ca18546c786b1025e01545e6815d17c90696710930680ab0cd43578611007e085418c853f04ca04bc02186b10c2a1b9c036806b1f820f8c9c887851d32363c441860109b60924194816902c232944318551071a15fc2da80550572069447a8e4511f114fe3c2826708661b62097c215007e14fc4418043025e0c5480385df0e262cfc35a8e690fde3fcc40f89e513ba27848db89e28e2717c42f98ef1173504be01f853f042a04bc34ecc2b167d04be44184fb0d3a04bc09f8a8915ca185234ec3350072149a10ac03f042a1a7402187078812136c320943b1bde38846e88905276a279234ec5ef15b64efa10acb23007d010e7ac803f870a010c09d8707026e523434e871304920ca42ad86fb081250ec5c68b8f066e0c5442f835d174235943b9803f03e60a8c10a4b8f96ba30ac08747138d3a010ca468707027604dc37d8713062a1da4209888315cd1c4e08b8b8f0b4e23442688c410e252e3ea1d872118de482c28a87c10f761fe478c948f0f5e31d234ec707008604ec0948137171e1a7418a8ca1024632bc30a888315111a765c78707008604ec0948137022e328434e8ca5195f3c7c30a807d151132961f1812328d2466418489f713ea26e497d89f90bce19941c78450971f010ca468707194a104c0828883062a04a409d81370246078c5c74ca58e0e010c09d811708261a7634e8c2e99171adc605d20b22551c1e1c2870691d70eac36c47078086397c383841304022c9c09d8ca08e0f397c0218129026e302c77e935b0e0e04843aa828d11d6196a63eca0118f227c2605ce5f008604a409d81370826302c6504b8fa8762e3a63ac9c71202284420e89aa983f270c1c789a6971f19045c7806118fa068465b816502c64c3a605d3bf24962aa2021cb9b00852ed65148a2b144e10d491b4ba196ba0d047b3943b22c62e8259fc9df1452270c47f8a0f086a05f422490d895cf53bc6cd80cd09b203e2087ca291386269ca6c894e80872cfc0218bb5021d10d621a8a28821f325c57380dd0ab61024588843128c2043c5d982650fc12ed65da8042974328a44e1894f1402289c13c841b1abd03fe07f89a6967f325c0218ae701ba104c65040dd89fa03745ef4ae7866a1ac4357831b0c2a5304a2086d68087325c1c2804308e62b9c3908c6f24164812390c9df1452270c47f89a7141e253c7598a00867b014c05282668087325c1c28ae700862d746178c6f189620c478c8809291e31d407f83f7225a271c20e8a1081ff28a44e19073129d010e5738385192e0ca43008335185e1abc18c831b1b1e304430886150f0a4e441f18fc1067a38842ad84db194a34445fa8ccd174235dc645804301a60a8c07f433d98220cf436b81550afe05bc1328720918727d42f393e88e432d7c49e8951128e4cfc4a2433d985e304444182490dae049434e857f0b5a1c8455c815500da0994066886305720e340d288ed120223dc99f88f4834b0694461804321364f7419e84bf167e302a431c863183d2b9e64b83851106124c6578c2b15cd32be19a8039006d32b61f08030994b409423a4ca18812156c26d8108992f0e14627833480c3240447b88f500c223fa573c9df138623fc4d38a1b141e253c0448ae6990b43849ef4bb5939a0cd2441c8c710ca221c438888d1106228a34ecc8527f61a744fb89ed13d2274c4dc88f525f63a4a5a5c8c71182226420d8d6c967b2d2c4184b2f90ae226c4328887165e2202000cb3d176a0002642d3fb106227b44fb89d313ea20249354c75931e269c49e899f180a26b2637c99713da27a44fa89f1137209dc96f86a986261e0c35447858f0a1b62625c8df120624048ba88fe985f) (ReplayFast.packedGroup 6 0x4161c3800d001e0e14a0b849308262d7461c86c70f0620a43fb810f04ee03fc80289ad1206107450940ff907a1f0c88489bc816b51bc36c82850755018ea0b800c80c31b642a0863080ab17347b380552046122202ace650b9a30a2021c0630776362c9d58acc807f077c164400d86fe003201bccd7091500d63328f34801b0e1c0064023872a3b1200fc0ff1ea22ed2006c00d001e07ec0118117006e007c006800f007e010c5ae8055105220c43df87d115622e840948137183200d49f94055870a00fc09b81cc808700340078023008600dc01f801f062a0e149ef863f1eca17cc8f1885f0ab604a405a93f3033244fc0304043804600dc01f801f001a003c1c28813025204dc4a182bf006b08bc44e401f801a003c3898037008600340078035070a0c5440d829916ba20c471a944900e6190400f94811af9010e006800f006e008c01a8073070a0c5401f8043199604a409b8055053200c42a888711e96233a02ac22f0be61f9410182671d9a2742021c00d001e00dc0118385020a04a45f240378276008a01ac03f001a003c1c28315004604ec01a8129026e338c02a87670c823d9c6ea8268806b0034011813b007e003c18a8385277e17bca5d8b3a8047010c006c385007e00d401183150ed200dc00692c1040204fc54a8035004600dc006813f022e45c41f180b52332225209fc03f062a1da49608201200e04fc37e90670bfe009c46d42019dfa409c926400d806e008c18a803f006a04ec0068ccb1622080409481371286366c018822f0e6908060068035006e321404080b4801b00d40118037007e080409d831510be086c0948137062a250c7b383410062408c00685ae868300bc1178bd30405086e01a8023006e00fc100813b062a4f7c31f83410be2086c2ad80b511324a04460421b90720f7a01bcb9b004700d401b8265004652dc465842d016a18fc03d889b110221c410d8886885b2d74087847307e21dca118c3190e8a448a01bc42d022e00d401f8037193e1c6c011855b04622d7423986f9021d08c605a807d046110b638d8023006a00fc01b8ccb0ab610b2239cb5d1372265c97d8b3c885b0cd4358831921ca2c443c28ce100d605cc1339113197500de01b8105022e1c6c01180350ab608c45ae842c846302d431f807f1136018699d8886806f008c38d803508e6325c637920b240a0182011c03f0276008c5d39126804700fc09d803708061c6c118800b108e01f444d888110ca221ca6b8022908f449c01f4231806a04ec118803f108e01ec062900c908f00fc09d9126846308c401f471b807e00d4269871b0b4e273446883348e373d7c269871b11a216b4926471b89a6325c38d946b20823c2441c802d003a25c455c48399cca11b40658dc68e373d7c05a849309a61c6c01683d109163c244238ab88e371c6c73286d68ee71ad441786c70ff21e0c82f8c748e8b1e145974035870a00d231ac9c311fe283c50d87451072536a216c829171e20f2030ca0f14022c9c2c08a1a806b00fc0308b23006a0c543ad81f5047e08bc5cd8117025210b45ae8635112a3a244514635968e00c415f91ab07aa0042216c23f062a00fc5c185f124f900d603094b7085a0ccc01f8061164610b431a8b5d026e20bc37886c70f061db47b380350e0f2514977894e8c6b04140948137022e2c8c7ac83331df22a2430a86b307c6139c31a87070d6e265c47a89ed13de0e3c0be81df149e13bc526470790521b1c3df87830a2a510c4cb4635a33226e2216c7730859086641786c70ff21e0c57b406180c200fc3838ccb082618d408b813b04322d7441487bf179a31f210cc13b025208fc18a803f1df22a2430a821910be2e1a383c63502760184082812917ca2d7441e87d910521efc08b823f062a1c1c6048ba118334fec56d4c0982760c543b48627007e46ec6ea864119ae476c1384be5847e0c541a088c3171a17bc54488c710e2230424a88ce971b2b8c30a4707822e221c49f89b913961cfc3834635973601822a4c8ef03be2702030cb8d022e00fc52d80610c6a104c5ae882f10521b1c37887bf0f1a1e0c5d08ab117ca152463c8a068a9315240ef8c79128e266c1c793728a9328744a689a300be152450f4be5932e152413b4bcd8c82156c21792ef10c637fa5c7c7bf0fb22ac45c78ba191ea31e447b4b8f95b63a2463c89fc95b727a44f6940913dd2ac64dc8c7913791aa65188a07139627e451589af0eda13a4354406195b618d45ae86c70f0631d40308745181a0fc44dc8997083a27b23b6c90513962ac44d7876d14292bde63a8af718fe23fa5c6c63508592c9e60f92f695ef31d463f87459386269c20e8a0e885b190419a83190f0a10b4134806d0e892b6e01f8a5b82760cd4358912327663be231ac03f20ce1dcc08b8137025218d452884131df22a2430a83e3233251a44dc89f513f227dc97d838f0626199460c4a518bde362231ac03f20ce1dcc09b81290c6a18548dd8a888c6b041408b83e325e2230c31a88290d8e1efc3c1827713b3482c28a463587c64bc408288c3022e18d2461c6b7137227d44f489ed083650fc5284635905220f436387bf0fb21e0c58188b1088a09cc98c92df0a2a4c7431a4773807e0cd4604831906360ff42028c2c809b13ac7234035807e38bc2598489091e3c24917804d013e099c01781fd0182))) (q (ReplayFast.packedGroup 6 0x17b400f800d046222c45818637033632642138fbf0bea1b7c2a1853f0d6508c6a25946e8337109ca164197870a007c00681971eb2066c4aa89af139624d474f8a3505c22ffa0cdc00d003e065c7ac821b268a10b41ac87451355065e0068a9d001a043c10d801f032e1d4c9a282e300c62a8c1ac8b23027e077c4c7899f0d6e13ac60e89c4832f043c006821b05d2065c1ac89971346264435b9330832f0034087821b05fe007c0cb86430335086e17f892d122e247446a8a97071e077c7e38a5309de29720cbc00d0bde52ec5728f9c821f3d6400fc385003d04164de89b91386272408289b28073245c01c88d481bb10b44994039883a24aa00fc039003e037436c8265113651bc685834081bb00e400680dd021e07ec0cb8359135d065e00681fb268a0b8c59982ff0ab6298c6d386c7107a1e0c3e182771d060f8c832412584f2353a06ec00d003e104c06e8c1105fe065c1ef812515464d141718359135a263c164899e824b25544e58905146a285413c817d05c2319206ec5f5133204949b28636807308c401c801f0db2226c68586d70756032c06e85b702760afa06ec01f0db20eac0658541027615bc9d940618bc6082c8b940398462007c030813b17be00e452d80dc80732e9c2f680391f750186030823108ce11cc10d86b510623c643b693450d6a20bc3fc82e30416305c5e08dd288e7003423382ff20ce30bc17481a589b60692233c00d08e6419c2dd4061803e003423385590276148c356806088cf007ca7785ed0db2150431b842b02764eda1efc2ff122224cc48e88d5152e24ac164c27902fa3192118c01f04ca51ba087c01f272a043c10cc00d0c9104962fa80618c920182087d4b5160502ae2f380aa820b13a47c4401f870a007a07fc3591241018e37c892c80ab01544cd86c11355015636186c51405007e03184830d62003423383df003e332c872911b021d007e241800d0d624a84031846707be007c249831905321ac400680551996439488d877303f5015610d86b50c860414164821900aa20f410587d9123a24a4a0488d4803f0f7c23384830636273400f94ef09a6039c199900d024a3c2455c401f89060c6c4e6819907be018c18c8299001a1ac495082ff0c86007c08286b5059208c463786a918960b9c07f817d18d908c6241846702761ac429181250461119e0318483001a0f7c2338b110e36043e0fd8b5d021d1c6e18d86b1298204ec86d446787be018c006872108e62a8c35a82c905c20d64105881513210f7e627848280c7120c031831b06321abc358800d0c22185420283fd1a0e3384736864700fa3d7c2bd847480c7018c241831b0d5e1ac40068c4f07be1dfc30a871b29820f44233477f801a0f7c35892a1001a0bfc0fd864717910f7e357861500722e9c441406389060c6c4e681990d5e00343bf888308e653bc9a284310c2a00e41ef88c300c51dfe3578ae1277d1d9e4a3808913a9120e2418767066900fe4f789b9132e4bec01f4293993e0a4a3b9c359135e26ac49e874513591d9e006811716661d9c1ac80c7132d1d9e06389248e371c6c239474585c61994342881f1042202c40184ed253e263a087c10f06b224f44d5898f184a26b239ac91d06b2263a38dcaa3166604fc1ac8b4f134621044cf447388e62442389c2650cbd1bf607b84dc8c6b1c3434642938bde22c4581829308c218d2233d3b908cd1be61ac89a283f707ec4884635817e13749e24293a34a0a4a2ddc92b125a24bc46a89290d6a15460ef916489271914347868d273603dc9ce88f288e724ac49988d51252245c48e8eb3124110b61ac89ac87bf46949c8824307bd018e47c88f111ee23bc48088ed12064b7c22486c100c50f7e16482e1027e0f7c1ac8991133e26b41f690f087bf271c4c789bf1366272410f84490112348c0528b6485934d1448841fb9266249448b891d04f21adc59e419b89b638841748da2827f265c1ac8924820b24ac4cf8a11137e2524509821f04f2347a031c5e71d2901564ff8a0d09e2268c50e89c114361b0c1898fac801f191c006c37f001e003411b81f500a9003e0078055296e0e1c1c2813f020a066c09d811700c60b2431a419b825204dc0078055001a17d44cc8fbf0c6e3fac6bc85430dad0416007800d070a018c09f8105033607ec164821a83f70e1402a800d0bea26647df86370cba0cd418c8feb274601ac9e3419b9ede015209fc00f1eb20152082c63d0db209641d54055801a066c00681051e2204141c38055027e07ec5cd8315001a08dca0b8769070a1cd465086271ba907ee00684fd174e3bb2082c38503f60414031834196ba043c164d2ef08e507ee1c3813f02760e145d3806303f60afe89380dc843723fc515894f086a286c4e189a703be0b9c16441fb827e16ec006413f801a04fc0cdc00f062a08dc1a5913f075e3bb4065856e827f01540068387282e066c5ae813f105220c408b87bf0fa22e8460c8ab0827f2e6c09f419b9c1204fe02a877e820b30e40064055801a041411b80550826227202ac00d020a08dc44e8105001a3c440828385001a0c5411b834f0696124c76e81cd10be53bc3b4823f070e066ca0b813f00aa02ec4328871110e231c45188cf015205f413c82e718c901565688cd703d6177402a85d8827f08dc4418cc71b0204fa0e6c5f51ffa04fe31b83d90a19) (q (ReplayFast.packedGroup 6 0x43e9d188b081b3274c0448944819f0d644d84047873a05f402340339cae196a00fc2e11a91003e5b38a9680170e1c1bf801f0016003c019838503ea08ec18a8f371eb24b0459191a1001a2e6c11f80d903f500ce00f800f00164b040a881f5164620ec18a86c9001a455c6f390090f0e00ac0fe8b9b0a06064c1c2865d226200cc067810589ae16ba067c00d0d92007c005800f164607d4960915710760c5480481510f0e2e6c0158193070a379c0fe865d0a0644c4019811709ce006c053841116ba065c59f937f105e27d490789448067140c27380cf02a214ac33f91a524923cf423784d707c63f5c8068f091d8e48bc2a08537034a00cc12b825b03862b5c55384cb15a500ce0198ced19d210e455a403384ba0eec552400f870a002c00791a1003e0c540068b9b047e04ec09480331622104c33b92151db6036605d93af12864e5a019c00b001e468400f8315001a12ec0198b9b027608fc41d86d7083a288c08b943b04ee4feca4b89f0806717d40d8862b08cd003e1c2801f062a00cc588928d001e20ec006810f020a402406c86450399041600f831500662e6c0878b11251a003c006834f02b20412087c01f0d1200ce007801f001620ec18a800d1736150c1a7815b02b200cc249410581b2191481f40d9803e0c540078b9b0276189a019c13b003e20ec18a800d01b21914313802905c5003e005801f107600345cd813b001e00cc6f382410a86009c8d292491e7a2c4481383e31fae156c0828f0902c655445af8951128e237c4a6841b20a5041600f800d1076090475c84e70b76007c5cd813b0ab620ec00681711d22156c55d81a48067007c5cd8129027608fc18a800d069e056c0ac81050526217c0198a8904062ca2082c01f062a00345c68a890be62f74019c07b275e2b14264400f803e003c2098542801f007c18a8b9b027608fc005883b001a0d3c0ad815702b2036480081b90bae01fc04093af02460fe2005c01f062a003c00581f5006600340a88f5904763cdc5cd823f03f602eca6b896b003e0c5479b81f504762e6c0fd80bb025208fc7368f59001a059c3d5864909c62bc429c862c8067007c007800b0bda07d411d83151e6e2c8c5cd823f03f618547ac8ef90245002e007801f001a2e6c11f8129070a0bfc0058033047638ac08284731db5041600f8385062a003c11f8b9b027604a411482188067007c1c28b9b025208fc18a800d06960d3c0ac815b0066041403d8ac516be219a082c3151b020f2c1018b1280673b341ef83928017007c18a800f1736043c11d800b020a08f40fd80330bed08f60628474820b007c5cd813b00160e140878e2b062a003c11f81290452045c31486b30cba2b8c36b918109ce48c404f848d16ba20f43e188310fa24dfc0828adb1741002e00f8385021e38ac18a800f047e2e6c09d81290452003417f821908e6003c00f8b9b02760c5411f8129070a08a4087821929de08f4715800d05fe360439f80cd15c619dc00581cda8be2eca005c11702ce2bc4005800515a9043e00f8315001e08fc5cd813b02520e14114800d05fe0d2c1a783a902b6073414b82191792043a114cf390bda2e3430a83df0246104c42f8ef9157a4972007c01f062a00340078b2303ea05448ab8de70f0e2e6c2818385022e08a41a083ea8a833c24763943887d72d7432182ff1a2e369c6bd8257053e2434744890e8683003c00f800d062a2c8c8ab81f5070a07f45cd82290c860bfc00d8de702ce53dc3138af10016001438342298c8e3cf2007c00d07d6003c00f8315173604ec1c285430d5208a466585410c4e0d04784898c84530fac00f8b9b0276003c0068de704511aa600f800f0a861a265cd813b0826156a114c00d070a0bfc08b8643291a00141144543973604ec2a185bb99661b622a1c315001a2cc43c38abf27010fae00f800f001a2e6c11f812907d64e4a2a0c0c3047207ea1f5c1fd1512030c120400f803e0c541a783eb02ae056c006838505fe003c6d383bb19a113be5448b2889932d7c82744bb98a62cb2249c41d0dad10b621686b289070a5c7668b0d16ad11ce03d800510e1119e36b8e7b0c6d10b61018ca8883b48c42db82fd018a34b21fccac516be413c485890d0e9237a21f5cb9b003d0f7e36b856d0b1d0e4ea2c86d88683191c171d03f02fe2c2a164c4a90db90afe46a892101122442125d0551582092c567401f86fe007a13bd34d145108c674881be840b116406641fb825204dc01841a59cf224920cdce371781065e492891111aa24846d5892f01120fdc5c54125a8de516436f410f85fe24cc488891d152e0492031cf851b8900e61ac89aa803f0e1c01c800d003e2c8c7ac8385027e1adc03181fb268a2a8c0ef82e11fdd00e647586d900720b5ca3740398072003447586d905a60b5c45880dd8c8a1a3a030cdb9188900fe35b882e807300e40068a9c80730694237803f001a007c0cb819b021e1cd45918b5d01ba1fbc363878b103e1ce43c1803905d22a8c1ac806310f6269c4cb81df00c20ef4a4b928b182e1a141c8839307f20fac10284bb09921c2c03a874c8073245c01c8c731089086e3f7881f1c421a220cdc5f50462527a01fc19b032e003410d81a5021e241c1c282e9154600fc1ac86b70956268a0d2c21b021e0e14174800d05fe069210dc00d021e0e1410d419b832e) (ReplayFast.packedGroup 6 0x74e10d8b6511220e0c72f800d1d3a1ad40e9897712c625bc4b991df12fd22460068e9d11224fc45af87c907c60fbc91989d513ae27744f084e71a4922460068e9d11222d741f1949716792d9609a800d17be0f8ca4b8b3d16ba2d7e35a88e7225a25f25aece9d11b52cfe41d8b11019a07946cd806d02d6099c1a486d884371ad410d8e9d129a251c4ab91071281086e74e800d0d6a086c59f82c327e2213c0e9898512ee25bc7cf83b71e59074e35a882f0ff2239c1088c7f03a62d5e1f789e0967f003409a86b517be0f8c89688e703a625f210dce9d001a086c2dc82c327e21fa459f898312ee435c4b14b3f9d3a1804473821107c634644488640843704d435a8bdf07c6239c4c182e7043514962928b2e967b239c4bf4b3b84222cba598c2111cd64b44597430181ee03342688300965f1ad48fd47f589b24fba395c7f50e56486482c4b2d846e18f485342bb8aae0aea4a5c31f1295225e78280e281d3331c6c08218800f099c07488970152001a595c667106e25fa593c559213a134c7ae8b9123ca07ac07184ad030e16fc7e1838b02ae42d258cc26904da2c5c036852301524c7a58bc26904da056403680a906a12b4e2ac8f5d045e06bc5698f4515aa335c595822f063e0d3c2b780a904ce05742ee4acd846e05dc29385290d5a38ec0b08ad504ce0c0c0748d568f2713f45668793232a2cac672479389fa2b34129831d198d17e611b863d0f26296476e85f91b490a5e56a8f54807704d4448823708063b7401d835311b60e0c14b4b0d8c7a50920e9c383026a18f411b859504da074c347816105e64c0a448c237026a48cc29486ad0d6213fc71d8f7502c22b54366889104cd0e4e12d8392884733141a5834d04763b62162c1511d6e430ca14947d26fa108c16240fd81fa0eba171c22f04d105be171816e96172f846b9823b0b350bd67a2863104763d72177c23305de09ba07cc4d5012e0bd407c4afb8dae16b456b8af78466451a572c03119521bda558cab5156208cc76e4ae18b664adc3b480cc957301ac55c46f7864204ac37b454b846e155c0a893211eee38ec2a585ab19360c1256dd4ef10762b5e66b80cd1bd6025c07c47458ab206bc11b8f4515a62b541d7831d0e8a3d5c3594ad5819644120b8c237069e05c40358cc495a708dc3c4931f063e4172566c4fd19962cac6728dfa957b0bdc5524abb845e098c5d38ccb1dca4fcc6728097029a07b40b54ab9813604e42018052956b2ac4190814d271d2ac68508030954f409c3494aa59076099c0368d2c953b0ebc9f14a97874a433a1e4c07f0791099635682648faf03cc59a431796da117c27e865b062e48f20dbc07d0052030c06281b72375103e34992c11dfa366a0dbc1b7081d063627e845f15222e640c681210cb51aae3338c3d0fae1aac42745b389fa16ca54ac0cb08b23f8a2d9c5b326a12a0e32091ac94c732a443a4a5ba14219741488030949f4af461a4a4da78a061a132c2650cb928ee1c69412921f243c7d64a238ab21772504c25118e1186e6e0861b1a6527ae35a82111c7d27462f09184939b026c207499989a645ac8f1498d89a6117c24582b50d2525c63318d890d5a25ae1bd86d8914f4ebc453494b845e3ada019c2c70aae1ac4357803328f9247e009838a921f0cac8b946339e8a18f4319879308f924362ab910c92171b5c36c85ad1ee508965e8822505b207d2479c9eb1939236e11b883691a315642a048cb9dfa230e41d8c210dad02d657780b4913b51bca258836913709cc98948838bc21fdc401914118fd21f616b865c90cf02242248b9c90bf17841089172908f177c37a484189e2271241cc5e1129520963328f52903703c426f4225801608923f2c4fd27c91d162fc87448f5700b483f4795801a455a1a9c5f906a51dfe2958d3a835f13fc0d740fb895a03ea3b9c6b721511db603e8a3a8eaf1af454147538d6a31aa391c5ef0e451d161918c488557084415546e99f4e21f20e4c1c90dd11cfe35e8b188e6b531c8114721814a430434a471b993a18ac75b470ba5ce42da383cba709fa30d459590608dcf2e9c27e8d148adf03042b741b3a7be1abc356863f03661b9a381c3a904664c8237cc3ff080e2e9c6628b7115123eea0d9c83b029a1d5c76e8aed03663d3469641b7802e07940db46f5a81a4a1a36fc41b17251b1648f85208a8752ec9df90510a851aa66728bde8a73155429c4689845e1e52316c1510aae05ba314cde303f1189e7bb855704c651ca2fbc28f0cb9092e82a824b156d16ee37a8a088b5f1ab4845454589f60ffc77a8543880e0ffc96a4541a9262fc461a83d11fb914e627d8aeb193a4df4265c3ff0a410a2627e82891f7513269868988897705cca75816a88e70a1c7cc44678bb214dc2ee4353863e2af214bcecd1cba0a6414b8e9903fe032c90a83530a8a15ba21cc2712732012c30b441182a205bca3e804b268d07f676081fc87f305442ab902e87d7098c0b743df8c2a04f609e910087970f8c712428995f648f202cc45f00b20a240188b130af604443594393904a2c5a1a0c68b274e3d020aac15502dd0b8ea7280ed02d909de192838a806f061c01b423d83e21c0a114c4451605086611d8abd04072ab498f41fd83b61a4a0e6c4d311a1070e9cd8692837323445c8927903d6061c24541a59c9a2c0a0cbc71906c9)))) (q (q (ReplayFast.packedGroup 6 0xf8c241806b081a36041e786368907099c16e949713c6287c2cf8a34885b08dc182883686ef13fc8cb8b6c867b278c5ae921d143d07a65a2838a8317267431b4015800e0054049cb450c51005600a8007001a062c6e5848303d216e4049811702720ddc19e808f085a004219ec6b5106238d4414876f0586170c19e83310f1e1a8c4e7947f1e750dde049801506ee2ad42b790a119c915be18e86888127120c00a80070316372c0f482c30b72003435a8093106220f471a87ed1e4a171c047856f0e8e299c2444747880632a4117903d06de4c7a2e3c6b5107a1fb44188e35105e1d843fc817705861a742e187471a1e0f8c8af80830b8e0eec15640938906005455a831d01262b34356868919512b3600a800703162b32129c00d0bf1024e20182530d5a081426b8093091d081632e828f040a196a55ac0070c51170e35a88310e8e38d4108833c83d3005424180070316372c00685c302724adc55a8b67105a07a494183fb08b62dc60d5848c96cf04ac09c8dcb16934fcc59ec22f0696310475490ac956b0ddc6c445c389060054003818b0c022ad20f4c00d105a4a0c0f490e30b86038a55ac4fd04a605dc6628bf11b963eec59e822f046600c42ff915d15692cf61a5834f02c207a48898371075d120e00a80070316372c00684830d6a20c471a8b67129a255c4aa894724e62542241c18b167a003430086410bf20f8c61a8483162e059c119940b04e12cf627e8acd801a15be216852685df2d24519418b831608dc76e8793060a0034177811702722b3418e8cc709fe147446d856f0356457a566c6b5106238d43a38b3b06790bbe11b8edd0f260c14161800d0c5225ec8f982ef060a2b32314c00d07150056003862900291b364ea89dd136623c4a0489d68c5300342d98629025604e46c08b651e2200343668b3c96cb252c64e842719c92cf600686b516ae0fbc46d8b07a92e180459e8c268d9b04e43664629801a18a42d9489193aa106c4f046298b2a08dca4a8edd03262bc435a862911222aac5ab4891801a1ad441e87ed105e1fe41f7889120b22c1a5abc9d513ca27744eb8e210d012c1e4bb8963266a23a2314c00d292a08dc35a8601107a1fb441787f907c618142ef8b070c5201ac20683cf022918a63148172960f0f8ca4b851911222cf46078fdb02492bc64378bdf257a2c1c8018c0e802b003400a818b0b6717e42d98b56831718f40c54411929613ec2aa8aab0f5610422d9c6b5105e1fe42fc8c7f0b660fbc4a0409981322872448c8df129a4cd44a0442d87c617e20c5c2371dba09b403590a6802b001c300800d002a045c2168641112217e46e586b5107a1fb441786f10ff2136c2dc82c3031638542d98e21165e260a448c4db0907372c3008641001a2c5c11985f907c630d40b38271060603042188af0885b04ac09c8305001a08dc6c086cd09060c744bd836f08591b3627e86e7232a0e2a2ddc5bb121212ac512460389fe2db200ac00d0d6a0054417883d0bf21bc43f683e315562f7c1618b67031517e635a8b5f225a254200ac007002916ce10886031fe6258a000c001292e240a182c5550609120e35a88310fa238d416185b909b61d1c19e82111a2638844828a21140e272ca048a14867b26144bb896f0dc6257200acf6f046e00341c5897b23e60dbc1b8835303d20b0c1778529002a058419e42ef8d6a20bc3fc838d07c618142ef869f1ffa3c5428c89851662255a0f4c4fd2479001e1c4800683a70ea4119889105dd045611b8636813328444f08a03097a1a0201dc9e11b9e4872003c6b50c02074c01d8007129a026408a894881333a744a384f10b021a0441484c30f96255475685f912a1001e01d81d30706180408a813502ee026466287691d3a07a49198529002a08bc81e90c31eea120c0b086cd152a080400341e98c02045404c8e9d07c607a4654822f207a120c46d800d16bd07a609a81770132331474e800d1d361acc2ef86050fe61ff43e88f190ec607a46d28121045e4fe47ba81611776099c04182dd05520ab4108934e83d305340f4834d02ea0e340c683171e9225bca0389bc862f2704a038976831b26fca038972822b04d40bb8099198a1da45ef84fd0b6606347dd8115198603342ff806d045e099c13682fb0c8100ee0e9803b062d1d1e4a389571292407449f43179d3a1ad44a6894712ae161c18b894924b6458218bce9d128e25344ab8587026a05dc04c8cc50c0213f41c18115062e331c4aa8b6512a100ee0e9874700752db635886ad046e1e2456a83ae80770e0c04c803b040632a204cc13500d6100c04c4203845e080c81e403b807617e400681350a4e0f8c5af421b84361aca01dce9d001a00ec5b3c5b90c020b0c3208d19042226144c1897712fa2d9626184e48e8f04d40e9800d17be0f8c3a385f916bd1a7651b869d13912d769fa8a36862f04d45ef840302ee33142fc8316822b053408a489182c20d4218bc13517be100c27e8bf102ee3a7418b86b30bfe08bc1a5834f075e0584889474783a60e0c09a8bdf080613f474e86010076190409a8177198a0034359821b1d3201cc6be8d1b27da300a10dc5fd1561074e74e86b50436074c4a68947128222444a4858109e239244a983831cbd062e4a68941031625543a385c891232504006893b026a1ad425e8b3f21aa33d44aa86f10e8d) (q (ReplayFast.packedGroup 6 0xbdc2e3826702c64eca029c001002a008484e85590c0223cc029838105ee12940e98061046605c20e9c4d10d25018617b8601280204cc0304053800200540298099846e02620b8c5bf178e0332029c60100a60262099c8f3213a00842ac806d02c605642eb85dd06a2134409985be80a715643194015800200540298adb157215640d78cc51eba1c544a586010e8a01cc3208e1a80a7014c00085590dae16b400a860100d204e40b8822f0466339465480cd0a42516c1ea83472289062e0b1881b0bb905c6000801500a6045636b85ad1bd620ec47040698dae16b46f593b30d621da403080cd046e190484b40538002005402985590d6a18043208069027204546728ca90a420f8c1ea883d225a525c3da89e114621bd45174133894a36742d283a2822b00bc07d40698ab2003429483e306ee2ff2030c559276614a427f82ed0819014e30085591e8a08dc2a5805302720ac4301806880a7152c9d983810c05005600080150c0201842ac80531eb901862ac8f5d12962b4a00ac001002a00842ac860100c23d6436b85ad022a19040998b170466425406641338c82329c58b813304be3c3a08ac00d292a0e2a030c00100c2026600685b280c3005409c812b1b0208dc2a58021001a18042ac80610132045400381591c7614841f18b06822b18042ac854b046e005409c812b1b0200840308099000e058c0ac8e3b02e2508429040998e1602a498f806988fa18da030c4fd0dce465425240158ab233e430080151eba2b4c029c641007708bc58c40158ab214a41f1800d0c0217e49d984ff0d5a15642948cf9046e103456a806b03f205ca003c23704cd0006000801500c201a4029800707022af45e2883b05ee0adc04b8d2c800f0054000803b00c201a46e5812b0272001c04c838105861ad41678689106238d479291ff0b85026695b83811691014e00a8001007601840348117000e003430080990c82014c84b8af701f600bc0d7816704e20e0430086410d6a074c31483e305362a0c2538d410fb503ee09c8ce5198a08bc1368159069d026600a8001007601840348dcb025604e400386010c8201cc1c0842d27e64adc59e4069a1420262030c03b1b9600540038069000200ec07d81150702003435a820301f60e0427e8b110a82018421881670a3e059417b82b70762010a08acdcb07021ad441e87ed05ee04ac10d84fd0a8253040b38445067a43ac13982b704ce0ec44c34069800e0054000803b01f61ad49bb8069292e20bc1f786f113c202b44f240fb8132372c1c087e50435026609c8ce5198a1c5201dc001002a08dc0c5803b05ee18f49e082f480770004095818b002a04e46c08b65046e026401d80fb035e059c1338deb084a04520e9d16d092100ee00380010256062c3c98015027236041588b650d6a026441887d11c6a08dc18282cf035e056c01d85bb06a2199c1c68a211e5a281a0c5c001027204ac6c0818b0c7a29620c5c007002a000409c812b1b020ac45b282370d6a026441786f10512062c0e983ef0906059c036816302b204540b88351084a3dca0c5c12b09fa062ca6042b1863a0af47ea42898d6a20bc3fc8289059e4be40e9409996ca236a01dc2c302b616ec956835080030054000800700760e0417b80988407074c1f7862883a727544ee88f11366275c2c08840813320ec36c8693214a3abc786816b06922a92000c007001a00ec00a8601000205dc7b78ab9198a026407d86410702014c3148ae507c608bc171852722be1ab415840539572014a07dcab9198a003435a8237292a1e2476e838d006236041a9827310623c6407d85e3292e2ee41f184450c6e390424440fb92fe3f944e440999572236c3208381198a1c545728053a12e2b82000c0070d6a014c000841100d2525c1f183ef17be2d5a034ca1f120612ac51a400180a600ec00386b5046e525476e8193105e2bc4378856f15562d5c1f7848300da160c0f6800080a7180400a86b500a61044320838100d22f7c04c884d16ad01a61f1803b002a014c003800d0c0218a4a2684fd17e253040e98461212e0332029c00d046e236c2c7932110de2bac2aa80fa8077005401d817700d2014c5ef852722be140404d80310702080a029c01507020f8c029806900760054a628411000e100ca4b82cf943e28dc4818a0514260b3c4e44403802a0bdc0038bf108060bdc57b90388807100c55d826702c20d441d78ea905ae295c24282b680d300ec0bb801500d2100c66283810e2a2ac2344c9011466287450189c714220b3e0ef84f102fa0b3a314c6b5107a1cdc8968377120228744e394db1421170e91389088077005402994c50822001c01d8bdf0702086e35a80990d6a20c43e8884d0d9900ee1f1803a80a70054006805302ee3dbc182821b0b85171e11791970405170e300864100e6300c1bb83e317be10b62dc8cfe84370054029821b00d3149c3588ab90e2a01a210dc01500a60e0430081771ede0c14320800d07c6100c662821b0b720b0c60083778d6a39ac896832f12f9086e27e821a860b08dc76e83811572180c546405380a6104400684db0d6a1804320803b07c62f7c2dc82c30132385460085e11c4245cc197898280771ad441e912d0fda00ec50e4053802a1ad411b8305105e1bc4216856f00a60ddc2934053846e01ac02982b504cd15be11b8edd0c02) (ReplayFast.packedGroup 6 0x22640068879119e06dc08a8886836f0034300838129a625eca3188d3071a3efc35e929d118d045635a8601061a045444a84e9202a481c43281b7111904565d380211146219427889c521fe05f4418857f11a63c645d186da802b000400a8115000223040628029001a3e5c44c88ab10f20314300841b03a20e04a6994630b7a234c2c38d0283a31b042f086b5110e0c3422688a3174e305444a41158052009400b8027206a32749778894816701fc03e860107020c74a69837d28c628ec4694015846e005431e80b303a23ada059c8990c7a08dc0628081005201f4788842b0c6216f446980b30d5a3b9ca6640159156020403f800d0d6a18044678d45118e439c94582dd0792518a000c115168a04541c0801500020034129c3bf13ea0ec44b44015822a0e0400a854b000200343008253060a100ca1d826d020225bc810896284db1ad44b4894513ee20bc10892be84a704544bd838d046e00542a58001001a094c13682c587e20402136c00d130624ec1ea898484a727ec4fc8969128a27a435e8211253a0b8a08ac001002a094c08a826d07c218044fa884d1332274a136c115002a00040068337058a3d6413683e187e200341bc426d93ea27e44b4888f112627a420d8c0d07ce0fd413642c584a6045497782c486f31ad4896810112f90b1600a86010c8200044fd89f513f226e435d866d057a4c2c4f488510aae200c57b90970dde0b1208ac253298a08dc00a8253022a000400a92ef046e152c30089fb13f227a49ae86bd06f250ec35582e286f327a435e883713ee0aae2ce8c3c84a700541bc8253107653bc5738d9b019a03ac349425386f20054000800d05561034000801506f20aac1f08601084a0aeca1d8252884b00341f8842516be251a212c3f109d242e4473910912a224fc4e887ba85570034300854b080650ec1558969082348e44b744038c7a478a155d4150c7a0aac1f89415001a2c1a155c9fb128a26e497d89f7072a3f9415591e313a50de6000800d06f2100c206c96912760fc45af4403800200341df83e193ea0ec642f894486f30ec400a8001001a152c1bc896912de0fc427492071c8a258c43489728763005400683b1130624ec4c2895d072a0f544be866d0d760dda1eac00d0a9608dc4b786bd16560dda1d8c001001a0de41d883bf87e217e21d8c9fb13ea27e44a289b9072a1de21bcc001002a152c11b92ef13f225144dc8211254a0b8a1bbcf8d24d10d26274901485c720dc4fb42cf9f06333a00ac2cf00260054167834705c60fc41294347846e18f478d42e3859e0054000800d12d20b8c41d92c11b36033403682ed13ea21344e98201002627dc876894485db18f45d642e3800200544f782cf13f6004c1a3800d12d205444a282e3042227d41768c7f0d761bca1a3c38d0eca4d72176c57f0b0a3ffc4f642e3846e18f49fc8630859f0b8c1f8860100020054171943b059e0bdc17689fb067b20ec55342ed8002005419e82ce85c7000400a800d05c60bdc1a3834905da0ddc1bc810112dd0de620d86c124b23a3a1bbca031d061efc41542ed8002005417182ed068d0d2611b863d175a3b740358b2c868f0bdc19e89fb10763c444fa8aa7109a274a19ec9ef13d2161c35e838911ea077c633838126b90b8e00a82e305da3c4412942ed801a0bb2182c23716190bb635a8101107a25dc4b7911d13090b8e0008015059f156c00689e9128a25a410882cf1e2227d420d86d7194e3402167c9ef13d21ad404c89fa84db1b042f090d504da45cc40286f109ea081c3118b1d0dca1d2c85f42bd90722014401885310420182158c7e9109e05c2051c0a3236d0a267f48a951be23a12136c5e1121d09a627490150712240212fc4e92402031a113c6bb0cda086e41788231e4d080e1dd83be83f319b47a94181830227ba0f8c4e9107a20c480a87ed1c6a05c44844015802a00040f883f10d6a27bc0fc8945071206020fcc9ef09861fc471741f187e227e20dfc4e90d821ee20b8c5871ff23cb2030c66d00c10426789905e80af17ec02b40998d7a161c93d9192802b000400680990212005400081710d6a20bc3fc92e282e300344b489ef098625b44a2801302e1060625588f482e327bc35a89e90d0227b4a4b87df13ed0586092838d072a2dfc18e89ca824b28c435d87250da628542bf8ffe821300044fc800d1306040635a9199065e51b2051d2650191018695490f6802b1804000943b0812136c9bb8061002a39aa030c6411bdd005630080012876102426d93770d6a20c478c8015053a092419b8619046e018469c855b03e214ac0a893211eee089c61b838d0e961d3c3a18e750eea3b5c080835d2332501c4dc40998d6a20bc41487f90f7e417c4fa914f12f9005630080010812136c00a810880c3136c2048108802b026426d86010002102400a943b26ee37ba00ac00d002a2a5c000860100c20544861943b0c822c1c092853d181d0186000855a802b180400080150ab6136c2048249066e05444a593211d6e3ddc725837928764ddc61b8d3918f63ec46b1401580020054035816700da028c0b4816106a202a413481bf27f21804204800d0ab6252c75b8edd00620604a1d8641084e0f84583401584ce000400a855a80a70e0c7a34015a6423ddc7a34001800215640068015004242740298f5d1722006c117894b164e))) (q (ReplayFast.packedGroup 6 0x45c005837f047e0c54000820d0462082c9f881012516213c0748cc7040a07ec1ec81b0846325344ab894709362512106c92d126e249424d8928840b1a7450f413180e636a2080c6b522e620a435285e10f7e144c4fa4015800222e400a404da91a05ca00ac04d002a000408081311eb225bc1c4891312760084105928912d104c60808389002a04040268f5900024d84979802125124c42080c001009a005408088e902621ad47ac84130dae25bc4b9857f09e227142dd41318c02244c49d820b05c2094c84e94ef107625a4066928903d61364486896e820300048bd81010002013400a86b51eb2104c36b936123fa15fc278835b138a0e0448e41018002013400a92f3094e083484e9311023a0fc48d89058802b04c41c481310202261435a801512d20fc4a4b897f0d8e37cc1bc87830d4e2bbca37889b12b9005609880150002013408089850d6a18042ac838112ba0b141ca88f3094a25bc8b08972802b00040268101130a244c35a86010c92260c97e849112fa4c244b18231002904c600081011226013449d820b040a0084098420580020404489893b0416180402686b511d20b8440a896304a60814098425385fe14f2098cd2f12d104060988389000204c402680212622094c0808f0084a701340988257004243a41c18001094e43b41298c39199104c600082bd0262095c026800122f64cbc35a86010ab20e0416288f3094a4d848fe90ff1ce10b162ac84d31eba1a3418f83c3201e191212bc001265e18048aa864904ae0af6162931084af0d6c02680010d6a095c78084bf07de20f43f18df30f6a211c6644257800208c46e58931057a4d82118c55905e904c600084a722f604c400084a7009a156459842058ab2134c5c88f5d23ca07ac346801b00560c7c322809f1b021e4c074820508a9083697986010a8104c62fc9310815f09e471f83b51b8901360268389015e000427f804d041a244c8c486b50c0223a409881df19924a2c12b8f851f8d0836026838100024624057932f041a004c026420d92ba0e5435a92a712dd02be02683810712247c000860109fe01340578131199246248bd86b526c208348fe928b0fde1b1c2ce832f0fd21ce42da420d8d6a1604278835b138a2472098c83b02624b04a5b8a43154e2a62098c6d9070208343318b1114861a3c34980dd0fc23c0c41b81310ab6264a106c6d7089616dc25494f2826313f43f2842b0686303a057c04d071201341c0800123124cbc35a80af19924a2c3f7820d109e180c09840af80020134057932f0d6a1b1c19c8b2e815f46248bd932f041a0cbc48e8e53072a05d40be892b015e4c448578131923e4d82057c6b5215a15fc009917d26c10136000918909fe08c4489893b05c202bc20e8383122624ec170820b083a20ec35a860112ba2f0c4bf862902621b5c7f18969296e15fc222804d12e5107647493f103be1e2c7c283bc815f244c49d820b265e02bc1c1820b05c21ad44ae8bc312fe45cc38c8e3e846315bc1c184ff0b0620ec000856f094e4bcc35a86010c32332436b8fe30afe11143148131296e239c41e91730fb21a942b283f113d904c641d8fe30dae08c420e8131024e118c2b68cc510e918a674e8135046118660008bc10fe63c641ad891d061a2f0c13c83b506c908c641d82308b0715bc1c18001094e160c8768cc88c071b8c48e458380024cbc00084a725e61ad459d86c7067345cc196878306b6160a118cc390dae3f8c06e83391e9e08c22b7c001094e4bcc1c5856f168a4cba2b7d1892516332435a8b3b11ce20f48b9856f022e0f8c3ec85df0d4a2f7c32d865d088a09cc7e789eb05c224aa253c35b122102be49d89770d6a23a4945883d22e625fc3ec85df0d4a17844be858f28de11141398fcf015e129a2fdc6b511aa247449b892921fe24aa2fcc11d1675170e481811d13ed16ee1c0895c89ff13fc4bb800125fa260c35a90e68b07247438c931289ff160c1c484ff0b3b000435a856f105e20a410687f90f7e167227fc0012312160c1c0800122f60d6c35a86c70e721fbc3f48001123a13fc49585b5022e0cbc7068bde8b6b13f45bb44ff8d6a20f43ec86c70e7205f4a6d8f49065e4d842aa84fe8b67235449283491251167639489248b07160c00089131276082c4c186b5251625fc619882e8b07180400092f30a8115be597931106b6047446a4563928a047446f454185fe003c29ec64919e1149648289c5142913fe2928e6a899b111472344a792c636244b9449b98b60edc753410187ee0402248c6bb0cda220c410868504ae2822241c6bb0d7a249a230c17d280d10b64a488df12ae24fc87f8946885303348cf8fe2884f0c7c38a44258b4a115c631440d8182116426680e287c30c7c1178db909350f563338f3a842b1af410a43bf90a2200c47242ed9076335ca7782ed01990ec666b82ed812a4032171c3b717e507461f78b1b0f5d04562618c5c816708dc31e84290dae20ec6cd85b50d2203c41764015a5de25a2000c001002a04540598f5f111a213446040b3802a000408a88c1001a21e406280c30052009400b8027119e02cc443830d03a209b62ab8151206a26a454e947c83a3230444c86c1005203147cb88cf0bc2020403e86b50c02190415e841b11a6320c6fa8bb10ac6228a08ac1151ebe0c1444688c7036f0fbca4b41158a96) (q (ReplayFast.packedGroup 6 0x23fa1edc001145a0d1c8bf812f07b64ad45eb441d8d72026217ac4351452179c33a8f348367447441e418d8d7207840008a2d01322802092c05f024a244c4c1818d000225e4685863f036611044be896f0ab60af494041b3800225e4685897d0c7e3cf44b993d9279a32a466286b3088217bc4b7897f0b021b0420d88d707e6258a0c6c973000225e407288e903be26145f987e9031a43e43f7418d800225e407288e903be26145f987e71c6a161431f8f3d27b24f346548031198a0634828815312fe38e48ff897c831b2614000897912de05c479c897c824b0634092805f126a24444958001125e342c41d86b90366249427582f519464b0448e80cd083a23540f2844d199210ee2a78aa7087603bca1c444d861a1ae49bf832f015d10ee45886d70a6e2fe220ec11d1a3a3a5ca6d42f59076124a0d9c931036614e449441b38b0213c49478eac831b049402f82f5083a18fc68586b90366063422089ed14221ae44fe86c12411063631f8f3d27b24f34654803119ca33140a68183069a2d144188175071a3c640c641b3824a017c17a841d0c7e06cc842863f1a161ae49ba855b057a113423192591d4610ec4ea44638b023a8c940843b13c111364fa89e90d82106c69b41b38c7e3cf49ec93cd195200c46728b4503661bda220d2c1085b366c347441d80be0bd450a86b9083a27e42168ca30881112e93789e48883272c4aa830d09d61ae4722937f07c60cbc05793bf146910ee2758c3a885b281c2c08ea313ca10b419cc58109d61b04756841b06721f2220ec41d1d3a281c2c084f1251e3ab4216d0d31461107674f890519b627948198551140d0bd60008a0f1456000441d841d13e213ac21688ff05ea4b0406681e500da3bfc25d42f589d63c445008a270b021b0482b841b1d461f243e58e8f05ea277a20ec0010d72024c1c18e9d13863c44500830d144e16042788ead089a1f242ef85e70fa628a4a068e26824b017c0008125126a24bc495893701ca23540ef85850d721e6466d87e912421ef420e873312491076200903312be24a40b88930844b468429c41258d72017c11286b9024a039431f8f3d083a286448481df19b6279c1f989fb085b13ac80a441d8c7e3cf407286b90fde1fa420e88f901324cd44fe89d702a2434c7b28345142200c469f9051071a3724509441d8d721fbc42787e90c7e3cf40728585243a0f747b28345198a00c40a68e3907e610748288d3f071a3c5436a87250d42521480a8900883b16e42ad8e1687e70d146728be887bb489c47841258d7228e450a85850fde3e7c04c884f076e281c8698124844b00045078001145a017c1128a2a82e34cac3e78170844b00043f780990fd22804112834722fd0b1661a87070a89017e02f82492312130c16290f900be092433f800f182d0b1602f82492312017c124867f0002130c16282ff001e4c1c93b84da8767299460b42c5a2b649144a741e18e0a372a02fc1e1231207840008a1b12ee0f744a5859b21a628744a689770d721fbc40f83dd1296000450d82c500be289450f8ca30e060eca1eec94d0002286c1ee89ef21a60b9c4ff83f309d2287493789dd05ce1ae473c8c171e960f8c25986651d0a287a1f9c4e90d72283472286c7018e49bc1f18763065e277415680832222123a1eec00114361ae433f82e7182e49dc9bb41e183c20f94489437988b60042165c9e913ee028c4fa41e189860f741bc90d309860de41f2897d127638bc40f880b03c21fbc65190f912762574276854312fd07861f2893b098638bc41387ed1042200c3e587a112fa04544b786970d321a6c20d8ead0b961104311861d0a6616240f082cb16e50f9635c811486f300041bc43dd80020f7486984c307ca1a5c34c86b9130a25f449d8e2f158e19b4410838d072a200c4ae861f063a50721f2c4c307ca48ec4a843e5898607e491d895687bb130c1bcd15b2476253a0fcc4c303f10d0e674825b049a2b3c6908fa91bce2dd4151c2a31a95097621d8e8e84a3094412e8cd5156e379c7d48cdf05422d6a19cc3391d1d08362c3820c84a7161c12943398f960bd61f187d30fd62c82171c2791add0b1616282d18d6e089a162c96505831ae411342bd964a4bc430742578bce097a129c5c518c24492112c2e31d8507de27490150d7a0b9c73c882f04be031c1f983e50ec204641978e23055a07dc37086ff08ee305a106d11d20ae05c642a87cb0fd605c209ed045027903f600c802d02a603f469f4205861a0e54228412184822afc11541018d72405a06ec3fd080a3312011c4070a320ffc68a40158d6e1ae44b3400180020054011837f110e002c469913f070a0e544538870804700541128015070a00541c3860100020404011831500161ad41bf8b9b1c1208fc08b812901d2331c6c080311db60f641e983dd0c6e38ac33085fb01ba51aca1d812119ba302c97d41218c02082c61340dd80160dfc2fd86010d6a003c17f842d041614f2011c01500160004300837f047e0e14090820501ba02fc10680230c8a01bc160402380462442106c2390419037606e91cf29e5048600a8001173604a411f837f062a002c090834b155a4d6a090c1212099083612082d101b9008e49b8931090624cc48e867500450816321800f05fe04c2080c015070a0054005837f02022f4479f81f4820300547048b9b0252) (ReplayFast.packedGroup 6 0x2424478866d0389094678480a504e108c650189f524be2782115c07321f226145058a3313f6273c51b82ef217213a418685e70e2d089620d82e283e31f1c29941e58b023e82026cf090c4a01320f0c6751e7506ce35c818d861a018a0c1d2fb07ad054e51b934b01de28ca07ec38d12f604ba059c63f1e7a3d9482140a788be5302049d2f10911017e02f80010126288450d80a7231218fc842809300be28840008a1b014e342c50e89ff0d8220ec4bb894d0d7218fc79e8257052a287c2f380b302a603f2059c0011436342c50e8a1f0bce18fc79e89ff08361b0435c80b301fb097c4f740b3941a287c68582bd279a0fcc5a289dd08d627042248d68814f024c02f8a21014e46240c180b30002286c0f080fc830700048d08a1a8167462450e80011436039451289770d7218fc11280b3063a2dfc308838d0bde4d7a059c8fd12ee27bc08e8a0d144a27041ca817d062e19e43c040a78126017c51080011436468405380b3231104966558652816728944ff86bd12ee1ae40008a1b0c7e02cc90489ee816718fc79e8a250d7213f49ec93cd19ca00c40c1915d02ea27047378830814f024c4ff805f1442287420d91890b720b0c0008a1b01ca18fc15e80a70ab637f2053c63f1e7a23f44a693d907e6029c4ee80891729024e05981b3296e024a077c5e71e69024e049818d0366017c09289831a1625f40598b11107624ec124896f0862106c36082e103ca25a42ad8d9305fa03bc8e786d715ea37e42bf825c83cb092427e81e504560d0c12d824d05fa03bc56041e5849213f4115825119aa33a412a80cd01de2ada0d9c05f000206344bc8983234202cc049818d00be260c0d98503127600044bc80e511d22614124815103c2077c3c390f919b60c2418e896312ba29441ca8dc5199106ce000897901ca23a44c2824912de161c8d0897d02921e6466487eb0bde1f2c7568d890d36441c78041498d7a0efc8ff40b38126092402f80b3024a063449d898312e620ec685897d05c205c44b792c1194614e406690f912d206cc47481e5029233249a785e724ae2ee44b1844509ae3f220d9c1df1fdd05c62c084f11d5a1f243e587d30fd6389c2e2921d088a12cc4b183391d0e4c420a4c83b25820334651843a824b00047b640b381660494072818d12e623a44c28585029243e49134149844a26144b9896f02e225f44af8639029241820c6c35b012505863d58615131205ba092c0011eda024a059c05f012609247bc409380be0004092809312f2244c4c180b3296e18fc79e82571a1625f44b782bd02a6156c94041538c7e3cf49ec93cd068e07c2059c63f1e7a039447480b30a06058487c89691f1e258c9138f65068a4adc2bf80311e72054c7fd41618c7e3cf42cd40b3930a25bc2c380b321f206cc4b440b39e7a24ec9e683470d52258c1f184bd243a2f645ac4093824a0584a5b812502c2024c059892500be24d4000892f122224a4274818d0706247422682931991063680a88d48167017c49a8001125e342c41d8b1109fa08ac54b8bf91b96244448e805f126a000449788b1126609e46858931125210c420d8cdf065e2f5409a838a8127063404985030b6202cc8d78bd68127063441d8093046218fc588908284af1b6445883a51c9508c65888f110d7200045008a2713e2106c360823104ae28a2118c83b0dae15fc100943d1d1d07c68f786a900621be45ed4093812604d459f418d80be0004515818d21a61d6a0c6c05f0d7225540c689f9140e13a40f88a35089a031c4e5838321f507c6503855b13f2000451585ef11b628c49b2841b03e20e0c118937709b637e2118c4e924ce0a220f8d0fb09922fb20c6c18d0b622baa0c6c4fd00be0004515834726ee063467a8e9f0df248ca0c6c4fd0bde0f847dd901926ca0c8466294211959058635c812500be00040b08935125e039446a818d124a16cc2818f8f124207c418e91671e724e120f8c9110d722474528893304f220c480a879110121a940ba8e770cad0636000892f00be24d409282c5000224bc07289371252161c88389210802257c5ef893102724efc0088be319910586092818d05ea07c40b080fd9026039431f8f3d0a0603f418e8f770c2208cc2f88231208e15ec0c884ef00d645c421c879705f607b425d4231a036404207ec0e501fa08c437d81510c7e01aca5283af27a908c631f8f3d1eca4fca0b0c18d03e21ae402f8a3921a620c471a816083e3063402f83790c7e4ca40c6805f06f2039411886b907b6107441e81f10e6e27a447b89d503be393a0f8c6b90fde07c415889fa883b18fc79e8f65068a2c4c018819124790f6e31f82bd1e7a156c409829907ba0f6c1ee8fb509661a321eeca0b140626f49aa8a0487b74d2c6b58a328463158c11843798d7228e404c8a0685eb04940c682f5058b155416242f5824a06341a384fd0d72017c17a863f01ca4f649e68f3d198a00c43548f3907c645741ed857f14ae11141bc894713aa23ec47b4379a1720de42c389092382279a1edc0e507ba0dee25e8f2086f3255c49f89410b0e0e5473342f58d7228e417a8a06868f13f4200924917be48cc354813906f10bd69bb8fb4831b000402f8a2b145a1ae40c689f1083a28041a38a2706f628a417a8dc9063a4b4a1bdc001145a0d1c8bf850307b60c745bf838d06f6277c7c78f1515be))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0404484bf260e4304520930881b700cc035936323a20f8c20092392621024e02f803300d6024c068c55702a214e42d78160812700cc02f806b26c646cc9c380d10126036c25984d31e02044c98883ed24be494c5ac411389a2134c25985590bae1d242df8fc3186a045c1c583e307fe324c089817523dd036e9b180db1446072678081e92621036e9b1932f06c646cc5c891e70ab215fc87c931109d21a4c9cd85bf14a233240f0901512f9024e04984b31ef2003c17f86470765024e9b1932f06c61774323855921f24c44904809281a300cc02f806b23664e1c06d80d10966134c78081c921f24bd498841c983d6134406685d10ba60e2c18e83a3022623740ae959d06a24c7c0ab93b282bb301c1dc93b2822717bc2fb40d180d6017c01980db03d646cc9c381130c4a3c04044869327364e747b1835102be057421880d08307461c400411383d6038c349939b273a3d8c65e8351029a057c1c585d5211a485a06dc2ff001e3de432380db09660eca06dd387001e0bfc0f591b30c8e036c3128f0101122dea06dd1b3206e044c87c9311091e0f8c41e87c31d064ff44b7402d8bde46948dc8615005a036a089c09f00322b22035c03300023dc201dd2e7112d00ce01990d30076017c7ac8033022618fc79e803b00be03942ab83f90f5601aa089c05f006600ec4a5855702a20fe43d5811300d6079ca1c816d0946062a035c59b02a2155c4c4862d00d600c45b783cf0c29044e4a5859b0aae02c4a39943903ce2622058c06b00620ff430a404d8aa602c201dc03300be013408991a10075044ea77883b019a366c26c91f0807700cc026803b00be43e44f98113030625bc0f48962830743e408980e50c7e2ea40c1894713aa23dc1f68089023a20f48e090710f8611140ba857b13b1060e31f90f9022643e485c92088227039431f872117520af44f4886313ea23d44fd80d90d821b1c39c811316a20edc79388132909044e47a81d50c6a06a45ca81750b2215dc4f6404d8066434c01d90f9009a25bc4b4897d0526013401d8969012726144c182d112f9013601d805f21f2024c0268a31140e27e427488cd11920cdc209811914290136049803b00be00cc87c81c90226060c0268a0313c207a6274926e809b0a4c4a3804d13a9060e4fa83830305044e1c1841326ea07a404a8113145e254422689c6822702541498947092a281204ac1e708260e0c48585ef08ba025426a90f51d6a331457186b302261e720a2c3e31d1d046620d86c126fe097c414811f023217ac2f487cb0dca415c299871d0b2605120f4c4130706218c4fa89b9061a27a4360894526ea07dc93487171042177c401814b1216087426a8eb51dba07a20fbc38303ce199436c89f70752242c2f788b119ae025475a91530f3a07a606e8ae283074354407818308261b5c581937513da15fc26641c983d2024e01d805f0066014e87c81c903ee079c50389f909d228c420d90b90576112c0498a5100e633041dd83b71b2e014c6e142bb940e27e4274930519cd07de50389f909d2405448241c9a1f207244a88a0313ea22fc45d81f7146507260e482c1141507260e482708563329ca23842f07b215d2154c3b71c9d09c620d82c113f64b744f34257897e10f20e4c1c921f2095c0f3809305ce42e420d8271055229441c1822a855327ec50c8e450d8e305c06383e30ec612cc19791c9091d09c63368377076e330212bc25714a201cc7a54257a6ea089c484901513f5072616089568127511c6288092807700cc02f803b0c7e4f6402bcf3d23e900ee01990d300be00ec49d898305ce25bc019897d0ab207644b18021097e23a47178089103e20843af87b110060aa423d80c904e611146b0897e807700cc86986b900be00cc19b803b0ab2008420981d90dae15fc02b8a0714622854360841b09e220a429287cb139614d418e83a502860d3202bc0570392095c026894684af12fc91d894909e22a3c723822912a507264ea89411122275c36082e709e2305c7a5883125d612e4263866f0f8e072429a40b78cca179c05b4255952e0e2a01dc05f006615640ec80210d7200ec51c8957009a279a01dc6b900ae00ec1608a0680af254451889e1009b0b9c984403b8d72095402686b9105e2014160895513ca022420d836311ca28d49b28b928067017c01d915b00020b1c507894b0b3627c4275855702a2152c513825705763d644ef943b145a20f480b87c31452145402b8117006618b40358b4684af00042a58a271456089c7ac8a2c8077000402f803b04ae00544bc8001140227c427482710562289c201943b1cf10ac60f389f109d220c473c87c728763b2482b429589d216446a88e8f0f920f8ca1d87d3259e51aa138c001140213a44a78a2b04e20a54a4a88db138611345144295800222bc45981f7145903f600080fc84e300045158a270d8209c4149c8310f8e496482b4271800228b43368377070604ba12bc05f004200ee000803b12f2280447f8257000225e447f8a01129e456c02f8559213a2c9c51689df0d7a0224363873904e206b408b832f17e2205450783b522c109c60ea83b7256a175a01dc001007609764bc8a0111fe095e1a489f08077000402f915b129e28ac173803b15a6095a01dc05f00021564515894f05ce456c320803b04af4c244ef403b80763d7212ac901120a) (q (ReplayFast.packedGroup 6 0x13a4507898d0562277ca1d840924be3a3c6c387bb070216642cb83b507763c6403289c31fca047406a8fc480c3156401083811eba23fc88589c3094a2de450740598066001c2b380011436456c019805913be20f43f69335071223fa02cc001000e00cc02c8a2d10760bdc5534059800200cc50080011436161c35e86c90002286c1c488ff03be319c1c0812e800f00cc02c8007282e0184503898314621b0405c89f909d203bc51a85e7012628e45a289cb230a1eec289838921f5024e5188a350bce281c4fc822109d2106c36086b901f61854592809281f7106c1f192f1039e06fa077d3bf07c6281c91c89f88173505c518855901f61b1451a840707fe179c02f8cc5045e4f44141827301720a1c51c8073040a272a049c1cf0e2d0186030805901de43e40039417012603f40c58161140a275433281c4831743e45a9823082c305845a290f91052200c360818b07c618542ef841326ea0324721813192fe0c344e4409380c2016407790f90066001ca0b829d01fa024c50289e912de280c5058665105e01943db84130de204744fe82030d09024e003941700b203bc07e81310066505c30a85df0d5e024c07c81f68263016401980ef07c6001c06e941701fa03e409881f78ed253bc06641c9a1f25042098d23913f503f60988363039218542ef90f901fa27d412f897c83930f8c0e441cf865634120e4c1c901fb43e411340618066016400393bf07c603bc87c8249053a018407e89e912de282c48580f913aa12fc3f791991fa21e7c08e8cfd088503f6030803300b2001c9df83e301de505c07e818b039348e44fa418ba1f248e44e989b5262d0586138898481fb4efc1f185ef01f2242c4fd80fd1cf10186003941700c204c64b782c11405018600393bf07c603bc87c941700c103f66c4937480c320a4418882f0f7e38d43788e8300c227d2077c03300b2001ca0b855901f61b1420383ff00be331411793d1050609cc05c80ef06c604c407e86b912dd02e636b834f055e16b405c8ad081df28cc4c28a3700e61ae407741318066001ca0b80590ab21b1497880fb06c6088407e86b914e6106c4be40fd806603eca0b8221043503ee21385ef2032017a049d0f913f6261485c825e80b301645038059012643e408a89fe80b3024c2ad8007282e016426d937701f627944fc8a2114624bfc20d92f11bf103eea0b80fb01ea27840f489f481f7156c9bb84db21f2505c9b293bf1bf20f8c4318b531d05016607d80930ab643e40198007282e27e44c18a21146213a4360841b00b228d42f381310c2a2c9407e8d008263106c1f192f1037e0cac6804059a82e28c44fc85ef277e43f41fe805906722852093c41b01923404197897e824317bc87e805881f7024c0198007282e03ec07a89f504d225f207ac55b21f21b0407a86150bbe2c9409089ef04be25da090c6c121f2106c16580a31a0213a44bf80fd865e0cac7c340f587c603d491c89ee81eb106c07a82ca81f7156c21385ef277e1e6c87e83fd0062053498683eb1db903d6261843c812700cc003941724ee4ddc0498a0712de280c35c80f5104a2812049c00724ee4ddc26d94170126260c5108a310d72106c07d868121e6285448286f907bd03ee9b280fb1bf1024e0039417012628741f2897c81f74efc011879a8127024c019800701ea03ec07e92771e7a18449e6861719ca101c544814d1dba4f4c1d293250712425c0f68f4d039d03f6003927726ee136ca0b80fd25e2008c20d8df881fb492430a85f119ca4402011c60d004503ee51280a3146d03d621385ef277e406404ac3ff1f31024e00394170126281c4b789ff14061ae40fc40938066001c93b9377053a024c510873f072a398a049c6c9000e49dc9bb9417012a28744be89e11b9e024a04ac253058225da049c6b91f41001e0038095000228044f884e900d349bc4ef40078002024c01980950ab203d451680690dae16b40c58deb000e16b46f5886081eb024c04a85590002280407a86bd00021b248ad80fd22c2283c85d8f1481eb28ac3208a270cda386a049c0330712000404a915b1456286c07a8092812b048404a800104b9036e27480da812b00cc04a80fb15b61d1207dc033012a15647ae81af1572190457d85c701f64eca090c3890065036e20d866d0d7a4c2c1ca884f10a21dec3e588031bc23f942998fb10295025601983890002456c50d8a2b0986024e87988fe80d720ec573405f8ab241dc65484ca806700cc02f809301b60084988806b1eb24d8c0f48f0080d7017c04980db1eb200840358413012a0bb206dc09300d600cc02f80db0aae0b1c0a881e71d3a50e492a816d21f24c4402484eb022e049c544883d0f8644cc28a40db812600cc02f936301b600840e440db8066017c035809301ca036c0078f79024243e488840db80be00cc9b1806b0126048498880e501b617b487c932f21ea04c492a91eb198a2ca411d8297069504c627485911c8a216c7234121826a1004a3d40db8c8e003c17f879b0261024e02f80931eb2017c049806b0066036c623883b29de033484e84d903d64aec09082548227332478089b708920d6c4b9409380d600cc02f93872366024c0b0855723420bfc0078f79022607868d0815123a241ac20280dd1d6e08ec3158b6e82c3024c03591a101b700cc8d9938705fe003c7bc80db0227) (ReplayFast.packedGroup 6 0x26e0ac8ad8812b249449b891d12624d24499406b9e76054a01ec031000e00bc1c2806b291a0dfc08b800d1c1204dc09493991512191c30a802d007a46945b491b907c60f4c14c9491191623d443192fb01b22daa049c93112520afc36f406b800e00bc1bf8031022e002c1c2800d20ce04dc0948a89159218541f183fd0c8e07ec03584d301262e440dc8157078608e41a840938c8e07342bf84d3022e056c04980950f76145a04ace350f8e02545059057146502561b193390da60e341ca869306a2456499940938afe27d44fd89e9029227dc2068d890b7d01ae1f1919913ea27ec4f789e911ea4d7402bc6bb1fed00f662881c3086100ce490892503d224a2017c001005e27c45008031022e031a018cb9b000d00be704800780660e2401e802f1eb200bc02b8001007a001c7b88031012618e4003803d005e00047b880570062024c780932f00d63de2049c1510aae17b458580d50c1d01ae25f800700023dc42f6806b21f24c4441e8f5307da1ed433386f5199101ae2cd831f0e3500c62ab81e0805f00040038f7100ae4684003803d26c6015c0198f79005e4c4427480311076104ca779255019a07ac0358cd7012e1764245848f0afe11141f18bfa8063015c0188001000e41ac7b8406ba4de3c02018c0330702001c7bc805726c600bc98884e924de3c0403580011ee217b487e8031000e4192018c5ed07fa03742118d1526ae08645898e6100de2c7c018406b800e00f40f580011ee2015c2f690fd00de01ac0b090650bda0374074814c80d7057c02c8f3901ba4192017c001007a001c7b885ed00661564383901903b2495402f8f01005e0c7c924823b06a6228425f847306960f8c6648aad24b2037a02bc001007a001c7b880d100d600f401988c300d600f4003936300ae4c449c486c1083600047b88033265e0e0404980951e020fb47478d8d0879025620d86c12622479c2bf90570f9a20144728cc90e4605148204093807a001c99793890d82106c0498f0107da497c21e8e8f0f8212cc2bf880507861754472815f19924f4c8268350812700f40f58007265e4e2436080011ee2134c04991e50afe415c3e6880511ca33242f793c5030e2c0a049c03d0066001c26983c3265e4e24360815f27a60d446f3865d1992239440387cf26564954212926280d7001c02b931127124d8c20d80011ee23de432386171e7a0f8c07d82571e01015e000803d000e3dc4019855903b2015c84e8093070201ac51185d709a2084c3a485bf1fbe293a035c0570ab24e240f7806a8127185c79e840700bd01ae2ac932f03b24d8c20d809324aa01ac1e18aad0e1a4d9c70086751991024e2ac916f03d630d4a498ff5257a3fc43068a4c80d74cbc9b192550b2201ac0e984d1055e175445884ad1992044c33a8df680d7290c2df8d95076a36fa02bc6470126015a034c66d09d2106c3608e831d1e10f43e087bb0b32131c3d188051c6a1f1c21f814b21ee4484299403d80660e24019801300d601a48d0806b00d202542ad800726c64624019829d2712106c050883b0702026c00d802b005e17cc18f9249249605042178b8d204e37e46808bed03264a6c262832f1902038401e8b92813701a4003806b26c602549c480a10d82106c988855b231200cc077809b1e0212f496c409b9076090476e86151512026c81d40ef89d20f8c07d8e8301aa1eec0a181f081434c448c4820d265d025603580692342001c035936323124e2420d8095005e17cc79e831f249252e42178133228a3eec5f68d0124aa0cbc0b84095800e00cc04a8381107601ac9c4918904823b740c9927701de0ffc20380a081df3c0430a93bf26c617c466491ef08361b045d79254812b01ac003918927124cbc93b8f0126c6161c90e81490fd633243d083cb277d01a60198013012a0c7c015800701de08ec1a9834b1a9a46247bc84c300d204bc8c441338046156a077c09500d63cf4003864681c30c7c04b82b3019a08e491240d58f2e05ba04ac033002601ac07785ed000e0254099918902c63c0426d80d501c24bfc98840e1803a136c78091891ef2130c09183d10b1e3814664844901c249520b1c5ed21fa47440a6c3fd00620534986816e82c3053482541338ab60256003806b01de17b480c809523a104be9b1812f0afe16048569254825f3de426192711e421ae497e40958bda0252077c0330026001c03580ef2312191c2ad82bd025e3de4261813321624744a728ec101da2eaa099cf0f207e03ec26d412f817e032c2718bb329ca3c3a07ec41b2905028666280a081f70ff406e8405014103be036864701264f340188cc5029a1e1a06ac06b0992136c00380d523a2012c9bb8bf51a222c14197825b1225035620591d081730b0c70c40a1806205349c18edc8127101c8e8406d8d5a4064654406b80023dc4003c0330026001a021c04317e501a687c8c5c80c346640c089f880b3028454e40439d423472003c0070066159c003803300b20bdc030883b29de427403585951a5a10c456b872709b201b4204804280c3001c0008979006601645008a2d012628a403089f109d201a427486bd00020e2420188ff144e047447287ff0a25018617b80010ab2018400d822f0b8e099c9d9813302c62e42049c001000e280435e89790066016445782f70cfe09242138305144e106c03089f1052a))) (q (ReplayFast.packedGroup 6 0x24cc49889b7242101c6562802e80af05fc346403d88be00f44d7858f135602744b88057127a01c444289a70bc202e405182b9132e0f8c27e88bc80e301c44cb80a314a2269a051c057127a117c2c789ab0bc202e41f882b880e3027402b893d08be163c4d5867d07c610044d385e101720ae202bc03d135e02744b889b111da01c44d1845f0b1e26ac1c0801305aa015c4cd409d870602741c48c9e813b06741c3895900ca24f403889a30706263c186845f007a26bc2c789ab01ca269c2f089b10d7602e49f88fad05721fa427383e3107d01c622f803d135e163c4d58beb131a51ac051899b00aa0e1c49e83e300420e0c4ac8997131e327c27480e5134e02b42f091850fe500f6528803d07c6269c35a845f0b1e44b44d5403d8cfe294403888ed013a117c01e409d94a2269c22f867f00e223b404e893d01723a142598beb0042266c4cb83f10c161fec3d28e1f0b1e26aa038c9af00e226c400580e112b2139c27e9015132d01c64d380d91346117c0ce807101b630c45cc8aff01be15fc1f180e920be09cc4d585f506ea2e640ba8881131e332c05387910032359c4ac40e99ac219844d385f51356042489240e18016256422f8b9902ea197c139879112d6263a06fcb9915fe15fc0ba845f110248fc7428fe9096603ac066858f135613944d8800b12b2197c139828f0f22263a06dc4fd0a06265c4cd8587199e0b3c42a83e30fda299c74240d99b121ab42f78aff134e067405189af0d6a104c4d8807117d64ba45be40a388be134c4c6848b14d2038a03ac6a7032d014e35c866710961fbc418884f1e321b542b08de0809b26b413c866700a62644051804d132e1adc39e8654809b26b4333827901b2269c02680748147199c13c80d9134e014c4c883e30802028c4cb40d98172066a051c6670ee501d613c86671346130c3418667103e20743bd880b1c6a51c4183910f0d4e15fc2c2899b06d6468c4cf404d86be0a7403a89590d7201344c880a3004223b2026c35f053a241c2008aaf172e076402689ab277e146c592899b0cda26b474c82248147014c25f8fd3093a26b203ac67f0d920034833800f05fe26441d682d514ba4c22029c0531346199c13c807504f21114224899f07424ba405189970d6e3cd43638f3b0d4e1e0c2bf8c8f06d5028e27e8a570af6028c0ba884f0ef6202c19f836a80eb2d04405881f2481014e03a893d09820b9c029800d12b21ae460b405380ea014c47681df127a0b9c04484c10cfe11bc17f8c1701ab294c3128a4080eb01d41c2895880a7014c26086b9247624f2068c385127902fe52889ac80eb19fc03a40b98422082c4ac800d122d02b61088c22814715fc2d192e90d9d01d64d786b9105e203c3f7881f10521fdc36387830146269c2f18ff31be6181c33485e513220f8c1fa8207071223b405c86670cd626c40568c17098e01d205cc6831d7e1942056c2eb05be1ae436387830cce26c403ac87b07021b644c7838d00ea501a051c9af0d721fbc40f80a3132212fc05689ab282e43bc48b40a3935e1ae44148803017217b44d580c9014502e630a8b9707120f8c4cb88ed023a466205bd3bf07fa0482051c0131335026e1c4893c80e3199c33689ad0fbe26aa02cc211061a09e468787f30ffa3c643b182a706c9014e1c38958807b0e0c04e8288805f245448c40298cee552405c401581963d6a003c0bf183500060038015001a0dfc005913f000222d4a5d8385003f4ebc03f886d11a6221c438803d072a007a00ac015005e001c45c854b000222d406280c30052009400b802704da40d41fc8383193a05043138610805f001c00088b5005e46840178007000222d4a5d88b90ace18fc43c88c710e2014ca6981b3110d014e45588c12976231c07288d329ae219433a81df19a500be0038001116a22e4a0b8007005e43e44678115115500be0148aeb26fa327200ac007000222d400a91a1005e0052018c0c500523e5c03f88c1113200f48c6402f800e22e400088b50c7e52ec06280291f2e020403f8b4a802b001c45c8001116a434c0038015066e00bc0188bb121f201c442c88791182226444a93750232228a018c02f000e22e41248001116a0cdc43c80310702014a018c8cf10f2230444c88d3110e036c44a402f800e000445a94bb174e156494b8021005e534c46788c711822264451888d10ca02dc443402f800e03142824015800e005445c8007000222d4a5d85670c7e00bc01894d300fe156c6bd803da86e231a018c007005e000445a863f2976020403d807f00fa156c0728acb19222e94a6b885d03423342017c007000222d494b8007018a02ec26e8001243622d200ac0071172005411b90cd005d00560038015297600c200ac007007a000445288ad002a045201ec007000200f411b90cd116900f60038ba7018a00bca5d929708ea00f2018c031118100f60038ba7111200c64638899119e028c455402f800e000445a4007805e001c18a80311e6e07d411d81fb066900c601780070f2a07d40a8837f1d72002c02c402f807a00bc8d08007001600f4003831501363ce401885ed062a0dfc10c4031800e026c018831503f63dec00691d08137001c1c28001000e0034018892f05fe00f418a864901a2026c1a740d1825204dc6c0831504762c0431740b9895e176201ec007070e00f2050c5b90171) (q (ReplayFast.packedGroup 6 0x147c5b840f9835e3e6a05bc4d30966456c5459027074e3b8405b40db89a60e0c34584d709660dfc8ad863d01b604342bf85790aea07b4281855b06e24c5206dc4d31566133c1bf882d09fa15ec2de902706e20b6c11690aa81a301341bf808108ae116c047857f0ae2034400d8323243e036c1c68d9b0d2612cc26984d7204e456c1d183a7007204bc41e8f150fda171451240d188ae0204068863d085903468d5837f011e548c22b8081088a0e0c359831d06da15fc06884d3249903468ad883d0fda03444818799143d034601c92110db24b32026c04d08be116c06880f92a460dcc082863d0d6636e42ff40b7907a3c843e180b713fe442450d410d906238d47908f24820b0dfc06f40d18702013422f80f92a4636e406840f986fe023a068d1d90d1d01361c0838306ea0dbc02680e309a6133c2bc86d91f2501361ba857b09fa0dcc082403d8002256448b800b136203444d38385127a0dfc88b83ad131e0b8401e89ad009a09e44d780f91b92468401c40f994ba4eb452a403d86fe0e1c07c8001131e23b400583ad222e245c0158319066a4dbc09d91a5007a267c0cc817d18be093462c40f980020dfc4c7800b222e4efc086840700a2265c07c8334821b4efc086833502522aa2086c5ef06362e1207cc001070a24f400589b10d5e0c2435b8dc5106226b478c90c526250346000895901a2000405c86b50016245c1c388ed01f2265c09d837f222e0b847e38e6b03be0f8ca3d89a281f3000405c8d2e81eb00f44cf40e98002127a06ec6b51c8d032620d88f6803f002c00694bb227e007a060c4491be902c62f38675016102de000899506aa0d644b2800d124502c613c831301d1028635a8830808b02c40228617282e18442ef90cb0f360e242b3800d0142004c97883e3053a00e405b810907c6048420d86c109d23a3c288843d0afe1f0425987a3100a176421f80c902ca05445f740b79cc627e44c18a07061a06fa050d4170c2e004c97880a08163011430b941700264bc4865855b0143004c00680b11bfd018600091a8808b0e0403085ef014249dca0b80390bbe159c00686d70afe004c022800121f2462c24f810909d219940988faa808b01842f8941701421b5c9be83810bde17cc6229277001a00e430685df04920a743008013016237946828d6f008a07cc10b87411dd2072430e86210d86420411140b1819600e2050c38124ee0034a0b803900c217bc2ef856700e6004c115836300d21b44428880301961872034c001222d014e1ca805280c3185405b809701ba2e5c39180830162505c00992f107920f8c2b3800d00c202842ad81690b9e099c066823305b21b7403440a183aa01941c08013001a00e487c8001093e462c084805509d23f140ac8801024d018630a80dd282e00e405b8487012e12141598b970e4602c40098381079243f41c48567001a030413180f90bba4c54030816d07d22b44086815701421da407a849e81f3004c1f1855b0bb215fc01c80012316042402a8aa0818318545cb8389001a030498694e68183185406e9417007202dc2438097090a2e5c39180b10702004c1e483e3001a43e41c480c101f217642bf815504ce05ac0a180cd046601540ac87c90a6204220acc7bd0a2227dc4cb875d1371055e2bd903d16250556273857b26e903e62ad817281830fa40b540b7a82e037415b8001018202c41c083c90ace09242378601016e03e41428ad681f31d547ca86db02a902dea0b82b70eaa0e041e4824908de180407c80b70b4e0eb40aad11700e633ec6c28b89047a34d207cc0f90026052e65a8a9e806b179c01a40cb88360422060c001172e185406e80130ab60adc058941725e2159c3aa8267018203c427140c1801a127ca0281092592106c2618df88163185406e838100260f241fe8b9721fa0e2400680cb018202c415b814d053600ac0c98989029601940aa81ed0ab62efa0aac38101960adc14d802b00261094571414d88b22c0a030c3e321f2045c03040b1829a185424380dd05662e5c39180c10196505c1c083c907fa43f41c4856702aa098c05883ab262a07b42ea85ad0a7502c666293d1177a02c20aad4170026003413380010196091c015898902a9053630a8487090a2e5ca0b801325e20f8c2b3814d0ab505462e1897e829f43ec4c1414d801a505c25885ad0299052e1928d9e81bb185415a80dd029e052c1f18b970ace505c006801309160b240a6414f85ba00345cb90f90ace37ac76584b3182e233a07ac0f5021105360008069893e50148c592cd00d204220a5c381000210ca06ec2610c2a076c157865d055e0e040408567282e037436b84ad1bd5037630a8485029e1854242808121fa11bc14e814b01ba01cc88b8cfb17120e4c574414b8026020430a86b3244a0d2c5898573152601cc88b806517ce31dc0d18b88828b112442540398002501401c800d126105062788b60826f1afc1ce8ec28073000401c413380022c22097c6c30d7626c2090c00123150466476811d132d04560008ece8227161c78b8cce821300044b78355133501de03b8c6881f715742dc4093958a024a077d46701de5194979893a81df24bca32894e81331adc04c40eb80020eb2074c39d08a1038616c8ad481bf00048c140db864a0df206cc5710fae1762056c63f03fa1852053c63f014700040059182813b) (ReplayFast.packedGroup 6 0x10b400c803101820e845d4857500021a342e68c5519d5030689e804a813f00ec072404b803a006401692612336176201dc413006300c401d8639003a00b401c809f0d920394060890311e223d447c804b07da475c93a880c818300ec04f8031003a18e401c802d0c7e030400080cf142649444fb40cf819e27b44928147132d033e1f680ff01b6033c4cf40db8cea179c22480da81ff19d42f38dab1256036e8eb929901b620440d191be81b711249e48d0d23ad030604f803b0c7200e431f801d005a24844f180c1065200f4067c6752192506c8a640c18062007401d89d30d6e275c27586390072027c01689e30cea179c31f89210d76258c0008991043e0c2c38f409f807618fc04f80ad926e0004067409f814e00ea04ec6bb0cea0492030cd3d049e3412018c03100320122026c0012541012e48188f9089223c201dc6110096156400e93990c2e00c401d86d701c900ee02585ed003a00e402785f10ab24f842ab8b25005a09fc2f9803b003205ac89b8061127201bc48188f911e20324060404b806200642eb403b8062007400c803b0c22185c357804b024601262ac85d6807718fc01d8e51015a0124357833501b100ee01880190bb100c6026863f005a007493f809d01b6027c018856704b2094407f91f100761d2207fc04d003a00b493f809d01b6027c01885670c7e09442d6803b1b3500c631f8259188e00640168383071217740188748813f036c026863f013d036e026863f0d1e013431f802d003a16ac07285670b5249fc6cd80a500750276026863f09ed013604e857f01be002c04f80df001600048ee801d005a18e4026409f9ec21a3204ec01d005a46842d5857f013a037a00fc37f003d0276194804d809a00f2038d1cf0d1901164bf86751309007600e80a723c5007607280191722479c8d08cb109a600b40389235008a027c78480db003a1014256846d002e027411f83c3222e2b7204ec02d0032479c269804501b601c491a84ad013e0074094846c812b04644ac4045808a042a038c01923ce134c7af848b095a498c820801909a6479c016845509161a343068017080a0f44a918f5f1ace0e2a017c001005d00ee4388865118e223443388a280334684016801906520034005803d06fe01c401d8559012901c600c800b06fe079c0068329007a468401c802d09a61744093838518c609d486080ff06b224cc49b82bf00e219d4524403b80320034005837f03ce0ca401e91a1005a17541c2803b1d7602561ac8094807715fc016804d187e00ea026c359013a24da00cc019009904962f381250c3904a600b838a821f1aec3608a0a809b486c06f40198ba21b5c01684d3234200e42e885d309a207ac026801911ba043a093d19b22ee04462f88614821f037c31f82f308710416080898481a300044d8401983ce0344269815d032a006437d80de81a300b426991a10072079c08291f701a2258c4c2897312fe405c224867514ed04162e884d109a62cdc7b5857681a3134c068810180024b2a068c0d106aa03e600089ac81a31ae401c8071016f000496240718cea179c35d90171e4e3cd41c68395245609cc90b89be809b350459a80cd0af221e4463888d11460404469402d805a134c34980b7009a00b42f784d3278a486c748404d805a134c90d804d0bde00b426993c520fa00b426985ef278a52ec0a68071019902de2f782af0cb901c601684d30916117c8f3904100e2028c9734071809a0be401683fd080a17bc26994bb1eb202dc072853f04ed0136797802d81a21a4c01685ef0c2a013c028804b01a24e7c01c93df209a0064026941f08620694458807101da104c07240ed81f201bc1ba819280e317bc30a81a511621364016805101a24f7c0878019283e174465a86dd01ca04140c99427066a0e2a037ca851c0622da016c0710f3618fc03780ed1ca2288c016409386b200f2038c0d100e2024c2e68692821f1e6c086c63f02170e1406f40f991aa0324125409381a217bc349810d00e217bc6c891b9215a185404986e902224122049c5ef0c2a22c40ff904880e317bc068941f01f201c45e38cb5116101c607c8bc70baa2c0c6a080d1273e1e6c31f80f90baa22c46f386dd012601342f7941f08620a3c08781a500e2042a087c8b1051e36447f8840b277d03e604980d10ba21a4a049c0d101f21b6407280d1273e1e6c31f85dd1162379c26c8c13009a17bca0f8431297603347ef8092821b069430a4071800201c207cc5ef283e22c44718cb481a303443cd80d98c7e037a068c0d100360dfc1c2810e81a31e6c0068b030bde52ec30a83d119c2102c1c290490681013658185ef01a24e9c02694bb01f24f0c20f838101b2366c18040f981a201342f7938d09a220cc90d939a81a301342f7941f16064e342f793c306ea197205bc4670d6501367ac80e5123e155c2f7861506fe0e1c0268e7f034901362f7837f0c2252ec9e2800d070a17741a081eb0851005e00b8885020a4f7c8b88f650d5a1abc2f990e509de06442bd845722ee4b5a00bc04d050204141c080d1070602dc12c80f9204e005c5d3894281f329b434a40db891648d407140b781a20e0405b848b0912013c91a902a817302e44d340b781a201341bf838109a6135c345838301b652dc0f680b7174e13f419e90270af60e9c0c88cb905b6098c11680f902d6)))) (q (q (ReplayFast.packedGroup 6 0x479c545857f0b4a1b4c6cd88511e3a1f2c31e81c8839b0ca406d81cd01d1073e19480210242036c20992a301a107360009117065204142ac85570242042405f81e907e202dc1558e4506aa03d20a9c4d30dae3d6441d94ef02a603320e4cead0071071635c8830826742f406840db8266003406d41c3801a02b20dfc51d26b1052e209814a8373104c06841b594564bb45e041ab87fe101c66241a58cce25fa0b1c7a702c5066e32c8f5911b5065e3808162821b19b40ad40d181a200340ab892a805715647ae85fd0056006c04394b1021a03320cac9cf1396199c4e4419386764a12079c0f303d9062e17d80de82cb2c740b2415982b2027a0afc3850301001e00586d911d61b5c16982d70d26197c003845f123e45e20a9c83b08261fd45a282010d1a30e40af40799eb2478c2698f2f00f20bec44e815e827f002c07440f581ea26b2097c8010c450436146935a8163002c0068937041628b202bc0df003200e4006800b126e245c1cb805701ca04340898911025e24ac1bf83ad123a02c449985ef1b123e8c15f889f17023abc5a6412f801a23540058937125a19ec038c37f1239015e1c2800d00ae17bca6e807080af015c35b80010072002c05681571266478448b4057800240b409f8001001600e409793cd06fe015c1d691170c3629ac7938152830f03142de41818ace037a0bfd2770ab505c61c4802281e305cc066868f05a61b62038c0710d1d008e0b6817100464b049d4841702da0064011800102e2002c96093a901e202ec4518881118e22ac43c888d09ba0d5c22484bd10da18fc70340f180460004051863f1e7a09640bf82fb0d2a03c4135411187fe04420bfd2c10199008e01180a70d1d008e0b8816d0032002c0bf863f27764ebc9cd86d90dae16dc16984fd0af60dc41c581b5075648cc011852282ff05c400c81730dfa1a320b9d00b0dad05c6819840102e2122424684d702e6149c91981aa82e7133c00c84fd08e905c6005840102da00a41c5923302df548c36b416d9026028a0b5c00b024105a6740924b064d05960b290928127024c771416581261b920b1c0930e110586049870e82bf191400c8646829716b40a5415d8cce19b44bf815ba8de00e20acc4c312c1055e1ac835b049200f20aac2a1054a337a0a8c9051206199c484414da77e0f8c1148ef282931adc363414792c623a4044893a805346f401441438d6a1b1a049c14306aa21dc006809310d5050e000887e8253003407441278016027a091c3cf203d036e06d8978822723540ef892c817f4ba43bf8a0a804b0094a26408783d613545114079819a09f436c404b8b0e012c7d0804b0982044c33986710b8214ac35e8587017e1b2409185b921c6157404381dd03ae16f425684af14ea29bc03c805b078e1532043c52b0d92170409185b90aba012c871869b0982044c33986710d7a161c05f85c90fd21fac3f385bd0e621ec43e58e35095a12bc3b586d31a8e29d4537839f00b60f1c22987a90f5a3bdc38880871d1614c2091c04b08de13042e085870cfe29ea05fc6c90cce3cec54090e314f9012e02586b50b0e3132025c123017e130c025873f073a00044d241238252048c05f80390fbe161c0a187e9024d050e3e993f12812283a05fc1290b0e04c41ce80010986012c2e287e90fa6502405f899e8263130c39f41298cfe17049bb873f073a00044c8412789861712012c02b004a3d747c04087810e07740d44125873a491a091c4c304a5042e00088ec81270d6c04940298052411a00bc017193d03fe0008b3281f3000455140ed800246d206dc0012205036600091dc81a3000496140cf84e6388a03ac39500e903263d987f91fe60fbc42340c19912355205cc72f1c45027e00092c8813b1ae441e40919f0a4e82037c0e9065200340498934802b0054a2a406180c2256c000806e80c3003448d800100c101be1aa898a80c30d644c540518ece23da026c5590121012e333811280771e3c018c001131d00b605c893c8053005c8e5401d89e21d4a00cc03b018218e431f80190052013200cc031003200742d185570bad007606086390c7e014400e88630d6e037c01680c10c7200e41bf841b07b90076060801d013e00b401886390072012c158863f00c20e141bf8c95006601bc064809d13ee07a450240c992ae4d2c0448b6b05c24eb45ba409d8bce043c33a809d0c3a4bec5a7880080df278c4e989e7269226ca030c0d90181014601880c10c7200e431f80510836380c75d835b12dd0146060863f00a201841c2932e80c300b40608051003a279c31f89370062027c31c803900960ac464a895701122d8c10f80d080a300b400e8031013e030431c803900960ac431f805113c624cc0308c9512a602245b1821f01f1018604f8031003a00b41c088d080a3030431c8039021e179c33a861d100a214c400880b006200a4837404b821e23c4481890911ee239440087bd1016497c8eb88f5088a13e40a44029818218e401c863f013e00c400c802d0d5a1ac42818029019e18540fe804b0192240c48488d50cea018457c404b819e030431c80390062140c31f86ad0c2a07f428484fd003a46e4027805100961ac400c80290a16027c03783cd0bb2134434580ed04ea1db41b882da819f00c400e80c10c7e18e427e91a50002090a060c031175203042ba85a521ca) (q (ReplayFast.packedGroup 6 0x27c06083951e2a161c0fe404583fa2574013915b130a01144188f1900ea0e548b080d1009e03a44c68963004e456c41787f91fe6036a022c04f01d20324022803900ce037a064c0c1004e456c4c2838112ba0e5479340c183fe2612027c9850cfe013c0d2802722b605b2027c985004e456c417812d01b6055406085f50192258c0c0838108be332c7a9895d09665274742848b03b6256402786e681832614013915b0fde213c060415587062574013915b130a20c478c8155021a09cc1004155870625744c2802722b61fbc4278154840351d40a9412d930a009c8ad80d1025a45840fe416d8fde0e040b641ff8d7e054a0c0c67f130a19b40d287df0071030601c812d21ed012e22485910181009e1c0895d130a009c87c804b003203a43f78395109e43dc01c941701bd009e013804b92ba0e244748181013e2614074804b03f9009e0ff84fd142e07fc013887911a2017e2f790191142017a0ffc95d01a208044c2416d909e05b2013c98503fe07ac0c0802701d2080c87c87ef109e49b40a9420390f205cea5c80ae804f06044c28879013e05cc068820329722abc0138ce4840725a40c080e9130a027c0ff81eb169e213c88781fc83ff0e241c0895d0bde23a44c28d8903fe0342100c38911d207fe1ca8b7903fb004c4b741fb8afe16142c380d10ea225ba0fcc7df01a107de0e8915b24ee43e20e8c0e92566027a0c6c1eb12ba26145db81528307505c01c406b8032001c4e786b923424d4ca3f836300d5039600380e482e7054c1c488e9070219ec4ae416d92ba0556092815380022562096c3950b7503ce003800b11d2051c0ef80a501e613845aa40f18d72051c52240e786520482065c1751fcd02be2ac8f5c814f054c0538b6b053e2dd2053c1550545028e00680f8812f23a4048c3550215009e22d94bd07f6295c04b8e5b26f5008e0ef88de802f055c48e40078002005c1c18006802f005c05380db0016039c01c884d016e005c073864500461b6436b8001000e0e9c01390270d26366c17d9028804700040114079a92e07aa013c0010702001a00bc0170002001a00bc0a3002e2d1400581730d2a3b3c6cd40178002005c97080e70f0a009c1228aed01e1005e97080cb00f203dc00b40798122409c03c80ae819701e404890270fa902be99e86d68123534c011c00b1d9d005e13780a2800f01e40518091004607ac77e8007015e005c5888d9b0fc2099a057c007004607ac72f80a3015e1a4c17988ea815f001c01181eb0e26111413280d1015e05b406d8efd01ce00e403c800b096639341c586d911d61b5c43e857f0d5e17f40658527152204b453140cb90be25344dd8944800f008c00381ea815f008c0f580af000f01e41c48006815f002c03c809f015e034401181eb02da036c4ae89590626039c01c86c30bc2456c05193f10d8e390c3f4878309e221144b7855f14ce103a057c00b00f2027c01181eb02da036c0738039296e005c4b781d112c5018e0e9893a8047032c00581830046456c031830d031a24f401680ae831b0d54031c00b0046456c0c180cb03f22562011c1830196002c01190f9031a2564031893a831b008c0e9800b21f206320c1c00b1e0d032e00980e700aa028c2b380db0072002c8ad85e7012201e403281091e0e032c4ac89a310f60c3487992271c8620c46069173098a12dc2c484f309ea3c641fa820704f6024a065c0db01ce00e4005915b05ee179c1898c1506aa25a46068fb907c6139c290852702ce099a048c0a30016039c01c821d03ee036c8ad809100260154065412f861a0c2c4c740cb8016178409780cb0bc2060c311412f92de1fbc20d812e812307f40f580a301ce00e40fb80db0bc2002c8ad81fb12b2257449d86c306261e1475c84e7012107f607387550cba17f43c241fb814607dc06d80e70072217c0e941f9a9b224ea0fbc0e70c7e3cf486341bb82ae244a0c5c5b101a1054e66f8b5b054233a2073c0a30c7a1a342598595001601e436b857f10f222ac35c8f2080f3104c03c815301ce3d640f5801901b6002c2ac9375241a04820a9c18b02a6002c4b1888d06aa42744c841538316274c00c80db00f207ac005896302a6250410881bb12ea23c20ddc18b0016258c0dbc01901b1054e0c5800b036e02da03cc07902a606de797838118ae0bc46e341538032036c03c88cb016a00e42f0838900163d640c5841301a2258c4ea828b11e2264427889b306162d840be838f0efa0d9a03cc41300f253bc36c8e5f06de119203cc1531dfa53bc03c415380162d140a9838a831706dc0c581ea836f00640db80da83173d64237841300161b5c3e2814b0316238a073d1e517224b1c62b81bb01cd07d64b182111281024640b877d012107ce0ab892483e3355408441ef9e42027a0f5c00103d626b20f6c84f0da507ae0ab8355126600344bf41a5930a069407441e9a60203420f3c4fd01a1054e7af815282e305c407241e18ea203420eecbdf01a1076e24589cd09110766217899d0b1d075e22281cf8aea03420e6d0ad01a10726a77883b08260ec44854129825224d2031c31300c503661c481e7070600840e780db03a6084400091170652041409080d90bae15fc1f892b90d3e0ae206cc001222e0ca408280d90aae073405f81c90211074e00092228393036c09083f109d2481c72280b701a2) (ReplayFast.packedGroup 6 0x15c03e855502761b2ca1480bd01be0ffca0b937c82073f44048808903a501f602b8555205e401a02bc0570706015c09c86cb07fe01f4a5d85ef064a401a03ec057027249dc08181eb040217cc544807d03f1080602b86cb07fe04e427d820100fa2f3a100c1eb00ae04e493b810309f6459c0fcc6cb07fe13ec75e8d07111a21940c8844903f2004c43841f984321ae494a40578026015c0068e9d0715015e74e813900ae4754199891e80af000442b81031512184432391a100ad07264c28217256a00220ddc93d0412245a0d6c33102ae0c2c48b40b1801602c44ab412d865203a2041c08312c604b44268038825b020c4b180e912764fc440f86b51062202406f82e7025a167c04f412d86be06e40cd8c0503d5020e041893b03ee06e47ac896f09e204b2041c6b506be24ec4c28083072a1b1c3f78783109e0004100807512b206b435f83131dde023a096c93b03ee06e435a86c70f061b5c2bf8e47088a04b44e28fcb11d104b62d68879025a033441d895920e6197c0f54035a4b200d401c81c9216606ea0e4c93b06be07dc01a8039037221e487c8215045611142c781eb0716072436389590f0641ca01ac93b06be07dc07481f921f208a40f5931b006908a60dc821521f208a4115ce47037107e649d84b503ed0306013893b130a20bc3fc88311e3211bc06080190456036c004838312ba07e403a860483f325740f5934f2562421c1b4844503f108b639d80da845700241ca838312b9089e9378968844b25a487c883d0fda20a43df882f0f6620c478c8e350cfe11bc11281eb24da26140dc820b013e05640aa8133037e25bc2228c790eb233d20aac17502aa21144ae4225a1f220c478c838312ba38b41398e35044a2614086914c844b25a487c883d0fda082c4188f190372027c1c1895d108a05d40df844507da3bca022c8e9001215fc022422391da268c04a81d1225d087e074809f029a02da10ec09f0b02042200bc00d002d086ea0b86ed007105760ae899a84330dfc43c4217872e25620ffc1ff0d6506f62c2911f0a8e06f210ac4eb02d5084ea209232828326440a089d482c3279c0b0914d132108362748514840b2c0c0f541fb82ae24dc006810483f305d40df41d5a82e00b20e8c93d011226420d6c98525562562024c0491e7506a64768461131d069e4c2896f00ce25a20d0c08312750636a0b80da82f303a425f896282c3279433389e682bb48a450541538d7223a40a381df147d053e0f38522828712a48474129a45a4f6c512405782ae015a060c96300320fbc06d4083834a063203bc1e7039d0026101893b0012051c03b80e905ce20c48688e3504e600044ac921301d205748a640778106080c03b801901b600240a3896303aa0fbc8a18fd0810701dc00c80db040624ec004896311d2001c4c28143105e1ecc39c93f1109e051c0d481750002256486f83ef23a611142b081be801301dc00480e9000e479c00c898503aa036c9f8878b000225641cb83bd05ba3cba004c6d7040624ec173867f001205d44748873130a1b1c418878d1c6a020c0bc8129034a19c4339810d04e643440d0808526e605841cb8777018104a68a68152810726144188e35105e203c33f893b034606fc024808f12fe11140c6895913b619541c68273242d002603b8083001206e44188e35011e054a024c98501d206943368048811f2614074914d20da0694024c1f90071002603b808301d2023c0ea8009009225a2004c203127601dc04180e9011e075436b898505ce00242c8896f0aae44442ed408f84061fbc3c5893b26e60e340008959072e1b6c4c2408380ee080c474800723ce134c4c281d50d8e20c439c87d10352069c04181172082122c1f184450716023c88a856b12d233e44b7407791d2027c0ef807712ba053c0d687ef0d8e1fa439c81570e9a020c1028129000e26145f9809f011e4674245408f8302023a0d6c8e9013e080c49d922112c5068e0c081be829f05d403b895d11d2027c0ef820312761fbc417878b0ec2053c0d681cd12d206fc068818109ce1ac4047937f01d2068c9b989a1071a09cc1be41ad840624ec04f81d10fde213c00389850b0a062686f815282f7303401c414f840623a404f81df0d8e1ce441787b302ea258c0a381ad0312027c0e6814f0296063c222817a829f027c4b792af2326053a0c4c09f0406051c4b187ef105e1ecc3f48188829f2614003814e831323a40bd85610f3105ee25e847a80ef23a404f81df040624ec439835f0fde20a4363878b109e1fdc39c878302ae08344c283950dc64dcc7e3800112de0b944ac86bf1c5a0c4c752914d1e5641cc139931b054206242c5858d00ee05d40bd81fb00ea06b445889631c86036c28785850296063c22283c52381083604f81df000e07dc074896326e60b9c11a83611091082e0dc809f000e03a42bf90d680bb53bc2c7873500b9080e0138203000e03a4102c8e90fde027c0ef87e91629080e013838112ba23a40dc817d0d8e1e0c100c84502a507fe2ae850c83fb157423441db8aba11aa0ccc55d033103462bb80d0837f15e406841918af603420c7c57d01a1060622f80d082db06440684155831e03420a5c50301a104b62d5814a81930f4c0df401f870a007a060c15706b9019e35b8214809f534452d404583be222a013c381130a009c8ad895d008a))) (q (q (ReplayFast.packedGroup 6 0x34194800702ae00f44928937070a2444038892102921e0c1c380f901562474014803281571adc839947503d609cc32f88b1088a470c06d4071870e00340ab83851222001c49b89250d6e0ca401e83970d7e03e478a86c70afe1e0c03883131c7a4e8420c8175034607aa052c11d0419017600089ae808b31040b04015802a04fc0c584c100ba00942e0800b000e136c052887912de02ac0f38045088a267405a87e929aa435c0ef857f11d207340f4923307c63bcc537852d07a2456c5258407197204f468a40b589821ec43f7881914f229bc1f1843703ba059c51e404580ba0054005804506be04fc0c58025014a25bc05581e710f2073c0c8857f02ea435c7d087e90fd61a5c34d915b0ef61f2c422852f29fa256420d81dd035600e49019060815713040f28d270b0213c48a5869703d6435c22287eb0b1e1f2c7558038814b005409f818b0d724cc400a818b0d7204fc1dd92ae81174efc0f5405d8016005487c883d0fda04fc02e896312d2089c92883ed09ce082c0eb8ef280bb011400590f9002a1704364813f000e4ddc02e81eb016e04844188f1910521efc41787b324a20fb49578fa123324ff4779847f1d0639e40e380d30afe047c22284470b42139c3ee818f0e0205d4a50808a80bb002c05b800b21f2005409f814d002a1704003937709b6002c87c813f081250ec6f78ef30a8e190200ac007001603a4052805d024e07ac00a800b22b6062c0dc800b10621f447ac86d70afe07c200ac00b016e0e240dc81eb089202ac01c94ef03fa00542f6882f0f6618541f184bf25210056a0b800700161ae497e8a5f02f2005453a40ab8372112400580450cca3f3440790d5105e23a434d80aa81530ba4a4540a580ba002c04f800b00c602940f581b3008902960dc804506be002c0f589632636112486c817d11d206e4005802121f20854375405d8016049c02e80a501be011400ec0db03720d7c0058063033600e4041830d1eb2084400e81088107001c0058082814b002c02e915b01b6049c0dc8001008a0e24101830d016a004c01c8055118a042202ec12700ba17bca5d81b900160004022835f1eb2018c9df805f00164e2c740816903fd017609381b900160004022835f053a029402e8039016e04847ac83ed021212fc07e40a5808a0d7c00580210715011600580a50372027c09f818d02f60e0c054882f0ec220f439b80450316074c0488089023502a60c6838302f6002c35c80a911d10296052800b01e6035447440f3814a024406ac3830319029600080a4808b001c00580e9008a258a054c5c1033a001c00586b9127603a40a3815905ce077c07980d4814b002c0bd819d031a00a400381ad127603a44b1896f028e0b9c27881b102f202a405290c114c102a6003800b148203c407b80a90592137a0d8c00b000e03a4173819d001220bc11a857f0de209cc7238e49088a07ac6b08d4501b600e460684711c5d06b60bd80070d720d544c8893d03a226bc173809d046a20543da8273005a210c22284491ac207aa0c6c00b02d9046e173811b225d04fe003813e8317002c05b417b80160e040b6c95d02d70004991416183224984068413b8d6a3c9c35091e8825b052c0684029870600a2091c00102c103be4b480cf801a07ca014c07d0002033c01483550032036c1948025012a00b459740b38d4e0ae2021c08911f900a6000807d06521ae401280ef00522bf41114029804a01f41948001019e03bc04a88ed1346077c00389b101be048c4cb88810166141c02180f502da192c01481908247265c35c802d107a20a43e1876f2269040e40991a103d6372401c40ef86aa01f2067c0cf025a01f2067c00100fa074c067807d06520414012807d06521ae4414876f06aa025408180ef1676036a081c1bb035903be35c882f0de2086a067c07d06521ae40128f590206025449e88ed134603bc0ef82e706122ce44178bcb02ea1d84195838d019e0df2081c07d03a601f4185809101df00940b58f5901de085480a40ef8652027c06f802502d6047435c814b031604cc0e78175088a03bc05b81e103d620c441488090ede3f34198803904220632077c0890e5a260205ec57f037d01f61bf802511d243e4004857f00fa16ac913809e80fb009487c80090afe25a402bc985169e213c0c440259646015c00080ef1d3a004c0128f5901b61ad47358df3005a1a7c1aa81c8804b009403e84b3017a4dda077c3e30d95009627d855515e601f42598b230026009402b8e6b01b5009602b80db01de00940fa83ef181a00e431e868c804b015c2aa86cb07f60f8c012805701b613ec7a19463024501f6591807d00ae036c27d81030aaa1b2c7a183e3004a1204a4b81eb1dfa338c8558db90cc1040e02b807d0276136c009800701b61ad40008e9d016e0fbc0818959130a1afc0e4413b80ae036c35a80011eb204ec4ac89850d7e00840e4413b80ae004c76983e301b60364081c6b5020602da091c123064a38c40bd41238d960f8c02b80db292e07ac7358c0d01de505401c407d80fa02f602b86cb07c613ec06d949703d63b2c8558db928de05ea03ec6cb00fa015c06d83e3017a0034009837f0c8a525c0f58123036102f61f18e9d00ae004c05e412380ae048c7b740bd81b639ac06d86b503ea20ac7e887f7028e41640e9407d8aaa384a02bc555173e) (ReplayFast.packedGroup 6 0x9410e8e468023003c00285010d5a005400894d11eba006c0274011801e036c0f5801123da14a2008c00f000a00541c18139019205bc0084005802a003c06d80470a4606bc2908f4302560f8c03c8007009201fc03d92431f7e21c4320800480930c9443a4047801e1564003800b0706036c35a87ef0fd2207c04f80e90986172c7178022808b13c44c2895d11d225642c88046807f009403b94870b79000e001802c807b003c0128fb500a23f4201dc00f004a28e45038fb5144100c60078025006225ba01ac00f004a279c4ea8fb513b900ce51089cb0eae0172018c985013e25643ab895c805b00942de818100ed00a60f5800f004a076c09480fb1c1e2a0479d844913cd005e0f38044802700e40398d42801f004c037801700621ae4019802d001e0e0436383550ee202ac01d400f805a00d4019801700621ae4194800f0c9600041aa8091020a018c08c882905ce20543b78e3f132200ec13980f5005204340338108805b00d4018803d0d720ca43f7881f00020d5408280df00c6086c016403d8062005c04880310d7200d41c0883d0f861fbc42786c70f06003c0198329023a04041aa800101be445c4c78fe521ee09cc01c810d282e012201ac00f0c96000400a803106aa03d400b8119150e00ce073803181de005c02980310016003435b800f006a1b1c3c18157007a24dc48e92e5006638b201ac37f00631adc00b8013040600242bf8031007e005400e895d00fa25bc2748035169e005c35b82030026005400e895d00fa25bc274893b001215fc3c587c926e600040c98094807f2d3c427805880631adc00b80090afe015c35b80170406004c00a801d12ba01f4063896e801f005c009800f0016005487c803112d2080c00e895d00fa25bc063800f002e002c01888e912d243e41018013002a00744ae807d12de13a449d80090afe1fbc3e4878b0002025401a819326e500d600581df013e067c97581b88063003c0058121001e005c00590f9006213a427581b9006a024408480ed019604ca01ac017015500c600b80ab26fd003e01f80170026003c01a803100a7028c47440318026005c01f800f006a07ac35b80310cce070c0d240318062070c4c240318fde213c8a680310d8e1e0c3f7884f072a212c79386d5088a1a8c2bf93b102ea05f40df40358d6e07ac36387830fde213c01a81010cce1adc3f7884f00d2047419486b7107a1f0c79390f70d4200e428a83e301be184c024c13b01b500d60f5890911de05441ca8de100a6212c36a8175088a02f2007c017001e003404b803f0d6e07ac00987ef109e00d4091800f001a00fc03880170d6e004c1c087ef109e00a403a914d010600244b781a70afe1af40244083870200a408e80c70002266a03aca0b06922612038c00d03d6199c082400f83d6003c33380ac801f004c01f86b707021fbc40f800f0d0900d601a803f819e048201ac1eb0d6e07ec3338035007e1fbc427914d006100fe0fd86b703d60e0401487ef109e00fc61e8001017d00fe1bf80170d6e1fbc42780590702005c0a4873903a60aa4048403583f61adc0a4803f0f06203c0f587ef109e199c1ca8157187a276c0a286d50d461af4222857f276205d40c7814b1252003408440178002005a00ec00b010600d406d40178706005c194801d024100ce139815a803b004c00b832901d2005c097801d0066445c1c486b906aa26c449e82e706b6371448b81eb10521fbc418882f17961dbc42787d11e321d8498593b100720704038846f01ea07540de8efb007501c600e8017025e00cc88b838906aa1ae449e8dc503d626440a487831fca09cc45880db07ee239a019c0170026108400b86b9003a20bc3b08831101200cc1c48355127a09e4711829d09da00b40c181ba8067005c35c882f0ec220c478c87ef103e0054237819d03d60d5443d803304e61e447f281cb072201c41c4893d05ce083c8688e2f1e96035c0468497032d01c6711809a80671ae4417876128de00e4019942b01b60e2405c893c80670e24458802c803b4c8c00bc01d0706005c4ae401d870e0e244ac801301d243e44188f191c5a09cc3f781571226213c1af893b263600cc00e81fb021a049200ec015006a0072019c013013e00cc08281f7002900ce07490f90d9204dc047822512c5004e003803321f201d40098985013e1fbc418884f1e3201641c1895d0dc625bc0008959026e437c0aa807080b3261487c80090afe0622009c001002600cc87c80990d8e1dc40528355012a1e3a009c03321f202644188f1921aa1fe400980d3000e0414031805901a9029604c835f000e445c009803321f2041406f8355020600b204cc01300ea00cc003816b0052041409080ed01320422009c389002602d203ac0330242034c01990f9000e02944c2807512ba0e54060896309a6001c4c2895d072a0064116857f11b20022060c007130a0064060857f045901d600380270052104202cc21100b2182403a81ea814b00cc0038105014a034c01990f9072a06dc0e2883d1e321f0c6f08175015614549e484e70d424ad406840a580320364069803321f220f41aa87c30002042c4c780a5070200a44cd40d581ca036a069c03301be02d41f183f122e2036a05ac0330241004e01990f910521efc05a8c790026042205ac03321f2080c055c11d012101c62bf812c8067)) (q (ReplayFast.packedGroup 6 0x94000896f12c626142c8800901d20b9c02581eb070605e40a3889f182e29045238d0901e10026007802512de26142c88003003218e40b880fb14fe0022000c00d0022003c01281090d7220bc37880150006003c01280010b2204a44f3801922a228e2000c4f10d7207143e88e3510520054723844500023dfc4f3858f008100062228003001e009458181eb1aaa1934000814080230054001800f004a251c49d894112ae13c435c85911c8e39242228204801b003c93b8002800f018c0088003001e00940b6800d000e00645058985025205c427886b9138a2422006c011020a005400d800d088a4354378802301d1003600d816d001e0094084809d0fb213c4714856902fa003404840238006003c6438e868023000c00780250d9200444de895d0d7a13c42c886b91e76391c2228b0300d60652008c00f004a04241ca8003001e1af45bc901d0d7223a40b8800d01d2130c587400d801e008404f400580220412001c00f004a00bc002800d0252000c06d86b5000202fc414815d0f96537a006c02f0056036c006838107060dfc05b83ef1cd6008c04f80db07de00ac35a84bd00790036006803f008a037a01fc38701be0036006802b01b600fc02380490072213405b4049800600140078025060a163c31e9117075a26746e0403f805e00ac00280db0d6a003c9bb883d006a1ed41f7884d292e11e401c81eb088a00fa023c02b01b607aca4b83ef016d00be017838107060124000804d008d013e0448062809b036c01591a707de20ac3fb835520b224f2024c37f005f00140178037870e0042017c00f00020084023802b000a036c35a800f004a03640828109012200bc0b6855921fe079c23e402b80920014082800f006e036c35a8025013e00ac8c98108805700ac01b804d013e077c048404d806e00ac007800501b61ad4012809f11d226144b781df232501260158045800a004201bc02b001e00940228381006e0134194804900ee2674017404d808a00140158011004d0126002802b008a0e0406d80a11e3200041aa9117035100de0028045070203ac01580450702003c01280491fda00dc0178003000a003403486491b8100be017816c8093003c0d78177070a013201bc045001e156404391e51e5e3d7c17882b5006d011601580050022003c00180250ab206bc031804500fe01ec05d80c3018a3d7c181842b014d011606d8063001e15640d7802b000a00940578001020a042405f8047008a10342fe842b005e05b41488661088a0604278859101b90116108800f0d6a01240f5800f004a04242ac81e70b220f5407484d323ca021ca9180e2805700ac016c021001d00ae00283830056013c0168387000600140078025130a25bc4ae809f26361b8c2c3884f10a21dec3e5905b262500b6002802b009e0e0c00780450059013e1c28026808b003c0128005025203ec1c18069000611740ec80eb1b7d00ae1c180d900560e24022402d952a00b2022c329000a003c01280010212018c04f9117008900ae194802a808b036c35e800f0d6a3cb4761884f03ce1caa020ce4903d500c635e86d30afe16440e6400380060e0c00280db0d6a003c0008041070e00840184041801e000c1c180050002445c01280db065203640828109013e3cb49f8884e8007003c00080050022036c20a802f02da0e040318047008a079c1088105004a042435a8049013e161c0208a9b0bc2178c01c81eb00060dec05b404181b61ad40028011020a003c20a802f02da0e0403187ef109e00940848001008e084402281e70092027c7968ccf059a128436387390122016c3538311061e0cb415c912f078201041cd80850125012635a88290ede15649d98521022e0f8c0598330808f00140078025017e036c35a81c8808b003c012800500220424082859109e21054017816d0702018c00080bf01b60244108805b0d6a4bac78a882f01ba3cec0e583b507321d841e3849913d62054156864f089e02140b1402f801e0094002801102120414000835f222e00bc0228b79012100be000800506be0eb488b800f004a00440848105017e036c0178559008e15fc0e683e91685011e0078001000a445c0088105004a02fc0f693f101b500be007802502121ad48e2809e8023003c0128001017e055c006837f01fe24dc48e802f0022079c9f381131daa24b2015c0050209008e002895701b6084405889848023003c012892916f22352002c0db0022008c002800f004a00e400580070d6a0004037810900aa0e24101830d0836055c00085e10d6a20ac6068355105e45cc721880307ce0fd443d86f1040e13d40b28622800b00140c64023800a006c008803901b6002c42f8062802300441c4800b000a003c06d80251872006c0f590ed00c50046002800f002a036c01280111872006c0f58023010e15640d7804721da21c2011c00b013e001400d80db0d6a00ac26190ed004633d2015c0db0d6a002c003882f0ff206d2008c0db001600ac35a8203000203b41aa80108057005400780870ab206bc01581eb008e47b48dd4047a9de15640128f45019a038436c402b9f7e00aa00ec9cb00c21524894401b802a001c005801d12b900161c080048023001c4d784ab11d9001606d800f000a00442ac8519003605bc00780150912079c01281430dad006e356940d001e079c35a800b09ce) (ReplayFast.packedGroup 5 0x20e14007800300020014003811500bd00160018007001e12d400380030002001436480270d720e0400c87ef103e00244e589b3032a3eba004c0050d92000400380270d7220c478c87ef109e207c0018019001e00941ca8de1002605d4a0b803113aa281c0548928800f000400286c90702000c0078025000e020400f88791132061c44386b9203a01da003c001070a0004001815f000a1b24003800f004a136c9bb80090016053c91680fb1c21002e00380050d92000401386b90702000c00781350256002c1ff800d043e005a006d37709b600143648001004e1ae41c0800f004a48b407d8199191a01940be801c8017003c09c80030256078a004c0070006003c08880090a3e49246724009a6ee136c00483e30016000400286c9004e1ae4007803521aa1ecc23c844500ee15fc0f7400b800a1b240008027001e009491680fb1a260cbc5fb40098006003c08880050d9200940ee9063277e0d8c1108028800f000c007802500110016002800b000e049c512400b8006003c94b801511a5001e001800f03f605cc00a400580020e242e08003001e00940028007252e0026a5c806d02fe5222003c01513cd0016237801500090006000800b006d000600180110032000400384bf00dd001e00680b68003003405b8007009e0002003c009012d000603180030022006400082e700dd0006003800d0006004400c800f0002079c00488a90042006c0374021948a29040c2940a8037000c7e8868707c6199c0454011801a00540828001001a002400781e711520094008896f12c6027c0a384bd220e054c7578a4480231ae4006800f004a042405b9107013d001e00680068013003c0068015000605c41c18009005a4ddc00886b9003600e401180690041008e00a800f004a28e40198a06804300540018ac713ce0534512401b800600243cd863b01bd004600a800f004a01a44b780e9013e04c44c24009801a0e0c007800302e200540d0800902ea008435c801526ee004435c81eb00761e44083934a8023005449f89cb032a3d2a004c001001a003c0f381cd04260642003c0150209000600680150022000c0078025000200e4087800700121ae40e2882f0fa21bc400d8a0714722b0c2c88f3b088a2c0c110401b807200543768e2f097e279a004c00f004a25bc4c280e90b2220d2003c00f004a04240038383001a00440008009016e003c01280150006006409480fb0072006c7de81ea8037000c00c8039001e00949b2889f083629c45ca91070085002600a80030032261451289090d721542000c00d002200540038003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43409 : (runProg 6 (evenMask 217) (s43409,get4 s43409 0) p43409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h76 h79 h82 h94 h96 h100 h119 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s43409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5805 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z7170 u52 52),Z1755,Z1755⟩,⟨Z2560,(R Z7831 u119 119),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4364 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z6705 u119 119),Z1049,Z1049⟩,⟨Z1951,(R Z7379 u44 44),Z1951,Z1951⟩,Z2888⟩,⟨⟨(R u1 Z398 1),(R (R Z5049 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,(R Z6872 u52 52),Z1231,Z1231⟩,⟨(R u121 Z2119 121),(R (R Z7548 u44 44) u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z615,Z5414,Z615,Z615⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7004,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2402,Z7699,Z2402,Z2402⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z5850 u60 60) u124 124),Z935,Z935⟩,⟨Z1791,(R Z7234 u44 44),Z1791,Z1791⟩,(R Z2636 u52 52)⟩,⟨⟨Z295,(R (R Z4643 u60 60) u124 124),Z295,Z295⟩,⟨Z1079,Z6773,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z7438,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z5146 u60 60) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z6894,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7581,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z654,Z5487,Z654,Z654⟩,⟨Z1579,(R Z7027 u44 44),Z1579,Z1579⟩,⟨Z2427,(R Z7723 u44 44),Z2427,Z2427⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,Z6057,Z966,Z966⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7281 u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u71 Z322 71),(R (R Z4704 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z6811,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z7473 u119 119),Z2044,Z2044⟩,(R u57 Z3032 57)⟩,⟨⟨Z491,(R (R Z5266 u60 60) u124 124),Z491,Z491⟩,⟨Z1358,Z6926,Z1358,Z1358⟩,⟨Z2224,(R Z7619 u44 44),Z2224,Z2224⟩,Z3488⟩,⟨⟨(R u7 Z707 7),(R (R Z5570 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z7070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z7780 u52 52),Z2454,Z2454⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4114 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z6513,Z1003,Z1003⟩,⟨Z1911,Z7326,Z1911,Z1911⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4941,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1193 32),Z6851,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2080,(R Z7506 u82 82),Z2080,Z2080⟩,Z3317⟩,⟨⟨(R u76 Z581 76),Z5370,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1461,(R (R Z6957 u52 52) u82 82),Z1461,Z1461⟩,⟨Z2310,Z7661,Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u32 Z778 32),(R (R Z5745 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1706,Z7140,Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z7799 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,Z5815,Z875,Z875⟩,⟨(R Z1759 u100 100),Z7182,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2585 u54 54),(R Z7837 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z267,Z4536,Z267,Z267⟩,⟨Z1056,Z6725,Z1056,Z1056⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7386 u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5056 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z6878 u44 44),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R (R Z7553 u44 44) u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨Z623,Z5423,Z623,Z623⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7008 u119 119),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2408,Z7706,Z2408,Z2408⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,(R (R Z5858 u60 60) u124 124),Z942,Z942⟩,⟨Z1808,Z7258,Z1808,Z1808⟩,Z2643⟩,⟨⟨(R u7 Z302 7),(R (R Z4666 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6785,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z7456,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z5163 u60 60) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z6898,Z1288,Z1288⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7587 u119 119),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3443⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5498,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1597,Z7047,Z1597,Z1597⟩,⟨Z2432,(R (R Z7732 u52 52) u119 119),Z2432,Z2432⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z6097 u119 119),Z970,Z970⟩,⟨Z1879,Z7294,Z1879,Z1879⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z4721 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z6823,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,(R Z7477 u52 52),Z2050,Z2050⟩,Z3211⟩,⟨⟨(R Z518 u12 12),(R (R Z5290 u60 60) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,Z6934,Z1384,Z1384⟩,⟨(R Z2236 u123 123),Z7634,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R (R Z5582 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z7075,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7784,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3718⟩⟩,⟨⟨⟨Z179,(R (R Z4182 u60 60) u124 124),Z179,Z179⟩,⟨(R (R Z1018 u82 82) u92 92),Z6589,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1921,Z7347,Z1921,Z1921⟩,Z2828⟩,⟨⟨(R u71 Z363 71),(R (R Z4950 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1200 32),(R Z6855 u119 119),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2086 57),(R Z7515 u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322⟩,⟨⟨(R u76 Z590 76),(R (R Z5380 u60 60) u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6973,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7667,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z799,(R (R Z5759 u60 60) u124 124),Z799,Z799⟩,⟨Z1717,Z7146,Z1717,Z1717⟩,⟨(R u57 Z2521 57),(R Z7804 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R Z5830 u60 60) u124 124),Z882,Z882⟩,⟨Z1763,Z7193,Z1763,Z1763⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7843 u44 44),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z272,(R (R Z4582 u60 60) u124 124),Z272,Z272⟩,⟨Z1067,Z6742,Z1067,Z1067⟩,⟨Z1977,(R (R Z7393 u44 44) u52 52),Z1977,Z1977⟩,(R (R Z2927 u118 118) u119 119)⟩,⟨⟨(R u65 Z430 65),(R (R Z5071 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),Z6885,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7557 u44 44) u82 82),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3390⟩,⟨⟨Z644,(R (R Z5462 u60 60) u124 124),Z644,Z644⟩,⟨(R u32 Z1555 32),Z7016,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z7713,Z2413,Z2413⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,(R (R Z5866 u60 60) u124 124),Z947,Z947⟩,⟨(R Z1816 u100 100),Z7262,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2661 u119 119) u123 123)⟩,⟨⟨(R u7 Z308 7),(R (R Z4686 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z6789 u44 44),Z1105,Z1105⟩,⟨(R Z2024 u119 119),Z7462,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z477 76),(R (R Z5185 u60 60) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1313 u30 30),Z6911,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2212 u44 44),Z7600,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3452⟩,⟨⟨Z680,(R (R Z5508 u60 60) u124 124),Z680,Z680⟩,⟨(R (R Z1604 u79 79) u96 96),Z7056,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2439,(R Z7772 u44 44),Z2439,Z2439⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z975 28),Z6265,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1895,Z7299,Z1895,Z1895⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z335 7),(R (R Z4730 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z6833,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R (R Z7484 u44 44) u52 52),Z2064,Z2064⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z529 76),(R (R Z5305 u60 60) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6939,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2241 u123 123),(R Z7641 u52 52),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3505⟩,⟨⟨(R u7 Z723 7),Z5713,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z7089 u82 82),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z7788,Z2489,Z2489⟩,Z3733⟩⟩,⟨⟨⟨Z194,(R (R Z4248 u60 60) u124 124),Z194,Z194⟩,⟨(R (R Z1022 u82 82) u92 92),Z6641,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1925,Z7364,Z1925,Z1925⟩,Z2833⟩,⟨⟨(R u71 Z367 71),(R (R Z5010 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z6861 u52 52),Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R (R Z7520 u52 52) u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5391,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u94 Z1476 94),(R Z6980 u52 52),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2336,Z7673,Z2336,Z2336⟩,Z3570⟩,⟨⟨(R u1 Z814 1),(R (R Z5777 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),Z7158,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2541 121),(R (R Z7813 u44 44) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,(R (R Z5837 u60 60) u124 124),Z888,Z888⟩,⟨(R u36 Z1771 36),(R (R Z7211 u44 44) u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2613,(R (R Z7850 u44 44) u119 119),Z2613,Z2613⟩⟩,⟨⟨Z291,(R (R Z4616 u60 60) u124 124),Z291,Z291⟩,⟨Z1074,Z6755,Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z7417,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z450,Z5101,Z450,Z450⟩,⟨(R u121 Z1270 121),Z6889,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R (R Z7564 u52 52) u82 82),Z2164,Z2164⟩,Z3418⟩,⟨⟨Z650,Z5472,Z650,Z650⟩,⟨(R u32 Z1562 32),(R Z7023 u44 44),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2420,Z7718,Z2420,Z2420⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z5872 u60 60) u124 124),Z954,Z954⟩,⟨(R u36 Z1825 36),Z7272,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2693⟩,⟨⟨(R u7 Z317 7),Z4700,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z6800 u82 82),Z1129,Z1129⟩,⟨(R u36 Z2036 36),Z7468,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u76 Z481 76),Z5202,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1346 28),Z6920,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2217,Z7607,Z2217,Z2217⟩,Z3458⟩,⟨⟨Z689,(R (R Z5549 u60 60) u124 124),Z689,Z689⟩,⟨(R u32 Z1614 32),Z7062,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2450 u79 79),Z7776,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3966 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z6481,Z982,Z982⟩,⟨Z1900,(R Z7311 u82 82),Z1900,Z1900⟩,Z2764⟩,⟨⟨(R u7 Z339 7),Z4926,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z6837 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,(R (R Z7499 u52 52) u82 82),Z2076,Z2076⟩,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z574 76),(R (R Z5325 u60 60) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6950 u82 82),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u76 Z2281 76),(R Z7656 u44 44),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3521⟩,⟨⟨(R u32 Z768 32),Z5732,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1700 65),Z7122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7792 u44 44) u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4308 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z6673 u44 44),Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),Z7371,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2849⟩,⟨⟨Z386,(R (R Z5034 u60 60) u124 124),Z386,Z386⟩,⟨Z1224,(R Z6868 u119 119),Z1224,Z1224⟩,⟨Z2105,(R (R Z7537 u52 52) u82 82),Z2105,Z2105⟩,Z3353⟩,⟨⟨Z603,(R (R Z5406 u60 60) u124 124),Z603,Z603⟩,⟨Z1485,(R Z6988 u44 44),Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7682 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R u65 Z849 65),(R (R Z5786 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R Z7165 u52 52),Z1732,Z1732⟩,⟨(R u121 Z2548 121),(R Z7823 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z859 u82 82),(R (R Z5809 u60 60) u124 124),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1756,(R (R Z7172 u52 52) u119 119),Z1756,Z1756⟩,⟨Z2570,(R (R Z7832 u52 52) u119 119),Z2570,Z2570⟩⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨Z1050,Z6713,Z1050,Z1050⟩,⟨Z1954,(R Z7381 u52 52),Z1954,Z1954⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5052 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z6873 u119 119),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2121 121),(R Z7549 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨Z618,(R (R Z5415 u60 60) u124 124),Z618,Z618⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7005 u44 44),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2403,(R Z7701 u44 44),Z2403,Z2403⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,Z5851,Z938,Z938⟩,⟨Z1802,Z7242,Z1802,Z1802⟩,(R Z2637 u52 52)⟩,⟨⟨Z296,(R (R Z4644 u60 60) u124 124),Z296,Z296⟩,⟨Z1082,(R Z6775 u44 44),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z7440 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z462 u12 12),Z5150,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z6895,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7582,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z657,(R (R Z5492 u60 60) u124 124),Z657,Z657⟩,⟨Z1590,(R Z7031 u44 44),Z1590,Z1590⟩,⟨Z2428,(R Z7725 u52 52),Z2428,Z2428⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z6077,Z967,Z967⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7287 u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R Z2714 u124 124)⟩,⟨⟨(R u71 Z325 71),Z4708,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z6812,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2047 36),Z7474,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3033 57)⟩,⟨⟨Z493,Z5271,Z493,Z493⟩,⟨Z1378,(R Z6928 u44 44),Z1378,Z1378⟩,⟨Z2226,(R Z7621 u52 52),Z2226,Z2226⟩,Z3489⟩,⟨⟨(R u7 Z710 7),(R (R Z5575 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z7071,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7781 u119 119),Z2463,Z2463⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4115 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,(R Z6517 u44 44),Z1006,Z1006⟩,⟨Z1914,(R Z7328 u44 44),Z1914,Z1914⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R Z6852 u44 44),Z1195,Z1195⟩,⟨(R Z2081 u100 100),(R (R Z7508 u44 44) u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3318⟩,⟨⟨(R u76 Z583 76),(R (R Z5371 u60 60) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1464,Z6964,Z1464,Z1464⟩,⟨Z2313,Z7662,Z2313,Z2313⟩,Z3534⟩,⟨⟨(R Z780 u12 12),(R (R Z5748 u60 60) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z7141 u44 44),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z7801 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R Z5816 u60 60) u124 124),Z877,Z877⟩,⟨(R Z1760 u100 100),Z7183,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7838 u44 44) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z268,(R (R Z4546 u60 60) u124 124),Z268,Z268⟩,⟨Z1058,(R Z6727 u44 44),Z1058,Z1058⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7388 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2923⟩,⟨⟨(R u65 Z424 65),Z5062,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z6879 u44 44) u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z7554 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨Z625,Z5424,Z625,Z625⟩,⟨(R (R u94 Z1547 94) u96 96),Z7010,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2409,Z7707,Z2409,Z2409⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5860 u60 60) u124 124),Z943,Z943⟩,⟨(R Z1813 u100 100),Z7259,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2649⟩,⟨⟨(R u7 Z304 7),(R (R Z4668 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6786,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z7457 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u76 Z470 76),(R (R Z5170 u60 60) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1290 28),(R Z6899 u52 52),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2189,Z7597,Z2189,Z2189⟩,Z3445⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5501 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7049 u44 44),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2433,Z7769,Z2433,Z2433⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z6213,Z971,Z971⟩,⟨Z1885,Z7295,Z1885,Z1885⟩,Z2719⟩,⟨⟨(R u71 Z332 71),(R (R Z4722 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z6827 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R Z7478 u119 119),Z2054,Z2054⟩,Z3228⟩,⟨⟨Z519,Z5294,Z519,Z519⟩,⟨(R (R Z1389 u92 92) u123 123),Z6935,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2238 u123 123),Z7636,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R (R Z5584 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),Z7076,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7785 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4183 u60 60) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1019 u82 82),(R Z6593 u52 52),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1922,(R Z7349 u44 44),Z1922,Z1922⟩,Z2829⟩,⟨⟨(R u71 Z364 71),Z4956,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1202 32),Z6857,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2089 57),(R Z7516 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5384,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6975,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z7669 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨(R u76 Z802 76),Z5761,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1720,Z7152,Z1720,Z1720⟩,⟨(R u57 Z2522 57),(R Z7806 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R (R Z5833 u60 60) u124 124),Z884,Z884⟩,⟨(R Z1764 u100 100),Z7196,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z7844 u44 44) u52 52),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z286,(R (R Z4583 u60 60) u124 124),Z286,Z286⟩,⟨Z1070,(R Z6744 u44 44),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z7405 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5086 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z6886,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7558 u82 82),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3412⟩,⟨⟨(R Z646 u79 79),Z5465,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u32 Z1556 32),(R Z7018 u44 44),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2414,(R Z7714 u44 44),Z2414,Z2414⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨Z948,(R (R Z5868 u60 60) u124 124),Z948,Z948⟩,⟨Z1817,(R Z7263 u52 52),Z1817,Z1817⟩,(R Z2663 u123 123)⟩,⟨⟨(R u7 Z314 7),(R (R Z4687 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1110 94),Z6790,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2030,Z7463,Z2030,Z2030⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u76 Z478 76),(R (R Z5188 u60 60) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u94 Z1320 94),(R Z6913 u44 44),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2213 u44 44),(R Z7603 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3454⟩,⟨⟨(R u94 Z681 94),(R (R Z5540 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1605 u79 79),Z7059,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2441,Z7773,Z2441,Z2441⟩,Z3675⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3884,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z976,Z6305,Z976,Z976⟩,⟨Z1897,Z7300,Z1897,Z1897⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z336 7),(R (R Z4732 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z6834,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,(R (R Z7488 u52 52) u119 119),Z2070,Z2070⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z535,(R (R Z5308 u60 60) u124 124),Z535,Z535⟩,⟨(R Z1393 u123 123),Z6940,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2269,Z7652,Z2269,Z2269⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R (R Z5715 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z7101,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z7789 u52 52),Z2498,Z2498⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4305 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z6649 u119 119),Z1023,Z1023⟩,⟨Z1928,(R Z7366 u44 44),Z1928,Z1928⟩,Z2834⟩,⟨⟨(R u71 Z368 71),Z5014,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,Z6863,Z1215,Z1215⟩,⟨(R u57 Z2097 57),(R Z7531 u82 82),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5395 u60 60) u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u94 Z1478 94),Z6983,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2339,(R Z7674 u44 44),Z2339,Z2339⟩,Z3582⟩,⟨⟨(R u1 Z817 1),Z5779,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1727 36),(R Z7162 u119 119),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u121 Z2542 121),(R (R Z7817 u52 52) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z890,(R (R Z5841 u60 60) u124 124),Z890,Z890⟩,⟨(R u36 Z1773 36),Z7221,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,(R (R (R Z7851 u44 44) u52 52) u119 119),Z2632,Z2632⟩⟩,⟨⟨Z292,Z4632,Z292,Z292⟩,⟨Z1075,Z6758,Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R Z7419 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z457,Z5108,Z457,Z457⟩,⟨(R u121 Z1271 121),Z6890,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,(R (R (R Z7566 u52 52) u82 82) u119 119),Z2166,Z2166⟩,Z3422⟩,⟨⟨(R Z651 u79 79),(R (R Z5479 u60 60) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1563 32),Z7024,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2423,(R Z7719 u44 44),Z2423,Z2423⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z6005,Z958,Z958⟩,⟨(R u36 Z1831 36),Z7275,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2696⟩,⟨⟨(R u71 Z318 71),(R (R Z4701 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z6802 u44 44) u82 82),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z7469,Z2038,Z2038⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 Z482 76),(R (R Z5206 u60 60) u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1347 28),Z6923,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2219,Z7615,Z2219,Z2219⟩,Z3470⟩,⟨⟨(R u94 Z692 94),Z5550,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7064 u44 44),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2451 u79 79),Z7777,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),(R Z6489 u119 119),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1902,(R Z7314 u82 82),Z1902,Z1902⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4927,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u119 119),Z6848,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2077 u100 100),(R Z7503 u82 82),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z576 76),Z5333,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6952 u82 82),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7658 u52 52),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3522⟩,⟨⟨(R u32 Z772 32),Z5734,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1701 65),(R Z7124 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),(R (R Z7793 u44 44) u119 119),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4361 u60 60) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z6677,Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),Z7372,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2850⟩,⟨⟨Z387,Z5038,Z387,Z387⟩,⟨Z1227,Z6869,Z1227,Z1227⟩,⟨(R u121 Z2112 121),(R (R Z7538 u82 82) u119 119),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨Z605,Z5407,Z605,Z605⟩,⟨Z1487,(R Z6990 u52 52),Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7683 u44 44) u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z851 65),(R (R Z5788 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z7167 u44 44),Z1743,Z1743⟩,⟨(R u121 Z2550 121),(R Z7825 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,(R (R Z5812 u60 60) u124 124),Z868,Z868⟩,⟨Z1757,Z7173,Z1757,Z1757⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7833 u44 44),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z261,(R (R Z4414 u60 60) u124 124),Z261,Z261⟩,⟨Z1053,Z6715,Z1053,Z1053⟩,⟨Z1957,Z7383,Z1957,Z1957⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5054 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R Z6874 u44 44),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),(R (R Z7551 u82 82) u119 119),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378⟩,⟨⟨Z620,(R (R Z5417 u60 60) u124 124),Z620,Z620⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7006,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2404,(R Z7704 u119 119),Z2404,Z2404⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5852 u60 60) u124 124),Z940,Z940⟩,⟨Z1803,(R Z7244 u44 44),Z1803,Z1803⟩,(R Z2638 u52 52)⟩,⟨⟨Z297,Z4652,Z297,Z297⟩,⟨Z1088,(R Z6779 u82 82),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z7453,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z464 u12 12),(R (R Z5155 u60 60) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z6896,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),(R Z7584 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3430⟩,⟨⟨Z663,Z5495,Z663,Z663⟩,⟨Z1592,(R (R Z7032 u44 44) u52 52),Z1592,Z1592⟩,⟨Z2429,(R Z7727 u44 44),Z2429,Z2429⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,Z6081,Z968,Z968⟩,⟨Z1871,(R (R Z7288 u44 44) u52 52),Z1871,Z1871⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u71 Z326 71),(R (R Z4714 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z6814 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2048 36),(R Z7475 u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z514 u12 12),(R (R Z5275 u60 60) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1379,(R Z6932 u82 82),Z1379,Z1379⟩,⟨Z2230,(R Z7622 u119 119),Z2230,Z2230⟩,Z3491⟩,⟨⟨(R u7 Z713 7),Z5576,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),Z7073,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7782,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u60 60) u124 124),Z141,Z141⟩,⟨Z1015,(R Z6525 u52 52),Z1015,Z1015⟩,⟨Z1919,Z7332,Z1919,Z1919⟩,Z2826⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1196 32),Z6853,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2082 u100 100),(R (R Z7510 u52 52) u82 82),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3319⟩,⟨⟨(R u76 Z585 76),Z5375,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6965,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7663 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u76 Z795 76),(R (R Z5750 u60 60) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1714 36),Z7142,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u57 Z2515 57),(R Z7802 u119 119),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R (R Z5821 u60 60) u124 124),Z879,Z879⟩,⟨(R Z1761 u100 100),(R Z7184 u44 44),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2589,(R (R Z7839 u44 44) u119 119),Z2589,Z2589⟩⟩,⟨⟨Z269,(R (R Z4548 u60 60) u124 124),Z269,Z269⟩,⟨Z1062,Z6732,Z1062,Z1062⟩,⟨(R (R Z1975 u110 110) u118 118),Z7389,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2925 u118 118) u119 119) u128 128)⟩,⟨⟨(R u65 Z427 65),Z5063,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z6883 u52 52) u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R (R Z7555 u52 52) u82 82),Z2131,Z2131⟩,Z3386⟩,⟨⟨Z632,Z5425,Z632,Z632⟩,⟨Z1553,(R Z7012 u44 44),Z1553,Z1553⟩,⟨Z2411,(R Z7708 u44 44),Z2411,Z2411⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z944,(R (R Z5862 u60 60) u124 124),Z944,Z944⟩,⟨(R Z1814 u100 100),Z7260,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2655⟩,⟨⟨(R u7 Z305 7),Z4684,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6787,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z7460 u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z473,(R (R Z5176 u60 60) u124 124),Z473,Z473⟩,⟨(R u28 Z1291 28),(R Z6900 u119 119),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2207,Z7598,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5504 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7054 u82 82),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2435,Z7770,Z2435,Z2435⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),Z6233,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1888,Z7296,Z1888,Z1888⟩,Z2731⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4723 u60 60) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1149 7),Z6831,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z7479 u44 44),Z2058,Z2058⟩,Z3231⟩,⟨⟨(R u76 Z522 76),(R (R Z5296 u60 60) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1390 u92 92) u123 123),Z6937,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R Z2239 u123 123),Z7637,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),Z5585,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1680,Z7077,Z1680,Z1680⟩,⟨Z2485,(R Z7786 u119 119),Z2485,Z2485⟩,Z3721⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4184 u60 60) u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z6597 u119 119),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1923,(R Z7351 u52 52),Z1923,Z1923⟩,Z2830⟩,⟨⟨(R u71 Z365 71),(R (R Z4964 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,(R Z6859 u44 44),Z1205,Z1205⟩,⟨(R u57 Z2091 57),(R Z7517 u82 82),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3325⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5386,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u94 Z1474 94),Z6976,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2332,(R Z7671 u52 52),Z2332,Z2332⟩,Z3564⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5766 u60 60) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u36 Z1723 36),(R Z7154 u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2535 121),(R Z7808 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,(R (R Z5835 u60 60) u124 124),Z885,Z885⟩,⟨Z1765,(R Z7198 u44 44),Z1765,Z1765⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7846 u52 52),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z288,(R (R Z4584 u60 60) u124 124),Z288,Z288⟩,⟨Z1072,Z6748,Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R (R Z7407 u44 44) u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z436,Z5088,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z6887 u82 82),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u46 46),(R (R Z7561 u44 44) u82 82),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3413⟩,⟨⟨(R Z647 u79 79),Z5466,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 Z1557 32),Z7019,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,Z7715,Z2415,Z2415⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z950,(R (R Z5869 u60 60) u124 124),Z950,Z950⟩,⟨(R u36 Z1819 36),Z7266,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2664 u119 119) u123 123)⟩,⟨⟨(R u7 Z315 7),(R (R Z4688 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1116 94),(R Z6795 u82 82),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2032,(R Z7464 u44 44),Z2032,Z2032⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u76 Z479 76),(R (R Z5190 u60 60) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z6918 u82 82),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2215,(R Z7604 u119 119),Z2215,Z2215⟩,Z3455⟩,⟨⟨(R u94 Z684 94),Z5544,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7060,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2444,(R Z7774 u52 52),Z2444,Z2444⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),Z6457,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1898,Z7301,Z1898,Z1898⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z337 7),(R (R Z4919 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z6835 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z7494 u82 82),Z2071,Z2071⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z545 u79 79),(R (R Z5310 u60 60) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6941,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u76 Z2272 76),Z7654,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3517⟩,⟨⟨Z758,(R (R Z5723 u60 60) u124 124),Z758,Z758⟩,⟨(R u65 Z1695 65),Z7111,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7790 u119 119),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4306 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z6653,Z1025,Z1025⟩,⟨Z1931,Z7367,Z1931,Z1931⟩,Z2836⟩,⟨⟨(R u71 Z369 71),(R (R Z5019 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,(R Z6865 u44 44),Z1220,Z1220⟩,⟨(R u57 Z2099 57),(R Z7533 u82 82),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨Z599,Z5397,Z599,Z599⟩,⟨(R u94 Z1481 94),Z6985,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7676 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3585⟩,⟨⟨(R u1 Z823 1),(R (R Z5781 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1728 36),(R Z7163 u44 44),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u121 Z2544 121),(R Z7821 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5845 u60 60) u124 124),Z917,Z917⟩,⟨Z1777,Z7224,Z1777,Z1777⟩,⟨(R Z2634 u52 52),(R (R Z7852 u52 52) u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z293,(R (R Z4641 u60 60) u124 124),Z293,Z293⟩,⟨Z1076,(R Z6760 u44 44),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z7428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2937 57)⟩,⟨⟨Z459,(R (R Z5113 u60 60) u124 124),Z459,Z459⟩,⟨(R u121 Z1274 121),Z6892,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z7572,Z2171,Z2171⟩,Z3424⟩,⟨⟨Z652,Z5484,Z652,Z652⟩,⟨Z1566,(R Z7025 u52 52),Z1566,Z1566⟩,⟨Z2425,Z7720,Z2425,Z2425⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z6009,Z961,Z961⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7278,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2699⟩,⟨⟨(R u71 Z319 71),(R (R Z4702 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z6804 u52 52) u82 82),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2041 36),(R Z7470 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3030 57)⟩,⟨⟨Z484,(R (R Z5220 u60 60) u124 124),Z484,Z484⟩,⟨(R u28 Z1349 28),Z6924,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,(R Z7617 u119 119),Z2220,Z2220⟩,Z3471⟩,⟨⟨(R u94 Z695 94),(R (R Z5557 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7068 u82 82),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2452 u79 79),(R Z7778 u44 44),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),Z6497,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,(R (R Z7316 u44 44) u82 82),Z1903,Z1903⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z6849,Z1182,Z1182⟩,⟨(R Z2078 u100 100),(R Z7504 u82 82),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u76 Z577 76),(R (R Z5338 u60 60) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),(R Z6953 u82 82),(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨Z2295,(R Z7659 u119 119),Z2295,Z2295⟩,Z3524⟩,⟨⟨Z773,(R (R Z5736 u60 60) u124 124),Z773,Z773⟩,⟨(R u65 Z1703 65),Z7137,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7795 u119 119),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4362 u60 60) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z6685 u119 119),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7375 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2851⟩,⟨⟨(R u1 Z389 1),(R (R Z5040 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R Z6870 u44 44),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2115 121),(R Z7540 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨Z609,(R (R Z5410 u60 60) u124 124),Z609,Z609⟩,⟨(R Z1499 u125 125),Z7001,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z7687 u52 52) u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3593⟩,⟨⟨(R u65 Z853 65),(R (R Z5794 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R (R Z7168 u44 44) u52 52),Z1744,Z1744⟩,⟨(R u121 Z2551 121),(R Z7827 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3791,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5814 u60 60) u124 124),Z873,Z873⟩,⟨Z1758,Z7179,Z1758,Z1758⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7835 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z262,(R (R Z4416 u60 60) u124 124),Z262,Z262⟩,⟨Z1054,Z6716,Z1054,Z1054⟩,⟨Z1963,(R Z7384 u44 44),Z1963,Z1963⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5055,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z6876 u52 52),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2125 121),(R Z7552 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z621,Z5421,Z621,Z621⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7007 u52 52),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2407,Z7705,Z2407,Z2407⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R (R Z5855 u60 60) u124 124),Z941,Z941⟩,⟨Z1805,Z7257,Z1805,Z1805⟩,Z2642⟩,⟨⟨Z298,Z4656,Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),Z6782,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z7455,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z467 76),Z5160,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1282,(R Z6897 u44 44),Z1282,Z1282⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7586 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5497 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1594,Z7037,Z1594,Z1594⟩,⟨Z2430,(R (R Z7728 u44 44) u52 52),Z2430,Z2430⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z6089,Z969,Z969⟩,⟨Z1874,(R Z7293 u82 82),Z1874,Z1874⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u71 Z328 71),(R (R Z4716 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z6816 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2049 36),Z7476,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z515 u12 12),(R (R Z5283 u60 60) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1381,Z6933,Z1381,Z1381⟩,⟨Z2233,(R Z7627 u44 44),Z2233,Z2233⟩,Z3495⟩,⟨⟨(R u7 Z714 7),(R (R Z5579 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z7074,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7783 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4124,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1017 u82 82) u92 92),Z6577,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1920,Z7337,Z1920,Z1920⟩,Z2827⟩,⟨⟨(R u71 Z362 71),Z4948,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1197 32),(R Z6854 u52 52),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,(R Z7513 u82 82),Z2083,Z2083⟩,Z3321⟩,⟨⟨(R u76 Z587 76),Z5376,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6967 u44 44),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7665 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u76 Z797 76),(R (R Z5752 u60 60) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1715 36),(R Z7144 u119 119),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2518 57),Z7803,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z881,(R (R Z5826 u60 60) u124 124),Z881,Z881⟩,⟨(R Z1762 u100 100),Z7185,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7841 u119 119),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z270,(R (R Z4581 u60 60) u124 124),Z270,Z270⟩,⟨Z1064,Z6733,Z1064,Z1064⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7392 u44 44),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z2926 u118 118) u119 119) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5065,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z6884,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,(R (R Z7556 u82 82) u119 119),Z2145,Z2145⟩,Z3388⟩,⟨⟨Z635,(R (R Z5429 u60 60) u124 124),Z635,Z635⟩,⟨(R u32 Z1554 32),(R Z7014 u52 52),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z7712,Z2412,Z2412⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,(R (R Z5864 u60 60) u124 124),Z945,Z945⟩,⟨(R Z1815 u100 100),(R Z7261 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2660 u119 119) u123 123)⟩,⟨⟨(R u7 Z306 7),(R (R Z4685 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 Z1104 94),Z6788,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2021 71),Z7461,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z476,(R (R Z5181 u60 60) u124 124),Z476,Z476⟩,⟨(R u28 Z1302 28),Z6901,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2210 u44 44),Z7599,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3451⟩,⟨⟨Z679,(R (R Z5506 u60 60) u124 124),Z679,Z679⟩,⟨(R (R Z1603 u79 79) u96 96),Z7055,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2438,Z7771,Z2438,Z2438⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z6257,Z973,Z973⟩,⟨Z1894,Z7298,Z1894,Z1894⟩,Z2735⟩,⟨⟨Z334,(R (R Z4724 u60 60) u124 124),Z334,Z334⟩,⟨(R u71 Z1158 71),Z6832,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z7480,Z2059,Z2059⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z523 76),(R (R Z5301 u60 60) u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6938,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2240 u123 123),(R Z7639 u44 44),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R (R Z5586 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z7078 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z7787 u44 44),Z2487,Z2487⟩,Z3722⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4246 u60 60) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1021 u92 92),Z6633,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1924,Z7362,Z1924,Z1924⟩,Z2832⟩,⟨⟨(R u71 Z366 71),(R (R Z4977 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,Z6860,Z1209,Z1209⟩,⟨(R u57 Z2093 57),(R (R Z7518 u44 44) u82 82),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3326⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5388 u60 60) u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1475 94),(R Z6978 u44 44),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2334,(R Z7672 u119 119),Z2334,Z2334⟩,Z3566⟩,⟨⟨Z811,(R (R Z5772 u60 60) u124 124),Z811,Z811⟩,⟨(R u36 Z1724 36),(R Z7156 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2538 121),(R Z7810 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,Z5836,Z887,Z887⟩,⟨(R u36 Z1768 36),(R Z7209 u82 82),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z7849 u44 44) u52 52),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z289,(R (R Z4614 u60 60) u124 124),Z289,Z289⟩,⟨Z1073,Z6749,Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z7414,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z440,(R (R Z5100 u60 60) u124 124),Z440,Z440⟩,⟨(R u121 Z1268 121),Z6888,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z7562 u44 44) u52 52) u82 82),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3415⟩,⟨⟨(R Z649 u79 79),(R (R Z5471 u60 60) u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u32 Z1560 32),Z7022,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2418,(R Z7717 u119 119),Z2418,Z2418⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R (R Z5871 u60 60) u124 124),Z952,Z952⟩,⟨(R u36 Z1822 36),Z7267,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2665 u119 119) u123 123)⟩,⟨⟨(R u7 Z316 7),Z4696,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z6799 u82 82),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u36 Z2035 36),(R Z7466 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u76 Z480 76),(R (R Z5192 u60 60) u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,Z6919,Z1341,Z1341⟩,⟨Z2216,Z7606,Z2216,Z2216⟩,Z3456⟩,⟨⟨(R u94 Z686 94),Z5545,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7061,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2449 u79 79),(R Z7775 u119 119),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),Z6469,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,(R Z7303 u44 44),Z1899,Z1899⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z338 7),Z4921,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z6836,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,(R Z7495 u82 82),Z2072,Z2072⟩,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z573 76),(R (R Z5312 u60 60) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1396 28),(R Z6942 u44 44),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u76 Z2275 76),Z7655,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3519⟩,⟨⟨Z762,(R (R Z5730 u60 60) u124 124),Z762,Z762⟩,⟨(R u65 Z1698 65),Z7112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7791 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4307 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,(R Z6669 u119 119),Z1030,Z1030⟩,⟨Z1937,(R Z7369 u119 119),Z1937,Z1937⟩,Z2848⟩,⟨⟨(R u71 Z370 71),(R (R Z5027 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,(R Z6867 u52 52),Z1221,Z1221⟩,⟨(R u57 Z2100 57),(R (R Z7535 u44 44) u82 82),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3352⟩,⟨⟨Z602,(R (R Z5401 u60 60) u124 124),Z602,Z602⟩,⟨Z1484,Z6986,Z1484,Z1484⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7678 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3586⟩,⟨⟨(R u1 Z830 1),(R (R Z5784 u60 60) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1729,Z7164,Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z7822 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5848 u60 60) u124 124),Z926,Z926⟩,⟨Z1782,Z7232,Z1782,Z1782⟩,(R Z2635 u52 52)⟩,⟨⟨Z294,(R (R Z4642 u60 60) u124 124),Z294,Z294⟩,⟨Z1077,Z6764,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z7430 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z460,Z5114,Z460,Z460⟩,⟨(R u121 Z1276 121),Z6893,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z7576 u52 52),Z2177,Z2177⟩,Z3425⟩,⟨⟨Z653,(R (R Z5486 u60 60) u124 124),Z653,Z653⟩,⟨Z1569,(R Z7026 u119 119),Z1569,Z1569⟩,⟨Z2426,(R Z7722 u119 119),Z2426,Z2426⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z6041,Z964,Z964⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7279 u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2705⟩,⟨⟨(R u71 Z321 71),(R (R Z4703 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z6809,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2042 36),Z7471,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3031 57)⟩,⟨⟨Z486,(R (R Z5233 u60 60) u124 124),Z486,Z486⟩,⟨(R u28 Z1350 28),Z6925,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2222,Z7618,Z2222,Z2222⟩,Z3472⟩,⟨⟨(R Z700 u110 110),(R (R Z5564 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1659,Z7069,Z1659,Z1659⟩,⟨(R Z2453 u79 79),Z7779,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4113 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z6509,Z1002,Z1002⟩,⟨Z1905,Z7323,Z1905,Z1905⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R Z4935 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1191 32),Z6850,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2079 u100 100),(R Z7505 u82 82),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨(R u76 Z579 76),Z5367,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,(R (R Z6955 u44 44) u82 82),Z1447,Z1447⟩,⟨Z2308,Z7660,Z2308,Z2308⟩,Z3528⟩,⟨⟨(R u32 Z774 32),(R (R Z5741 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1704 65),Z7139,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R (R Z7796 u52 52) u119 119),Z2507,Z2507⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4363 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z6701 u52 52),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),Z7377,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2878⟩,⟨⟨(R u1 Z392 1),(R (R Z5045 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),Z6871,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2117 121),(R Z7546 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z611,(R (R Z5413 u60 60) u124 124),Z611,Z611⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7003,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2401,Z7697,Z2401,Z2401⟩,Z3594⟩,⟨⟨(R u65 Z854 65),(R (R Z5800 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R (R Z7169 u44 44) u119 119),Z1746,Z1746⟩,⟨Z2556,(R (R Z7828 u44 44) u52 52),Z2556,Z2556⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43409 ok43409)
