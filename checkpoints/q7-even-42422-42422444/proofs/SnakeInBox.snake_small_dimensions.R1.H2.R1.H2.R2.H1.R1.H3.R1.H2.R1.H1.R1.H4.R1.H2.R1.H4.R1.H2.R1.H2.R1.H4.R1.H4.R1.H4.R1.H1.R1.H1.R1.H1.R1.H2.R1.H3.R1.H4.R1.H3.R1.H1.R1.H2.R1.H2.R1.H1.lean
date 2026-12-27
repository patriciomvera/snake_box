import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 999907975236354118) (lf 90117)) (node (lf 783720904639398026) (lf 11543756844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1117009264277127252) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291503) (lf 134704133767248) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1663115) (lf 1008918476045942860) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 900819988146356278) (lf 11879686289) (lf 11879686289)) (node (lf 51132995624981) (lf 1103472078054785036) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 882780299661443080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 696341) (lf 7822320290746845429784) (lf 696341) (lf 696341)) (node (lf 141300197744825) (lf 126458065109076) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 1130534358689366042) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 6494001592850987663380) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207314849808) (lf 868392) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 13893181639) (lf 9150503904843137646664) (lf 13893181639) (lf 13893181639)) (node (lf 61029808365607) (lf 1103489672657010736) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 891813892429758502) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 1008889888743620632) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 8486421102795223040044) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1026943868799320160) (lf 6375989319) (lf 6375989319)) (node (lf 17248690353) (lf 7305541231908302716936) (lf 17248690353) (lf 17248690353))) (node (node (lf 1187979) (lf 8456585227) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 8265123229802647207990) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967005383) (lf 1103492968776024076) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533))) (node (node (lf 1499295) (lf 9150539907251877609496) (lf 1499295) (lf 1499295)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382577569822) (lf 1103496268921569316) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 109958276907048) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 9150620998433449492552) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 134703463465030) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 7305703380186586021930) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 1130484879457419272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 7305604282303086018568) (lf 2007251) (lf 2007251))) (node (node (lf 139273) (lf 8412490000317058220056) (lf 139273) (lf 139273)) (node (lf 9076653869361651925158) (lf 100064014712886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1130500273425743892) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018081) (lf 693631314334793740) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404368998033136959498) (lf 83571340296216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 8265060184905422045248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 1103489671985922086) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326257) (lf 855785094605422618) (lf 3326257) (lf 3326257))) (node (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 134702925807678) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 936853188446388286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 868359) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 1103490769484300296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 7305676339897124077576) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 125354526933016) (lf 3422773267) (lf 3422773267)) (node (lf 11732696719620923834398) (lf 125357748158536) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 104576584816600607743361050) (lf 1103503964429336596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 891789697939456012) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 954863182198259752) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 8486511185782886891584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1035953273856082082) (lf 138001058709546) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 1071957877390688292) (lf 3440961) (lf 3440961))) (node (node (lf 126456052375714) (lf 7822239236948668891180) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132727140427) (lf 981901274113589332) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 1130534361507938372) (lf 7315742765) (lf 7315742765)) (node (lf 3211631) (lf 7453376422963449479230) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 999910174259609674) (lf 286731)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8486529214475047567450) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1130534362313244752) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 116556688949259) (lf 112711552868493) (lf 112711552868493)) (node (lf 450611) (lf 8043699250522946633782) (lf 450611) (lf 450611)) (node (lf 51132995510293) (lf 1130494775330652172) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007707) (lf 7674737322161552801800) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 9150485864056349065240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 869299194305118384) (lf 123159932829786) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832853205) (lf 1130496975964553252) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 765693306419363860) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 954868679756480552) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278210) (lf 954873079279550536) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13208400242012121219142) (lf 1130514568956166192) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457357) (lf 999900283486847014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 873787397950750852) (lf 1138728) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 103915728511117) (lf 8043735273822407524396) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 1117015860944126048) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 6051198663690790535176) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 864774695634141208) (lf 1302667) (lf 1302667)) (node (lf 1396180759362289702) (lf 9150566945342316298294) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1827015) (lf 134699570364428) (lf 1827015) (lf 1827015)) (node (lf 1941725) (lf 7453151215494289850380) (lf 1941725) (lf 1941725))) (node (node (lf 5972893717) (lf 9150566928849641881624) (lf 5972893717) (lf 5972893717)) (node (lf 13624729795) (lf 15436071014) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 1130525563267301412) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 891794095985967124) (lf 3162411) (lf 3162411))) (node (node (lf 3020234789) (lf 1008918473160097832) (lf 3020234789) (lf 3020234789)) (node (lf 14027399367) (lf 1117002667207360584) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 134704134553680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 8781541985277836836906) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074117765) (lf 12886040640) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 1026915281496997932) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632368042000) (lf 1103473177297993736) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 828752500516749320) (lf 2023635) (lf 2023635))) (node (node (lf 663569) (lf 7527091320773662916632) (lf 663569) (lf 663569)) (node (lf 136902151184537) (lf 116561118134336) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 1130507970007253012) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 828753600296828940) (lf 17248821441) (lf 17248821441))) (node (node (lf 119857170497674) (lf 900814488306286632) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111478853827) (lf 9150503900445091135552) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589668560) (lf 1130514568285077542) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 7305793443383040573466) (lf 3473717) (lf 3473717))) (node (node (lf 56628003282983) (lf 119855223881768) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 1008918473831350348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 1130534361105285182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 107764488273988) (lf 3424613) (lf 3424613)))) (node (node (node (lf 83572548509828) (lf 16644137080) (lf 83572548509828) (lf 83572548509828)) (node (lf 35737416605737) (lf 7379562420672666271798) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586579) (lf 1103496267042521096) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 10201579544) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 13422805064) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 1130493676758532122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 828747003763834900) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 1035927976698888232) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8486529200181396406336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603340847750594628) (lf 1130512369530224682) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3195205) (lf 7453376408669798318116) (lf 3195205) (lf 3195205))) (node (node (lf 22542605918217) (lf 819749697295401004) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1008922871877861460) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941733) (lf 134703462678598) (lf 1941733) (lf 1941733)) (node (lf 3342703) (lf 7453376426261984362564) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 8412616112101741101100) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1035947768177016922) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 138004682096728) (lf 1958065) (lf 1958065))) (node (node (lf 7527046280383705464964) (lf 123152416636939) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 12544200349672429617172) (lf 1130500272888872972) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 208915397443676) (lf 7674755336560062316552) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 116558434312324) (lf 8412634115505134338072) (lf 116558434312324) (lf 116558434312324)) (node (lf 1153027620231119024) (lf 136354072559706) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 138001058660388) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 882806691967041556) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 1035933474257109032) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 138000521166896) (lf 16040911075) (lf 16040911075)) (node (lf 3244369) (lf 882796792335859750) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 126450682626059) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 954857686116761644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1035953267077333092) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 7231790284410349322248) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 1026904284635398168) (lf 1695903) (lf 1695903)) (node (lf 12416639155) (lf 9150593966940080570422) (lf 12416639155) (lf 12416639155)) (node (lf 53332287332425) (lf 1130534357749841932) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975227967) (lf 8781316788803793485836) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10268876937) (lf 1008889886529028120) (lf 10268876937) (lf 10268876937)) (node (lf 15235375299) (lf 7527172407557188288576) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 1130496976098770982) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 6493992588950267789338) (lf 3309867) (lf 3309867))) (node (node (lf 6778298373) (lf 112158642372648) (lf 6778298373) (lf 6778298373)) (node (lf 114912455598217) (lf 8486457149184428113996) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040039) (lf 134705074077790) (lf 2040039) (lf 2040039)) (node (lf 3391835) (lf 7305793455477668479024) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 14228217940) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1116987274044571692) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1103478674856214536) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056371) (lf 738665111585325064) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 819738702179123224) (lf 14026940557) (lf 14026940557)) (node (lf 1116998273120780440) (lf 126456722931776) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 51133398212635) (lf 1103490770289606676) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 855785093665898508) (lf 3227907) (lf 3227907))) (node (node (lf 1812111373) (lf 1008900880973791272) (lf 1812111373) (lf 1812111373)) (node (lf 117111747322053) (lf 9150539929242110165056) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 137999850078246) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 747687704002871332) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 1117015860944044072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300482) (lf 9150611993433217990732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 109412288176133265261609034) (lf 1130514570298343492) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408231) (lf 999907981276201030) (lf 3408231) (lf 3408231)))) (node (node (node (lf 109961364504713) (lf 105561572507655) (lf 109961364504713) (lf 109961364504713)) (node (lf 11215908654132681342992) (lf 864791191127326774) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 936849886690279432) (lf 2023655) (lf 2023655))) (node (node (lf 1728659) (lf 8043645190834743672856) (lf 1728659) (lf 1728659)) (node (lf 864796144030826654) (lf 125358016593996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 138001058578458) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 7674539170375017906196) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 12885426216) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 1116998268758081600) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603340847750348836) (lf 138000118513706) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3211591) (lf 8781541981979301953572) (lf 3211591) (lf 3211591))) (node (node (lf 1333088032240467976) (lf 109962706092076) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082885) (lf 1026937270387376212) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1130534361642156102) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 8781541999571487998020) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 7822338316140471222316) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 119855224012890) (lf 7449747535) (lf 7449747535)) (node (lf 15906513073) (lf 6051162634893771505672) (lf 15906513073) (lf 15906513073))) (node (node (lf 647185) (lf 125352782102539) (lf 647185) (lf 647185)) (node (lf 169328146415636) (lf 8486457137089800208438) (lf 169328146415636) (lf 169328146415636)) (node (lf 1098999269653364884) (lf 1103489670241091596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056381) (lf 6051198665889813790732) (lf 2056381) (lf 2056381))) (node (node (lf 1302681) (lf 8265096191712208519192) (lf 1302681) (lf 1302681)) (node (lf 5033730115) (lf 15033253984) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451359) (lf 1103490771363348516) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 7453340371076686266388) (lf 3195173) (lf 3195173))) (node (node (lf 11476983971) (lf 918844280247222312) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1008916276150272072) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 1130534360165761072) (lf 16040911047) (lf 16040911047)) (node (lf 3277139) (lf 8191246172719034187814) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483200005) (lf 136348770959400) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 8412697176895033917484) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 136347898544234) (lf 16040845519) (lf 16040845519)) (node (lf 13651140118577370775602) (lf 666607517547266056) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1140957193) (lf 7379472332187444281368) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1026920779055136822) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 1103473178103300116) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101165338624136) (lf 1026904285038542872) (lf 101165338624136) (lf 101165338624136)) (node (lf 46734412161093) (lf 900825485704495168) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288977) (lf 101166210834470) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 828753601236353050) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 1035944469373550632) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 1876169) (lf 1130511271360757822) (lf 1876169) (lf 1876169)) (node (lf 3277151) (lf 8191246178216592326704) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 1103486371437723656) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 7674593206973476683784) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845489248239752) (lf 112160387203096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1103496267847827476) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 936849886958714892) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 981890278997311552) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1130534359494672422) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 792723700276658212) (lf 3211583) (lf 3211583))) (node (node (lf 127005338427555) (lf 8456585256) (lf 127005338427555) (lf 127005338427555)) (node (lf 981896882577490058) (lf 112158642618444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176132714901618730) (lf 138001863344196) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 114361558040656) (lf 3391851) (lf 3391851)))) (node (node (node (lf 614411) (lf 1008916274136809483) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 8043681236124437119030) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 1103463281961631756) (lf 1728659) (lf 1728659)) (node (lf 206716307161176) (lf 7305766411889671651336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 172051) (lf 864774698452910104) (lf 172051) (lf 172051)) (node (lf 175926223028272) (lf 13691240524) (lf 175926223028272) (lf 175926223028272)) (node (lf 761947) (lf 1130514567479771162) (lf 761947) (lf 761947)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 532497) (lf 14630469672) (lf 532497) (lf 532497)) (node (lf 12027736546106405347334) (lf 8043699260418551283784) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906676901) (lf 134702523875376) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 7305703377987562766374) (lf 3342663) (lf 3342663))) (node (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 138002265997386) (lf 61030076833871) (lf 61030076833871)) (node (lf 3449251) (lf 8191264204709729747014) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1071965570348023878) (lf 155653)) (node (lf 95669055742090) (lf 7527136367765052981292) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 8412724223781565628506) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 138002668650576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 1117004865827602439) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 9150485880549023481910) (lf 12953460881) (lf 12953460881)) (node (lf 51133264076869) (lf 738667312957390860) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 8191237149027105013768) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235091) (lf 8043681219631762702360) (lf 117108257235091) (lf 117108257235091)) (node (lf 141300197744817) (lf 14227947604) (lf 141300197744817) (lf 141300197744817)) (node (lf 761941) (lf 1103473179177041956) (lf 761941) (lf 761941)) (node (lf 3293455) (lf 828753600833699860) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 16643981352) (lf 1335331) (lf 1335331)) (node (lf 15503794375) (lf 918844283602698312) (lf 15503794375) (lf 15503794375)) (node (lf 65428391780391) (lf 1103490772168654896) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293515) (lf 909828290939273254) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 83571339624459) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 918828889097732140) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 1035951066711900256) (lf 7449731143) (lf 7449731143)) (node (lf 1153052362329948336) (lf 7453115184498247565320) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1302673) (lf 136348771008632) (lf 1302673) (lf 1302673)) (node (lf 1396149973036711974) (lf 8412697182392592056374) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1827027) (lf 1130514566540247052) (lf 1827027) (lf 1827027)) (node (lf 2007277) (lf 7010429357724455305228) (lf 2007277) (lf 2007277))) (node (node (lf 100066162573458) (lf 954846692342661144) (lf 100066162573458) (lf 100066162573458)) (node (lf 13624713411) (lf 15301853284) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 1130517866685792292) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 1117002666804314152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 1035937873914544200) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 138001998348358) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 792726998811541546) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 12214951990) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 1008900882987483180) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 1130488177992351752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 693629115311538184) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 9150359763266782461976) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719513) (lf 1116992771602710582) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426767385) (lf 134702523645972) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018049) (lf 6125057699778824273932) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871821664394) (lf 819749693805658152) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 8412634137495366893632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095056) (lf 1130511269750145062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 882806692369694746) (lf 3375413) (lf 3375413))) (node (node (lf 125355869642884) (lf 1026940568519524392) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 981896877409255500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 138001460691006) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 891820490707484740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 868363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 12214681654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 828759097586614280) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 126454038577176) (lf 5570256915) (lf 5570256915)) (node (lf 11732696719070564040734) (lf 126457259802696) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610379350219) (lf 1130525562193559572) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 981884780365135912) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 1008911876761583680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130507971483648042) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305793448880598712356) (lf 3522881) (lf 3522881))) (node (node (lf 126456052433063) (lf 8043600165833586163756) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921869) (lf 9150566961834990714964) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1130514570432561222) (lf 7315693645) (lf 7315693645)) (node (lf 3244399) (lf 891817185730150462) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 1071967769371279434) (lf 548875)) (node (lf 26941055131685) (lf 7527172396562072010796) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 1026940568922259546) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 134705073340504) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 1008926172627337306) (lf 112711552835717) (lf 112711552835717)) (node (lf 417827) (lf 8265060179407863906358) (lf 417827) (lf 417827)) (node (lf 12544200349672429731860) (lf 1103475376589717516) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056411) (lf 891787498916200456) (lf 2056411) (lf 2056411))) (node (node (lf 116558434312338) (lf 900803496814116888) (lf 116558434312338) (lf 116558434312338)) (node (lf 9445602264933595545776) (lf 125358956118106) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853197) (lf 1103478676735262756) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 828759098391920660) (lf 3277083) (lf 3277083))) (node (node (lf 3422871587) (lf 981890277923356712) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 1103496269726875696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 1071957877524906022) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 116553870016519) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 8265096202707324796972) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 123153758896224) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 6124985639985762959368) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 918817891967893528) (lf 1433739) (lf 1433739)) (node (lf 1396180759832092710) (lf 8412724203990356328502) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 2023647) (lf 1103503963892465676) (lf 2023647) (lf 2023647)) (node (lf 1941693) (lf 7674512144379207122956) (lf 1941693) (lf 1941693))) (node (node (lf 48929945329673) (lf 981868290106933272) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 16643981418) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 1103512761596231716) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 7674755343157132083220) (lf 3195179) (lf 3195179))) (node (node (lf 55528357437477) (lf 1026932871938015272) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 8043735291414593568844) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892581) (lf 138002669437008) (lf 1892581) (lf 1892581)) (node (lf 3227993) (lf 891813893100847152) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1035922480751755308) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1130494775062216712) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 7822239225953552613400) (lf 5436219409) (lf 5436219409)) (node (lf 105565532897432) (lf 119859653066816) (lf 105565532897432) (lf 105565532897432)) (node (lf 52233044189259) (lf 1103489670777962516) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162371) (lf 7305658327697637818380) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 918828887084204072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 8265096213702441074752) (lf 117111747289283) (lf 117111747289283)) (node (lf 140752589652176) (lf 1103496269055787046) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506485) (lf 891797394520850458) (lf 3506485) (lf 3506485))) (node (node (lf 56628540153895) (lf 1026943867054456872) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801067) (lf 1103490773510832196) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 909835988728627270) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900803498022609028) (lf 1032203) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 91880723694654925561987088) (lf 7527136373262611120182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12470404363979179180050) (lf 1130517864806744072) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 7379562404179991855128) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550638) (lf 116561923440716) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956933029609626) (lf 1130494776270176282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 100062672109608) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1026926275271098432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603340847750594596) (lf 1130514568553513002) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3227973) (lf 7674737337554715590692) (lf 3227973) (lf 3227973))) (node (node (lf 26940786663433) (lf 9150404810258172526636) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 9150593983432754987092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941709) (lf 138001997561926) (lf 1941709) (lf 1941709)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 900814490588217388) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150621008329054142554) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 1130534363252768862) (lf 16040730801) (lf 16040730801))) (node (node (lf 918828891648401546) (lf 1117015862219309152) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100067571941522) (lf 8043735279319965663286) (lf 100067571941522) (lf 100067571941522)) (node (lf 117112149942421) (lf 134702523580428) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 936823495189987336) (lf 2105595) (lf 2105595))) (node (node (lf 12282175635) (lf 918817893981454360) (lf 12282175635) (lf 12282175635)) (node (lf 1153027620096901296) (lf 14630764634) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1008927827197329612) (lf 1103486373316771876) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178785) (lf 909828289731313684) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 105560230330408) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 981894678385999944) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 1103503966308384816) (lf 15504007367) (lf 15504007367)) (node (lf 3260753) (lf 7453376409769309945894) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 9150539918246993887276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1117018059967381604) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 83569997578264) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 1008906380545622070) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975096895) (lf 6051225687487578062860) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416393365) (lf 9150593950447406153752) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 7822320312737077985344) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 1103478676869480486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 828752501724708890) (lf 3326251) (lf 3326251))) (node (node (lf 88255274378863047984037892) (lf 981901273039798312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 954875278302806092) (lf 13490495625) (lf 13490495625)) (node (lf 1892553) (lf 138003608961118) (lf 1892553) (lf 1892553)) (node (lf 3473755) (lf 882802289893998640) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7231862348606289805445) (lf 14630469643) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (node (lf 14027432137) (lf 1130500272620437512) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 819738703521300504) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261784) (lf 12885770304) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909905995) (lf 1130512368053829652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 882806691430170636) (lf 3252619) (lf 3252619))) (node (node (lf 172045) (lf 1026915279751708712) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 954868682575216704) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806339) (lf 1103503965637296166) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 765702102512386084) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 1117018059967332392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 1026932873683042380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 1103496271069052996) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424615) (lf 1071965575314260038) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 105561572507659) (lf 106507) (lf 106507)) (node (lf 11215908654132681310224) (lf 9150449851752004452406) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 101164197281800) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 8265006119719660945432) (lf 12013756563) (lf 12013756563)) (node (lf 105015575691422) (lf 126457528238156) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321755) (lf 1130507970409906202) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 693635712381304852) (lf 3178765) (lf 3178765))) (node (node (lf 532511) (lf 13422362664) (lf 532511) (lf 532511)) (node (lf 12027628456416746422278) (lf 105561572851776) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789637) (lf 1130525563669954602) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 936838888352776228) (lf 3227975) (lf 3227975))) (node (node (lf 1333091880732491784) (lf 112161729380396) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301387) (lf 9150611997831264501844) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 1103496271471706186) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 936856480538820676) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8486529217773582450784) (lf 5302214727) (lf 5302214727)) (node (lf 2105553) (lf 6124949611188743929864) (lf 2105553) (lf 2105553))) (node (node (lf 385055) (lf 1117019160754192486) (lf 385055) (lf 385055)) (node (lf 20669825044) (lf 954863183674900534) (lf 20669825044) (lf 20669825044)) (node (lf 1098995421161226388) (lf 1130511268005314572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 6124985642184786214924) (lf 2105589) (lf 2105589))) (node (node (lf 1499289) (lf 8412670144302153367576) (lf 1499289) (lf 1499289)) (node (lf 5570601027) (lf 136354475212896) (lf 5570601027) (lf 5570601027)) (node (lf 12913153249393756454942) (lf 1130512369127571492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 855765298966937620) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1026930673317609544) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 134702926594110) (lf 16040911015) (lf 16040911015)) (node (lf 3342675) (lf 8781541983078813581350) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630683653) (lf 8456044555) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 981879283881033772) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1103458883646619656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 6051225685288554807304) (lf 2023669) (lf 2023669))) (node (node (lf 139277) (lf 7527046284777389129752) (lf 139277) (lf 139277)) (node (lf 12819292339) (lf 1035927976967716918) (lf 12819292339) (lf 12819292339)) (node (lf 66526426865689) (lf 1130494775867523092) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902398014) (lf 7231817308207136849932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 1026904286380720152) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 9150485886046581620800) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 138001058676774) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 747682206444732442) (lf 3244337) (lf 3244337))) (node (node (lf 125355869642914) (lf 116555346772008) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 8412697194487219961932) (lf 50032947060803) (lf 50032947060803)) (node (lf 16711983305) (lf 1130512370872401982) (lf 16711983305) (lf 16711983305)) (node (lf 3318163) (lf 8781541988576371720240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 15301640203) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (node (lf 15101206729) (lf 1130507969201946632) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 747672310840082440) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 69823350956087) (lf 116561655005256) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961290) (lf 1130517865612050452) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326211) (lf 101164465717260) (lf 3326211) (lf 3326211))) (node (node (lf 253979) (lf 94566456066088) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 9150566950839874437184) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1103478677137915946) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 855785095276511268) (lf 3277119) (lf 3277119))) (node (node (lf 127005875298467) (lf 136347898544168) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 1117004866230616140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1103503967650562116) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 130854232637528) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155211) (lf 1008916277022687304) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 8265042165009354391606) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 1130484879725854732) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 855758701897170952) (lf 25233924214) (lf 25233924214))) (node (node (lf 204821) (lf 9150449835259330035736) (lf 204821) (lf 204821)) (node (lf 106115691421881) (lf 119860995244116) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321749) (lf 1130517866014703642) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383))) (node (node (lf 794689) (lf 15033172008) (lf 794689) (lf 794689)) (node (lf 12027736546106338197510) (lf 8265060189303468556360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 138001058758704) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 792724799788285990) (lf 3457353) (lf 3457353))) (node (node (lf 10994736874783114616842) (lf 125355869110316) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121509793849485) (lf 1035944470984310868) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076833839) (lf 1130525565817438282) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473785) (lf 8781560015069509140550) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 8781650087062056714310) (lf 286725)) (node (lf 94569476931722) (lf 8412580083304722071596) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 1008926170412744794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538449985582) (lf 1130525566220091472) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5167751181) (lf 1117004867103031372) (lf 5167751181) (lf 5167751181)) (node (lf 864788446912544912) (lf 900819989488533558) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076821) (lf 1130493675819008012) (lf 51133264076821) (lf 51133264076821)) (node (lf 1040507) (lf 8781532959386884407304) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235077) (lf 8265042148516679974936) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557171377) (lf 136353669906516) (lf 106115557171377) (lf 106115557171377)) (node (lf 761933) (lf 1130494776941264932) (lf 761933) (lf 761933)) (node (lf 3326223) (lf 828755799856988180) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1032232) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 8043735289215570313288) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 1130512369932877872) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 936849888703545382) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 94560953106443) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 9150503889449974857772) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 9150621011627589025888) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 7674476113383164837896) (lf 1007735) (lf 1007735))) (node (node (lf 1433745) (lf 774702701744554008) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 8486484158687564480566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728711) (lf 1103496267310956556) (lf 1728711) (lf 1728711)) (node (lf 2007261) (lf 7231790286609372577804) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 8412697165899917639704) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 15435907174) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 134701180977188) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 882786896731209748) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 954875276826345512) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1117002666804592712) (lf 13490512069) (lf 13490512069)) (node (lf 135805726941383) (lf 134703731900490) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 891813892698193962) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 12885426183) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 1026915280154820652) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 1103472077786349576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056439) (lf 6272631650169745866760) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210304249880) (lf 138001058529300) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105569) (lf 828752500785184780) (lf 2105569) (lf 2105569))) (node (node (lf 981871590588432522) (lf 11543085096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 8486421113790339317824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668572) (lf 1130512369261789222) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391797) (lf 101165405241370) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 119853881704488) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8412724216084984234060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173323) (lf 1103503967247908926) (lf 59930565173323) (lf 59930565173323)) (node (lf 3375461) (lf 909834889216999492) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014209030) (lf 1138794) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 10201415704) (lf 1220755) (lf 1220755)) (node (lf 106115691372719) (lf 13422641224) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 1130534358286712852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 1008906378532012072) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 9150593972437638709312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531981545509) (lf 1103489672254357546) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652258) (lf 8264961094718503436332) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 981901275455766612) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1103496271203270726) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 8191246185913173721150) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9150612001129799385178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 138003608223832) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774698310208405636) (lf 1035947770391609434) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 417811) (lf 8412634131997808754742) (lf 417811) (lf 417811)) (node (lf 12544182333624451366932) (lf 1130496974353940492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007725) (lf 8191246156226359771144) (lf 1007725) (lf 1007725))) (node (node (lf 954846693886673028) (lf 7822338305145354944536) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1153027620231151800) (lf 126458467762266) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305045) (lf 1130500274499485732) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 7674638249566820237332) (lf 3293467) (lf 3293467))) (node (node (lf 3422904355) (lf 1008911876090232872) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 954873080621727816) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 1130517867491098672) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178833) (lf 7305793449980110340134) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 116553870016523) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 8412670155297269645356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1117015861346893920) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 6493920521460625080328) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 954846689523728408) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 8486511180285328752694) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023623) (lf 1130525561656688652) (lf 2023623) (lf 2023623)) (node (lf 1810621) (lf 666609716570521612) (lf 1810621) (lf 1810621))) (node (node (lf 5972893705) (lf 8412724187497681911832) (lf 5972893705) (lf 5972893705)) (node (lf 15235342531) (lf 1032298) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 1130534359360454692) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 909808494495481876) (lf 3244331) (lf 3244331))) (node (node (lf 6778331173) (lf 112157300195368) (lf 6778331173) (lf 6778331173)) (node (lf 13490512009) (lf 8265096220299510841420) (lf 13490512009) (lf 13490512009)) (node (lf 16711999717) (lf 16443179096) (lf 16711999717) (lf 16711999717)) (node (lf 3277145) (lf 909828291610361904) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 14227767303) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 1103475376321282056) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 7305649318299359805448) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 8043600154838469885976) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 123158187999296) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189211) (lf 882786899080019988) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 765688908372852748) (lf 3187075) (lf 3187075))) (node (node (lf 221205) (lf 954857684640038952) (lf 221205) (lf 221205)) (node (lf 125907840311491) (lf 8412670166292385923136) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1130517866820010022) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 56628540137507) (lf 1035951066443415592) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 1008918475173527628) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1130512371275055172) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 936857586492899398) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576452) (lf 1138814) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681343016) (lf 7822284278442500816950) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 134699301928968) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 891813890416492552) (lf 2040055) (lf 2040055))) (node (node (lf 1269907) (lf 7527136356769936703512) (lf 1269907) (lf 1269907)) (node (lf 105565935550622) (lf 119860458373196) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224362949183415074970) (lf 1130496975293464602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 7231817312605183361044) (lf 3260681) (lf 3260681))) (node (node (lf 1564831) (lf 1116992771199516712) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 1103496269324222506) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342661) (lf 891802892078989348) (lf 3342661) (lf 3342661))) (node (node (lf 26940786647049) (lf 819749698637578284) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 1008922873220038740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941677) (lf 1103503967784779846) (lf 1941677) (lf 1941677)) (node (lf 3359091) (lf 891820484265033796) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 9150485875051465343020) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 1035947769519194202) (lf 5436465223) (lf 5436465223)) (node (lf 1941713) (lf 5460866824533992112136) (lf 1941713) (lf 1941713))) (node (node (lf 918828891447050372) (lf 123153758814219) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 20669939748) (lf 8265096208204882935862) (lf 20669939748) (lf 20669939748)) (node (lf 121510330671253) (lf 138001058463756) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 8781587002582412951560) (lf 2056429) (lf 2056429))) (node (node (lf 1253523) (lf 9150503878454858579992) (lf 1253523) (lf 1253523)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 936849887495585812) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 1116998268757737512) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1008916274808094792) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 1130525564072607792) (lf 15504007335) (lf 15504007335)) (node (lf 3293521) (lf 7674737338654227218470) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483134469) (lf 9329000488) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 954857687458938924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 125352782151780) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 927837191354318986) (lf 1116976278524985368) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819308727) (lf 8486529194683838267446) (lf 12819308727) (lf 12819308727)) (node (lf 53332287332377) (lf 1103472078591655956) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 6125012663782550487052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393353) (lf 1008889887871205400) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 1130500274633703462) (lf 6510338137) (lf 6510338137)) (node (lf 3457325) (lf 7305649328194964455450) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 1008922871206674472) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399305) (lf 9150539935839179931724) (lf 14027399305) (lf 14027399305)) (node (lf 16711999689) (lf 134706147819630) (lf 16711999689) (lf 16711999689)) (node (lf 3162463) (lf 7453376415266868084784) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 134702523547656) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 7231871349203642138632) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 105563317338136) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 136352327729216) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 1103492969312894996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 891813890684928012) (lf 3260675) (lf 3260675))) (node (node (lf 761877) (lf 1035922479140667432) (lf 761877) (lf 761877)) (node (lf 125908377215173) (lf 8265123235300205346880) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 1130525563401519142) (lf 7181492323) (lf 7181492323)) (node (lf 3473719) (lf 828759099465662500) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952419553286) (lf 125352782102568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 1035940072937799756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261412394) (lf 1130517868833275972) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 936859785516154954) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 918844284475113544) (lf 221195) (lf 221195)) (node (lf 11215908654132547092496) (lf 7527172402059630149686) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1794259) (lf 1103512759717183496) (lf 1794259) (lf 1794259)) (node (lf 2023607) (lf 1071957875511640072) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 8412580072309605793816) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 13691076684) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 1130511268944838682) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 532505) (lf 13690830888) (lf 532505) (lf 532505)) (node (lf 98531217785703672605851654) (lf 1116998269160849472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789605) (lf 1103512761998884906) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 828755801064947750) (lf 3260743) (lf 3260743))) (node (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1026937271729553492) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1130517869235929162) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 7674755370644922777670) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 8265060173910305767468) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1026943867457142880) (lf 6375989323) (lf 6375989323)) (node (lf 2105521) (lf 6272523563778688778248) (lf 2105521) (lf 2105521))) (node (node (lf 647199) (lf 126452293746699) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1103490769752735756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105581) (lf 6272559594774731063308) (lf 2105581) (lf 2105581))) (node (node (lf 12282224787) (lf 8486457120597125791768) (lf 12282224787) (lf 12282224787)) (node (lf 5033746499) (lf 15033417824) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664121374) (lf 1103492970386636836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 8191210134026410508308) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 1008916274136809512) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 9150611991234194735176) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 138001461477438) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 936839987864404006) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 6125012661583527231496) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 7822194189957278826520) (lf 3288473613) (lf 3288473613)) (node (lf 12282388647) (lf 1035927978309894198) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769417) (lf 1130496974890811412) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 7305604284502109274124) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6107160603) (lf 1035911485635477528) (lf 6107160603) (lf 6107160603)) (node (lf 55531042054213) (lf 900825487046672448) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 1103486373450989606) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260721) (lf 7305703371390492999706) (lf 3260721) (lf 3260721))) (node (node (lf 1026915284114751620) (lf 1117009263874179112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 8486484170782192386124) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040009) (lf 1130514569895690302) (lf 2040009) (lf 2040009)) (node (lf 3342687) (lf 882809992917844030) (lf 3342687) (lf 3342687)))) (node (node (node (lf 40134926082057) (lf 15435874315) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 1103489669972656136) (lf 14027399313) (lf 14027399313)) (node (lf 2007269) (lf 6494019600652427411464) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956063) (lf 119860189937736) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608357357961242) (lf 134700107235348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 516127) (lf 12214255656) (lf 516127) (lf 516127)) (node (lf 125907840311429) (lf 981890280339488832) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935))) (node (node (lf 100067236438178) (lf 7379517379178834346028) (lf 100067236438178) (lf 100067236438178)) (node (lf 1679437) (lf 8265123246295321624660) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 1130525565414785092) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 7305793463174249873470) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1269899) (lf 109960491941960) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8412616117599299239990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1103466580496564236) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 7305793433487435923464) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704458261) (lf 864774699795087384) (lf 5704458261) (lf 5704458261)) (node (lf 106115691421873) (lf 123159530176596) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321741) (lf 137999044771866) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 738671708655091732) (lf 3211535) (lf 3211535))) (node (node (lf 4362280977) (lf 15301640232) (lf 4362280977) (lf 4362280977)) (node (lf 113812943986883) (lf 8486421118188385828936) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003074083391570215076) (lf 1103486374122078256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 855785095410728998) (lf 3162443) (lf 3162443))) (node (node (lf 10994736874783047434250) (lf 11543593004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306155323589) (lf 1117009263874359380) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324303) (lf 1103512764146368586) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 936857580050448454) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 8191291228506517274698) (lf 548869)) (node (lf 95668988559498) (lf 864785693569187884) (lf 95668988559498) (lf 95668988559498)) (node (lf 8117504253868195217548) (lf 1008926171754922074) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538181550126) (lf 1103512764549021776) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 1117009265149542484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1103473177566429196) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 7453376393276635529224) (lf 1007723) (lf 1007723))) (node (node (lf 83572884127876) (lf 900803495471939608) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197695665) (lf 14228111444) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305051) (lf 1103475378200330276) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 7010528441314304147476) (lf 3490073) (lf 3490073))) (node (node (lf 2885984291) (lf 918839882200645672) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 8265096218100487585864) (lf 15503843527) (lf 15503843527)) (node (lf 65427854647335) (lf 1103492971191943216) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391821) (lf 101166210547750) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 918828890439909420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1035951068054077536) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 5682263782215928414216) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 10200875032) (lf 1695889) (lf 1695889)) (node (lf 1396180759832092722) (lf 981884781439172662) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16577716423) (lf 1130517865075179532) (lf 16577716423) (lf 16577716423)) (node (lf 2007229) (lf 7305577262904345001996) (lf 2007229) (lf 2007229))) (node (node (lf 1677893641) (lf 981868288764755992) (lf 1677893641) (lf 1677893641)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 1103503965503078436) (lf 15101321423) (lf 15101321423)) (node (lf 3457321) (lf 7674737328758622568468) (lf 3457321) (lf 3457321))) (node (node (lf 6778298403) (lf 981896874993221672) (lf 6778298403) (lf 6778298403)) (node (lf 110514274869385) (lf 109959619362888) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 7453376411968333201450) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 1130493675550572552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 401425) (lf 7379517368183718068248) (lf 401425) (lf 401425)) (node (lf 136901614297241) (lf 112163071557696) (lf 136901614297241) (lf 136901614297241)) (node (lf 12691900407449987383320) (lf 1103486372243030036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105537) (lf 738667310608580620) (lf 2105537) (lf 2105537))) (node (node (lf 119857371897994) (lf 864785690750451752) (lf 119857371897994) (lf 119857371897994)) (node (lf 112713432342723) (lf 918839884214009920) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942032) (lf 1103492970520854566) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 855768597501820954) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 1117012562409111592) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918090) (lf 8486511192379956658252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 1130525565012131902) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 936856486981271620) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187435657) (lf 16643981323) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416622121) (lf 12214845494) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 1130514566271811592) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 792708307113869320) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 136352864600136) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029675210) (lf 1103472078994309146) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 1026920777309929512) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 1008911878103760960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162274341) (lf 1130511270018580522) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178821) (lf 882795692824231972) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 8412724220483030745172) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130517868967493702) (lf 7315497005) (lf 7315497005)) (node (lf 3309935) (lf 8781541996272953114686) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 59926672416811) (lf 8265042159511796252716) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898083468) (lf 1026940570264436826) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958097) (lf 134706147213400) (lf 1958097) (lf 1958097))) (node (node (lf 918813498284261508) (lf 119856096428122) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388643) (lf 918834386655871030) (lf 12282388643) (lf 12282388643)) (node (lf 12544200348022960848916) (lf 1103478675124649996) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 893021) (lf 8781541966586139164680) (lf 893021) (lf 893021))) (node (node (lf 116558232961156) (lf 8265060162915189489688) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231151792) (lf 14630600794) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305037) (lf 134702523777060) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 792714904183635988) (lf 3391773) (lf 3391773))) (node (node (lf 6644129827) (lf 1026926274868150312) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964805) (lf 981894677043822664) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012120989734) (lf 134701986283568) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211601) (lf 7674728331454972461094) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 125353654517800) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 8486457131592242069548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 828743704423596040) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 1008889885857480728) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 1008906379203444790) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104774) (lf 1103512759985618956) (lf 135254830104774) (lf 135254830104774)) (node (lf 9445858999802391134396) (lf 8191020978444014092300) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1261056275853246472) (lf 8486511163792654336024) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14161633475) (lf 16644030584) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 1103475378334548006) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 6125057707475405668378) (lf 3260715) (lf 3260715))) (node (node (lf 6778363941) (lf 1117004865827602472) (lf 6778363941) (lf 6778363941)) (node (lf 14027399365) (lf 8412670172889455689804) (lf 14027399365) (lf 14027399365)) (node (lf 15504023753) (lf 16845832280) (lf 15504023753) (lf 15504023753)) (node (lf 3359067) (lf 1071957878195994672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 14227767307) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 94566456573996) (lf 11879702699) (lf 11879702699)) (node (lf 15101206735) (lf 1130496974085505032) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 7674584199774221926408) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 8412535036313332006936) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 125357211287616) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398278219) (lf 1130511268542185492) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195139) (lf 792710506137124876) (lf 3195139) (lf 3195139))) (node (node (lf 221197) (lf 981879282806915112) (lf 221197) (lf 221197)) (node (lf 125908377182403) (lf 954868681233039424) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 134701315194918) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 123152416636968) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 1026932872340865100) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 1103492972534120516) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539301) (lf 108863999901766) (lf 3539301) (lf 3539301)))) (node (node (node (lf 109961364447364) (lf 981890277923356679) (lf 109961364447364) (lf 109961364447364)) (node (lf 11215841098488869093392) (lf 8412580088802280210486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 137997836812296) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 909828288926007304) (lf 16712130743) (lf 16712130743))) (node (node (lf 1466515) (lf 7822284261949826400280) (lf 1466515) (lf 1466515)) (node (lf 105565935485086) (lf 123158993305676) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956382669815962) (lf 1130500273828397082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 1826975) (lf 100064014286888) (lf 1826975) (lf 1826975)) (node (lf 56629748359235) (lf 1026926276613275712) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134568224772871192612) (lf 1130517867088445482) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162439) (lf 8191246171619522560036) (lf 3162439) (lf 3162439))) (node (node (lf 1333091880732508196) (lf 105564659515436) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114897932) (lf 8486529211176512684116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 1130525565549002822) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 8191246189211708604484) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 900814491930394668) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 1117012562409242714) (lf 6376005711) (lf 6376005711)) (node (lf 1941681) (lf 5682227753418909384712) (lf 1941681) (lf 1941681))) (node (node (lf 253969) (lf 125351439925259) (lf 253969) (lf 253969)) (node (lf 20669939732) (lf 8412670160794827784246) (lf 20669939732) (lf 20669939732)) (node (lf 1098999269653364932) (lf 1130507969470382092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056413) (lf 5682263784414951669772) (lf 2056413) (lf 2056413))) (node (node (lf 12282224793) (lf 8043735262827291246616) (lf 12282224793) (lf 12282224793)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 101165002588180) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 105561572507688) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 9150593976835685220424) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1103512762401538096) (lf 16577847527) (lf 16577847527)) (node (lf 3342673) (lf 891803991590617126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 136347495235595) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 8265123224305089069100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 126452293779558) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7674512142180183867400) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 1026920777712959542) (lf 12416639143) (lf 12416639143)) (node (lf 66526426865737) (lf 1130493676355878932) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 828747003226963980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 8486529178191163850776) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530236715075) (lf 8486403099391829803072) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338129) (lf 134702523793446) (lf 6510338129) (lf 6510338129)) (node (lf 3178801) (lf 738675007189975066) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 954875279644983372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2040037) (lf 138004682702958) (lf 2040037) (lf 2040037)) (node (lf 3244383) (lf 891809489148756016) (lf 3244383) (lf 3244383)))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 138001058430984) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 109961363914776) (lf 14027202705) (lf 14027202705)) (node (lf 12886450348) (lf 12885934144) (lf 12886450348) (lf 12886450348)) (node (lf 52232909840411) (lf 1130514567077117972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 909828289194442764) (lf 3293443) (lf 3293443))) (node (node (lf 1279072873453092876) (lf 94565113888808) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853765) (lf 8412697187890150195264) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1103512761730449446) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 7305703376888051138596) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 136347495776296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300426) (lf 1117004865827848268) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288167125515646877738) (lf 134703328460868) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 111063023157322) (lf 3359083) (lf 3359083)))) (node (node (node (lf 352267) (lf 1008916274136809479) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 7822320307239519846454) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 7231979435594699227144) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 8486367048604578218008) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 136353133035596) (lf 4362592305) (lf 4362592305)) (node (lf 6241869901) (lf 1130512368456482842) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 794649) (lf 14227767336) (lf 794649) (lf 794649)) (node (lf 12027736542807803314182) (lf 7822338331533634011208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 125909316706469) (lf 1130534359763107882) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 828759099599880230) (lf 3293511) (lf 3293511))) (node (node (lf 10994466657705893576714) (lf 119858310889516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 1035944469642133588) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324327) (lf 134703731114058) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424633) (lf 909835982286176326) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335435) (lf 900803497686532120) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8412634126500250615852) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 1712305) (lf 6493884492663606050824) (lf 1712305) (lf 1712305))) (node (node (lf 81605370723245044590002182) (lf 136348770959466) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 954863185017077814) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653250196) (lf 1130512367516958732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105565) (lf 6493920523659648335884) (lf 2105565) (lf 2105565))) (node (node (lf 1499283) (lf 954846691000483864) (lf 1499283) (lf 1499283)) (node (lf 5570617411) (lf 15301689444) (lf 5570617411) (lf 5570617411)) (node (lf 12913288357932668928030) (lf 1130514568150859812) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 1026930672914726952) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1026930674659786824) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 134703329247300) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 828759099868315690) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 1008900881645305900) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 1103463281693196296) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 6493947543058389352456) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 8264916047727113371672) (lf 5435957261) (lf 5435957261)) (node (lf 12819292327) (lf 1116992771199942710) (lf 12819292327) (lf 12819292327)) (node (lf 53332287234073) (lf 1103478675661520916) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105593) (lf 7674539165976971395084) (lf 2105593) (lf 2105593))) (node (node (lf 6107127827) (lf 1116976278525526040) (lf 6107127827) (lf 6107127827)) (node (lf 55530236715013) (lf 7822338327135587500096) (lf 55530236715013) (lf 55530236715013)) (node (lf 141302345490641) (lf 1130507971215212582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 792718202718519322) (lf 3309873) (lf 3309873))) (node (node (lf 125355399856260) (lf 116556688949288) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 981896876067078220) (lf 58829979639883) (lf 58829979639883)) (node (lf 136354878750920) (lf 1130517868430622782) (lf 136354878750920) (lf 136354878750920)) (node (lf 3440993) (lf 909831590682116158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 15436177510) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 1130511267736879112) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 828755799051681800) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (node (lf 11732417495893667069982) (lf 123158724870216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608357357895706) (lf 137998642118676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 7453376395475658784780) (lf 3449251) (lf 3449251))) (node (node (lf 778271) (lf 918834384642424872) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 936849888569327652) (lf 3375425) (lf 3375425))) (node (node (lf 126455515504802) (lf 7527091331768779194412) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 8412697198885266473044) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1103512763743715396) (lf 7315742797) (lf 7315742797)) (node (lf 3506539) (lf 882809986475393086) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1400971) (lf 981896878281670732) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 8486403093894271664182) (lf 12953460909) (lf 12953460909)) (node (lf 51132995625029) (lf 1130488178260787212) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924184) (lf 7674728314962298044424) (lf 25233924184) (lf 25233924184))) (node (node (lf 5704458261) (lf 7527172385566955733016) (lf 5704458261) (lf 5704458261)) (node (lf 106115691389105) (lf 125358553464916) (lf 106115691389105) (lf 106115691389105)) (node (lf 794717) (lf 1130525562596212762) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 8781388850795878055956) (lf 3244303) (lf 3244303))) (node (node (lf 6510092313) (lf 15435874344) (lf 6510092313) (lf 6510092313)) (node (lf 13490512067) (lf 918844282260521032) (lf 13490512067) (lf 13490512067)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211))) (node (node (lf 96218878664867) (lf 136350985551916) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724033677) (lf 116556689129556) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 1130534361910591562) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539321) (lf 8191291226307494019142) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p38818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2e3f2870a92ff26142fb897e92ab255c4ad85f712a916b634c86950b5a440c03d9099216e0974889822f222b06641035113a16e43e46db511187460d92887c57f06f543e617f82b305d542de84c8d2d220643e46ac90b703d231dc6db803f219b04d403450b7a19a42da886c29d05ea442286ed05d04d542de84c8d2d1ab2061402b910300f643e42d690b71b32094c10f8d7700ee090c88690dd05e60a740e8871f0fe21bfc05a8411013d43762d69103043e35dc121807700ae05c470990bb013e1bfc369871f21960a7486e510d8b5a440c85b8d99043e42643268651034601ec87c80c1019231dc704803f02da443286ed0dd05d54436129864f0c9a0bcc05a842708520ec403483330226415285bd0991a5a35640c2910300f616b410486990d2a09941178259040e008c8748d0100ea42dc063909aa16f0964881807b21f2104485d80b502e2384a84dc23d00ae027c86386ff05ea1b4c175871f053a074284cc16d220616b411386990d26426412e82f305de0acc1895099a20616b41138d99216e31dc06182211aee35640c4909b047601dc104909905d60bd413587370d9a1ca40fb510ba1c21c6a85bd103219e340402490f9216d426e8678d01220616b41138d99009243e484d8d5903d631dc85bcdb700d204dc85b509b84ba064484d81dca21309ac82e81d0a20f200438d51039962441c0b49102a20f16b4880825321ba0bba882c8030e11440e0a78d00a2031a6434a90ff846608dc03f825921f543e62d686990d2a028405180a505de09f487c823321fb08dc87dc193040d43e62d680a3014a0bbc13e8d9905ea42d405380a104121a64349868b0112034406683d71c120c4c63b8dff219a0acc02a80791ab208f40f590c0a1ef20043b750f5882a01640b190f3813e1bfc878c6d30ee60dca877c09f0e1243b640186fc8b5b16b46db50ab8d321a4c85550e7a1861c4a85fd0bf029e01ec65845ada1ce16b46cc82ff05de43ae05182848b5b070c6bb85ad041634b41068cb1009201ec04682b5216943a60b4909ea1cf16b40e18d77014a02ac1298d99041608346968cb121cb012404650e3826e01a2870c8010dcd16b68718db705fe36640b689450b5a06ec69681e71ab2438415982f2a1c705b417790e1928a16b412e82531ab236640f381bb1a59437e40a87eca1bb0bfc6db41c380fe070a86dc0c91c1143661fa83d6a093020482450d78db21c8a86ac81721a720243ec50d18e46027c36c87028387096410141bb837600640e150cf8d164322866c1590d16056c68090c980fa4322865c18903a14326076814aa18f09ac862c09f0e6e430e40086faa1831a2c065826b0e6e1b3437d809f0826105485350bf829a053c6728cb1217b011c04650bb8d16108420e90a79be241946ff45ad8b5a426485a868305b242ec12e82531ab236648538959202a256a853c1eb18ee429c2dc806ca177426485cc16d05e542de0a68ce4a16b028c05282f2a1670974858c19103b916b684c82eb0b5a42c400c90a703c231dc6ac8db705920bfc7088d99025a07ac45250b18b76426417590b31b6e0b2417f8e11037236640c890b100de35640f58c76a1670bac6968db705920bfc7088d99216207b40378c76a1632294037812d18ed42be12e90ad8322077a855c0a501a642a618982eea14f1a54326863d008601142be508d8cc2423435c50a58036009c0dc50a3808a0ec2850c0cd00d91b9640986e5100b2014348509f8d16427603e814aa02b198480a509b856636da84cc2b51b6d0bb6330867a85d70bb405782eaa12f098430680b105dd41e627a90788eaf197c1a88511092d1b8e3718756a12b197c34046e18336067432c467d89161e9433e86e10ff942368468812a127198484050918fea423e40487448dbf1fdc36f876105f1423637287f30cf9422e21e8622a11303dc14b42c58cde196c36182c50d01421e330867ca10b413401450838cd21aea3a7c8150e9d420634286baa09f204c40a87428e8f0a5c348904f0e8d41fe23a865f0a12126483ec0f720f70a2414b507988ca122a83bc28903960a9283ac4590c451e863fc87a08e0f1b8438347af902a1eba839c7f90e8d41c6141827b016941be01180250ac11efe29d87f70ff21efa836c66905b60a92835c017004a0d8a834c0d300d1419e16a89f2a06b0ca481a5065810210bc19483daa0c703940835061820e008c0df505f84de417638d88010e6d416e05180a70a5d416616a86aea0af19c41c4459d8712164c2ce8658a0ab02b401450538ae2414634887c9209f1fe4405504d832a065c32c504b810231cc824c43107b5411e21c80b4a08b143c2055043882611123dac8010f694106287840ea07f0ed4036503d81a601b281dc3b300d940e63b7903790021e3281ac081085e0f4a29fc53f0a7a1aba819cc6709ae31ca814c081064640a2818c429074640be1908388876303541d8806ca05b10ac297502b81aa0ec4035502987e2109c1e9502789ee1a241de85df204b136c34887af20472054402502184b6080a2eac6890bbe0ef42ea501f8cf615ac80ec7f50f8f20243e347358d221cd43f5880ca037193c32085f32033143c35750178d1213dc1de84e0a02b19ec35c90138fe6404640a8812828b03d40a2500f8cca19f2239c47108e600a2806c62b052907960cc825703c9) (ReplayFast.packedGroup 6 0x39409991d799d2013408351d5828e0adc67851d38a72111a8e8c0cf044e0a128e6d1d119de03dc678814712aa473c67482b7239a33c44c08ceb03d204d462151d18d2e03dc0a391cd19e20b0c31e864f0932474417b82b519e547460808b4ea39f01ec067822721c91b7636e8796a39b03dc34b863d0c9e12648e351cb8332095c10351c98fea0bb28e3c0fb0202247a8e2c39119e9470e3dd86d6a38309440ee51bf8cf646f634887f51012201a393c7eb0e4d46ee32291b98c9e12ba874c7e50e01438e8b88296828f051c8d28ad305b21a2c5968b0f2126438c0729115024605bc67f86b50a2e34048748b18a22b1a6434981330619438e84990e2a1d31a6434b8693061e184c2a3482584a242c20a3d1ab13022194412814721c71a5c31e864f1966040424c8b02904b1a6434a90e919e246dc67790e319d206a40f3882519d608bc12e9114a1c743a48db8cef216a42cc0268ceb03d6438c62151b785fe0baa8dac54b0a5d46ce2d081e28f6320243d841478d16051a3fbc7f90fed46c6381809ea35f116c2a5414782d2051a8d6d09319e11e7e404879ea357424c67951a9840e358a8d2d1a51659469e17f8cf0a34b0b6c53151a388ae188a8d0d0cb05b609ca8cfcdbd083e37228cec16905e5424e0b390ce902720544099092a15342a44a2519b99da173467c50a984ca42a489588251a76079c0f58d1118ae466c855c0a32155466e13286930d2a44d431150a9904a099434c869304c205b48545199a066310a8cbc23b047a34c2412c265104a45f28c8c041232146160b69184a327033488950e981ce43a285ec0a3015242f24aac95518f6053463f495582a6053c659482592aa20948c985f505b227fc34190151401464e16482c705d52096412895504c2464400b9126a32301a403780a70b661832412c825002e449c4aa8261232120964aa8261104a46460b682f305860bba412c825224f05b48c9505f8c1a1044890482592aa09840639191047a071402b81c30d16008c00e8025104a028c058860d07b615fc0b4808d223a06e487091270d16253c4ab90c5077e417a412c025003a008c4aa8261018e464411e81c500ae070c34582ef05ea06e4870894f12ae20948638411077e18341ed857f20be35aa8c8c95504c205648c2c2b505e525568c2919112a946562138622a32305648c88017026a464e15a8122a32304d415a90b500d125564fe85ad038646148c785cd02b2433c0ad81c50d1619343228c4319f207ac83285a912a9463e0ac815b219e33b28c2c265230945be0fc90ed813e43b4395472990021ca266fccdf22de3232845c6950d26422a8c6c0cd00d1462e06a83b500e1462634590651bea03541d58070a30f108c20f8419082245d48ab8ca31bea0eac850c03f214146162d685f922f91b4e3458d6b20ca35a2366c0570482027c37f86d30e3e1bec36687372309426e03f82590406081c104818321354616865829d05d60bd41395183831216140eb5181a246432a8b6c7f10e3d43860f381eb188d337e109820d1a1117e60b682b505d642d417982f5015602cc12c80c7219e44742fc8ced19be048c0728cbd829a32f266fd0cf19da049409a8133189e32f466f916d19af1c54459c7f10dd517e68678cd71166049409a8133188617e465990e122d922ce867868b0246005c01280e500d20f6c6598c4319f207ac09385cd1165335e34591810246005c01280e500d20f6c0a68c4119ae07ac2e68980a303049409a81330bf21b343898cdf8d1606040a6853119be14bc29a8ce28bf3015c12086fb0e36027c20f842322fe07ac8a485f90bfe27628bfc68b18ce4194631516d80ae07ac8b6517da25605b486782b519d645fc091813322f945fe8678ceb01ca45f60a68cbaa2f717346a451798d16107c2118d4920ca351288dc0c3017a446c86c8c3ca2ef02c417951758d16020483283d7193e0fd46f35173852a45c6848867aa2df082c642516d805e017a3a2c745052945ae6a485851bc544c689880868deb200c37a50c5a18a09ba8b4c29d2195408e3458ceb19f216148328cf68dcb18e434890230fd91aee37286baa2cf1b9484951659bce12a47025163993e12a465650df8ad618e486f87c4a2c3200c3955123a2461c7a8afc0572291417e6a48c672292030c82f515d8df62004379515b80960242889c07b2225456601686d900c6074c37380110d9a1dbc1ba50d9884e43628abc41f0846378a88fc7790dbb027c36e87048db31c6c39186cd0db21b9c3bb911ea2ab1bfc04f5153813e1bec37f86cd0da61b9c3b9911fa23e018a8a8c317013e0dd437f914f8fe21dca8a6c7230f761dda8a5c05700b235128a4c18903a5451e6c291458b0a451286cc07b0d1643628a2c31d06f5450e0118206a283015c0e890cb0306357412c8206a27f1a2c20f8423227b36248328d84a277173418e84d7079144e68328deea25744ac34c869306260afc175513799ee419467c5135808640fa899c0cb08324482898c6f5225f200c39c512d8102109c05a512b84ba0acc85c5129829e3242893cc8d224b053c67651238fe21bfa890c09f0e0609c439fc6d90e7d447e0038374a23b01d403b8ceca237032c0618c6aa2330afc179511780f642f2889c03f0119440e03d814d011a011c65b50c380be42de04f90c30dcd426612e82b303b9)) (q (ReplayFast.packedGroup 6 0xadc6ce5255a41621ca923cd9d24270adc90951ffa43e08fc6b151a9813e431437d88010e6e48546b1820b1a2921ce34c86970d2605bc0b68873235234fc6aa91ff061e34d417b860f0a8e353429b8acca3ff184443951a9815e21cc0b780a900aa46a48ff80c124aa18446ca82f72476060c0c49246a4ab47fc439816f03d618446ca5247840e35ca8ffd247016202bc439860d0afe424c0ac80a900aa1a2c92a91ff018244dc9248207004e060c1ed90d100f233e2924d11d19da062486851378d1610742109136a3ff030403a92552352491c439815900aa18449319249013e0bdc8ff5263816202bc30680a9083a108492f82f72476060c0c482070da5497e2cc8d84a4ab21cc0f586110182183c92484171b1949268498873249e01d4923815900aa1b74924524f8c2233ba924c0b1015e21cc30686110b32183c6c28d8d0a6e0e5422351a9a48e02c405788730c1a15fc0b6816f02b201548d591a91b8e01d4060924921a207ac3088d7ea4931a2c20e84211b7a41946dd5247815e05b49238249047a090c8d58d6324aa35fa923c0af02da424c6758d3f048a08fc6988d3523da477a439c16d10e648f691e824b049a34fa91ecd5904923722439c0c102de424c0ac80af015201544398d591a02384c85d8075013e1bec40086e7247a35dc10381931a5a48b40968e10a47b424c680807502b2015485d809f0dfa200c39580a3031248460fb8209217d21ce060816f0d1621cc6aa9211083e108c89cd1391bf5484691e8d730312424c67f807502b202c405480550d16027c37e86ff10061fc4395877303fa17346fd906507b637bc18a83230b0a48446ee523da12633fc03a8159016202bc05480550d16081c013818303260f6c6948dfb03d200c420f90d1013e15fc2c286fb1bde200491c4873818205b40ac80550d321a2c3498425249e0c3c923887300ea027c37f87f10ee6492491e8d3f1a9234d435a925ea4c30bdc5ae523d815e498491e81eb03d23432930c6930d3205b418780af01521a2c0c181852352081c68686b51ad6497e17b84d716b948f6212815900aa01d404f86ff0fe21c7c37d88010e6e1a4c34c816d061e074414e923d015e02a46b18d7f04064976104826ea47b1ad491e82f724ae481291ec075084a1a2c5ae923d24af135c6c448738d261a640b6830f084a424c0ac8ceb19e633bc35a81eb05ee21cc91e524782da493c212909302b201dc9238ceb19e633bc0f582f72479493e21280c12126056405880a900aa1a2c9278cb319d6495c88e8ced2336027c2e6906507b61bfc8118cf7062a0c8c3f88cf50ee6484292bd09302b202c405780a900aa081c8f69099004e060c63f8ce900e600b40f4809f21a21bec2bf8585100233dc91cc6e72471493e21280c102b2015403a809f0dfe1fc43b9924724921c043f287b902da02bc92b86b5249e135c6b5925ba3da49660a78ca2a4af02bc6b19255a3da494e0a78c96a49f0564290524d8d16358c6b586b509ae3052924c0b1015e02a402a868b07720f6c01383150646081c6b38d31249a1b4a923c4250182056402a8075013e1c043f2875b0dfe1fc43b9816d016202a4345924720ca0f6c18a9249064643648ef924f24a3053c64f524f80aa16141ba8391029e326a926c585242149260b786930d2e151c054868b016205b4212815900aa01d404f87010fca1d6c92383d707ba419437d88010f1a492435a82e1249705ec58e52499b7e36ec29b83950881491e0ac868b248a36f426b9240a48b1a2c34186b516260b8c59684d709aa13342e585c31a92490e150829f0dc949062e68b0ea1a343440e941d5a0ba075291fc5cd1ac548f6125805501864802872c20b192e439468a523b847a02c4057860d0afe074c82ed05d04e548e61c4838b00c548de40487ef8fde18e291ac189246708240fb52058d16481416d8b12a4631a2c565522f841242f2916c05503d200c402f522b91661cea8d4c0af0152060c0c491a8a4530e746e15227873e370a912c57f0c19488e0a78c8ca44335dc84c8d2ca43f091411d8d7ea43b02c4057841b083e37bc709921b8b4e183290cc5cd1bf5485e1268d76a42b0bdc1395213815e42c2908c39106e9483e2bf81dea41b14dc223520b816202bc904c59b0c19481e21290baa247448c0ea52058d16296a901c7e50eb5439e04f90e70301480604f91ff8df6200439b8272a3fb0bd48fdc209050947e620e809ea34b469456947318f761cc2686cd0d1aba43ee03f90faa3ef0ad48db5099832642623b5c7f10ed547d60c98232a3e7039489351f1861e0b4a8f7c75d0ef147b603d821f040547ae1ee808ea3d3457404f51e7809208840c981b8a3cb200c8f1c6fd013d40de04f8447206e1bea8f0c07f239532560a791cf1929426603f821b040933060c89098996f00b40178cb718f6473c66051df829e32228eec8b30ded475612982eea39b01dc0fb474590121d128c8c24f040d32ce8498147828e26048ea8cef1966310c0f58cf1056e33aa659d1dd23aa473465986930d2a010403480a501aa464431151dd8236051a8ead1cd1966475402080d323b304c403451d5988647648d391d4a3af09fc0dc51d5a3b24734659911501ca26048ea8ceb03d2475a8edc75d0df147668ec825302da0bba8ecd1cd1966051c4c086510c8a47541608ceb03d2) (q (ReplayFast.packedGroup 6 0x346c6c2927b841642a28c2d1851b6549e66de826124f1116622c80b4a4f346146d3527581a208da937c07f04b6081c013868b08660f6a935c0551bc637d46a48d1f086e031420b824903d218342bf90d0a4af183c21084d700ea063c34b868b0d2a4954040843307ae0f6c01383150646103c041925721ea21cc12d8206a1eb01d4062839521e9495e11c823f016a081c0678d5ca4ab01546b58df5018201fc8e5825b040e0e546a481930492347c917c09f03d200c490cc6ff1166018a8f5d21b1b0a184c6f35115995a43647024ce39962436470448739ae632346b784d721b235aa31ec6131922365486c9256831f03044399093016202bc345863d031e33dc832921b24e9063e0b7818e999337c48ab841924c5063e43991e11992495405780b10c7a42f42d68247031e334e87c8d6099934954439818f0c7a48bc671909323c244740ac8055013e05b438087e50f721bf4401877f0e561c2488e8159014602a43458705197a334c6dd9065029a053c6de8cc9192e173402391eb078d334e3458cd316262c3c83290bf8d6a486265ed0bf0412050400681f68e0b1a2c6b18cbd1ae635dc35a851d02f605dc5ae911512551ac6382809e831b13e434185cd09b20f0459681fb03fa0f14358818ca467384c26b90a6a17b42f412282471b76486c6e450bda3c2358c6b4921b242d338e0b78ce29a13485c6844cd3829a053c6698c9f239e42f49198d1a99c721cc0c7863d19c648be05880af0d1648bc9038def243a440a917d21b0c2637bc20b8de699c721cc8f0863d196e05b489d8245212644740ac80550d16027c37e870110061f94395875b24aa48bc6f78e1320ca05340a78dfb19c632b42e690bd041207ea917d13b048a135c85386b505c21a5c349817b0a8a2c72853c68b214d44ee3458dbb1b8e419426b8dbc996f1b4c26b8d728c7b424c43991e1223a056402a925524d618f46808ced196e091c04f4d099ac6091c6e4463d8c7a49ac92a909310e6478488e815900aa05b48928d631b92091c04f86fd10061dfc684913b1b793426849887323c24474935815900aa18f492a8dc91ac6091c04f80b1015e02a434583db24de0c8c6dc45218d6a148231ec87324aa424c8f0911d24d6056402a9217013e18f465bd26b24aa21cc84980b1015e02a4345927507b649bc1918cf499370f741eb463da12621cc8f0911d24d6056402a9255242e027c37e88030e561c240c780a3015e02a431e8c9b12aa32f48fe8141001a03740fb8ccf0412012c0464c9b8c7a49ec849887323c24474935815900aa495490b809f0dfa200c3958709014602a465b8141029e003c0068c9b03ee08240469279072a329a65bd27b212621cc8f0911d24d6056402a9255242e027c37d88010f1a1b9c0c780a3015235bc1ca814f191a473c023808f1a120f74018844102ee018231ed09310e6478488e926b02b2015492a9217013e1bf4401872b031e099493f814f0c7a00140188cb71a12321491781f68c7b49ec34b86930c7a05bc2a3463d82de18f2919c187246518f692a926b212621cc8f0911d02b2015490b809f24f604fc37e88030e561b3c05880a90d2e18f434586950c9e05340a7928301ca326c9409285092e0d2c1ed80290816060c85e801304120c740fb8d6aa50b0394087528399b6339467185370d6a2c72940c0b1014602a434583d7011e328c26b8cac993721cc8f09255242e49ac0c79093223a056405180af009e011c64691fd193549fe4399093015e06448e781df12aa013493ec5ab037d49ee30f818ea4f3424c43991e1223a49ac0ac805524aa485c04f87010fca1d6c37f87f10ee6063c05180af06ea15fc93bc1e3050a0a7417a82dea3fb015404f87010fca1d6c37f87f10ee61bf4401872b07220c5c1ba857f03be078c0c1829d03ee47f416f527590e6478484992739966466c68052718b9a0f2290bc245242d49be37f87f10ee60c5401380550722483c1ba526d829e32b2935d25506da424c211841522ae3404934ce0921b2499e0a78cb0a06f14dc81b520ba1f236ca85dc8b30f21063e43990bb031e44ac6bf418f90e642ec933913f241636620c6c18f031a179c37243c1848a003c0088141078207f2933d09310e6478488e90bb1aba09140ac8055013e1c043f2875b212642ec677887302b202c405780a924163664933816f1b29499e8f08d5d048a1a2c35a8b1305c6135c14e8d8907b6009c0ee515380aa454a909d11f06f1471618a8323238a0dca881d0651bf542ee849887323c244740ac80af00aa1a643498695217649548958623061e47fc8818209045e08cc0c890d903be16848ab912105ee44928abd1571be2106c6ff510390e64784881812d224a35c44f7820b242544960b78dc6a207424c43991e124ce440c892820d13de053c6795125a12621cc8f09124a4cf015401881ed00be1bac3f8873b04de48541058d62a207424c051926719d2440c642526790e602bc93352478df6027a909c87302de34a49098db293df0bdc4f750bb90e6424c05880af248e105c212841d084244dc85d860d0b4e378c931c14f22e9491e849887323c244740ac80af00aa495489591ff013e1c043f2875b24c607b492382f7224208249338d2d0d6a0b82933c19103be49962d581baa48f491c68a5263813e1bec400873723c246a490a819103ba) (ReplayFast.packedGroup 6 0x8e41078dff240e058c03a80550d6a13541288d890186027c38087e50eb60bdc17044d5841e135c6ff8dd11ad648bc11c920702c601d402a84cd0182027a266c4d71a921ad459685cb0b86133426a81630d061c043f2875b24860b8a6e8c20f240e01d40b1922f0472015426b824f1b12030c04f86fb10021b9c05591cb1a9207ac6ff82591b7a1ad48d992910afe45ac8188dd10066018c1ce8df8a523027c38192898f761f9c303522fa366083c26b8dff099a1354903816300ea063c02a922f1ad6091c94c92891b7a0bcc060809f0dfa1bfc38088030fe21f94395871f0eb60afc94852898d6a21b405a80d725114a668d99245885246ea91ccdff0c9a191494d522f841e135c6ff920702c601d4922922f2471491606180b91b1247b465151b3841e135c6ff920702c601d402a8df5018a46cc11c809f0e021f943ad92991ad649146de825d04a61b366a48d8903d61b32922c6930d2a49141288622a48b135c9228dfea53716a48b58b28a5331a4c34a824f0c4546ce26b8df5018a083c6ff84cd09aa481c0b18075031e01548d992391ad6091c04f86fd0dfe1c0440187f10fca1cac38f875b25224a5494bd1191b794a566ff86b5252737d434b86930a8e14dc58e5291848e063c6a492911b7a0bcc177829d24b54a466a48189048e058c03a86830d6a07dc0fe82e30bc2172c921523980aa01fc8e582071a92009c0c181930496347c04f81e900621bec86888010afe48e48b551b389ae37d4062820f1bfe481c0b18075031e015421d836d245e35ac123809f0dfe1c043f887e50e3e1d6c8d9913b05e60bbc14e925b1a920acc6d3525b80aa432c0f58da705fe36228d9c4d71bfe091c0b186b505c60a748d9924582c6091c922522f815a083c26b8dff240e058c03a818f00aa472c1038d490046060c0c9824b1a3e027c0f480310df61bfc40087f10dce1c7c02f81d121eb049481cc29d0245083e03a818f00aa1a2c87a820f0102419421983d724de0f6c6f783dd1ae60c541918ddd00660e4481c8e0521b232b405c91850472095412f8d951aaa08340c481eb03ee018c459872ca30b10cc22c503980ea01540628415207208e412a825f04c236546aa8dc703d6058490c5039882a0314306857f088640e4946420f8c1e43d46fd84d109b201d402a86831c0a031420991850472095412f826104b636546aa8dc71ae607ac0c48161013e1bf437f88030fe21cac38f90c503fa432c10785cf2485461687a8dfb1c0a104c8c2922f1ae6056c92d528f83d6417292dc60d0afe43d46fd818f2522371c179925b251e4a2e2098055063a4a2a948c60d0afe104c062807500aa091404f86fd0dfe200c3f887090e561dcc1e0928d251f16646f7528d80aa4a2e1ca8374a45f43d470280c500ea063c02a807f2396080c1038d550412064c05a8d29050207a46ca823d027a43128c2d0f51bf6381491791851b8d417682e90caa4ff0bfc6d9525b9bf6104c062807500aa1dcc3f886ff013e090c15f8d54a4af04fc009522fa1ea10dc6f78395014e02b420980c500ea01540b0920f1ae6091404f86fb0dfa2004401878d0e56110c1ee83bd07be0f8c0fd8ddd195a456e104915aa41f01548e582071aaa064c124922f1a5143d6307920f04c208e405980ab09ae1a2c92b913b1b7a36fc1ed831521e9495e907825f04aa08e405980ab099a135426b816300ea0154345925724b641941eb83db07ba0c54191927f1a9a36346f38dd503d6030c21080330722486690c809ea4ff058c03a8055018a105c87a809f1b9a1bec1cd927990021e34221525b80aa1a0c6fa8d891a92031420b818903d6027c86886fb0dfa1bfc40088030fe21cdc395871f04de07f40e885e10aaa490a92bd20f04b6135c0b19256a41f183c907818f0d2e1a2c349869524b64a2c3069279010241941eb83db004e006c19180b5081e022406785470b5616cc0de927f251a0e541c88dd4a51b2ba428b8adea4f3483c26b9278a517483c26b843324f1496e26b816300ea063c345925b0c1a4a2c040926f07b635bc6b186d3062a0bbc83890f51aba166c8cb528b831e36f46fa8d6b05de031420b807f2396080c6a4827f1b1207ac84d525b80ea02b420884331b7a37d46b580c52396081c6a481931a3e07a484d925b1b11483e26b818f0d321a54907842d0c2649ac22c8d6b1b124a2405a807b194608cc106883ea51336246b582d90d321a4c34a80d1061e4a1e651823324eb08344f744598d16020422c83d6a4d71a6434a807f0406081c05a819324e9483e16c816300ea063c02a86970d161a5493581f5048a483c040906508660f5c1ed80b50c1a009c00d8315064602dc2078089019e166c2d581bd250e379c6a28d85082e07ac8d4528782c601d402a842121ea348c6a68d8d03d246a2907c4d702c601d402a8df5018a105c04f86ff0fe21dcc907860d0afe4a1c2cc8de2a50f105c940c055072a0de2907c07509ae37d4062816300aa105c04f86ff0fe21dcc37e88030e561bec400878d015a029c21b8de3072a483c94081f6a507003c1b9520f80aa060c008818906ea483c6a452818d2e1a541049281011a024c0258404a50337d420b86970d2a102c651808515f2145c220526b89ae058c03a926b24de495e92b86d2a4d737d46b5841700fe472c10392550306064c935527fa276)))) (q (q (ReplayFast.packedGroup 6 0x161c3ec8809102e1adc4c24ce3990a091403a816100aa027c37f87f10ee61bf4401872b0e1207d416c820f0782338c898826306e60e5c3078e02a5673214122807502c2015404f86ff0fe21dcc37e88030e561c2410783c119c644c2951d2a30c2237fa951cc85048a01d40b08055013e1bfc3f887730dfa200c3958709041e0f04671913104aa483e9108372a26301546a1837306f60e5c2bf860d1c21350e21584391c11338e02a92ba990b058410780750d1632141dc808120ca10c41eb83db07ba009c1918d43230a472c9378207040a093c1048ce3214e35146c28dcd083207ac019917522624aca671c68b20ca108c20a8de119c621cc01991dd010d46161dc86d3082a35bc86c92229a871a2c218808107b60c8c18a802720ca0b6402a9185239649bc103923d049e027c37d86ff10021fc4373877310e6350c95b8d449a8701541b9837b072216146a151858d16063c218852f0a6202041ed8323062a0f5c1ee83b900aa1b4c6b392bf07221dbc3b988010fe21e3437f8441013e35bc11c9185242d321610782e12546483c1268161041e01d402a809f0dfe1fc43b98c8523c235ac95392c1a3c20c7495fc05506e60e5c6b852bb872a0dca642d20f049a058410792a907763214107816100ea4aec95ec4a91a894aee1268055013e12a495b52b9a4ba081295bc07f0dfe1fc438f86fb10021cdc373824d031e01546c281eb2566082410280230306064c0e88d1b053a48b495ac12502454ace126826e990b093403a816100aa027c37f87f10e3e1dcc1b68c851a9245ac6c481eb03a600441bd4c8580ea015404f86ff0fe21dcc18e8581190a0dca958c07f0df620043738055040e064c682803103da018c642c3971aa1160618e8055013e1bfc3f887730b010eee03f807500aa027c107818f049e42648f68203040e08240c18c85255e0eec6f152af8d2e1a2c34984350a5e02d4956c0d70a950eee37e88030d9e1bec40086f300ea015468d8c9f00620eea642c07500aa027c37e88030d9e321401892ab1a920c7492b52ab80aa16140f490d0990b1bf440186cf00ea015468f8c85063a00b492b52a9849a01d40b08055013e1bfc3f887731ad634c495292a7895235a2952c0552289483e10782e11bfe483c951c4a922ad483e6bb807f23960b6491e816100ea015404f86ff0fe21dcc9079255895237c2907c31d241e48861cb8e10a41f01541b950398dfe1fc438f86fb10021b9c6bb807f2396356416c923d031e0154910824f03d20614916820703a20494011903885c310e4170920b84be4822170c61109b20b8425491159bba378c209860f1bcd377620d84151937183c6fa44d9847e092469a42e18c2210e40b0807500aa027c37f87f10ee61c7c17084a91ad21364366c25b2449172e12d85990c19136602a8d451ad2361403f825b040e07ac0c181d285c310e402a8215063a0dec1b9857f072e183412d8d70842b183c92a420f8d16083c170821520ca37bc26c85cb05c6371c0ad8e132416091c211807500aa0624381858525464342171c5cb00ea058417145cb8172031488a42e39c26091c34590651bde108c0408055013e1bec40086f305c636548458e0521b2109c64d8cac85c71a2c8328ddd1c2637bc211824700aa027c37d88010dfe1fc43b985cb0e021f943ad86fd10061cac3c6818f04a248bc70286cd251a15fc0ef81e303060a740fe85f705c51b36040868b062a1b322e5ce131bde108c02a8d550b0a0de226cc20f05c2384c345821520ca37bc211808100ea35cc8e58d55049616142e584d91b8e058490745cb85c235cc10a80c30b96093c6ca520f8102472c6aa8ddd0d1641946f7920f22a64a8e0f58d949bbb1a2c8328def07220e546ee90291c09483e34590651bde02040c7824f241e48bc1ca8e04842b0b8410a80c31b2a031430f8e04a5433554709864d0c8a37bc94fc5a924ff161459251ed849e47b210ac20f05c2384c6fd841f042a371c26c8d730b9a49fc905cd55241644aa93fc2e10e0636540f589808e07063c129927f05dd136603a818f00aa01fc8e582591aaa081c179824b0306064c14e8d2903d2074439187bb0e0613460ad809e842b083c1708e13083e01d402a8161049a027c37e88030e121cac3bf821523c206346b94215841e0b84709841f00ea058402a824d013e1bf4401872b1aaa08546b985cd031207f210ac2e11aaa083c709841f00ea058402a824d013e134426c929f1b2a07ac10a45838fe21dcc8a245818b0a0dea10ac07f049a027c37f87f10e3e1a0c8628209040a060c0c990d103a234a42c18581053e0854372529f80fe1bf440186cf0df6200437982e100ea015412791ed0406081c6568209030600b41ddc4d50776495a64dc20d19354a766df90f91b554a6e04f86fb10021e3437f87f10ee60204345839508860f741b9831507b1326e64d84d4a2fb45f469d52999b760bbc17f8da2a36734fc8d982eea45f020491752438646033c207522f884e46e606b80b4a3670bfc69d4dc98b5a3722170c6450d160b8483291b89ba31a4c34a862290e701546ac8df11b3237840f580330722018a366c3d907ba110a2e5c081031e02dc06180b9018a21cc05a84271b1a47b465344d5805a021a170c4d7041e481c0b180751bfe48bc6e88d6b05c236f412e825301821b32170c4d7245e) (q (ReplayFast.packedGroup 6 0x7560c7805504c20bbc179860d05ea0a742bf859924be35140f581d487a30eec224807500aa0f4422c920b1b9244ac2118d7f1b8609041cb815b025a134604f86fb0dfe20043f886e70ee60184003837288b30f441dd844900ea015422c8dc90846354450087730fe21bfc2684459a1160f44345818f0776112493190f108361d041cb83910b86370c04083db04c20c8c22c8dd48e830eec1e8908b24c643c420d84490e8209846df8dbd21b2494a3a0d263031e0154306857f0c1e36fc6a68d8d21f20bbc0f5837705ea1d02931c60f1a9a08f46c650f1a1160f440c783bb0892015487883971b860984177860d05ea15fc30790f91a9a36341bd81eb0e831de4139875d0e8143e618a831d236637d2878c3d1077601d402a815b013e1bec37f88010fe21b9c3b98373062a001c18e91b300c636240f58d48a1170f44345820f031e0eec29785310892422c821c395082a015487882611bb20dcc18a831d236636f21e8c36d0d16083c0c783bb0a5e112403a805507a24acc128904321f237248ab9263048e056c04f9297063a09440c780550d2e1a4c37f87f10ee60dec2bf81df003e4ab42fe5263a3c244646b150f98c264a72821c3d104a2063c345820f077614bc9598449252e01541dd820f0d16063c2978531072a105482150f1882a18342bf90f887a311241dd86111b92108c03a818f07a243c402a8d510ee61fc437f813d013d3546211836d00aa354418a831d236645ac2e18378a3671a2c8c7c08107b543c611c8247049634c46a6807f23713546211805506e60dec1cb85851aa10f4622483bb0c223724211868b041e063c297853100ea01541ca90f107a2463c8d9824709a1463e02a83bb041e1a2c0c7852f0a6211243088dc9072a463a8d9c36d0d1645ac2c2808107b634c40139190a31f108c87ccdd906f10f46211836d0d161bec37f88010fe21e343b9844106e60de41ee831507a245aa878c39508920eec3088dc908461a2c107818f0a5e14c402a9043863a0dcc6ecc76f10021e3422343bb841e1a4c34a842b0872188c0c780b30892083c21a9299041e10e421586930d2a188c0c780b30892083c21583bb1b7e0bbc17f8daa8777083c21c842b0d261a541dd862295e70e5402a8c8487771124107843115e60eec6de90f91b4d0eee5798449041e10e46e483bb048e0e5420880b300ea015418e85cd1bb2077c0c181fd21e21cb26ecc3950b662b92669c09f0dfe1fc43b98395190b0c741b94af38892083c1dd84310166063c5798dbd05de0bfc6d34af3841e10e432284350c9a16a42248dc90166063c2e68b250b0a46ca1ddc20f087210ac34986950776188a500c241049634d21ddc449077647846698d628777112410784391b9210c421a842b082202cc0568075031e015432686450b522bcc50083bb23da34c412592a5231e447a1ddc15b0775280634b869501060f8c2058a0095e735ac6de820304fe0bba500caf515f217dc57943bb8892083c21c8dc9086210446468c8904960eea224c0c108911c6e21584351bcd17f612880b48b0f37d470485cd0b0d0636384872b0efe06322c3c36d0c9a191494f8d4c8893083c0c786990d161a5464281f50b0e0ee4040906508620f5c2978dd90e3611249598d8524ae45d482192a30106083485385fd0466280292bc4192416429a224c0810d16083c21883db064641946e6818f0a5e14c41eb83dd1a8a495c3088d8524c607ac01980550736018c37587f10f22112292bc0810d1610c41eb90650772429c20c84571bcd1c6e6ec820f0b0e10c46428423082a49a490586cb81021a2c21883db06460c54012818f0a5e0f5c3088457048a01d40c780551a9a36346ea818903d600cc1c880630dce2004365871b0026432c06e829d19b6048c0998daa9bb31a2c107818f0b0e10c4297853101020f6c191831507ae0f748328c85048a058403a8055013e1bec37f88010fe21bcc3c687731bb237340199257257a4acc6c292b722ea083404352b787361102959c0810d160f6c19183d70d2a094491780b5019e410292bc58701021a2c107843107b60c8c8328315190a091403a816100aa027c37f87f10ee637646e680330dfa200c367818924ad376602a837319370e5c1c88dd88b0f083c2c38c9b2566409290dc25f24354ace10785871936107c1df92b2a087097c82152b3a566184492a52b389524a8e16c86990d263614187920f85ee2b4a821c60d08ae16646f34c9b86da106c20a8c9b22ad380e0328cd799ae06022c3cc85048a0584107807500aa027c37e88030e121cac3bf85871c0606348124e038b0e083c3ec92552416380c812c4a91bc5380e345820f031e1f642978531190a091403a816100aa027c37e88030e561bec400878d0a2a4af40c481fd077a4954821860f22c937e602a857f21a207ac92f47d9886a10e46f84587990a091403a816100aa027c37f87f10ee61bf4401877f0e561c2410785150d06161c0c685c3063e0dca2e1c3971bf10c7e395807500220c7c0fe84f90b8640920c6c24502c201d40c64587841e161c3ec8dff19c710e490547d9990a091403a816100aa027c37f87f10ee61bf4401872b0e120f04959825f241d161e9518c85048a01d40b08055013e1bfc3f8871f0dfa200c395820f0a2a1a0c6718d491b1206240f581fd03ee45242f085550ba2) (ReplayFast.packedGroup 6 0xbbc17f8c951b4610a46d54d1182b6344410a86110b5a02b4129818f05de0bfc69d8253031e0bbc17f8703255e368a381c43d031e094c179829d05de0bd434b86930a8e1c0c03a80550496027c37d88010f1a1c4c107868b0a6e301c60281810bee42fc02e920c9a23056c64ac611042a16b4129818f05de0bfc69d818f042a094c179829d05de0bfc03a80550496161485f81e9192a344285fd123013d346e12190ca993f1a2c03f923f111d1d06345864d0c8a0db49284215842a1d0430f8dbe8e8308541078741193e184468d8deb895233262088cc89a371a2c208818f0a5e083c1b6842322ae382404083d72052114464d8adc993f1a2c30892071c26108c20f910324691d060b0821500ea015485f925f0c2248f404f86ff0fe21dcc3a08d51257a42fc10a925f02c201d402a8611247a027c37f87f10ee61d046a886fb10021b9c2548deb025a48b40a78d1b239e327a3a0c05524aa48843a0525f841e1a2c3268645085610d421c8d430e363534928c5a9248942fe107868b0c2242fc6aa92131ab142fe0b0807500aa08549288611247a027c38087e50f72083c345925f06da419494b9299161e42fc5895299831e4a647028d7301ae43e294cc161041e148294bc16100ea015404f86fd10061dfc3958709041e1a2c7049039214e035c0c483c1078621540fb83dd010a08240498cb0a4bf48f410a820f0d16193432285a9246a491437e88030e561c240b0820f00ea382481c80d71979494610a820f0d16184491e925f24a210a470292131c11497e0b0807500aa027c38087e50f72083c326864506da16a494b820f0d163734922c585161937369228e0895e7141407180e10dc9085692f8af31a7e08540c7868b253214bc308853108b20e546ec8dcca533083c03a8435087210c46dd8dc91b7a161418e928b253e4a0e3b8926390061dfa579caf324bf105420c84130c22429a579c215087a063c34b868b0d262bcc8da50f980fe093c05a50f181020f5a6e6c055072a1d02579c161042a01d402a8435087210c491e809f0dfe1fc43b98dcd1a8a2bcc6a44dcd80ea058402a809f0dfa200c3bf872b0df620043798431086a02cc056820f21e20e543ec8de31b9a0f1c1e185cd000e43e2878c07502c2015404f86fd10061dfc39587090df6200437384350862083c92f8de31b9a43c41e1525f80ea058402a9227813e1bfc3f887730dfa200c384820f07774a0c0a04215887a083c03a80550d16085470683bb1b8e34fc6dd816320ca36f4308923d1b92027c37d86fd1002200c373877f253e489c94e4e0d8d16105c20991388777383410a820f0c2248f41dd9234a3b71ad429b851c87771a2c832807502c2015404f86fd10061dfc10791db073e0eec92f8b132532384292fc7010fca1ee437e88030efe0584107807524c640e21ddc07502c2015404f86fd10061c2410783baa3b71a2c83286fd10061dfc107807524be476c5898dd5253349c494c51db8d16419438087e50f721bf4401877f02c2083c03a818f2072476c35a851d0a664a946b8525f8df620043c686e724bd4a9612792a4a55b015404f86fb10021b9c031800521a14a9603f820325470a0405a4e0d842a083c03a80550d1610447068dc71b76058c83284371b7a48f46e4809f0dfa200c384877f07764a7a1f0c3e10dc94a7e93883c31ac60f8c8f68c96a53b1a2c8328dbd00aa1a5c34a8315000e0c640318db903d234541d2857b00a2473c2058364a5331ad46fd5263887a1a5c345869523b61ad428e843f07862f0c36991ed0815476e6fd8d73078647b41f18cac9c1b085402a820f23b6104403a8161247a027c93492510e021f943dc9263073e058420885211c1949a637e88030e561c240b08075214e40e41e09268a52f35542908d58a4d31bf4401877f0822029c056820f00ea429c1e183dd07be0f8c6f08cb10096023a931c68b041e0e0456e525f80aa001c0308177088d494610792358d1637bc6f892138d6a2c4a8edc161082202cc0568075086610dc6f18d450492027c37d86fd1002200c37987090e561dfc6e683c3000e0f0487ccd6923da080c64f8209010d373612480a7015a01d41ee83df07c6373464f91ed009635a491a8090a1e3058403a8055000e0f040318d6903d2426468d421580ea015420a8395042a184491e90f91b8e058c87850f9842a184491e8395082a01d402a816121e3027c37f87f10ee61d026eac43d0d261a5c2a3820f0d16384c3bcc53716111d061b6837306f20c5418e91b322d637fa10ac395082a01d402a82151b8e34fc0b186111b9248f42c292128bf3325c8f68d62842b10541b6843d00ea01540b08215247a10ec04f86ff0fe21dcc37d88010f1a1b9c0568395082a01543458373062a001c1ec806107ba05dc22042158866058405980ad072a105403a80550892027c1228249042a34c418e91ed04060dcc64482090ef20f8c8ed84d48893015437e86ff10061fc4384877306e60f460b0820f00ea0eee0078140841f030410783bb22561d02107c3d1041e11243a083bb095235146c2815b0bf2368a1ddc74107a2083c0c783bb1402094c06b80b5095201ec92844499baa0f441dd84491b9218443a0908b1a9a363411e81d4a117183c6e44dd5887a083c0c783bb14031a2c29786970d26152a3a0c3d1041e112422cc4a91b75))) (q (ReplayFast.packedGroup 6 0xf42224c07500aa027c37e88030e121bec40086e7041e34c40f5806300060502171c21505c635fa13ac43d042a1a4c34a862304ea02cc0c7843908924464447444984ea02cc0c791190866085403a80550e36487c04f86ff0fe21dcc1ca8055089232146de471b84ea47841ca871a84eb10f410a86930d2a188c0598215031e015421c82750136058c4478d551b2a0bbc17981eb05ea0a74375905d1ae51bae05980ad040e080c0c18209221109d610a827503ea1bac8cb888d848634d2375c275031e02cc44682f3053a0bbc219807500aa027c37f87f10e3e1bac92d8d488dd701d402a8cd284eb02cc0c7888d05de0bd421980ad072a085403a805515e6081c101819304123674686823d1a0a00c40f680630dd61fc439d82749a1b02cc10a80551a6a3624686831d006207a46d5c0630dce20043b783729b3b02cc056818f05de0bd45798203041210cc02a809f0dfe1fc43b9871f1b3a417c863857f03d64a2c6a44d9d831e02cc179829d015a34d468681e922812bce02a8d5d1a6208f40f59200911b02cc0568395042a01d402a888d0e36081c0c982e31a7e35fc68a823d03d600c490c42e3872a085403a805509b20b8a446c433014e02b41ca821500ea015490f809f0df620043c6844308920f7469f8dbd1afe0f8c1ef81eb218a325c8ad8db88e37085403a80551aba358c11f82e38892027a10ac18f04ca08548f0825105c6104438d888d23d6481c107818f0d1640e46648855255d223638d841104a20db420d8421111a48bc3099156911b1a2c7028df5256614ba38dc4110d16105420c84131c1a429c297921b2566378a171c15b042a09440c7911905c6223410a825123c20994107818f0b8647ac38d8dab21791c6e6df8dc901ae48bc89180b48b871c6c2e18af31b3a325481c4d9d9b7e10a46dd4c958d16484a579c5c31c1210a46f845c3885a10dc6f343bb8776027a171c2e3042a063c12891188777498c37e42e3911a085412891e1041e01d40c780550d162bcc3088d09013e1bf437f88030fe21dfc3b98dd51b9a0eec171852f256636742e1831d192a44c26e6c21504a222345798611041e063c6d5c68b1626215435a80b501ae3822579c88d042a478403a805515e63734684809f1b5636fc2158dc69b571bf4401877f111a373410a91e1041e01d46d582e3085610c46a18c951be9373621c842d1c092bce446821504a247841078075031e01545798d09013e1bf4401877f1b9a37566b18dbf1b9248bc64a8dbc9b9b1454446820f0d162c4c35a8dcc95e701d43458683086610b46fa8dbf1ade0c74122809f161e2c4c37e85c70b9e1acc40187090efe2bcc0a0488d82b60854128818f2232223410a91031baa482c85e5123993e36f285ec25123c2083c0c7868b207214bc92a92b3254e2c3c42a85cd255e378a81cc68b1bde35cc7099065248237ea6eac07500aa223410a8251220642f404f91e1041e1a2c3088dd52071440e10a91e100ea01541ca86111a12489a1ddc6ff0fe21dcc37e88030e12083c03a805507750b8e10780751c2635cc1718c951bf5375638087e50f72145410791db1ba9368e28a8702911b0854128818f22322232688c4371b45325618e9270911b32544468161111e10d46dd488d992a08548f0888d041e1a2c68890399ac636ec6e49065248236f2688c21523c22234684807500aa027c38087e50f723254107868b24d214846888b0f162617342fb8b0d0b4237bc2188de29a2335cc21a8d68992b223410a820f00ea01541ca8d1102c2223c6e484311b7a0c7494f87810fe21dcc64a4d11842a47844468d09041e01d402a809f1a221bf4401877f2072371c6e484311b7a0c7494f5039842a47844468d0900ea015404f87010fca1d6c37f87f10ee61bf4401872b0e1234440538251041e36ac0a0800f001a4a340fb857f041249da6d5d1e11ae610c46cec6ff0fe21dcc8f092c11ad534461ca888d042a01d402a809f0dfe1fc43b98d11192b32546ce4d1180ea015404f86fd10061c2437d88010dce10f41b6851508760e5405380ad042a0944107868b1a222c4c8fe8add02821ad46f080db00060374191806119ca0f64092804f06a20422688c7010fca1ee410785212071325612882b703c615fc1bc488d842a4784107807500aa1a2c3418439086610dc447888d1b7635a46f78de3048a2c3c589809f0b8e173c35986fd10061c24395877f02820f04579caf30785223e0b081631b8d223603a8055111e027c4468c95048a367264ac21523c222346b04703887a1a5c34985370a8e1c0a447c88d072a11246ce488d842a094430482b703c51c0e3458b0887a31bfc3f887730dfa200c384928b251a0f446de4215831e0854381888d0c22094c2d692070846107c8b2922f22ae12a46fd488d882210f420a8a011c191c0e10a8253031e083c3458c950e0622346a680d7245e184c05a8d490b5a01fc44785cd1a61223610a820f192a1c0c68885ad04a6063c17782ff0d1622346d18dab20ca035c6d380b500fe223c2e68d609a23094c0c782ef05fe184c6d5488d8e06325410a8253031e0bbc17f820f0d161934322836d0c2216b42d485851b5622348dc4703992a0854129818f05de083c34b868b0d2610f450085470e06355429b888b20e11c0e0ad82d90e0618446e44c9582b6344410a8253031e) (q (ReplayFast.packedGroup 6 0x44ac13a917903d60372070c60f042a03840018411041e1a2c6c6920b07a107560018215041e1a64345869303aa09d41f0830f0d670bdc56543e180060754345919f1b9241942118cc883ab183c0ea800301c21a2c6df83e11bce41946fa841d22c90f8600184112416038420d84211bea1b2c70242e1a40a48c20eac003042a083c0ea920704ea0b84211841f1bd60f1e345913885c31a6434586931b9235dc03f91cb1ab20c3c0f582f7131509d689f8d9883ab000c0718d6303aa1b4c1dc841d05c235ca0ead1851bb9038e208926f0b964452001c215041e09d4001912b03aa03763458978801f01540f586ea801b0984179829d05de0bd402a928e800709d40708215041e01d402a868b02b6000c8f091ff013e1bf440187090e561dfc07183e1001e00346df8dc91b7641946de8c9f0b9a49c41e3801107ba07e4104820d192e0344049400d8b8647fc0ad80750d162c3c42a81411ba2003406e81f70412083410591750d6632542e690252071003e1f080e302b601d402a8275042a000c8f091ff013e1bfc3f887730dfa200c3958709041e1a2c5878b1310aa0504007800d01ba07dc104820d0416374435985f706f51ace6728cb11a5a01343f743e1800647846b0800323c2358c10a820f0d321a4c15b9205061e48c2071c0e102b601d402a8275042a000c8f091ff013e1bf4401872b0e12038c070820f00ea1a2c42a8141001a03740fb8209041a082c3078cdb194e348c905804d014e0232071c25f23c235bc21692088007056c13a807500aa0f8491e809f0df61bf437f880110061fc437387090e561c7c35980e3041e03840fa85c3247a056c03a868b161e050400681f7041a45d4001917b1ab1000e0ad8075041e050400180db031e01540f590cb21ea017a071c6b301c2056c03a805507c248f404f86fb10021b9c13a80e31b7e36ec69f8d6303d61c6c8188db9006648a4031471b80fe15fc38d40e38d66056c03a805507c248f404f87010fca1ee410780e31ab24af43a040e38d66056c03a805507c248f413a8215041e1a2c0f58dd1111a01fc439857f01c6272434585f7161d038e13a81eb00ea015404f86fb10021b9c8538df101c640c40318de1073a3842446c6b307c209d410a820f0d321a2c3498d770da60ee495490390d6a0c3c930487380fe027c37d88010e6e42fc868829d03064814102820904d51ace0ad807500aa0f8491e809f0dfa200c39587090df620043738275042a0db46e886b30c8a19342d48215041e01d43458b0f162621540a08b0d001a03742fb81f719ca21cc104820d009e32c43f7c0d101191ace1f0923d02b609d403a80550d6634fc6b18dc903d601fc2c2871ba1a2060c102820921891ace1f0815b00ea015491e809f0dfe1fc43b982750d663564698871b1aa11d062908d548e3702cc95846b3841e0f84322864d06da16a40ad807500aa48f404f86ff0fe21c7c37d88010e6e09d40f586b300fe43141398209240a081414e818303a11ace34592451aed112602a809f0dfe1fc438f86fb10021cdc0f591a087c3183c13a80e1041e1a2c1e8c3e11a9909d60708215041e063c3458d8d07a21acc6cc84491b0a09d4214871b2482357238dc25924d511268958d350e8236621e8c21500ea01546bf81610d663664126809f0e021f943dc83d11b0a35fc6cc8161041e12a42908d9487a308546bf816100ea01543598d99049a027c37f87f10ee60384107844923c235741e883971b2111266cc8d8d089210ac6a846b3842a03843078d8c81c308540708411082a104c706925704ea12a420a820f0d1635141f0c1eb12f109d6345913c81c310f410a86930d2a038431141d583d645f2071c07500aa027c37e88030efe083c0158007000a00b41e180e319620f74104809481c701d402a809f0dfe1fc438f820f03d6431c0e8829d2409038613a818f01c2098417980e324160acc68840e3842a038c1f081d5232e08f42e58d4487c3063c13082f3053a01d402a8439086e35146f781eb047a058c84d809f230235a2071cd85086e172c90d81d5111a3572070c275042a083c03a80550d161a0c38d87ef23c2482c8ff8439086610dc4478de31bde36ec6b4809f0dfa2c3c58988030b8e173c35987090e561dfc1e081410786038c07083e08fdf09d43f7816108b2223a3f7c2750e361fbc10a807500aa2bcc6dd8d3f0b9607ac11e8d63031237e430680ab014a4314104820d21c92bce13a871b0bea0854107807500aa1a2c341823f013e1bf44018709161e2c4c0a0800d01c603845798b0d0aaa199c2c492370fa12bce2cc8df91a891fbe107807500aa02b40598439086e223c6a28dbb049207ac04f86fb0dfe20043f887370e3e43141398209240a080c14e90cb1ad11c6e2fa8215041e01d402a868b0d0635fc6c2816120ca10dc2e58d892436357469a84d903122c3c5898df9013e173c58686fd0cce200c2c487090fa2050440480e301c21fba13ac43d042a1a4c34a82750c4511261b686450c9a16a43458d7f1a6a36646ca82e38d6a161460a427584ea0e54107868b0d0617d417182d904c218342d985b1172640545c842e384ea482c0c7868b05c60584447852f0a62410a171c39505c60f4603a8055042a487c91342e3842a0b8c1e884d9047a34fa1e8c2e304ea0e5403a8055013e1124937825b244a) (ReplayFast.packedGroup 6 0x1a4c34b85470822025c2698dc71aaa384c702903900ae160606491e50319134e26b85c309971a2c3bc446780061a2c32686451896319c63b85cd161e466425485a924fe318a224c0c91be90f6e00180c918d50a7e6bb864d0c8a35a42d487ef2499063e6b586111aee107c69880570006313c6768097223a063c04f80bb019232346b783b5042b00fc81e418f9aee107c69880570dfe1fc43b9818f095235a418e87ef06f5063e38087e50f7235dc20f8d7309ae1c120a5c03f2319025e04b8245048634fa04bc6d31ac5003e26b800d8a6e146a001c18f0296000c12e9118800721542248081042a0a7c04b809b0296000c0c7868b19d633bc0068ced04b20bbc179820705ea0a74013800f07b5003610a800319de33ac0f5868b089241940a58cb30c9a191400685ad0b5225fa006c29f012e026c0a5818f0019112642a8215053e025c04d814b0006063c02a8ceb19de07ac224807f03860964103820905de0bcc0c1910c8893000c14f80970136052c0c786eb001a33b214fc18f219e063c0a580c108ce215422482150d1641940a5800300aa19343228ceb19ee33bc0f5823d053e16b42d484230b0a4924418909a8893063c867814b0892063c233c25d05e60acc0018cf0889303040c78449219e052c0c7823905de000c675823d234e33ba224c855042a052c16c800319de33e46758449083e104c8458cfa889307ac0018cf900f2052c0c78055013e426c37f86eb19da1fc4130871f22d20bca10ac14b0006063c12982ef05fe46b2107c4110836486c6dd414b8006052c42a8cf28297052c10a820f23c20a841f0815d0d1641940018449000601548498cef223a34040618423013e1bfc3f8877308ce47148d944678d261a548ca43e18866482a107c68b042a41940a5800300aa0f8404b809d041e10c48d983150646424c67a8cef19ee33ac64d803303d636aa1f0c68b042a419400183e10893424c67b43e18296085484984d9053e0ee400180551a0233bc67590230846030c0f583e123660c8c67a8391255a1b6400481d287c3000c21384310e8233ea14fc68b20ca000c0c78055086649bc8d980250646427c67a8cef19ee33ac88e80330722030c0f580630dce200437d809f082a183c67d4215842a0f8410a923d02960a7c42a80031a021bac6778cf919ee33ac03c841f089212a410744498186015404f86fb0dfe1c0440087f10fca1b9c39b871f0f7207ac061807f000612a467f86b50892008c95c444980fe000c02a8449245a017c674802b0066064c014832119e91126001818f095233fc02a812502460a740e8851f19fa001425f8062853f085414f83e1a3c2215437543d79b1235742e68d98853f052c10a923d10aa0db48ab80031a0233e4675815d00f2000c67780c30b010856001818f042a0f5c36583d7042a052c0c790cf09b2000c67c8cf719d612a40018cf70b9633b40c48cb30b8e173c03c8cef03d6030c02a868b0d06083c67f913721a2027c22486ff0fe21c7c865866b053e2c4c26984cb0dc90f5e0c790cf042a000c67c920b063a106c0a5800319de030c67581eb19fa01541cb83730ede2004373812d00c90a8690f91ff1ab908560a59093000610e4107842d07c210dc208805519de33e467d8cf7047e01e4669414b800646ac308818f0d2e1a2c34a82150296478412890cf0efe1bac21e808107ae0f6c92185fc82970854001818f0d160a84233808120ca0f6c67b80250295119e3088215031e433c0c792a50dd50a86308923d042a000c0c780550d161f641dc808107ae0f6c1ee8027004a0c54191909f19ea3404675902300660e44211837b0ede1dc43bb880110061eec3b386cf0e460d141a19191000632cc2ee855100aa1a0c88e8ced031245248c1801303d20a8414f846721bd1f660c78611247a433c3ec4855831e433a3ecc36d22ae000c02a8d0119d633e43758585063a42641bd8ce90eee06140f487bb0e46074a375c00324e5085610a86eb016618448f090930efd10ee30f843a8eff000c659818f19f63404917919a8dd7000c10a877f0dd6424c67d842919ed1dfe05980ad000632cc0c7868b0856350c2188cfb1bea052c2e68023040e35ba375c2150166000c0c7877f245e1baa3bfc003041e184491e818f219e104405980ad000632cc6808ceb19f2466c03c909923da081c6748c7f030602e495542158c22000c3bf8215041e1f648f0921710a91f66001877f042a083c308923d10a9085605980ad000632cc0c787d9255e10c410a85cd1bc5215684980c5082202cc0568003196601543458cf71a0241948cd8cf9213247b4101807919d231fc104809f00620f8c8ae80868eff1844849877e8fdf35dc2c28d308eff0314208800319660154680824d0efe478488e919b0862083c94d477f800634041268395018a10446598ceb0b0a1dfc8cd84310e811dfe0018055213247b46748c7f03d245623a0c0031a0233ac2c2836d0c8a19342d4824d018a104402a820f19fe1ad444e871b813e1bfc3f8877325011bae8498cfa8da7092469846cba436433c67b43e18006063c06290cf19f50f4687b86e6842b000c0c7868b19ee35a48a1814a841f05948498cfe83ab027c93c86fa81c3015403c911f2515000e060800281bb34fc6e4868b0c9a19142d48dbb0b0a3042001c20f042a000c0ea80e10b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc30680a30d321a4c18787ef0da520c606e80b1015e1834051816f1061217e1d5806c908b49d464448318d261a6404b830f053e1b943f7c03f0fb316cc03640dd812e03740018c671b121a6434b868b0d260c3c17b86d3019a00fc3bf84390a5e152c22d806c8eff1a2c5658ad70d2e1a4c6fd85170a8a2b32369cd6b1b121a6434a928681bb0374216809709b2058403a80030d321a2c349830f0da6312c69a80d505ee031c4228ad315960ef41df84d7158e027c6aa86fb0a5e200429884510e2606040a6814f024a32ec644804700d51b4e3498699012e0c3c06e842d0d161c14297876f01a21b4c3ec803f0efe0bdc56983bd158e114403647d980061a2c63782f715a62b2c1de8ac707fe114462f8ac509520e3c63146d3812e037438284d90d261a64187842d0d1614bc3b787d901a2000c629877f0fde1b4c0bc883090ab08bc048483195a60ef422b8ac68fdf106c2548d848da7000c629818900ae058403a86d28fb31a2c216852f0d261a641878003189e35746b882f70efe2b4c1de8ac709520ffc2288d691ace0e3c562477f807e0b8408d918c8edf1a6434a8233244644a43b786b30d2e1a5417b89ef15a6337c1de895500862b1c206813120551dbe001927518791d06380809e8e0b1a4c34c8097061e0a7c372803f0e0a135c3758db28e0b00fc382471f89ae1c161d886eb826a4632372c6990d2a08cc91191290d66135c93a8cac8d671a2c359429f80061a2c62991990d65037614f80971a6a1a6434b868b0d260c3c17b8acb09ae03746aa46d38da6027a1d8c6990ca2191434982c106160b8214fc097053e136434c86970d161a4c18783b101ba033402b816100ea171c0c485cb0da71bf4401872b03ee17e610491128b9716b46c68e05018e47e22d6c4130b59171e34986970a8e1a2c6ae8d731ade133617b84d70a6e2d521d8c6930d32025c18786970d16037434b868b0d26151c93684d705c72c240bd8aca853f1a5c3458693053e037621c91b4812f025c05480af02b203746798cf919d601e402b824905c649cc680909923da080c103841f19d231fc1048019006a0ec405d83c68763000c62183e507c633d41d88cfa85c7099492740dd812e0b8c06e800318b6028c266925285c718441718dff01ba025c0b78dfb0d6a37ec0018c67252610f46d381352311134e2e691a4899b00fc34142e38c2203741b68097015e02a40b782e309960eac2698019007e081c26644d3814601b2266c4cd2072325493344cd89ae49b2265c00318ee466464a8c7285c7025c0b78611247a03741b68159015e02a426582e30d96081a171c07505c610ec70990391c0a107c2e6818d0192200c37e8861013d10ee26b8c950875132e34986970a8e000c3458c77233231cc63586b50a6e301a233c003029e30f2171c6930d2e151c3458d6f196e1de46b9429f8d261a5c2a380030d164664639877918d5037604b829f1b7a18446e4912509ae03742e6814f0bf10a7e30f8645012e184432685a9053e37fc8b58df50d2e1a4c0b785471bf614dc35a8c26853f025c30880af01521a6432886450d2605bc17184cb053e081c26682c1061a0b8426b91ed24d90a7e14f8d72812f119c0018c43012e01fc1278207099a33c2233c4670c8a000c62d809700fe093c103802323da19442e3446780ea184404b807f049e080c10491ed2132058426985cf0b96119a365c0d300321a0e1d6806c88cf000c2338c668b9f035c21480b48b97025c03f824f040e134c00c80d3016a0e040364467800631dc20f8c4b00ae119a266c0d30999134e0b080750c8a18448ab914b012e01fc12782070046080c10491ed213219448dd858109a6171e06984cd0582048c09889548b03035c21580b485c7191432685a900061a2c6258c7718c646641718c7289a7000c2338c66899b006486644678006312c6358c47187a092401a83e3017e0f1e8f48086812f193432280970c2249cc0b0888f1b7a34fc6b18dc9095217342d4927f1b750c7e0018c5b06da44ec26683ab042b01b40c7c041007e255204bc18f0c2249cc18f84d309520db42338097078e36f489d8dc90b9a13341d5821524a513366e386970d161a4c2a38dbf0a6e30121e3c4a906da49cc88e85810b8e35241e38057240e1ad464a9293099a0eac04f82150176328a2e3c4a906da1a2c20f85cd10c22c3c26b818d10061bf404f80bb019232b48b283ab04291606254836d246610ec1d5821524cd10ee70986970d2610ea269c6450c9a16a423384d30b0236f2269c6450c9a16a406986970d161a4c2698d491bc637fc91c85850d6a217c6fd90710a5e2b442a582db08b6298408d807089a71a5c3458693099614bc30f854a8997132c2e68b2d0d6a4a82265c6970d26384c26b861f0877151c2658e08863f063c30884670822029c04b911d0d161934322868308761454254842b229616a42698d491bc611246ff8585013e2c3437e86ff10061fc418f877306ea0e2c6d385c3826a01c2269c6450c22193488e818f087612a42d4842b0a2a025c26985819a7e36ec6e485850b9a2c92269d14b0822029c345858109a62c3c2e680c9013e1bf440187090e5632f22c0c58722c9134e8a584110b02134a2d6c0c9013d134e20880a71ab20624064809f0dfa200c3959210887710ec1b6842909a636f494a8dfa89a7) (q (ReplayFast.packedGroup 6 0x77c3ec80430b9a34b2266c0d302c2094417a827f05be49dc14e87d9099700648e04459a3c234241288d771ade107c22c8d690d96119e2d081de88b3034c02c831d013e1bfc3f8877306e647841c5838d00da01146b3443b82c2478468480030d1631dc627841f0b9a2c3c430818d10061bf404f861f07b50c7e20d84131bcd025e00691e100061914327809718b636f46b18dc701a6135c21d8dc90b9a0c7c257443b9b8e184c3818dbe81c7027c38087e50f72146a04bc00d012e37ec0718dff0d6a187c94940e38c8a193c0a384ae812f00348f086110996025c21d80e31c2635cc15b84d281c7038c21dcdb309ae32546db40e389ae0adc1704097911e478488e86990d260c3404b861f0876032420980e2887710ec70240e38d261a5c2a3921701c610ec7098d730b9a061c43090ed03f905f634986970a8e01646f78de70a6e215a0a3c4372435038e3458d2909ae1de204bc04320d20b0c412400d801a33ac02b8cf900f2025c67984d919de1a64349830f02ba031c071817d1a02107c04f86fb10021cdc0a38dd082fb33cc675817d083612a467b417d80f2031c0ae8057013e1c043f2875b0df6200439b82f7242a4484104817d19da01fc810417d8006310c10682df18fe072c06687ef15a1038e04b800d19e61a4c34c830f19d6136467780c719f201e40ae805719fe44dc04f86fb10021cdc38982f701c6051e90a8003188603540f3913519d1038e67f80c70006310c67c81470d2e1a2c349869519f6151c29b8b5503020ef40928b410296102a06ec0452055003606e80971b7a01d40ad800d233e35fc0638d3f00ae08f404f86fd10061cac6e4800318b6374406a83b502fa01b46b1801501c505f611e800318b606242e681f90412083428e40e381aa1a6434a83b5226a01b400c803f046e0812006cd7f1a7e003407184cd02fa106c22c417d8006316c06a82751a2a06140be8439018e056c11e805700ea434436684668b07096c306451da226325a233c00318b603540ad807508cd133621c868b08b605bc2974467818e08f402b800318b605f48d48275808601b20bec00318b6079c03680431a29038e21c800318b6280405780a30c1a1fbc929400d8c1e056c03a8d7f018e015c11e8dc7083a027c38087e50f72135c0068dbe81bb037404b86990d260c3c071817d1b120bdc28e816f1bf505f6071816f0d261a6404b830f01ba000c2338c531a6a09d46cc8d9500ae05f2071c6930d32025c18780dd09b2058403a80030d2e1a2c0718c671a9236246ff805705ee031c266807f0a3a37ec92c80830b0614bc2a586b30e2e1f943809187013d160e208871e8a3b37fc35a8ad6899b362417b800318ce1a4c34c830f0d2a098c369807b019a16b43bf40e3812e037407184cd08ce147403f84d902c201d400186970d161a4c17b80c70b06356462591790b0e14bc2a586b30e2e1f94380809f0952452a2c3c6930d2a161a2c1c0c705ee01fc0b080750d2e1a2c34980570b06107c04f86fb10021c4c382871f0a5e1acc2a5471f80ae01fc059842b040608241109133218e079c691470582c201d40638057083e027c37f87f10ee6000c254914518c5160e02b80c705ee01fc0b0807500061a5c345869318ee160c297854b0d661c5c3f28701013e106c92a46b38a62033401f8181024a023c228806a8b07015c03f80b31a86080c10482212182079c696451d8a2a136406391df02c201d402b814f1962107c04f86ff0b06458a233c6930d32025c18780dd0d16119c28e82f70d6635648bc8d5509ae21bc0be46b3819a00fc359816100ea031c02b84d9083e027c37f87f10ee61a4c34c830f02fa1c1442f8dd08e0b107c02b91451bdd1ace01f871f1c251476001868b18ee466463982f70d6a2d72233c6930d320c3c23382f70a3a499c02b88710d6a355228ed267083e05f493644cd8d261a6418784d90006314c69a82751b32015c0be8d95099a000c629803f0dd635ea266c05702c201d464880bb013e1bfc3f887730952451a1d8c07f0d321a5487e820282fb13640b080750d16135c35a83b116ba04d4495817f02fa147404f90e90f71038e3498699012e0c3c06e869504c6038c38283d7099a01ec06685ad816a161e2158622899b025c06e86930d320c3c07186950466488c42286930d32025c187876f012e03743498699061e038c34b92230d661c1434591b50312015c26c816100ea104421a84cd10061bf42d685871bcd133603a872b031a07dc1068cb087af000c63b8c4f0b9a483a071c4d90d160f5c69a8d5d04ea36644308b2d161e2b4c35a82db031a3654401871d0952460c6c240dd81ba096c03f82070326080c104809709b2058403a84cd1a92362468f805703ce0bdc06380e3218d133604b80dd00fe096c10381930306006426680a30162183441887d90006312c06390e100ae0bdc91d48318032000c3ec8c52899b1a5434c807f04b6080c1038193046e006410484d902c201d400180e3099a10e405a80cd10e6314a266c6930d320c3c26c816100ea1a5c345883110e6033405a842d086e151c8a5888d1a9a13346aa488d80ea058426c85cb0df6200439b871f1a52031c0f3921490e7000c62580c721c2015c17b90c69063000c34b868b0d26314c6ca80cd09ae02d421685470ef2363206ec09701ba20c40018c670162) (ReplayFast.packedGroup 6 0x18c0038372901741340e048099166018a403c437205d200e31c874284630394091422d84621aac116480186420e941b347f98f1a11023f8c26105e115be828856e8fdf0bd417447ed81a20ffc04847eb86420d9a192c327064a19623f4c2a50fcf1d3c3a147e581ca04cc08347e181a202323eed14d06e90c7e02a831e878f01cc1e347d980ae43423ebc057217d1aee34286ba81c3106c07046d980b21b623eac0c5256d1f4e20b920c8f9701e49384521884a14823e4c05923051f0e34291668f831a1480a47bd809a41823ddc4152519135603984d48f73000c8cc47ad809a06e23d5c68521191e9634290828f371a2c8254799800640ca031c05500c5017e02a805e80c30154030406580aa01922ecc6870bb1175e34385d68ba71a1c2e945d18d0e174226fc68909bd136e34484da83a3015c0e8408780e6021a0fcc07703f1050603a814086ef01641bb437580b20dd21e2c07907890dce02c837286f701641bd437980b20de20ebc05703ad074e02b81d2878701e41e141fd80ee07f21e4c07907911ade34286b689c31a2427044dd8d12137235cc6850d711af634286bc8f2f1fe43e947538ff21d4a3c5c7f90f911bfe40486fe8f0f20243c3470f90121c3a368c7f10da11e263f887aa8efb2004923476590021df23b1c7650ec51d363b2874c8e231d9438847858f861f023bfc7c30f491dee3e1878a8ef31fac3ee47738fd61f523b7c7eb0f111db63f5877a8ed31fac3e54639902a18e23aec8150fad11ae3ae846a8eb71d743f447598eba1ef2395c75d0f2d1c8e3ae876c8e3f1eec3f346db8fca1b6a38cc7e50f711c5e3f287ac8e131f9438b46cf90061b3a382c8030ed11c0e40187188d2320443484701901e1a4237fc8070d211bf640686908df7202c34846398fda18e2235c79b08d51b6e3cc846a80271b6c00946d78dae004a36ac6d500251b4636880128d9f1b3c00946eb84b2081a372c0571a351b4e336909487a702041e9409580f60252048c07b01210f5604083d487b302041ec420780fe081a100c07f0401080e03f8202840b01fc10244998cbe1262274c68b09d113ae34584ea89db1a2c27644e78d16139a047c07b011d023603d808c812701ec049457d8cba15f224fc65f093d126e32f849a892f197c24b449d8cbe1272340c65b0d01051603e8144828701f40a1414980fa0522277c68b09dd063e1dc818e8d9b000c8bf46cb826647ca359c043207918f606a91348bf3000c63b45cb800631ca2e3c00318d516b60018c668b0f000c63144d98006317a269c00318a513360018c4e88b3000c62544498006311a21dc00318810f5e0018c3c8783000c621437d8006316a1a3c5ef0d5d0c7e29c839f1c050c4617b823f04e50c260f5921485c30b5411742a18be608ba14fc23f018e0bdc1354215807e1baa107d12f0e5507ee297847509d9068e18886a10611063e849800d04a642e40a380d3031e01fc26c9190831f051c0d180d3031d068e0699113001a05b412980d300f602d401f86510c9a193c113918d00da068c0898029011e0df41a3833283ef1d743c2418f92aa063602091d8828f003c8fb800c813f004c8e18722801b424c006400f8006315a006c00d23c2003c67c9273028e33dc20d831d031a478488e8cf302ba051c67b805919da091467780c7013e1bfc3f8877305ee097c0c78191221e077a0c7ccef028e33dc02c825f23c233b488e8ce90416166c82f418d801e00348f0861124e5045e0c8825f0133166c0ef4097804e0da2007c0030132316c00780d5042a000c1da8c5a801f02646de800d23c2447404b8dd10c1e083c0ad8d7f018e478415081471b76016404f87010fca1ee46df920b0872003c6e340998d261a6404b830f001a4784001809918ce362436982f7007e033456b8ad30efe338c6ff85f70fb22b4204cc00d012e1a4c34c830f022e02640c7817d81aa40fa08bc0971ba2003404b86930d320c3c04c817d085a045c0c780d50d1601b4034845b023214ba08bc25f085a03540a381610d261a6418791e105424474372808300f600fc05a811705c2135c31e8def243a0bdc06380590bf2448208bc11700d105f6006814704be025c3498699061e02640b091e10542447434b8695241602b405384390dca171c0be803f0b961bf437f88030fe21c2439587730782063403681df076606442028854831b051c0be857f031a0e2c036418d863e0dd46f78de709ae368a04cd1e10006314c14f8ce307ad025e30f80971b7a00348f08d630c2237242e6800318b6034c34b86930d2a36fc929803f00da0ecc6e1854b080a36e429c83df1791025e30f8097013207ec0018c6701a600343088dff23c235ac0b08d0904a244746fa84490832027c0c681f683f7016481241f781a6094437e870110061f94395875b03ee13348fd418da3c235ac0018c670306061c0ef8d1f00861f6204cc611012e00348f0911d087607ec22c861f0132034c8f08d0904a21a2c86d85cd161e063440187590fc2133430184d30afe077c26cc019023601a222cc0d323c2032405d8d6f191a10ac03d816f0bf907ee30f800d23c2447404b86110876034c0b08d0908b207ec26c84350d060eb42d0851d80360e2226cd157013e016443085cd1be107ee06982510dfa1c0440187e50e561d6c2668285041207ec0fb8183030e))) (q (ReplayFast.packedGroup 6 0x440e78a8294a1fb48ac13750ed85b61e9417c8763103943a610d82849eab07ac0f48f54a1cb00441bd4df98d4e37e286fc6ed0eea0e5486dc373000e0182868c23d0fb11b6636c81d2a19f0c5c1c78372a1970614863c24b03a54306220880990121e4285fc03f019a01aa82ad055071142f621b8388a173168485650a786460f4a84fc241017a45523c1c6e103b91c7e1e286030e3e1e0a84dc4d702814256272903483af090c0eb4c638a160f34631508ba1161c92846c1f90e66422e3ad86029d733ae4301508386be01342be50698cb210cc19883d48f671de43d9506181f6040448d505f88ae0d9282ec1df003e02d282cc7f50f8e15a2825c46d208f19d432c503b8bc640ea821c6c920b140fe19e903d8aa215a2704c6290c56382281dc33b0ad140e62f380850edf1bf43b783eea06719d4257502b89e6145c26d409580960252812cf751f0617347c55023897a408627f8cb09c23143c708445188a2152a80ac6ff0fea19fa805cee9029e3a82708c5eb1c21402633291bea00f0a5c3a687ff0cf13fd683982969f6701ec00a807f003e06fc11a4f4180f601fc119822d0be2379a799c56b1e2b1da43a44df585aa01ec03f827f1be93b4614480fb052d3afe2868cf29d731c7c8d84e13829e3a620abc1570d2120be0d481af105d3846040807b08ae102a706c5510ad5380e040807d0a12380a704c48b1c0b0a5c3d3c74d0f4d380e23784ec9bff00b402f45918b2219626fdc6bf108537e663f82349beb17b41194df18dfa1da42b44def8ef2174a6f5c2351bcf005400f81be9bbb377433d4dc99b923d026e6cdc71b9937863328de09bc737741534de1854e19e46eec6e30ffd137628b84dc9bab11d42764dd1805a01848ee84d4908719b4340482982a6053475f42e990860ba436380a901560bcc414486d85aa09fc189483f9e8a053c76d482990860ba4414807b002a007c03e830d05aa20fc0dc81a91d8a053c79948518cda1b0c3404843803a02a4091884310d20b2443688489087210c3328289003a02a40918133026a02ac00f81dd10a205348714851905201ec00a801f00fa438c080815310a23ad470b8d0903d2359c7594dcd9dd6054c75c4dc7829a053c7514dc38bc646fa436c8431052370c436828900f601fc33482a70ea21d4c8478761052a0be40d281a904ca08b441f42e99092210c05480ab05d201ec6e38dc31b93053c7684dc780fa3d046e1c2db10d936fe12b819903bd36f612890ac933726dc4d2833b133506860cf81a10cb136ee03b823b23610f2620d831d06f64a0c1e44a01864228026dcc41f063a16141bd4db78b0a0de26d9c3d5231e36ae2858cda9b4f01e420e877c9b4714cc28f4d9d82d2050a6cccf1507363c426cac04300d5204e40987f29b23407433d4d8d87c60f7c7524d89a37a403a6c2c7a10fb535fe637837285570b2c34042a3854618ac1554d7b89ae0f0a6bbc20d18e535ce026810c9ae317341e246058b9a18126b7c07f04b202d26b5c25d03b91b3e36786e89ad301446b3c57b037d358e02880289ac309f416a85f3011208ca6aec23b04d6083e10791cc9ab315f42f785f10129355611d8187041607e26a8c0b3014e077c00c806c8e2310bc3884091819e02426a6c25305e535262a7856a9a8b1b0c3574d438a1a1aba088c50d092d042e0888017021534fe23784968e230ca41c441578e22055a69ac78b0fb534c62f486ae86d71a1437e436186c2006c1b54d2d8d7e1aba694c2890e9a0a52691c77f0e01347e284846f093132ce2ee8cb29a3718d42b44d1588de1272688c359093934361aa8d0988da126a682c355093d33fe364854099fb1b148d74cfb8a2a1ada67ac28905b60a9a2ebc6fd0ef2175a679c46d093133c61ac857c99df039c0a14ce98c6e0a5a26fc51709bd339612c82ee99c71b1c3574cdf8ab615640144cdb88ea13a2669c2792545328e27a8ca2999304040ab4cbd8ef21bf265dc6910c4a19e265bc193040132ce03c8077194d32c68de8678995b10ac22f80b4994f15442eb4ca388ca138264fc2592339002602b8777229e435c8aa800903a5326e03c841f0ef9325e00b81b8992b142c2764c918096023a646d0f1231e0c8c8204c89809a06fa642c37507a2018a63fc65d037d31de05e83e5006e021a639c0bd07ca00dc1e34c6f87a20182635cc6b1f6e0e747d84c6b87220e5c7d94c67807e023a631c52b08ea139a62fc16701da050a2a4c5f30819150e2a4869f0a85316e06980452075315e099812298a711d4283852309cd313e09c8122989702fc01b83e7010d03d60a190c901ea139a623c03100c516962d2841708423fd22d2d007082a3fe22d1c5a30b4a1962621c5610cb1310611486ae86570cb41958658987b47bc1b94c118a1e10125aec7190a3d2c962148388961b11b424b4af38d8e0c32500c3a5071127be20b877c931705b405a497f860a1aba4aac39f00c224ae378872b088d227602687e4911f05bc091488d826a449c00b806883ab10640ea46198c421864357487381661182438c5110d5d215e0b8885690df11b43ab48618a72110242fc31706e5215e130904690ab402c2129008908b15d432c48318a22126240ad04d037d186e21484608c2b186c30a86ae90230344200808e86030c0435741c18382203e0138364901b1df435886e723de) (q (ReplayFast.packedGroup 6 0x18e296dc7f5211e0a5431a901ea06711d48195283a506403a96cc10b19694b5e22b8540a5ab153c79992caa5a70a24969874905294b4e2a887690ad54b4621e92cf8bea188a966c1af25970a2414a516ba2d61a42964c6fd0ef24b12963d2c11841287e2ee8a1e9a5317746944331804e006c19852c58aaa17dc2e851878682461a694c3410aa21a1c37d878b230d29166948690944729142f285e31445291652285e7179d287e2f085df143d460e3bd83ec86630cc41919182a58715f42dc8362a58312cc94b4bad8a0613fc2828baca57f012404752bd8a0a2cfa95dc50517654ae62ee921aa56f12cc90452b38bba2d0a958c62b0cf54abe2fb9266a55718dc24752a98bbe17745e252a78bbe17745e852758cc619ea704c1011c1249d2952c4270866188a951c1ad1a91370e34286611b854a860809156a53f109c1ea529d8e961d343bf86910c5e123a94dc5e320b14a66674848ea52f04049044d239a461242904ce0924114a56194842f07a94a4e219860ca51f177437f528d835a1a1c943c5510bba41442b552838512389a93fc5570ce2196289ec51107e2109c24b8471227949ee14b828914bd49e60bd8175125949de1448a62a4eb490c33c5273a31e11342074d4585aa3512938c7db0f1640f2937c02500360432936c455016949ae32d86c10d5d329e2ee8ca6a4d30b4c68752678cd20b6c35c52618662463a92fc671095d496e33885a8a4b319b425752578866096c1038027231d48869108818a4ab059c86452098cf21fd4847879f2411494e31b848aa4a3389c33f524f8d0a486a926c6ff0df61fd48399149a29219ea924cd23091d36666cc8e2ea48f1d0c14a5245835a490e89a87f4a48311e432c523f80a206fa91dc51722b548e60bd8be8a46b17745af4d2d8cb634b2919c01b037d48c631d86aea45f113421991a4a45312cc2484d458cb63512409c8130cf117662aa85f70bb1489e3a68296a28f451c8075167851204048b3900ea44b0d74911c1b70af948863fb82eca43f09fc8d2521d8df641cc83d521b8dfe472290bc101052d485625884b31739484e25884b317494846080829aa41f05dc47a520d820212443d3829aa4172c5c2fb8b1ca40314e490045d78d0e17742eb520999d2122a2ebc5510bad055e0808156a40f1a14902c6611961480629b8e0aa3f70b346d650c1818a430238fc41f0e3d40e62829038989f05bc627431f818a0c7a8ddc0c5237537e63518df8a1bf031486f509f80e6427a6d1c4171b45038606280e0810f00d4043509b82c6426a81fc5dd207d412e32f904a9b6f108c6db44df89e6137a8f5c24523991f4e06487d28623031c18847cb883e1f2a290c1650a411f2612387c88337066c8f551b580a246d21e1c413078546760b5919c9a0305ac89d486d8d8e21b267cc2db0f491fc60b887f099ef0344047488d81a62232676c0d30d05135605c84d48f37000c3cd4ceb80ea1a2c03c8cf920ca33dc03b8ced23c233ac9378d010c9a19148fd51978b2a465a8ffc6c11085204602388108db3161436c51fd84b602d28fdc5850b5221728fcc0f7053547de2918540a3e709440f14d7f8046005c0df44d189a200040058d7ea3db0d9c8998364a3d70abc0f051e9832207828f2c00b06e5477e06186d8a23b0344049429f84160a7a36cd11d0db1476e21c91d982e214ba0ebc18903ad474e026810ea397143424c491789f2245a8e2c0d70a85470e1a0833d133146ee1cf91d2a373061412481d098cf03346334109808203940988108a36b086c8d7c57b032606f28d6c46f09d146ae0b58ceea35302fc20c83c6a34f157c01451a58d8e188a1e1c31907be0f0a8d0c5992179467e06a83b500d53d5e15a8c9e9e9f3d3c0f58f56a33b10c4272852ea33703b489351998036041a62bc0e50562315a8cbc6470c7e193432986e104a2077a8cac04b011946461cc83e7006e02fc20a8317219e1dc48a787050f220d0c25a8440a31b453c1b95189808a0ecc03551878bc615a282cc6630a9e416433d50c78b0a431a868c18521a1461607b8ebea30706e42be4dbba39a1cc46dd4ec182a605347605181880218527abc1e91ead45fe629909ca2fb194c24e517b8bc232c24bfc511093d021e1098086860f0c1c4bf51798d621cac2225175830a07428b5c74d053545a68b48e6d073a3f0a8b4c397071e39aa8b3d091052d3f661ca8fd8a2cb0e7c7e6516383121f628afc5e5035e0a6c78a8570a2bb090c8af515b90260bb2868c1e721a145662368110a2af45c483d4e91a4f613320c7c18f0b59389674883e51c493d7e0f48f5ea29b144458651498c560a5a8a3c7f5228b423c83d4eef9dde053c75351439d5a053c77951418cf218e43f9513f8aa217742b5513d88de463a89dc4e5213944e62a78568a26f44dc0f481ed1f3a187c7bd51379ea23dcc0f5861f1eb144d6847829aa2671444679513187223f1a75ec153029a3af2698c65d1a6131062018c409a2311b42888d10a25f198435b51298cfe17848de5125863a0f0a713c7450fe9385e70b8e15029e389a70bc153029a385a891c1af0bca15c288fd1131cd944760088005190944661ee8368a22b0e541cd8f1e9c6338cc1c68e30a2270e541cd8fc2a21f1b9c87b8372a21b17c4357510981fe12427a7cf4f03da3de2401c8030529399e0f381e91ccd) (ReplayFast.packedGroup 6 0x2bd27a9c5e70bc22d1a767c5e925853b3604093ce9d8f3b1c7d18ecf04223d62763cec70416084c7664ec79d8e08347a94e9189a600347488448a7b702840558284a7b30b049ebc11b05a5080e1278202a08f11d482341fb83f613aa198c33107a942a605990a8a6bf028c9af50eb815e43aa854c0a70509070e0e190a9041a13329eac19304094f4e0b380ed02454f4605280b308c2188a64bc023192d4f3e1918028a73f4e7c56f84b715f94e7e259939ea79b14548ad53cb87b21564191857ca587006401392c2a79309fc11b53c7883a16929e2d39123494f0e78b814d1e894f06363827f045e4efe375830e9d23070c74853bd8b9a07e29ddd1b300194cde19783d294ef4cdc25e8a76a773179c4d453b784c218329dac2f71e7d4ece21a838899eb19a467a53b18e5a13b29d7d2cb0fce33d29d6d2a521e129de53b8a7b09662a0a1f7c43f07dd4eae4d189bd096227429d4c9a313a210fc4d753a78ce64e5432c5389a7122b529d2c02f00c14e8e16993a182360b3238fc5cd0e3d4d0619090549eab4d044ae4e639cc639247aa8f4c83df06a40f7539f897a2b6a9cec0a501460bba920c67524814e6e50784b314194e5614793948fdb012c3f65399942a29042588a32a72f02c41c45391814a029c3064e63a722398a9cac29100514d862158460a6830b6c4b85097a12e00325c3d341120213045c35341897612cc482533585a6003a5f5d341266a4d845f5520ba4162c629c9cb2b0bee2c9a9c8c1ed03ce394a9c7c67508f20a4432c533f96362c142588ae6a6774e449c7933e96a34cec54e4b3589662962599cb3316762d442588b6496672ccc25b84b316694e465d48c01096230b29c7c4b709662e62731cf771eaa398a9c6c2930649134602c84d0a717013c086538985b629929c3c75310314e1607480eb0cb14e0e23b8332a7030a2452e52fb839641b2976c0ef0cb130964e881cb18494116910912e991b4bb497d44838cc23644241924e8797411464683cb209122e69c084b7097622e29c0ca0d098622f29bfd37f096e12ec483537f9712130c48f537d911e12ba98fc1af263d0bc605280a305e117462a885d0a6f7145467c537984a60bc29bbc6850d0e2ffa82cc33520b14dce1a09372a6eb4dd427a84f717694dd65f1850117814dce19e8b80a6e31b1c18751a78512469c24c50178d0e13dc80b51a781ee1d1a881d1030ad5157633886590aba469a9b7c34b0939070602881c0a6db03dc9b652e78aa2177497348138cc2204a9b6c335093d38362ee8e0ca6d70ee426d53698bd6103a938d2710ba54d9e0c48dbb847636ea8a0c665228140762f285dd1461383633c901d1c194bbe3d3848e90070a2440152df810202d2929c1af25bd1e8625a80ff0df61d1c3d09252a09f33e482792ca8ba715442e94ff59fea1aea969c1ad25a51a061638680a4db1a1c9774def8d121a1c51d4c0b8d121a1c6054ca38dfa15446f74a238396162a225c44b24d91ece65187b30ba10fae29983ea943f287c51153658596210a9b1c04702194d8625f8b8aa6bf02c4230535d886243c29adc4770cb14d6621390f0a6af0ee419a8404a6ab1a243438bbea6a71bfc40b86b6a6a31a143438c388e5b10c41ea46d1830e1b4439691cc8f7f1efc33c534fa69e179c2ef8a30a69f2ecc2f08a18a69b0064013836298331a1c60c4cbb99761d3414a86310c5632c226ec46509b94d2e9a585df0bc228729a5cbc90bce28fa9a0d34126694d2625984b7097624129a3c9a3035228529a2c6890d0e2f829a1c6650cc62a629a0c4b509722e5a99fcbed097a2e3299ecbed0982248a99dcab109622a0a99cc2890cca0a92599cb4b097a2cca99bca95096e29ea99ac933121212c4490522989f648a255ec6610cca198c55e53338d121a1c60b53318d121a1c5ac4cbb8ffe32ea939d27308194cbe1278200a02f20143d79016a65b0c8c1ea532ba09e0a5a527ca4f0bbe17845134a4f949e179c5ec4a4d949a177c2f08a24949b29342f38bd6a113118c31b9088a65306a414a53278ab6155c82a5089a112127260cc6850d123062992c1a925954c8e19183d8a4b311b492c53218cc219945605311a62218943189006a63f4b6c17651038c56440a98ec0f719e54c6e07b8d1ea5ab06bc2f292d4948b17945225319835e06b44a84a45835e29122afc6730abe196298bc1af035a25620edc6530c92076a51cc5e11471076e0ed85a8a62b0c8c989c04f06c94c466588ff58df618ac7fa4bd58cc2198c5ea530f95564c363329156a61706a44e55251a03e18ac92853099e660a6a983c50509fe2f2a981c4ff26054c1627f850516814c0e2828bc4a60313fc2828bcc8f2f1f6c3cb858aa5ff142423792fd80a2013424e43318bd20cc297dcbe509ee2eda97cc5df0bba2eba90fc5e921e20f642138433243e0cc297bc1af25c54bd62f6921e97bb13e427f8bdc8dbf1b7c33d521b89fe486a6c8c5dd1b2240f2979c5df249d435696290d525d14bc62f286fe928f06bc0d68946a5df414481e500d8e9a403277fc4271dfd4bb627a850117854bae0288366a5d317dc33386b6a2830a248a052e78356407a77fc45721e10fb60a883ec9df73bd477f85851df54b962598aaaa58f140c96352d78a1e4b5a971c1a9136d4b8622d85429c0b381424852df835a256a96ec2890cd6)))) (q (q (ReplayFast.packedGroup 6 0xfde1fb84e328854aae08092ab0e8d452628185051761405e2ef901690071994401514382024522760c101290522062f7888091173b048a148818a220d649f8487f91162204279887e911713dc27e888a9dcb0d5458641fb8d1602b4054808100fa07ea709ce131dc93bbe8a794109d7b423c9654e479d7a3bba70ece1d1c8e38641058e1e9c8f08341088e469cbb15fc1bd4e45a3de515a70ece1d1c8a084c72e44ef88ea13ba921c1ad24860bb2a5bc027004a0a4a8bec51106b245f459654b58d0e177c28286fea5a71774969522799e236443e7862b244d50b611a90f9046d325627f850315f911ee012847b192a50b42734b4b89fe2d2aa59c68f28ed52c627c850315f552be27c84ff161152b627f8c0696ab13fc27c8b54a44717c41af9222a95708d4a54c0cf011d529e2ad81b5165903e614680f9052d529627f86fea9431a9434d854aa3bb477426a549d872a3462a43c10111951d163a286350ad951ee2f191029b1703140618d8a831706140c58294a8a3348430f8d0aa63312a41db530b8cca45c496552f7a6324c2c51e42a782020a9a4dac63505290a9ea3d82a70236197c52c42a7a90e0a24a3d80f7136a0a7432d8139059a199433d87f50fe6423c3a782a705b24b2c9b8917fa2fe197432f949d129945fe32e865f25ed26d6080917f28a226d4a3d8539026a36a41da947b214204d40a98c92a8a351eca2881351a1d5146a51865d008606fc0c981bb0c7a5144a5054a38cba010c0df819303761a9c35190a10d6608caa50d47b024a0e2c1d981351b3e36a46d08539082a1314867949fa1ee1ea2a28c6a70d460eb467690a1046545fe352869b0a9603542a283b5214201b400b917f28a152760d68a2c936b197432f8be7035a26d2a3dc0fb28f5526e0808920a8f7040432f88da87a30f44a08446b8bca51ea009c31b08d6004aa4cd0f70ecd525e1fc8368a92b0ffc64854938a9e37c2a48c3a51b3d523e06293fea90b0084a42548d8a521512936c5dd24d94cfe9cf933ea42b196c32f865d273206bc5f99215183d522e02287eaa913197432f87eaa90f196c32f8b04a90b1a9432e865f0d460054040840b06d150361b08c5c807700eca064a238cd6288aa41c5030e8d520612e8782a8ff3254a3ed1ab09cd51ee0d79102a8f3393c1cb8f6a901f0064407545ba8b633caa3bc1ad220551d649685dd126151ce2888359092d2cde59b802885170a2c14b54718d321a541178e90a8df0154061823b0e8151b60c88c88a87b50dc0f6943ca63f19842f2931ea8d7197c34585090d5d51a628b912ea8cf141c84e54658d521ab4119546393f606b44a25461a7760c8c006543988da33cca1c8496a8bf19846c8545d9d7e1434a2dc04f092d516607380eb09d1304622b8c109d6f054c75b4eb582a6053475a46d988461b62a2bc15d01921ac2a2ac25b040d514e28186fea8a305340a98c7c9d7705340a98eba9dcf3b9c74d4eed829e3bb2773c14f1dcd3ade0a68eb6a89f0e3c18b818908461f72a26c1ad0352279aa1bc031286d512e0188060a8931c2439e54478046041aa22c43109ca429aa21c431214d51060cc8098a87f132484e543da45609aaa1dc5950cb150e602787e4a86f07b402f5435a1260f028bfcd0102d645faa19c02d00c14cb6213932ca8631b24a17c50d0a9550ae00b942aa85b05ac0a14ff58d0a3fd26aec18704163572a15c02506c94e360138025271940b60b7902c985f066412b81dc97df01040864b6798362fbc2598c2e8017002c00887d891fb50ac5b3817711f950ae0bd8175126950a68cb8dbd0af921861c98860a84f015c15442e18bda0b8296dc25f03c5440e96d862722054b6e96d867aa84b0404a11c503241143f606190fd00c550862098442a83b10c41e948bfa83a22fc25988bca83f28cc52084b51185507626084bb1455206e3b9881aa83717d497a541989f21bfa9d7c505249d48962a887690ef248942b5537185aa09fc9b852a78cd24eba8efc23d23bd30ce9538c330bc62f5a90cc0552431505e2d08a00a82b1084867541380fe095c05a541188360c741b9540f81da3402a06c317071e121c1a1540b81a2109c1fa808f00360f4a8d6c509235950260618062a80f1dac1a2540589f64ada8a2d145102d500e21181850fb95006080907aa7bf144424b44918a061242367c6cf00c54f1e2ee87c721a63524912c5d3034a07d41174b5d96ba1d0204fc185013e46e286fc41521bd40f628a93c68ba317742e845d38bba174a5eec50317b934fe2f9922499e3177481e4b2d8bde33c2043c0bd010d1b0628393de8d031a14596466f8a1234fa204c66f0d821a02203c4090d52101a3eec5850fba431a9ffc39b006601829fec7210dda017c00281d2a7f713dc37d53f9808201aa9fbc0fb200d09de11b823504ee081a9fac5170f494fce022806ea7e301ec040840ca48301f404084ec966f4e54920487b966e17dc59c4821815600a240fc821097a130440f48219042130c43d53ef88ca123a5a8c42708c129de53b8b508c17182c10353ed9efa07a473453eba1e200329f4c55b1d9d4f9e2f48235046e15f413c855b040d4d6e33a935aa7cb4e4431153e3846a08dc13c8206a7c314542a253df8a46336a0e1c4d303860f5a9eec359081d4f3e2918544965b1a1c59652c38d122c4a7d1c5e70bc2) (q (ReplayFast.packedGroup 6 0x466e1f8932ca23312a4757510ba3363a8286dc15b281e3a5a865c0cb082a432c1ba914f0f22111c298919d1d9d432e18a904909ca3b3a805c7dd1d413fce8a783789eaf3a84795c13518df38543f8c3971d591f760ad815f02ba3a5c7578ea327a6049409a84a91c2a3ab475383970fba453c45990da8fbb128c2558c7b18f21cec3ee94811d351f762548f571d3a3a9c9e981351c2a3ab41cb81250fba3ac43f882f505fe3a7c0f582728fbb1f246db800718dd1f262118585031201dc12580570fba0dd40f58777229e3a7c86b87c9053a03048aa815d236e3a8a767c15b1d2d223675b83ad111a3a9a75bc0d31c8b3a4c038488d98b63a9406980770496015c2c28423062e3a8444681351d4601c41c583b506ea39147554e93826a3a82740c585062e108c1bd45918b2e1642703c3a5234137e66fc8e81072a3fca6fcc38d07223a4a5f5cbeb170f2e1c9a484c3097a24626f5c8c11223179c4884dd38bca178c51348bb8bc622ea6e8c4bb09822f9a6d2ceb7201535965678d5f85b6297a6a5cad105b629826a0c4a1094e1b822d3c5a725b5339e9c48b2e966b4e2467394b905b62cd2673cac909662b3266ac41712a932be45f941e994b040449148bd81f6040445e4c939b1a3c8a643cc871e560f947554c8787ce0f7c7544809818a2024a104c4b804e0674767836889ab06341e9d4c91b59044e1e9827f022652fc08d94c287a70a0413f818d09aa04d4661827f0502063426a813507a5135632d82d309a9263620a85390726111a0fccca902a633720d9cd25054e32d2089c27f0cb64e8c0d981130cbe09fc0fc936309ab532c1e9c2a71b5907e606083d30366087c6af818700aa049430f86111b5236d420c81f90dce512c9ff838b072a13546cf41f9848e01dc10487290efa07e40ac815f0b9a37ac6d884311b491356a448da0836709fc0d98c9309aa31e41538ca889ab04cc6a041b389aa03140d983d30062263403086e90dea016c13f82091ba2312c1ee83e3190e329413f8c8702a604cc4c681b3041213540628dd107c60f741e9803100c21ba437a8c4b02261a943208ccb19aa0c8c6734ca58cba197c6cf8da506460da40278138990f197c643498d84fe196c4c64c878216054ca6544d58cb609fc26a812505a6533226ac1b30226197c10484d5021e006c0278d65017237441ee86a50c82187c6738dd28e0710943be44d589aa187c66c44d58c3e054c65241b387a6197432d82090716187c30885bf0afe321c6528e070366352c2d08de5072e38020d9c0b9071600c432e865f03d20614865871d220e1bd438186e709aa06cc91683dd01f60cec09283610216332a643c65b0cba0e2c2df861107a609fc062839f072a321c6578df9024a0b4c6d64df98cb619742df922d1a9e16846f44caf873e0e6c1c5865d0cbe082437486f509aa0f741b08dd6990f15fc6a08caf193a04942d08c8703d248b488590ca9be702e46e84dd39ba60f946f94d658c3e32926a0c65b05a6324a673c3d50e5a0f64058814309d1326632d926898fb0c641ef94210b9a1bce3c7926307890f4e060865d0cb617b430f83d318fa0e2c30885bf0de6089c68b8d2129125272379c6f31a420e7c69246f387161a94104821b297a374c2078d651bbe0e541238dcb2976168494a86f31a82373c3948189277931f61e9861f0226197432f827904fe082463e8d211ba6474410d8051299e32946fc91191ba131f61e981130cbe339ca4b8c7d1932054c8e98cca98fb1974028865f043637e41b483dd022609fc10494cf23a6374463c802f00c21bc439594d1029a31f2a68c7d3088632ac208816b1bd5525e32f8d171902054c65a8d6d809e043a673c3d30cba197c1138d170096339c191949699cf0f4c1138d17009609fca6881130cbe34746738061005e043c65a4ce788261bc439591bb1a490f4e30f827f00660f4c1138d210736534403088b30de21e4467394211a39339e1138d210226197c39587d31a4e10c46b690f10116043c6808cb5029a339a6b6c4e51ada339aa68c65b29a535b632f814d196a1c7e023810e87a709fc30f8033066a044c352865f0bda103c38f8ca519020e6c10d94cf1bf20184378872b0fa632ac6b68439284232841e984e518fa05348e98c78a8430f7ca104d6d995e1064396844307be328238fc1130cba196c13f820929a20e2c1cd83910b7e18446908e071bca15fc10d8d6d048e4a5438f8df2a9a300cc32d94d11a42312c37b88b300c2534e0929268a9a300cc32f94cf00c21ba40a986f523a6312c66c54cf8cbe04940938d7329951c7e18c83e50e3d025e32e865f0032025a6f5c65d0d4e0a042f68cd321f201ec6f5411381ca044aa66c61f1b51044e13f865b02260b4ca668dac8227533413f811323f7196c8fd54cd84fe0a9c08a94cb8cb60b4c6614955818a2552a64c2a7198532e66a782a71971531e1538cd0a98b31b41538c3ea987196c1668c54a98336fc6de8234a97f196c1698c549bf3009c00d8df8a913012ca4454bd8d4a197432f836100a2102c1918366a97710f42078c991b964a5426a83e31b9d263632f812502160b4c0938cc28c0b091c30248af931a22baa5cc2db14b926360bb8175131922be457817b115103ce0798142a7f303549fc548385b62952a2bc947131d510e06993f1808a01b2271c0d300e1) (ReplayFast.packedGroup 6 0x3a5c03a809922aa453c8d890d70b223a9c2c290e5218d164621680ed1d2e01d404c8161016603c4077802518f631e42c0838b0b39160695692190afe00cc500444ba9c2015c063842d02c203b474b8075013246c439f90d7089614861888ea28897096474e8189218e50ea216c0ed1d9d05860b08ea300d20bcc15a8ea0861310c475441ab856a1f720b0c0ed1d2e036c0d581610e1610b421c843306123aba216c1ab01e203bc63d8c790b2218340d54309a1363aa20b0c1ab085a03b474b816122163a6c02b807501e203bc04c80250e82112c7578309082a50ea184c02501de03c40d580ed1d2e058403a809922163a6c02b842d0e8200740348411016a112c757873d1d56160406a8e9f06123852225cc7b18f2105c2108ea70b46537c85e442d803a01a405b80c9016a10b475541ab81da3a5c8858e9b003a01a475881ab016e032405a8eab085210ac2138ea71d5e3aa426b8db90eea14820d5ceb101da3a5c0b0910b1d36015c03a8099035653843a091550e32453c08a844b1d4e3a046db8ea507164fcc637444b81da3a5c0b08025003a01a42548eaf1d5a1ad42908da30992135c7558ea9164a112c81a41ab8ce215fc75880ed1d2e05848858e9b00ae01d407880ef0132036c0128017004631ec63c86590aae081c74e81890e5e47ac0fe82090b9a3aa4a70874122c61c2c0a081bd09923a6482481ab1d5e1ad459154e1884a108ca70543b89523a9a397c0750132036c39791610e16478c0a08423083e132475390651d51442e9a4910aa2a331e463d86712875442e01181dc8133442c11c802303ba442c04c8eb1049a539204cd10b0472008c04c510b9d36090c74e82390046081a6d9c4331b65350604d81650fba0ad47514b8f885e28045c78e1499ab058c0b28e971d462e3c092910a971f00cc2998cd48dc30154299841701921df43c687d522a20f7481a84c901c51b7663d8c791a823abc75685331d62066474e802700321b741c4941707163a94379906508ea12b437046f3883210f47548c8722a2173418c86f28dbb3ac474e824700ee0324053842f07023aa42e6851900da385228cc533083201541cf8b9518a62e9c5c784470a321b72a7ec15f206d076e14781db0abd53ee20c8423083e3aac7538ea90102173aa7cc419049a4552a7ac15d1d4553be0f59408a9db1e443e953bd88820f7428d9034a2a3032421e8ea9190e104c220451b8992146a1bac3751d36187c9168e9e86eb0c5c211838f0afe0dd48a780590c3e3a7c06181ed04823a6466082b71d4630bc3ee82451d391c6e060812d00c11c0e1ca84230e060594751871b0afe454238dc39508461c6c8a8c0c91d5a14cca7a471b8b0a3a6c15fc2bf23e51c0e1ca80c90846016412380770efa1b9c381871b0b0a3a6c6de8e99006253b4031471b80ee091c211805901921c6a381c05901921ac48f794ee8ce70e348a84167848e4ef2034c6731c2a01a41c581671d56028c75693f107323a92339c06902ce3aac1cf8eac80d301a438141598e561f4a034c1671d56032433980691d36015c0ac824902de40dc7574a0194023a92a7bc0331d49217e1c6885ea9eb37641bc416782ce38541da80a31c89059e0b3870382da3a8a0b3d4dd0182059c74b807502de3abc0348e9b03d601a474d824900ae056430783111d621c0c39b54cf8c1e3ac2339c07502ce3a5a309c1a1040d0476061943680d3047470a934900d10476a78811d018201540b78eaf02da3a8ca678159015e017c37788b30e7e4d240ee8c2f03223a7474c829f048a3a7c21284171d62184c755411d815e02a463d8c79006200cc74c8ea50322077c0ee8673057a04746b154f39d3a3a6474f822d04162512034c0a3015e077400c811900d1533e05180af299e4d240ee80191d273a4c03454cf815e3854a7990ad299d53ce70a805502b215fc2cd85a11d623a9c211816d02ce05bc7518e971d5e093435a807501824a423bac7190ee953c60968eaca9df15fc94054ed84a236f4a67c1e3299e3a62a75c41306320f12a74c4150f22453c86754e7974a30a42588bfc929308b410581ed1291539615f8ea284df08ec105826ea9c7035c7558415082e538688c8ea68fdf08ec10587ef287940de20b9036a9bf0ea475554dd8c3e3a7a75bc0431d32079c75b8e9ea9b7187c75554d9875a39126a8c3ad0b4235441c454d7802a02040508ea900da0ed475583ad299a3a9aa6ac0d30169534e0ae823f0ef953460a18e96848b01dc1229154a99f07a475082b71d35358e1928d62a99b507c0648eef29971e444c68eaca99318447585441847208ec11e82411d3a3a6ca208eb0a97b10e42198eaf1d5201e40af9155229e507ca0854bb9d3e07b406582411b7e09bc1058e9ca93b0bfc75054978d6a368aa44c5fd21f23a6c4468e9ca903031403154218196111aa0fc3931d591f8e7f98e9b03221f8c8a7932d0afe07849a4c2b71d414cb61ca873988460de216ec5cd047601dc6aa820b0e6645843ad873923c6181416e82708997132c0365269a1623a62846c24721190cbe12791e11d36194c324832f016210cc21784311d623a9c2d48eaf0b0a0bbc75186b516510cbe1978475231d458e03b9162a45b079c0f58e991c2a47467f9863d1d553fce2c2842301963ab44c683931fe61e428dbc0cb049607ac8cec3950db1))) (q (ReplayFast.packedGroup 6 0x1dc06485a31c2a015412a82531d623a8ca7a94f8844b16640feceb10b9a20d20ebd4dd1d563a7c00585a31c2a01a487c91b5085e3a9475480e180660e6c404400b8c3e002c75382030b4638540348eab01920e5420a82251d524a2c8a7879101c23a7403f85fd1d3618442218eb11b1a092c30291b503d23a62070cea70406168c70a8eab044a3aa4945877721ae105406481fd1d36090c0eb80e1048b0a7480541fd844a3aa4005806903fa17f475885cd10c908960058069010217f474d8ea720e2168c70a86111d623aac125860503d23a6430b861d18f631e410e8e9d0e063abc12286af044a06ec852857b081e1cb2122c5a31c2a092c30281e91d32087474e87031d5e3a841ca83f71d4a0c5c3e4421d849e43a2005cea70406168c70a8c7b18f2087435486ad048a173c308861f1d623aac1848e9b232e5304183859f0de63aa42188eaf0e063a74197800b0cb11bce2d18e1501924a2c8a794ca8613082420885a31c2a092c30281e91d32086c74e870303120c22302c5a31c2a03248ce45cf84fe0912183cc2f104a08d2122c2030c223ac42d18e150c3e3aac1ca80c92152104402a809900d2173c74d83071d323a8417f8ea3056e057461792b51d3a512c45982448b9f168c70a83950822092c75082ff1d4605740708ea908623abc3e986b525121e52183d2651b7908767538c7b18f208748548617060d087630b8209040610442d18e1518f631e4308861f1d623aac30e86af043a089474e8e99030e1c0c184d08d1d5e17341844307860e3a8228cc3952901080ea6d82030c223ac42e78e9b0b0a3a9c2bf86050e223aa420f85a31c2a01a40648519049e43e4142843504363abc74c81e900623ab4370c39f0a6624aca4045198192184475885cf1d361614753857f0c0a1c4475480790496168c70a8e9d0b9a1a0c752832127663abc28c8eac8d07107c1cd8c7c8c0b173c74d86111d62092c03483a91d56181487c84a91d3a3abc03b86dc8407173c74d857f00d2184430f827b04fe3ac4755824b0b0a3a9c101838b074a3ab4752860521f202d474e80810a721bca302c435085e3abc75480790db9080e064806929f6168c70a80550d061c4421a8ea91d5e01e4a4e8ea30d6a0594358875b0c0a080c74e46dd874a3a94756838b0b46385466a86e087a30f440314683816a00841c445cf8afe0a7a2e1c24122a9168e2d18eab076a035472245a38b46057c75784a91d4e533486d8ea88b4701a42d18e9f01a6535c2e186830b9e3ac475784312911170e75494cd0b863a9a2e7c5150b463a7c62d8ea50b9e10f436e83ad19da0ca475685431aa20e644ce8eb71d351b7620b85a31d3e316c75285cf01923a9c1c683171bb20dca341c43304aa53522e1c5a31d3e034ca6c45a3813201a463d8c790b463a9c75083ad026a170c091806f014e1294158801b0b39168e2d18ea5008a0ecc750813500dd173e29c8eac8b470c5c1c684152882032402c809900d20dcc8a7915500ea53422c8cea71d3608f402c80c908223fcca5e8eb083333ac42198ea908723abca0f831d00f20164064841103323a7411d815f21e514860b294e488cf1b74233444b873a3ab214fd34923e5079605290ad1d321bbc39f844b1d460adc0f2829f1d39112e05290ad1d3202dc03482b303ca1fbc74e442d80621c6a06dc1eb047a031c04c8069116645b403290f501b50dee7568241018e0e5c1b88e9b245a1b621b8c2b723d10afe1cb839d1d4e40c475241fd84be166c82e41618642381a078c7290bea01a412e80f11d3a17340b08ea70b4242e474c8d551d3e077c00f86dd0b9e3aaa078c41f1b7e43dc2bf85a101e23a9a0b0c25d063a43dc394841f0b9a05846aa8e991cba42b20b0c41f063a43dc74f8e5d057d05060af8da680170abc75040098012002c1bd40f1863a0dea06dc1eb29de00140e840998132036c01280ed1d2e01d40b0842d08963ac412a825f1d3e3a6c063805701e23a9c2548eaf1b663aa484d841d21dd03c60b0844b1d62097c74d825b1d3a062404c8017014a095474f859100ae03b474b82611d46031c077842d00ea03c406d802318f631e4a7981fd02821c3438587310e8247ac21082091d5e06f4255884483fb005c0b080a508963ac412f8e9b04aa3a7c2c8825b1d3a148475081890132074c8668e1500ae031c21680ed1d2e01d426481fd0dd2478c20d841506e23aa475594ef205253da0fec4c902c2112c758825504c2096c7518e9d002e029474f825f1d361644a798ea1031202648668e150166009401191610e0a47ac0fe8209037a463c2b1857b1d523a9418e83bd072200cc1a2459183d63a4c70a452182c2112c758825f1d36015c0768e9704aa3a7c063842d016601d404c80db004a1c748b6910522aa050420d8520889716440b0844b1d3e094474d805701da3a5c1278e9d085a01d404c94e123c622340608e148b2303b474b816108963a7c1278e9d04a23a6c0c4842d0166026406d802522c244140fe81410b9a1486264918f1d51112e2258e9b1d4203bc0788023056e45440f0444b82c2029400b844b03d648b470a86831d4d112e063842d02c202cc0768e9700ea0264012844b1d5e10942c88e150b463a9c290857f075a0e22290c057018e46c439f91631d3a096429045a3818e161486891d11d311646216805701da) (q (ReplayFast.packedGroup 6 0x2e04c806900164d24091409d901a000428c400b800a029463d8c790236002c75384a5095a1e0a005c11b024a3a7c00280b7014a168c70a800b0dce50dc934400b8236049474f8005016e02942d18e1521ee3a8479590b11d3207b4a1b81e50afe0de4211859b1d6100160028eab037a03c4753809d1d36002c2d18e1509523ab4757839f0a66036c3c89420833300cc1cd9480800b183c0788ea70852168c70a800b013a3a6c0f580c700d200140ec8d6f1d3a080c2bf90311d4a00cc0cd8781116645b402f81990dc9066e0cd80f11d4e10a4101857f07120c540eb8ea91d6201a400281d91ade3a7404c87cb099212a47578163213a3a5a101c1d71d523ac40788ea7085201a400281d91ade3a742e6809d1d3606f4005823d0b4638540f5908b22b900160eb8ea900f20014005809d1d3608f406381d71d5201e42d18e15037a03c4753842903d616042bf82bf1d5900160de800b013a3a6c11e85a31c2a07ac0638055013201a43ec87d7000a0a7495a90c283b33a8c0b29118833703c40cd41d781e23a9c0eb80f11d4e0e0c04e806901e23a9c896800b04ca3ac40ec826306520204214809918f631e482b84a5034200a401581d91d4603c475381bd0016031c04e8e9b047a12a475786b502ca129419484290b4638540f5805518f631e42ce81fd1076430a0fec09900d2049409182b11d4107660788ea70852168c70a800b013a3a6c0f580691ade3a741d487110afe466c8ae8ea5220e00cc373844b29dd075e1d48710837b03c475384a91d5e105c21294cf1d55066614e809900d24ad20c2c585299d03c62d18e150fe203c4755800b013a3a6c11e85a31c2a07ac06386d9299d03c61b6800b013a3a6c2d18e1500d246dc2c88eb101e23a7403f91fc81e3027474d818900ee10542d18e15072a002c11e81eb018e015440684150b4638541ca800b013a3a6c11e81eb01e2074439291070dce53bc0038c3c81e3002c04e8e9b047a031c122409d8016031c2d18e1500aa027411c825f04ae09747588e9d1d4601dc0788eab083206647538395030a3a640c887e3037a15fc30386030d6a17347578ea91ad2432c3398ea4837b168c70a800b018e027412b8e9d01e23aac0cc8ea7072a06140de8e98833306640788eab013a095c74e825f1d6202cc00580c70b463854a0b85a11d4a1c443418ea88333027412f8eb1001603c475582571d3a01dc11c80c70b4638541c581851d32075c0cc81fd1d4d06660cc857f037b4d248f44199833206f20ebc00b013a08e412b8e9d01e23aac03b81fd1d4e07640eb41fd8dba44620ebc5a301e20db41db40f1813a095c74e825f1d62002c06385a31c2a03c41c581851d32075c75083a9075e3a9c7568ea506ea0dea0ebc2571d3a097475181d703fa1cdc18841fd80ee031c2d18e1500aa534a0ebc25f1d62108c0cdc3a91d4d061601881ed00c61bbc39f826e81e3027412b8e9d04be3ac40058c7b18f203c475385a1164a1c441968ea90b9a06148f4935b03363a820c2ce9d04ca168c70a8e99045a07b40c240f181e2075c8cd8ea883af027412b8e9d04be3ac4078842304ba3a8c00580c70b46385402a81d705ba3a620ecc5a31c2a07b474c81d7832235a2078c5a31c2a3a941c880f1013a095c74e800b04ca4d248f489491d3103c604e825f1d62108c12b800b018e168c70a857f03b2075c754919b1d4a00cc18b839101e232120ebceb11d3a09942d18e150b9a03c44d083911d4a35a474c822d030b082c4ab40f18b4638540f68e991d4235a475283751d59027600585a31c2a01a404e8eab225a3aa40c28ea703ae03c20c2c09d1d5601a421480b5004216841d48b2481e30274755806901e23abc2159413016a3a7430781fc81e3168c70a87f1083601e404e8eab0016031c2d18e150c1e3ac412080f122a648642bf8031215a3a62078c5a31c2a0264034852102ca3a8c07881230dce0494032409d8016168c70a809d1d4e06142bf859b1d6209040cc81bd03af07b474c8ea1056e42c20dec0c70b46385428c802b000e00cc01887bb1d4a3a643bb857b03221cfc92e81bc8333168c70a86e721ee4cb20c2c09d1d4e002c13285a31c2a01a48568e99006207b428c86ef0e7e52ec0ef819920b902762d084670b4201a421b905c80173a7c005809d1d36168414f409da9ba3aac74f8069043a027420c84131d623aa412a92de813b3a7ca648e9f030a3a7412194dd1d5603242d18e1500aa027403b86b10eb20874005806903ae3aa404080b504a63a8c2548ead292e3aba0ebce9f0406061474e824329ba3aac06485a31c2a01540eb809d843a061474e81891d423a7c1018069013a53d412982ff016a184414280811d62082475485cd211908760c28e9d0486168c70a8ea129ba3aac0648e9f0016080c02a8411086a10bc21b8eaf1d523ac46a081d78b9a01dc75c41858b4638540c28ea103d23a64a6e8eab01923a7c005805500d243e410e91b5086a10bc21b82ff1d4a3abc7548eb11d460e6c03c824b02ba40da0c2d4dd1d56032474f800b040601a4750822521f2075c2088435085e10dc74c8eaf1d523ac40c28079049635043ec42259d42537475580c91d3e002c10185a31c2a01540348e9d00ee090c8ae916d21ae093c11280b5082210d48d88d411d5d089674e808110660894754424f9d3a) (ReplayFast.packedGroup 6 0x4f3c4198ac6906b50e436946e59a3e046c07286e4906705ec5774825969205ec5e5472d88ea1ab4337834f06b233cc396826e901b1ea467948098c5a2d8c0ba89308faf202468f84750d5a09bc3eb880907ba125c1a7872d8e5a1eea404c7d70b6e1f5c40487c90b72148c99f48098bbe2024581868f252d20262ef8b2a8fe305ec5f647ef82022d323f1d2c717e91f766b28b228fb30ed431147d78f92148c16a85e30bbe30740bd8b6a8f931ab43ddcc5f19b513b632586430ca2195c309432f865e13b23d4c103020a00a2290c6670a4111ee064898c879f0f3c23d47a180ee51ba3cbc50319911e5620d91248f070f7ca7547818d92164213ec6c704f91dde20a885e8997034c26547758a224dba0e1d10103851d6e2f58c108eb302e4a1942e184fe0b8238cc5ed0e311d06236945c8e7b01eca42473781a25252241c5dd09051cd62f693c084ef0b5413b472f8bda4f8a155c6bf05551ca62818e0882af140c0ab471d8d16411a38cc2d52791114628784508e2b177493844f58ab24c9a26ec4f509b9157e147855e8e1b140c960470b8bd648ba381c1bb037e064ca3243a38746186a379c04d21091b96083810b009e19ba36ec13727f10c0e025832307f20d9217ec2fd06061aba36cc25b196d1b060b286b52521066e0cd8df9072e0e4c1c78e7e8337066c360839d07323a22360cfeb073e39f20cdc19b1fd91ac688f8fcc8d0709740f1467386424442316c17702f623e2303c33501ee126a221c4430da518162f6827f06ee4f22301c10506ae126a2fec5571659173e23684ae8b87197488645a389723c922cdc54f0bc6414481d45918a1a1512101c65f0405160636292d68337066c7fe41ab85aa1b1c0d54197832e15d46444491820212422b5c1af1a9114862aa85f70b1513ae0af815d102503d607a84ea8433021428287350431147e2f394a489cf01dc8b744d198be1b02233cc9723a50caea5b832a889703949be444388da33cc24b804f06ca00941938323064212bc0b78133224e048c62b800d209510d62a791330a2203dc5868335048910be0d6842d8dfa1a443b4874d07ed10862f281af0f8e423c1fbc9b50ad50dee27d87a086f30b1c4214377837606fc2f691f486eb166c96d41c988620722197c143029205ac2734009883e002218fc31f1356266c18f8339133d0c7e8e1899a8623040407d891c8613140c90642f1884214d41b9949f09890b7606382f71ab90b0620e8d7a857f01540f5823d21850af637d862d0ad10ac635f86d2853f178c2ef8c3484fb0b542f6946a84df51f46ea4257808e33da12ac047011d093e0d69308848b06b40e9829a844b010c037421d8bd61b1480c42038d8a350a0fec5dd19450796316901e83af1a7c20741118cc619843158627180e30540eb8c0f139206b414a87490ed215b408885b31725074e78a856c82230cf40e9811083b31a84356948c83af198433185ab1829074e2368be482230cd419e811117c90726191918e838f00948cc41bda58a15543cb41ab84fe0c2a0cdcdf907363a2a0c2c28927ed060e236947281e30d444bf40db8be215f204ec6550c8e0b0204cc3f9264501a6073909c8023031c2e1400b819227ba004c3191ae100162d18e1529e2026474d80110012002c00280b70b46385402a8ea1056a3a8c0ae82490efa01dc0348e9c80130014a71800880d3026474d85a31c2a02740f48e99000a002406b8eab016e029403491b51d4a4ffc30886f11d621caca7d91bb1d59027604e82f501323a6c005910700220a743728e9d000a002484c8e9923724e7475140d98a6e147a04ec0991d36002c8838011053a1b9474e811b000a002406b8eab0b463854454827d265e060c0e88ead01360c7a04cd3490023002404c8e9b053e19c40084099800a002404c8ea709523abc0af80d71d56105c75685390b4638541cf91c5001602dc02a809d01b60e0c4ce8a7b10f2036206dc9cd155a217406cc1c70ef90276002800901ae3aac04c8ea71d5a14e425491c51d5e002c05b85a31c2a01542bf8b8f1d5205040e481cf12c9026600590f7000a002406b8eab0b4638541ca8db72991004600590f7000a002406b8eab014a168c70a8c7b18f20a7c2bf8783094a3a9ca71928080173ab400285a31c2a00240058e9b053e19c437380d71d5602dc050809918f631e41cf812d085a4ffc74c8ea5104a064415e8d6280171ea437380050012035c75580b70b46385400581e91d323a84756839f025a14e438d93ff098a00ac752847d236a15ec74e880104863a9c20a84d1035653d2005c0050012035c75580b70b463854756839f025a0192004cead1d3e002c74d823d0b4638540f58005016e00441cf8eab00120afc384812d0afe4ff2008c5a31c2a3a7c0058e9b01b61c54004c0091d4e12a47578ead1d3e168c70a8005016e04b40af853503023a8417a82f71d460ad417840099d3e002c74d823d0b4638540f580090dce43dc883809d01b206140e9801106ed03662d180d9000902762d18c6e8013168c70a8e9f00163a6c0f58005016e02640348009024604947ab80648013168c70a8e9f00163a6c0f58005016e028404c8c7b18f219d40048eaf09463ab41cb842d00c6019474c803303fa41346b18ea4801308f42d18e1503d610840af8005016e168c70a80550012061475583950139)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c17c81791b8e152ca0582231e323c1c53183bf1b7519ce80887af0d7a136e26d85c114c517262d5867287d30fa46f9403f86f61a84356817d007e0de42a28c190a2a172408594b110ca16f42db85b10fae1b3c45388e311c2235c43cc54f067a09123ebc97715fe2c0456d854f0b360914575833507320e3c22b875b0e223c9a367c4b915ba2b8c4b98ae108ca153c21781ad048a178c14d833515b21d0c3ad87af26d51726a1c91fe807f046c01f413f804a006c087403f85aa0b4c35686a1291a046c3eb86a10d5a046c0be837b21920c9c08588651dd200fc717854b00aa01d4432810b02f205d40a788db11ce237400284b7027e502c111822b04521cdc7898f051df23c2c7888319030e00f40f686ce807f042c1bd90c910ca3ba42e4803f029e00122e4c6ad0d42467c2a543278d320b542e4832710f21a8435688351d7e03dc14b874d0ffe2b5c1768ad490f30a1c144904b14a5210e08d8106864f0b5442483270b911ade08890e2864f456475f87410d5a1a8419380e50a9633f466f905e8b931eec0be82d50b922b2446a84bb097216ec56a45c98d4217241bc82d502fa21e442145c986f6306428a82d515ae294c56594b115922014334828908ca1d0c80887af0c72136c35b85c915a523be080914490f32b5456484b708b62b12421c6ad0d42152a402d40114a505f635686a102fa152a400c10116091f260808a5885bb040458341d980a215ec400417d86f6076486482dd1e8a0dec3e481d9219205f41148133111505f63e4811b0f920dec0ec90c905ba3cfc29882d505d63d1c7a293b5047e049410488051086390c0be8137007e222a421c2d5059a0824061943d03d63cdc79d85b123d1201611f812502ba23ba16ec14f05ba3b6c3e4880505ba1a8443c884291df031c13594490301210e09c81150e3d0b763e4814f1086053416a811b02660bac0028f1b044608ac1148f091dfa3c3c0f682dc90871f240a6884290f3319c22890a0908704cc09a8e38907f41ac6b648058d5a1a8475f859122b246ac39b9439107d1fc605c8dfe8f931f243ebc74120c63afa3e4c37b0d5a1a84104810b0f7614a486484a910ca3bcc79480590a96222ca058223045608a40ad8f2d1e123bf4787841b030e031c6dd47c381f624aa3ddc6ad0d4215123b7c0fb29350dee35086ad279e0dea372c28919e603dc87144e981f632921bdc2d506f6492c56b437b89d20dec16a8ad506f614ae0bd8b1a89d30b54295876f0dca14b490386ad08ea317c27485150a560dec16a876f0dca14b43e187bb098212cc59a811b11dd1b963dd876f0d0a1ab423a82d50a5613fc8d386e514a51eee16a8acd0edf1dbc27f86ad08ea317c27485150f7652e48ad47bb823605d446f476f8a56493a3a3cc2d02f62dd2396c4ff15dd18b627f8b1a86f7134416a852b0c5a0dec35086ad106a0b5448e8ac886f71a843568835192a0dec5638ad7159a1a1439685bb8b7a2b121bdc6a10d5a20d464a876f0dfa1c0476087690efe18d4955874706f20dec577918706722c542dd8ade86f7040464a8ec10c6e1c043bf848b06f612c42de88d68edf1a1492547479d8205ec9c0472d867210fc2588d2302a61dba316c2d50a5616c435086ad0f7616f463183cf0cda11d41c48835095e145462f8dd507721a043a3862d0e5a2d4a316c52d0d022014808862d085e2b4486a85b716d51d1e1dc87c90e8e2c0c86a8b008e8f1a04281810128a61d1c40b862b0d6e05ec90547c98fe21a04396c50302021c043a3877f0c6e122c57484b1163918b64c8899725d2264a296c503169514ae31685bd0f92148c39687d705aa14ac4128aef0e1a05ec59f452b8c5a114c42186ad0f9214b429585230a2a1cb423a92410d421aac43c85dd13de263482249ef98561c345ff48798b72114c28a86a10d5621e44c6c5f519a6188a43cd0450fc5210e3e485230fdf0b544c6462d8fde046c62f862d0e5a1f2429182d50d42210c2db82d28c5b0b543e4852310f218b42ee817702f623d243cc87902ea51d24dacbe70bba2fa24cfc91b0bba247a4cec0bd078d210e085884317d64f0a4cdc5dd17b1263658d817b15a92526a128b3e925704044774879a46a2d8a432c10101f6236a3f7c72d05aa1fbc43288790d5a1eec2db85b90512247490b874d10be1ffc597933b201d24760bd8afc90f31ab43478ac90f7604042db85b915aa2ccc904486585aa1cb43f788650a621a3c43c8a6d020216dc2dc8a7314ee482243cc72d0fde05ec432c6ad0f7616dc54a81010d1e2ac490488458b7229da3ddc5230f751fbe43c87ef10ca223442285dd155e05ec3f7488d8a461602432c7ef10ca2232454c10116051fbe44686ad0e5a11d416a8c5f09d2145445487ef0bba2b4a3f7c2890fba1fbc99587a4915329bc2ee8a70911b0b544468b6f0bba2dca446c88d0bba2c8a446c6ad0f76148c0bd8c2a90f31f5c57c82d50fae2b1c35087d70d5a21940bd93cf151521963e48515103333e440c875319e9217e3a1874f19e921160bd8aaa9067500457f472d8d5a1a8441a86e505aa0b3441986ad05aa1cb4350884505d621bc23a8cf3092e4f3c3dd80f707f246ac6e487dd0bba217c4328879264212f493b900690f34e2461c48659856273c9218c2890bf2ce4a418ba6908b11d4a3f913290671f5c16a86ad0d42) (ReplayFast.packedGroup 6 0x36ce9a584b3269d24be0ba817b125d369e6d38505178d369e34790229b474afc1194d8da72a412a6bdc67508da3572496c5df077a4b2248dc92d0966246a6b8c5070d5d2ebe2828bae947b28b43868a3c9ad346b4218826f88de14241374d65949202145e9460585aa18126aec65f0cb21a5c24c4d55831e070a6a8c041093911ce32f8473274d352614f8bd29a8700fc11a47a98a22348c24c849706961ea2691c51108e211cc3d4835b093d1fbe11787ef046533b608990ea9947047c08347bf943e1bfa279c66109e6145c3df4c7982e202d25f6c523206508662f3821897cb13f427d8bae973f1a143438c3485cf0b9c05a4b3d8a0a29d257cc5030a0a2dda56ed08f148b41f475f481389b62b9a35dd3e10d75136e26d8a5515d2204c57c8b7315c22b7c63d8a4513e209f456e8b9b24752be626d8ae9102614343638ae115f24f3c63c4af9a3922dcc56cc6ff0bba2b92534cb9b27e9204e574881315c22b6c5f285031796370c56c481394aa2ba484387f5211e500456d44db902629a457c8ca309b6143436293cd0a892be65cf8b3d19da19945b98bcb1706178c57c4a6989b62a1453e8a6917da1984362850d1796151453a85150bc6141435d481390262ba4691939e9a83178c9d74bcb8d8a2f2a691c6c515c22b6c281924f0bc62f2c56c48139026328a676c17b1731204e26d8ae9210e204c3fa851516e62b8456d94530bc633b268ac5dd244933b62c08ad8958b140c27c8b8489b7136c5624ce9846641343f74ca399462b1266dc28320e92e6e16c9370942328442f08b9a99ab0b641874cc989fe46fa65bc33501ee3422651c17b15bd1d7607d924c8ba71f143ae85d28abb11b42ae4c8589f214145bc4c7d89fe29ea63dc4ff15bd31e627c8adc96f7141427f8b7a98c7318c63c83e307be3b4a63ccfc507ce3b5a637ce2507be0f9c7114c639db23f541f28fc698af42248a04c3da71a0d9261cd04d247d30b6067809298571bfc37d87f520e6450a60ac5f31a8930468479400981f069438c4c07835a153c14492dd248d2fb60bd8a7a97cb4e7c5734bcb8a1e115c2a54b9d8bca17745094501868214049364b9385aa0c4a5c7c35f210612725bacb8b26e62e725b9c68715c92d562f5904096a70d2c9ef4b4b862e0d0a33ec317280518be312862f0cf92cde0d29282966b17ac3d341858cca0612591c1e718912c2607d90e296033c0471681e91ded2be628291be95e7142468a4ad7a20e1b9ca774ad38bbe46fa568c68927f52b3e19a866e958f153c1224a678be608da530cf5d0b0a3d82500c6c508b6188a4f7c1ed1cb5265e331866512d1182e30585be93234a7414b86310c6e49223f3c7e705512636020806c925724ac7094989829e0534002496d8b9a3eb2495c153029a3aca48ec69b0d4e0c4a475d12b001906fe02181bf00da0294856819124f91eee3dd8fbb048e3e823ddc23b04823ea229bc5370f7500261ee800891c74d6c59b48798f52126a0dfc043032216e40df4871882a10642098ffa909310642234841808606fa075c0eb23a520d635f88349033474c6b6857c9003100c64847ef809206fa3ebc45f0c4510ce21983d48f77104c06481410ff11ebe2a781ad0ad91e9e32f88708ebf403c80992668d9f12dc2598a0e8b371a142cd46bd82da2bcc87545bb80ee08ec8aa452b92ca25b4259896087d7102c8ca840486f70dec5e885e7148d0dee2f285e3144907c62a7903a82f351cc3298b2c827b409c1de83ea807f00fc0bc87ef03e205ec09e41f1807e14ac35086ad106a2bf458b810112f607c42db8b1483e3153c122833d0b7a2b7a09ec03f05aa2b341bd82d515961af435086ad05aa04f441a8689007e0dec5aa89890b6e2d340f8842e827b0b5409e84b10b761af60bc82d515a904f616a81790d5a1a8409e86bd06f22b5209ec13d100a19ce3d390788a570b540bc85b115aa00fc0bc85b10a5505e60bc803f06f652bc3398b090d124934339803f0d9e2c542ee8b188d9f1b3c236803f0ce651cc57785df16311b3e01f81790ce60deca578afd24124e7c2d985b9162e2c544bd924524e919ce0bd867306f600fca57817905aa4adc564467386f600fca57817905aa1ab4353869902f62b2c34486730d9e451c52946cf85aa05ec08d86bd82ee2352339c84908da130425e8cf3092e2354562833510de3b941a48ac7159e1ea42f1929b234e2b442af8a5289b7520c574432795e20b762ef8b1e851712cc83c422381f623aa0f8c5dd169d05e635680f719e605e20bec0fb11ad05e6080803f05aa1ab448e813d81ee04046798ac8807f1a843568327027a00fc0bc817d165e41ec3a1854520224dea0bec179261a00fa0bcc327027a00fc07b8ebf05ba200416d93cd0f7500fe01f817901ee3afc3e441798d421ab42a2803f06f604f45328a5b14ce306428a9221225e05f43fa908f19d205e20bec2ed14cd05e628a84f90f62136c37f413d807e04f4533813d02fa16dc2de8b2315d226140d692cb0e921c9c3b981790b622ca20bcc66b0396153c2c6839703e104f635686a127c247fc3569439064e206401f8327027a29643e4895d0b7a520c2d885b714c221e452f413d807e47fc3e4813d0266042a09ec03f05aa0bac193837b0d5a1a841048f1d0a5243247758a5b10822964a58813d08ca3fd433987430ebe)) (q (ReplayFast.packedGroup 6 0x4022465d401169923263438ee6918f19e43fa93050d0e1bfca5a92b289071a1c94742238bba46fa06fc46f276246b201cc0df0072088c46884c3097613045408a9b155e21bc28691591d622a3c772833515764a6c55b42238072037c332898711f219ec3f990110446247c9bf84b31262250467c851525c1088e3328039130e19ec3fa908f01be2914332867b0fea1f1c3fb8931097a241c43782230b7224e2111c9130bc6244c6b48ad1057a2b3c493403981be00e411188c90906233c46584b70b72231a241c2230072037c46488cb0906234a464c039044623340c188c90bbe141492788d2919b00e411188cf119a1984469499f866a49b2466c5dd0d0e36448df833509f22332111c03901be12ec111817514d9088e06f84c1098600e41118183133e14347728a85167a4bcc53a499f83061a1c53d8e9b15160d542ef8eb3237e198c556422381be130426180390446456419a899f14fa517c542499fa2b20cd44378eb1157a19ec6c887f5296a2a32111c687155629ec11185dd09e249b48df83350cc63acc5564919a49e49b455c490f9a3e19bc476c0f7066a489a111caab14f6177474f8b0d20b22ab20d3c5150b0100e64c3822314a6199433d87f5211e500446d40138cca19ec3fa908f20f64c2c01c87f30e9e0a24a1390d30d0e17742a88cb31b22069ca299009246e03e427c80128447261c33280df0cf61fd48478223170e5004343891909fe40242dc899e8447199433d87f50d0e088c0c284f10a2240242ef817b121d088e84788f320f652d425e80f7044603c44764a538cca19ec56e87f4930f19941448b08830b199437240df81be0614468817514e1061606f818511c923165f887c3137522ae84787c3835a4b2a06fc0df118a05d43e146df8d0e405475586df0c7225923e1c0df14a51b7e2a885dd035a4942267c66525961b7c0f39338844f52d44c340df81be089c26786650cf21fd4847907b01ee1f0c9928ebf11791f0e84792cb034a41ec07b8ed1280252d4456917d1155089e267867705a21f0c33286790fea423c83d85ab15ba0c441138ed119491f0e33286790fea423c2f487c3007e369a3e1c7c320f5133e59b86650cf21fec3b9867705a216ac267810b1e2e0c4445781cb0a4223f2267c5ab099e24bc11388fc899f199433c87f5211e1a1c83d80f722fa3b4426785df11d93ae62ef894a9d4b47cc96d86229b5f07ac7524da79b5e080a276c3850b7d0a062f680a5050213b411740df8cca19e43fa908f01be369c830907a9b4f199433c87f5211e41ec07b8ebf16bd159633286790fea1f1c67885dd211e1a1c2b2463989fe405206fc6650cf21fd43e3913f19e2434c2ee87f30e9e423c3438cb1259a18e406f4731a2b20cd467884d11d711b6e2f085df140518e62ee900f0fe61a1c33282890c7232c236ac6870cca2dec98082271b4d133e81088f281bf00f465985510d0e1994144907b034e4504a13831b01be1b5c36a87310db6133c2e88ca7048e4732775c5e10bbe277a774c4fd2011233633788cc9dcf1784a524565a01213c42b24c579f4627f22b2d283066a159462b4b5fa4f2483c5af45258a0e149266dc5eb19b5136e33b84da8faf1b143eb4849819621220f2c62503c9036620b80d890c3064443046cf81921b3a0b4c16921912d5622b8b54879f142c1e7477588e21dd2625c0552185027e02b809e888719b422142bf81860afa0dec5f703791b8606286e08e6b0b5439a41fd8d0e07f20f2c68d03c928ae06394d28017057c00540d982be0362430c01918951b3e20a88608ad307ac8ef45538d9e4e6219bc3370aa615a2367d39b0d9e12f45154edb8bda080a317d0150c5e4d126b4c505122509be13783d5016233bc6b44923896e130c49146398aa2364423f863897d313fc5f44ed989f22c4a76bc4f929593b3e34090149527140c27c8a929d7313e455144fb952e13ec5554eb7a8a62a5a5dfc4f90a0a2efa75ac4ff0a0a2f22759c3830ce211b42258d0889bb053426e4eb18a1a3a7a757c50517a51d7e34e86a1045d089e2fb875e8123089c0484bbb8a0a2eea5d5c4f91755269e28284f9134d3ab628192ba9d5713fc5554ea98a0a2a326ddc6851b753a9e55592c1152d30765f8870d18393a9611e90fc9b470b542f68da305c1352e6a58b289d473ad47734baf8a062eba750cbf5097624ea49ecbfb097624f2613cbfb0966309a6e8caad09662a6248dcdd112353a7e338838308da112c6794e9d804a11dc9be4e9b89fe14145454e998a0614145db4e978a064af2749c50309fe2a52740c50509fe26a2360c4250d81279e74089e70bba27a2740c5e10bca2ada73fc04d005130d62f08c349cbb407451685e117e139162818505150d370e2818dc29c8717844d64e2f89fe140c5f34e2d8a0604047024e2584de347a505ce251416177c5094e258bc2179c5bf4a11973a2842711c5f30f4d157632f855c9c2b034439b93df011d384e06892be9513141427c8a88977713e45dd4e0982020012703c7430e9e41b26ffcf550d7137e66d1822e9be7199414480ff0976401a6ecc68713f937260678254860336fc1804473869e11ca6e3c5f120852fb6629929517d9370e28289a49b771a1c4ec430183be094411742fb85f60c02239c55706be11ca292c5250a8d2ef627c8505177936e622f844f1315) (q (ReplayFast.packedGroup 6 0x159625b94248a5716e41f7448580260fbc09e868703063afc07b84d1151249342ed84851dd50fbe1f7868f027a1a1c009852b15720bb43fa87c70e623ada295c013027a0fbc29585650c0f22345494565802604f41f78e450a573afc476915887df004c1f78687099e177452f44fb8d0e133e92791bf0c563b0454f43ef802604f45e582230d0e0fb68c2924c827b0fbc1f6813d00263a4c1ac84ff0cde126627c8aa0820b22048be8b2d0206041466f43ef87da1a3c009867707de126427d94770a55126627f8eab09f2243c55043ef8d1e1b7a1f6c3ef07da004c24c8a950cee2114a12449980260fb40bd870d14d90fbe1f680130d0e19dc1f784cf0bba10bc29543ef87da004c343867f0fea1bfc2ee8ea687db04f40c1813d00260fb41f78aab24da0cd48a643ef897a0fbc2ee886f14f90fb609e86870cfe1fd484790150bba44cc07b927a827b004c74d84990d0e004c09e86070aca177c00991bf0cc616ac6e8413d80261264303876d027a2a2c25e8d0d14e904f668f86870bbe1c048df924d0ef618a46868d09066a04f455083bd07da405a09ec6870bbe1c043bd84bd027a29e23b6c68701ee49342ef8a8b097a16e453a460780261a1c80a85df14d605ec545449980263a6c24c4565950e12cc54544cfa5ca2a5a24cc01304461a1c24c90151d4e49b4217924d090e258224cc01304460fbe3438919074311b4303924c844717742ef8a8c80730404518401380264c2c01c81a90cca0a248718223057b04044dd42238512199487180f71d7e088a01cc0130512199401c90e301ee088c08082bc8447004c332867b0fea423c96581a50512438c07b822307423ad48be940117d10e8600980390446199433d87f70512438c07b87f50f0e423c96581a507de12642e0917d0741126600980390cca19ec14490e301ee1fd4847900909324c9426794011375133e33280130cf61fd484780390512438c07b900909324c9434489c50512199498d90e2893328fc6f7870d1a3e28c21f7ca0716c61c3427f8b4f22fa2d1c7a98ad1010a2d642848af31a0a0cd41f78b38857b3afc518405b8cf61fd43fb87c7057900e602d80130cca00e41448223119e22a4871422380260a2402d86650cf6438c3fa908f099e0404462405b8cca016c33d87f30e9e1fd484780130512088c24c94010b5626ec5fb92fb17fd1266332867b0fea423ca0088c48447294c11180130cca19ec14487f30e9e12642d589cf0aca308a24cc17b00b5088e009805b0446126400986650cf61fd48478bcf0f8626b224cc5e3163d088e332867b0fea423c83d80f704460e86a0092388447199433d87f5211e1f1c3fb846d1a3e342424c833520120af4605405b80b6004c332828921c603dc0808ebf169d016e0098b630cee088c5a38665007219ec144870d21c61fec5a780f70eda34346848b39066a12f421f83a1059a016c09c452d8c66123a111c013168e2dac00985e30a0a199414490e3237e03dc08093311a3e2d3a009c2230a5a199433d87f5002630440c1817b17962bf23dfc07f00f608d2009c2231796088c29686650cf61fd484784cf00265004343900902f626d2009c0131c5d1b5633292a08a5b14b41118665030619ec3fa908f100a2b22296c22317961b5429686870cca19ec8df87f50bba423c46546d58446133e28881848447133c11186650daa19ec3fa87f320221efc52988d10a0616ac47c48d18cca19ec3fa908f0d0e500454247bf8cca19ec3fa86870f7e2b7446848f9a96a2edc9578bb08b8b15542fb8a22899f17142f886650daa19ec3fa908f0446134424294010cca19ec3f9874f0fea423ca5a8bb7099e2692242c48522b11716332867b0fea423c2e288d128021a1c97c900891a3004c5d748c78bda3eca2e2c5ed0cca19ec3fa822322b21714242d32309091b5636a8e970d0e19948df85df25422cfa36dd29524bd1b565298222890b00fc101822785d60032111c2270d0e199433d87f50fe6423c1118bad090a40242ef85ab28021b52111c6650cf61fcc3a787f5211e1a1c2368499201217742ef8223178a0a244d485ab178e15960e582a8844705ec98282270d0e1994111856515a62d022b2c687097a46fc2ef8b430b722cc2111d3050d0e199411144858cca19ec3fa908f0d0e15949549009002641ec2428be68acb1a1c25992f92012004c5f24227844e159434386650db62eb4a128a848db7403c3fa908f0d0e19942368499196217060bd934a893313c483e84988acb19942b286870b822eb465885df201e1fcc33285ab284a1b56144874f11f20aa22e0c6770aca0b3401c82270b7219943438abb0b561b5465885f1007e403c3fa908f261641ec0d280f727963f5c2e08fdb0c2208dc63381388acb19942b28687175a234465845658d0e15949818a711b111716847907e844f4c1411386db0d0e3622113d305118e17c434386650cee19e43fa87fb0ee632c42ef9283059a089c4a481a515764f2c2d58fd7168a17042e28a229577347c337834f04dd231e33288c6950b4d3c8df4a718bba177c57846d19966174465382470da129162ef89f290ff380c43f498789f2300a4a0c67b126352d43fa44cf85b6133a493ca35264a26fa489ce6f1cea173472f48f99762072c4d248d3a142316c11b48d1a84a4be2467c881294e348ca3948cd8a0a) (ReplayFast.packedGroup 6 0x4c36385e90b564fa40f086d5269e493c5d889bf176e28d44988bfa92bf072c5fd46d587621b54722895f096e16e45b98c2b14ea177c540495f87621b54722929692af04044a0d2ef280124c60e581a9010a3b0a1d8c5b907611e06069823687631e0400982d5076216ac363827f12ae0c3c16c895f128212f453a8a7f150224c493a4941951628744a08aae92bf19941448de30cf5255e4ab80130f021c64170827f214230bc489495792be16ac4cb867b0fea266425e89cf12ad26664cc94b51341273e009878105124dc416c8de092bf0ec44b289a90cca19ec3fa94b5139d255e4af94b512d51e061d887810b56277c4ab89dd1436189433186651d36369a50dc67b0fea423c99293291d3618c48df4957802617a436389df12ae288451d863920ce1a24a358a1a9477255c51084fd13be255c6ec901494430ec44fc495793be1e041d88956943b198c3328aac92af19fc848895693bf277c50583b1097a4d2a4f4c4bd1415277e3c08a0b0cfe1fd48478a1d0fe61d3c2d583b1269627a451089df0cc6072c14482a893d3177c21f89e90cca455c07b8d1f147613cc5274a1d8bce4c9452b49e5a2e24c924eec9e5097a2dcc5bd900913b927964f28a1d0a0a19948ab900901ee1a2468f8a3692af06a49928e9b19751e061d885ab132e3a043c091bf0d1218c434390e301ee347c4e247818b56265c33d87f507621e045c78eb912ad2e3e346851f1c851e069dc8950876316e428680130d9219743c082d50be2170c621864f0c9a4f2c5c780db001a2b4446990b5185e0964648818f07611e062d5801328621e0421583311c4a1a0475f80f7157a29145444dd38be208da544c67b0fea423c54491be9ba3071c1374da7a0122ab425e8a7e9b1b4d5447986fe8fe347743f84d71849646a26b4c16b0169348e0d4930a9a3750044ee4a89a0f62a2249ac4b31269341633a8659056a0032652cad104aa02941034ac58d8a2b12649cc5b27ca4fc2643c61f080d2ec604993911761248e52790149217248c5c684bb1215315e50584b7269d310e3648ac49847178c2f289de97f3178c2f2894a97ef198434285db143e46fa5f9c6610d0a0bb48df87f512a64bc42f1894a948b315c7d18a4492a7254c2f389aa97e34fb47ad472d8a0a1cb25f4c60f033517062e0901497cf2bdc1de8b1097cb384ca32492992520ef448a4bd1935e02144ac4bcf9e9e395c0f38e648ba7174c89f4b4996922dc41de8b5a978f41346214091809202425a8d01516a246fa13cc5ed014a09e412c8df9046610043114bc58a0a13e45e04bb981ee34425b6cc1f02f62db25dac4f90a0626ca5d8cc2d223a188a5d5c0b10285261e27f898696eb02840354acf959e2dd25c3c08515ed2dae07280288fc349cc02387e1011a1014053926096cb2d94331914896cb32c433c86299d5a140c31487f48a3300c428c4b63811a033c5a24b419ba62d025a8c6630cca37425a7cb1d29722b325a6c5e30bca28725a2d3910fad2d0e97485f7278e205a5a0cbd30bce292259fc5e30bca280a59ecba517020ef45c84b39895a0eda55dcb3d16722aea59ecfdd1cee0e5c7ef4b39873a0e3c73c4b3797fa2fe42fb8c0096634e4c59743338cae0cca584c68526a52b76211837295a352ac1174acf959e2fcc19c833d17a12b3e19d833d176924462f28910926705dc0ba8b6491f724cc0bd88fa958b1a2c6b848f389f213fc5dc48f191e2145c47948f7925e23da55dce7b07223f8a0fdc3cf0a1607ec0144935897624d254acabd0cf52a4e2f4857c90eb020403d8c6310e906f633481cb0379223634b868b0d2a0034a30888c9197232c812491987223daa467c919119d28fe0ad94348dbf12dc36f8a3e950b14a42939070922f245c70b4a798cd6072c53c4a7d8eda275a53cc3bd037929c67238e1707223aec776800494db445479183911e4d29ae7188e3694b3321c6498f2094a738a40f38e2a917322e451984b9118528fe9278922944702c41184a19804a0d9a4f7d323001a440485a92be936b438422c49ad8bd2156c2be4917925607a47514805900a245a4b6c6b110251036288840c8dc345a437049499cae0e3c72a4919923239641ce8f8e92330e7c1cc8e54922f3f3c7ec8e729227244c7338e5103d63d62489cf7b13de3d42487ce511ee60e547b648f9a26e07a41cd8f6691db013c1b348d1847a017a1f9c3f316a1233e72d8f9107363e7205dc0bb21cd232e46581eb1225232e7cf896d1f5d23164628e590726395a462c397073e3e52440c8811cb5017e06181eb04e648ac02f488d881e43c2440cf9107223e5a422ce4d1c9e0e34725418181820602398c5c709b20e342c346b18d621cc48988e70900b201473883931cd920161cb91648f0f17bc3d3477b81aa01c2199c65506651db64d783bd138d1b863708fc88e63444c1c68e6a8e0302cc8bb46e19ce60e447e746df922e130c56246db99be3632314d4b51755181e2828a188bb7141457845d18f8e434c67893570ba113ee28184f917bd04f61e793948027004c09e8a62890b346c87143ef8a46314c23a86da827b04f4242801307de181c72243ef827a121400983ef17963bac27d44cf882e1b821f7c3ef0bd204f432e8677007e0b34267888d08ae08742c0800f079614ae2dc90a0899f004c2428a590d0e14ac26785df14ea)))) (q (q (ReplayFast.packedGroup 6 0x2f605e82dd01b62bc216ec6d105ba1d7406d80bd2606493c1f6475d817a036c75f84d101ee1d72368c0bd01b62ebc36882dd817a036c16e46d1a49e21d21a0c03f05ad093e1dc86d0813b02749f140bd9012093c05e94771d0222ea05ec5dd10120d040f280bc9013202412783411336143402d84f909a22f0a02dc05b26da18a2404c24f0682202492784f904de2bb2404c5dd15e9093e1278341119a1a3c40448cd85da1fd43cf908f249e17745d9856782020a6c2b39298868314142f1947700b618a419a80f71a12178c02d8341249e26fa45dc05b196e18a202dc05b0c4e18946f848af887a506a43dcc6719220eda3aecbbb0c511b060808629a49a189431890e281bf142406f43b18d8a0ec2292c6c90a49176e3638cda88e311c45a945518d0e24b2126c24d0d81130606494fc874309fc6d143918722375a14fc4b7252d07960f2875d01b6130498089d5136236ec4ec8551053e0e8493644c181b60fb4a3b829f13350fb69808bd3173e308414f86392012130424f8ab883cb21ec3ae85db0d0207944d885e307d907960f286290bb50fb628283ec8bb721ec3ae824f849e154674c89b1137e34a44ec424f8bb62edc5ec81010aa21774127487b8eba036c5e9829f173e3abc1f68875973e30ac5fa481f91c205dc58a475d8eba207c43a924f28ee3a0243ac81f0bba178c57a481f8eba036c9818327864e493a404d4771b86493a3aec1e51bea0b8413f85ed0d924dc416c82590f8217d46dc86228e0f4bd42fa8d148c530b542f6827f05c21c6410191e118ce26d42694485a8d24b4427941e581b607942428b4108d651dc4ad448583ca036c24245db8bc651da242d31f1a82252c50f947683cb036c40f8a4903ca27540d48b411d5e12146108cbb0982127e08d893a890b036c0f2881f1d5e12146b28a4913aa06a45a0849f19063b14161875d1275127e88e9430890b2fd494b811b1d41079624280db093e0794314887b263e1a144a8894b1dd2250a24fc49f10ea21ea24fcbf7115d12160f280db0e0e21ec314866105da127c3fa83350f8e2fcc75f85db01ee1212383c707137e256c4ea89b112de0d044048f1522451c1e6e18bf283cb1c1c45d80db08d606b40f28b4113da233451348bb8e0e036c457cab91a46292243fc34106762e3224fc50d0cc21a14337849f01ee2a2243dc95b08d6275243ac9cb135613f45f94707903e0bb43fa908f0e0e51da40fc0db17ed20264ad92cd13a91c1e3e18c228dab0984179462997f2254a2e0c6c90a8911ce6f5891111750ec622d83018a0e47da107c6b110e904be32e868b1c0611bc337855f08e5036e2d58004813b011c65240058cee0014097820f17aa027431485b90762046c303881f0d2e13c4284830d183226b48df82d301b6242a107c005025e027431485b9076211b408d8607103e1a5c2788509061a306424d80f7249a177c404412f93ba18a205ecb4702f62f2204ec629000a0ec44e7811b11fa0ec431485b9023602f42ad85e9000a170401f86d506020bb43fe8707139e19dc169820f013a0b643d5915b025e20242fb892e825f21ec47880fb025e017445746d5807e19342f4835f15a201fc18645c18762001417687f5017a15642ad8629139e1b542e089df10f2083c4cc487988da21e22e0c87f0b81277e326830c933326642e0868f1b19170634285c093331a1428285c08dab0bb43fa9305249e3d4c50394b5140502f61d886290b72273c2f480050cee15f41af834f017a412c147939510fe046c16980db133102f634980bd02364cd2317cb030bbe2baa314c62927d21b5433b800505a60ec406dc03f0be21cbc03d8c67001e27a406d862f13bd27a601f8301013a05b437591d5045d277e32e80db0096238a317c281192118a631486d50cee18bc2dc8bea8c5f2eb450d8a1c8c5317a432e8005144216e43148c5713d118a64ef867f0c5218ba510c2d71589277e34789de943b405434388a92621286e5d68db313bd18be317901502024d124f4cc1913d219843318e9918562fea4f4c67b0c5246fa4efd297269d1b7e7a78bcf1c9900162dc86df04fe0012186c11f13c900161d8830d000a1b544ef860709e21a5c340881f1216047c4f28d0901ee49324f2c35f069e1b6a137ce251a3e19bc191826e93bf0c344eec3b1139f046c0c346df8dbe0ec436a86070d3e1ab418986c70c0e1ab44cbc2b5061d242e4f4934a8dbf265c186c005273e0ec40028c5702362fb4485924f0dbe2be217ec00d05fe003a002c00504fe1b54002828300e217a44e7865d13ba2664278800f05fa0c324ccca451d9d0c3636a80050762273c36389dd13320c324eec6c70bd2197417f830528d6487c60c800d0d5e13c4491c9dd0cc2248a4eeca451961273e002827f000a1b540858c2d18be222a4d0d34d135900162d58004841f374457940058762001410786c70daa0c4c4ccc6ad0c0d1b5608d83b0841f0ec41618005041e1ab41d8860788da33cc138d45b1945083e363830f056a0ec20c3cebf0e82328a002c9970762046c9f482050bd2001205ed0a31925001617a86c71762042c76388bd000a3bf47848f0f030e08ec05e820f04e10ec61d885ab0daa4d0c3038e45150e2a6c3438ad28c0f004c30383b1132f4fa439a493197364ce2303c5ab07621b549a189311b86279430349318762) (q (ReplayFast.packedGroup 6 0x9aa160c0ed01aa02841608c4f0cea0aec4e48d62858303b405084ab09460dcc18a86f28543054c7814243895203547298f8701ae3ddc120805501a23b2403980b71f1214d4212815f01c6053c26492551e7108d63c691ba837f040407d890082c703ec4564147925e23da04cc00d1aaa330400740358d2e1a2c1ee85f10412051c8f08035036a086c2bd82210dd651542a4840f247a0ee4832863d0d9a452c26c943509a60f5c2fc8423006e056c4ce4035828e47848498ceb0d321a2c328864d0c8a193c1ee85f1041223141a9834d11a650d4224845900ae026411b83d7031e00d41f892570f36171c2fc81631ae102668f0845900ae01fc34583dd013202241ff821f001a16b42e384d30826032c11e92cf0bf2468442b85870b960c7416081630775051e3268d3f0d321a2c2f881bf046a3564150809918b6051a0dfc6990d2e17c42bd890f037e14ac51f41bfa39e17c410482430d161a5c2bd840520ca0ee44c581bf229614ac26984cd0b8e0f6c3668459082a4d9a0dfc3e1037e17e24c5d1cf259d090e8e790d90c7a0034a1a84cd09a616b4307815b018e17e489585cd083e090c22c490f8466187c20745c1a7d61aba296c77f0a59141e28385230b8123f62f386fa90ab145420e8854918b19742be86950cb122361c5857d17d215648d048878b7216ac51a8a0b2379200e5b980bd034a2ddc5bc8b7f16fa12ec232855511fe200c08d8a748e67040454e473197c62f0419c8b9089cb13944de8bd11c1113964878913179e06a4462839311fa079c78644db802a00744428887021e040452c437d832651520fbc4e5283907762158c7883870064a234189a62e274c0d48a4682cf30d4524400980360084013888d09b6077422c81c3001a16b40c782eb216a1c0437584cd28e206241e690a5001209844c54009841213342fc81670af61ccc26c81f700120e820e1c4590d321a2c32686450d26006c01280270772419476686cd0e62502c30f860f038617e42d4837d0b0a0c3c6a541dd8d161a4c34a91e103c235ac8e081dd099a15fc1be800d09a64a94057825f00ee0ee49d6911b0bf2188c366845700b214bc12685ca89b7136c00d888d004e298c40985b103c2116452a897303962b8a446d0a100da029c06a90b51119298e2db8ae689b7136c52a8ae914c64c340d2810102fa036c0828ada94d716ac9c84a6385da1fd475e8a548f4b1a4480691be8cd319a415293870f491f9e14481cb0fce4c9252bc79f211e514c2b3c5030acd243e4879479073e0e4c7264a4f802a2dd251dc5df258928de70c8e1f03ce386a10cc219167528d633d82ed0cc62e8a519c1b7036a00a2516c6671611289e0608064944316e42f48a1b0afa428c62d8622943718f4359862294332e845d485f71749285611e81e722e9281632c85751afd1a7607283250de5075e34e81d6928f251ca2b81a91409281e1d993f2925f0494497817716c1280e9718a2c93db014402593e28c1318242d449e980f6020420545698b0a15a24efcc131552072c4e349dd8942167235ac6b51d09276627b85508ba3115c362850f0bd617443114619807e186411b49c9894612ac82649b588260f7c3ea49b1a26632424d5c5ed0f01266e00b8a188f03052c3c08070933301c406a854a90e7029443949899c2e20a41ca8e469303015402c8e6c800b45f4002424380ae090a273c06b2312354210cca1504d20862121c1890486139a414c98910523bc24bcc5f123a602724b7c5f11b7e077ca1480a51bf109de2f88019036e022c13b495b8be2156c0da857c92a74134466494b8d16142c60a48618bd250a443081de926b041406d435d869a0d749ca492d82022fd2189c313046524460808bfc921704044de48fd820228ca07ac50b01e922960d781ad1149230e5368a6a8eeb071c3ba46ab948205dc46143138d3a1aac189483190620d9424d48f38a9e15ba478cf631eca0e5442248cd83422b4243ac50511e52026a4c8b4a8ff301fc03d82328ebb03542074735815e02c4306470783ea1c52372c935267912261e686f287db19149184391872237a21e6c02724650af60dd81e480b7004c1e683ed057a177424485110dca1c1c3328ab309fe016a383c6e509120f3415e85dd1b220cd41f6851100b619bc76b46e587da122432f82bd079a1c1c2f982d518860fb428885dd1db2016a2e8c5f50ba1122615e86e525a60f344df82bd09121b962ee86870dca51dc4b046e58a0630aa244c6650bba1a1c80491570912364215ec3cd07da0af42888ac126421b9215ec3cd158219949859157035a0af2383c3cd0e0e494c985470788d627b21e6c2ed0fea1f1c3fc913f034a17741e682d507da17cc86987fb0d8e09fc17087190e0e34540fa808b0bea329c97a83b908021cd459a864f1c291cd617687f50d0a1d7416a868b0c2a190419780230e691c1e16a85f304fe115c38347f985da1fd48478a630f8626023b2c7650ff10f361e682ed0fea1a1498f89fd13f21774a5243cd87da20242fa83cd05da1fd4330868510ea13e4978924f117717744fe487593ee2c3c973897890130fb4292c1a720890f3622b85251c22143c2f585db234a0fac1e69070893313fc24c44dd89f213fc51b428b89ba0a2a3aecbdd0dfd1b46342868913910fb616e80bd034a440c2ee930b151d0b7605e81a528f5) (ReplayFast.packedGroup 6 0x21e0a98f03010e028c0a78198810f021c79c80b7029e3b2205bc0010016021c8d68f39029a3c0c074871e810f002c05180f280d3054c0c9400181ae3e140348f7f0002021c729948f0dce43dc3bb83ba810f0eec0348f7f019a3b2406b8f8507ce1ddc0718770800304940348f7f0016035c7c284a91f021054077888f1f0e0aec8c88f7d00023b22034c0d71f0a01a420c841502b63e2a034cf8700d202dc729812d010d02de0668ec90016192c32b82bb01de12a49be81310541021e034800b04d6035c7c28e530a720aec07784a9189e3e0402790df0e2e131423e810e80d33df40008ec9029e317c79c400184d6035c7c280b7019a033c7298f7705ee05747c38069000208d2034c539025a335c38d400b81ae3e1400581691d92021c7bf80691a6e34ec20c841508263e2c7c08f830942129c1fc906880d33e1c0348e53025a035c7c2853912aa021c7bf80691ca6002c0508d371a7600bc0188f031e9a12ac251869c846b01545158234810f3e1c0348e5302d23b24096800b0952021a0fbc4131f0505a60348e53005a3e1c005826b01ae3e1429c871b0de21cac0a78f3903ee3dfc16083dd07c605a2160c26b01ae3e1405b80a302a611047818413069907de0348e531f0e00b4135871b0de21cac06b8f850a72002c05189b502a60d4a0c9c0ed1e0501a67c3800b04d6035c7c280b701460334764853903263dfc1f38153029e3c0c79c80ed00d23e0c26484130eca0f0a0c9c1931f02002c0538d371a760c841d389dc832703347648f870016035c7c281931efe0b041ee83e31f060c8c0fb82428583035c7c28f8700161b3c3c780e3a4c6033476481531e06028c071814f099206660348f388327033476480d71f0a0f9ca7486ce82d351147c140e38146054c3ca835281b315ec7314087819a394c7c0826b016e00cc03086e701ae3e1487b87768017035c7c28f89001614cc7c3400b9f12038c7c0800b1d9201cc02c80d71f0a09ac26080d901ae3e1420b826b02d2394c0698f7704763dd41eb87910f1e453c37a808728223e0a043c0d71f0a064c043837d1e99064e1ee83e708660c8c7bf416982be035c7c2841704d602dc05381690f221edc22083dd07c60f9c7c18f7f0a36429a0b4c02d04d622cc16040d99f16016413580d71f0a05a43e987910f1a064c3da860101b1064e135914f0e7105a603980d71f0a09ac260400b81c63e0402c8f8904d6035c7c280cf1eee002c7c1807902d23e2c12084c082d33e0c18e80cf1eee0334729805901ae3e147c4826b0bea064c0b48f7e8327105c01989b507be43043c8878f0a6e07b43b5926304760d142e9878282d33e0c18e815f019e3ddc02c80d71f0a105c13580b702d23dd48c685ba82d3012c7c180cf019a035c7c28169032608848d741939ca6398c28c8f4c82d30c7406b8f85082e09ac887400b819e3ddc06b8f85082e09ac05b800b0dce1bc487b872b02d21104424831507ba10cc7c5400b81ae3e1420b826b016e002c223416984d6035c7c2841706e5002e02c80d71f0a105c13587910f1a453c0b491e5001505a60678f77014e090411d8f8b1eea05a41ea802728a905a60678f7704763dd41208f8b019a394c06b81991f09038e06b8f851f12105c07181691f060ca40c98ec9019a033c7298f77048208ec1eb8f8b1eea1e4421988b3033302241fc86d91efe398c0cc41939f12035c7c2841703261be439583d683273e2407181691f060ca405084051ca6034c7bb824104763e2c7ba843307ba419404381530a163d347819459032639fa202c1691f06026c06b8f85082e09ac05b84050dce1bc43da872b27791016016826b058105a606b8f85082e09ac20287910f1e22cc93181691eee033c0698ec91ca600b4160c71b1f0d05a606b8f85047e09047be8f8b05820f0c26484d702d23ce2202c26b01ae3e1405b844107c63b2406794211eed038e06b8f851f12105c0718ec9019a0f5c72980d71f0a09ac05b83db07c304b47c343db80aa1e443c688b30016000403043d784d6035c7c280b7088d0b060b08f7e81c73e240af807301ae3e1420b826b016e0f5c3be80e30f1a132422083dd07c60b021ebc26b01ae015472983ad0a8621da135c0d71f0a029c69b8d3b07163e1c1cc83931efe3e0419083d704d612942ce43d781ae3e147c38393077712a47c043539e060d360768f8284d7035c7c28f8707323dfc1cf8e53008a0e4c7c0832101424e5429c80d30a8609ac0d18b4f1ef90b0681a8f8284d7028c05280a1272a0bca0adc1611f0103b60a78f3901ce44ea06bc0d70c1e3e2a06bcf8702b63dfc06b8f7704820354729805501a23b240168073016e0e7438d86e701da3e24212815f0ef903b606a80d11d92056c7bf8e53005a0e7438d80ed0487053c79c40ed8dce035c7bb80d51ca601540688ec900e6090c5158f7d01da3672121c0b701ae03540688ec902b63dfc12180a7014234dc69d8423083e3e047c18329212a11540a9871120ae3c0c2508593270a1bca121c6ef0e7e1ba437a88b31eee090472980551cc63d340a9808704263c0c1f2814f04d63e0c79c817301ce427c68084251f11056e06b8f7704820354729805501a23b240168073016e34dc69d82431f02108c7c383970e361b9c37790f714561df439f8f7d02be056c7c48f3905823d3410981731cc6))) (q (ReplayFast.packedGroup 6 0xcc615d90a516490cb63708ed501b22f42115c5f50bd21b14311853d089e1f5c0cc865d045614a4133c03f0b8235bc6fc422b8bea17a436286230a7a113c3eb819926ba1974115825d04ce046c8c5425d84ba0d042e0426781260b5c3578d550b8108ae2fa85e90fae1b14311844f04cd085e54c89b9264a28ba0ccc58108ae143c2f4865d0d8a085c2d5822b158a1abc1f6864f0c9a194401a88c503920662115c5810b56115c362850f007e06642f4822b032610c4046801b0602463a115c6c508ae16042f483010795085e10b857b16a9085e196850f0456085a196c50f0bd2197436286af006a085a194cc630d62282c642924f17050c5e2278330862b16e410c8af9110d0bc602b917885832f9c59542bb964a40c4196857c85432764588426b815602b430642678a5202d210cc9a316e608645c042439d1a1074743423b834a02f211ac67527b1088632e927e842f115c2f5857b0b564da40248b62840351344a181af12cd07de92989d5035229220cfc1891a1d03ce45280f2833317ac20583eb0327033c9f2416f8cba371a0b4c1cb0001056e329857709390566287926a821308943c040f3918206a445840ed8a1e02f2074ce3b1e5e07ac79840e782022642071c03f1ba5021e4df895f153d020e432829a80d310e49db400b80aa42dc38d400198be3ce4000814d1e05001e26490288003001c005800122b203940038f7f1f0e0424729839d00d100060038f7f1f0e002c29880870dda1c5c8ac81091ca60e742638007001600047c09159095203948e98581017901a604380f28003002c000800722b1000600081591d910006000800b000e020c5aa40019f0e021c00082551d9201a47c1810901d101a600082551d923e1c0038f7f071e021c0848e530eb21b9c87b94151f1205bc03440d781ce474a003c0d71f0a001c7c08f872146394c1cb80d71f0a428c72987371d92013c04387590dda1c5c071847d2509038e7c3800b0a62021c26240d7800e3e047c3808700020e4c07187911166035c7c180ed1d921d640c68e5281db0fe412a40e3800e3e0423d8f8681af3e1c1c98eee800f013c00080071ca60e9c098806a800f002c0038f8508ae40c402785c8800f001c764802d01ca3e1c0058531010e035c1ee83e31f0640d44aa84170a463e2206bc0871f0e0e7c3ac86f10e5602e400585310882105c2098f891f06340412140079f0e021c000911704aa1cdc1fc83dd1f0a3e0c20980e31ca603141cf80d70f221e3c4599263289601840328f4d000e473c11083c502c2232a071c04f00020e9c03640d78e6e3e1400082551f0e002c29880c5073e0f741fc81f70881002e076800b0002035c1fa825481af038c729800b076a035a071cec901c63dfc06b800b07523e0418b838b010e1d6437390f70c1e2b747c5415981ca1c7a076cf8301c63dfc00580d707160ea41da8f871f02394c019941123de1bc438d400b9f0a3e1c29c8001031a3e14064815b1f1205647bf8f8701ae0e2c0438e5302d23b243ac86f102de1cac0768f830826002a0b4c0c9010e000403d911704aa0f741fc8f8300f2104c22087910f1e22cc931871b2896001c7a683c5239e08848128f7710ae08d47be415b9f0a3e1c29980d7071600040c68e530fa6057c06480870f221e4c1ed88b30e121d64032944b03023b241338f4d239e3dda0accf871f0a021c000815b1f1214cc20b818d1ca6523c378872b02b21f520adc33501ae00040c6931882b300041ee83e704aa3b2206ec2891c0e41ea06bc0f701ae37ec7c38d3902b203742a9800108ce445c7a682171d9103760718f7f1f0e0374729839d01ae37ec5f580870412045438f83e91d9105665f58c95243a046c53b40d98b7e187c06c40f38eb21c7c76440e381ae03946b640dd8002263206bc0dd1f0e035c7c2800101c60e641cf8f7f1ca6124c24a813109cd038e7c380d71f0a038c7c0847d010e12a47c48533098a1e24a7640e39f0e035c7c285391f0e035c7c2839301ba11f40438905098a04c438b90df1ca5037606b80dd1f0221bc1c58f871f0a11f4043800104aa3b240718f7f0766394c86f87170a721312071c777006e0f9c40440dd90de0e2c7c2847d010e00041d683a51ca63dfc3378033291e40d412a86e91f06318c38280f281af000406b80dd1efe038c7c1831902b2186c9b08f891f0211f40438f87071e0bc20acc0dd01c63e0c1c58f7f063211f40438b0d10223b2401b83e506861d9c39190f70de250443ac8f810756394a071cf8701ae0004213846101ba19bc99b9035092e20447648f8107163dfc04383b50c1e394c7c5875908461b9c87b90ce81bb0ebc06b800107463e047c3804f010e4d7c439912d1f0633dc76480e300da394a06bc0011a6e34ec1ee80d708e203747c08429229a0ffc1a8804f09260ff41ac8ec920ae1e9c01f880b00da3d340438e530c3e3ddc731810f84261fc2079c319068503768a68f87010e0ffc1f88ec91f0603a409880dc81d3394c071c397063a106c887875881af14443508d371a76185205bcde70911021e1f08e5300023e1c094818d1e05002e1f184408003021c76480cd1ca6000409281271e06011c8314001810e3b240668e53019e3ddc0008f8901ae3e1413580b71eea002c1108e63144e056437840b780aa01dc11d84c08017002c052819f0401) (q (ReplayFast.packedGroup 6 0x2c09285b90a62057c0308ffb048201fc7c981eb106e02444eb407f80aa36fc7d387a10b761c244598181023a0bdc7b490af1fc101865938531167a29f40f681eb00fe026c5eb8c1717fa0ce4030407f9ee23e6c7e990af23d20b0c03f8b48813701e402a8241012317dc5ae406189ae49547a4857b1e6900460d1861f1dfe00b410c85ab0b6e007c0cc8e8f1d0e01843b685cd1cc236fc00886de80c33a3460b84d724aa390201bc0c1018e3992016c01f006e02440b9860f00be0304016405f80be10742128ffa80bf3fe420f9004805b066406d809102e602ec30f803700aa002c09285ab003e14c401680b31f323ee48578fe502ba0bdc5158713030100b60cc80db012205cc05d80370a62007c00581250af6183c30f802d0066018404d815f1f72057402f8fd11fca0bd415a8012817701cc03c8e131dbd018609282bf00c2092c7dd406180aa04943be82bf0dce31ac03040b38a62066400f800b024a036c2bd8037012205cc307861f005a15d40d18587043216ac32e80b31b7e42b48f487bb015e384c12d82af0572196407581451c8d02ce01980551f263de47cd807902be090464d8c4b0e260604709826918e63b2a016c0551fd23fbc7d88ff100f21074063815f0482326c38981811c260bdc76e8fdd1f8600b466082bf1f1902460cc80db0432007c2f486c51dfe4eb41ec90f10a8e024401280b128ce04fc72340378332036c2bd85ab0346007c2f486c51d1a39f40af80bb1dfe4eb41ec90f11d12184484c80911b7a009c00d80b3014e3a3c7308e211cae475c1428247006e0f9c02b8209235102ee0d1801f1d1a057c0cc80db0af639f42d585311d0e090c03c80bb0c3e184484c80911b7a3a247478e611c4231bc72b80bf048e0bc205dc01f0346090c743819901b615ec73e8e8d0bd21b142988e65018e02ec744862307be045c2228e570f1a015c11e81408177066406d81a3043200467098e2102a6053c71980d71c81002e10c85ab0b6e068c2dc801f0332158c29885431dfe183c30f820301b615ec709801100163a1c7458e7d1c4208ac1f284b71219002e06080bb1ff23fec7fb8fb51fd23b7c0af842504820e740198073001502ee11586e118d602ec1ce9255113a3aec78f40bb80f2030402a8fed1dc24004801803307ca057c42a824118960f1c13480ba8023097c00884c31dc2053c92a8f4a8023097403c805504ce3fb4770900120063edc019831907ca057c42a94070021099e25d937f170a0ef45bb425f9d0e3a2c73e8e21098612ec1f28b768407080c12f8e871d163a3c59e84b9166d097e12e8b3d00ba29f212ec12d1fed080e4908909122a080c45a83391d0e3ed40f68fe90af63da212dced51f9626047e88fa51f563f0c20e815f1aed08ae4818907077a23fa10cc6c5003e1642101c929127d077619c8308834716e42f485ab034609d43598b44834705cc307801f0d8a288432385e90b5616e415d8653095d05ce00f854280ff0bdc7f340418af60ccc519401f803e1b142d58041150a05cc03f8093034501fe00f8041150a16ac03f81738bd21b14356853d061e0456034862280ff1b1403f80938c1e152a03fc19902e616dc00f807f00822a142f4935d0b562d140498b2b17ce27fc5c38ee2808314540b9801f00fe16ac020822b033216dc5268bc5164e28b45974041833217a4362801f00fe16ac2db852703ba2ec42dc85290c462d149db820304ea01c403680db02360454020909d19ce3732101c6c503ba50bc2db801f00fe06642d581dd0406036c2dc825b268e086212dc19901b61b142f486230a4e183412f85b7176216e412d8807107e139212dc5e91119080e2938199003e01fc2d586c503ba17a42db8bb10b72306429481a50af6456464b90a523a60c5484e83891311077600f807f03324d742f4865d0d8a183c293845f0a7a187c19682d70a7d06e692a8da480ff149c29485e919a601fc2d58b4480ff149c2948cd3007e06642f4865d0d8a02d46fc826704b614f4311401f82e606649ae85150bd2197400f807f002a0074010807b014216dc2dc806d037200fc6a18099040614fc1b185ab09b64154822819b10f906e60cc85b7002a007c2d581b901b6226c45188850542227a0b9c173015a02a40508015003e17d40cc85e90cba1b142db825d0c4616ac29e81dd04ce06e406d425d8b5616dc00a801f0332077406d91d700264f6c9eb803f00f6007400f807d139e25e46d241dd9136228c2fb889e82e70774115825d0b6e149c2948cd306520bec2d58b2703324d742988341095217d400085851f9a3f2c438817316910d062d581990bd21b147528251139e21820b9c079019230b476a83e317ae220c2fd817322f10ca612e85b727450bee30f81dc84bb2a140ee422b8b7208ac294852719a508ae0cc80db0d66024454285ab0c3e15ec85293b30026066433b935d27ae0ca20eec5f5045609740d1c5290cba17a42dc86c50c461f5c227819926ba14f419685ab02de036c2bd8a1b03ba068c9ea8cad06e2098a0eecc970a7a077417d82e522b2119c627432d8bd2188c32e864d11d6003451081711aaa099c88e425d8b5616dc598422b8bea17a436285b70b5608ac0098b27059a188c29e844f0fae16e40cc865d143214a465682670662097404985f5000216147d58ed5065a2f4413a81e714c1) (ReplayFast.packedGroup 6 0x16dc1e643398386013c5b542bf857e042a199c07100de029c28e432d9aba15cc4184129922604a417d42a9851219ac3a782a886130c240b443299afe35ca18cc6ad092d0a86150942a862f22044a4839d072e3e3218ac01700360c2e1ea832e86131a0c8f9830a86031dd43f042fb9602294c0f681eb1de9079e0748e3f03ce38f2178cf5f1ce10b7673186b112e50afe236844a85770a2482782db21da079c33442b9951616dc55582b914f60aec19d85e307ba3a6c2b887cf0e9a0a5431a86310add0aee0d689648573016c2de8ab0855f177c34384f7197a1752150c023003a1ea44cd425f85121fa483d42418106229c150809111d21a142db88e1048223642de88d7006e097a150c0830b7a002c470826701050a4e287883481070a4c47088e911ce2394041829f80160242149c8e705420a4c47388e90cc21a1414f8cc9055b134404842a185ba236214fc8dd09f218a407b913310c90a4e2ee88e4850b1fdc83992b1052909e62a787c3035a3cca041c2790bbe236413c85dd11c2472484788c9116e14c4041817b11a9020e45380350cee0b543638787050a0694041428585aa00d4363878704fe16e417089ab17d6478448942798d0e486a137c5fd000909a6237875704dd099e133850d1069099e46b88a704bf236c19e825d8a06040412dc1ad05360914296874a848f05e406d424385aa00d43c342418bc613f4217422b8f8e06b43a24163897e12e457e40fd81fa058a110ccf30d3e1b4a10cc5e50859080e2de8972838b0ce471641bd834a03dc8be80da837319cc83d41a3838a23e20ccc68b13dd0656130827882e7140c4ab4145871622e20a0c5b7037504fe0058ae0806b1a4c01a411d80622b5c50a40eb97522e643868b8c81cf309455840d78af6200438c40c1992a0a7c57e40bf8d42013c02393e6813742fc03893f30eb9024604d80910b7a2c6a048c0910b66026a048cb170cc6026c05f85b901222c5205fc67b0fea423c05f921115f902fe04d85bd163602fc06b8b150182026c93a85b3162d035e2dc809a817f026c05f85b9162902fe04d85bd163603dc04d80f105ba2bba059c04b0e5d026e073809b192a2bf49cf9296813702cc06b8b1b12f6026c0d281a901b601844fc81050c9a237c01f8b350d8e02fa04dc0d71636026c0758b170cc619e43fa908f053603dc05980d71636026c0758b170cc619e43fa8b191a2252d457740eb8b5602ca04dc09b01cf2c6c06bc5b70165026e0598adf10b2130c46f818308da2bbc06d872d013633cc24b8103069e28cc4fc85e7249e2c7204dc11b0166060c06d846d10b21a5c04d8221032a0a4c012857b10f1026e08d8677162e026c4bd40bb88da15ec24b40b3962a02cc58d805b0176046c46f40c18fea024489a40bf82ea2b3205dc0b316362b7c2618b1512f606b458e86611c1a2c62059c5b115be2c54059897b162e10d42a78afd067a040412240b395be2c544bd8aef0bc60cec58e81ad0ae21da4342872d0df9026e04d80131635026e58d8a5d0136348c4fc409b963629740e586651bba24c2048c1ad12f5018659680da806f144441a401f8a1a110a008cc2f216608ba005c1990cba17a40058ac50d8a0c04629803f062d002e0cc85b9043200440058bbf003e2ffc5d384b700c1007e927862f053e2b92005c199002208642d586870016007c00581990022086401b8a1c80c34a5c58340378bbe4a5c575401f8d1e2d92005c6c5003e151435681990022036c2a18e130c3e117c005836d0432068c2dc85e9006e01840da807f8dd637e2030c4f101b615ec64b8467029229c4505924f15d100de362801f0a8a13c42a1860f0332004406d857b001608642d581a30b721a1c01b8ad306da200c25b838f072e2aec5db86b51d0500de3308663165100b6394862e802316dc0cc85b90b560864593802d006e00440308ba5157e2ff419c8c1708ca4dd44a085b7033216e42d58219164e00b401b8011122201862ef806117c626f453c8a9c80c3177c9ba80610e620ce41de89a3037a2a0a030c06113be2aa42908c110fa101862ef85f70aaa0ef451d87b300fe1f7c0a89182802300dc0168219033216dc9ba85ab164e16e400889bd1346271c4eb811b067222d407e807e802300dc2db802d0b5608640d185b90332018490f8b2b01222f8c5c583bd023624843b7810b002102462dc85b715ce16dc10c803703322cac08d83390bbe16dc9ba876f132101fe1de93ef1b0a28ea030c06116e2046c0ba893e80c3177c9ba8b270aa21cc40738be280bf17dc2e2881b24cd00de2db819915ed00b62db8b2e8023017471a400b803e002c008861f0a85004600885b90b561c4410c85b70346007c0cc85e90cba1b1431187d705762c942ba8027004a006c23b808f013200b408d84ad05261962016c5450d5a1c4404c8477005a12b432c402da4de00b40dc4011803e0042016c2cf055a47c2005c01f0332002c20890f100be183c2d2903d08263ffa005c01f001600463078542801705cc2db85ab005a16e400f81991dfe187c008800b1f6a2cf453e80371b7e3d3c2bd8c6a806f3eec7dc8fa10b9a305c26b92551e79002e0088eff005a002c2d585b7003e066401b8ff914fa07b40f58f6f1f323f4485791e905863f9417b8b48806f004402a81a30c3e00dc77f8219033216dc01685ab164e))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc62d9334839f0a740e690bf2669073634a820905ea09fc117823723c242fc22c844909a6285411e90e1018e4372067c5ed007e02fc0e68d43045e033c0e7803f0c3a388a0e7cc911a11073601f87bf039a02cc236865f0abe047c2ae81cf043e4f8a0e7c03f017e3afc0ac846d046e012c045849d017a1a7c375830f0245073603581bf82b216fa05fc5ed017d065e0278ca2813b065c04e415b801e449c006410791e221141cd8918817f00fc6518019008e4f8a035c11b023e01ac8938159037d01ae059806b2096156c2f8803f017e21bc6868575013902fe059806b209615640ac803f0236047c05f850d0a22041c519886d0281041e2f88015014202b452787bf09ea11842bb820e817f02cc236806b023e412c2f8803f017e12740ad87bf13c902fe035803f0b86047c08d8107009a02fa035c6971dca193491180350d1602cc2368497264601aa0e3cd05001e42ac036406b801a11b432f811b038e003c855806a838f19346824159816611b432f8159038e0d640e686930c9a1a2c36993231a0907360e385f102b202cc01f904b0aee1efc18641c78236181c0ac80b30cea00fc236865f0d521a5c288849520960c940e1855f0b6a27b441841c38ac22f1c0cbc01911990566059803f08da2c349ef8d090d521a7c34b83792096070c0cb809c8167056405986552446046c14881071a1106fe9b882d282b302cc148828f0ca219d401f846d0cbe45346848497016e1aa404e40b381660a3c148815900f600a432889e5079a0d2c01f8281011d056601f80b3051e359c39740b3851e00fc02880b282a31864207414d869234220a0c0bd024504ae4ca817b13a1048e49988fa821315649c140fd82f60242077c03f27c503a6348874d0536260c0d489fe819b03341db404999863314357401f809216dc42882c9114e007c16280e9226603f407785b1024626e44b089b720f61d243a18769021225342f2856a821344cc42882c512c226dc4dc854f105a20ac16488a705ea082401f894b0be626cc34492dd05520c6c23481cd039e16f44b98109067e09fc21d86d702b21cfc0b1826d1e1d048e07785bd12e60cf44be40ef90a20b2400f80e9114e44cc07e80ef199e3c9409184b90405048e89989b722be253401f85f302b2058c10140ef90a20b24453801f058a19b4074913301fa196c19a8a07087616c409580ef137225844db907b0a9e457c3a4894d0ed230542b68403181d03be16488a701de048a095d3d31b56223c83783628247270c4b1915f0512253c716803f0be612d40ac89c081df11940b9895c81d3042c23693df06b61f9200fc8510592229c00f80e9097e080a074c5b10b6e214433682c9058a03a42de80ee81d319b42de88a701d203f41b0831f1e4903a60778d0901d250ac407815081df071c15f401f8b6e048c162801f057226a442882c9114e03ec83d87490ed203ba00fc5bd0d86214416488a7058a007c08580fd1b8625844d289b706c20c7c2f18ccd243904a678a91388247214416488a708fa03fc08585b70b7a25cc1b0831f0b4503be2d885b70b7a27344e581f112e503a623680ef26f901262d88048811b0d841b3804b14cd01262de885105920b140a080f705f603a41128049011a342418881bf03ce072c4678341062d02362bd80510c0a06ea024c0e901ee0124046857b079a47b2046c85101d20d44164822505f603dc1628d09062206fc0f381cb08b2233c0688049257e02342008d4481d303a413f812901ee19b442882c9058a05346798d091002028c09180ef81de04aa0a6c2fb10a20b2409480e9058a0c440df814d03cf03eca43414d8d8619b442882c9029600fc32d81cb0cd6116418782d9224e0a8c23c80ef0ea21d5432c88ab0ee61534830858d0ae60db418b40e990a20b24094814b05f603dc16281e701d23424899809481d322f49e981a9029a03a2182c66b0fcd079e33688510592052c07b82c50cb60c140678c2d011a46548998017037e0d0c44784af0336193c8c0412990a204a407b82c909c60bec16293d3122d05461a1934082530bec42882c9058a04a2095c479004a005c1968d0882534f4c07b82410252005c03789130256079c0a88a368253048c051807102510bee42882c9058a0bea0a0c85105920b140a082fb83c2078c01180af02450506336885105920b1432d8333057e0d1421d814105f60dc49be80ef06990dc602491cf058a2144164847906e20b5404680a302450dc642882c90d86449c18742fb82820b1442882c90cda0afc1a282fb06e24df423a82fb019e2144182843b183209fc2db861f0c2e34b48ca84f103362b84508842e86e3033c00b827f011905061628851059219b415f834508763a7432d814106e216dc1b980230ac20d8a1b9d37d08ea495448b43718b6e0d4a1b1c47925d90d4e13f81ba82830b1442882c90cda0afc1a282fb06a612bc32b814086a721441a882c505920d4c64b888e86a71b0c162803f04660c3c12c817105e50d462bc85ed0375050632d866d0d860b1442882c9057e10ec1a68479224e0c3c16a8140869b28149be434580e201bc051801702450cce42882c9058a071c1998344838f071c5118388868b19b425282c510a20b2421d865b068a048c058832b07110d1621d865b0046009407786590b6e15821a1c01700364e5c0914341964a) (q (ReplayFast.packedGroup 6 0x1774107811b07622c4c49e915908a20cd45ea84f71be1083e33d86630cfe0bb45d184b708d62fec0598a4a825f19fc33d862505da083c05982110306091c0d2812f097a290c5e69301050a23f2097c2110cf6198c176821b041e084412381a5030602cc33d862505da16bc0978b831dae0a1447e8a16843716e45d14211841e02cc33f867b0cc60bb410884bd043616cc525846b1861086e570846b142d0846610846b1485083e33f867b0cc60bb433b933b0b66309a106c5ef27b9080e97f86da83ab1e94312863122e501ce03981d483e301cc126409f80e6027a0f3c0732431073e03990d0839b01cc86241c980e644820e3c82103bd070e0808673053106fe00f82aa83430aa43a1419994521c3408086b6832706ec05e415b980a1c345f041118cf61fd4847811105362ee40ac411182222bea0acc67b0fea2c3ca5a8aec82af1ffc93a411182021c3414d811122e1053e0a782110426356a0a7cd07041a342a0a6c2b70b4d042605f884081fb142c1a34079a14a325c1854077885635a2039c86300e601dc07e823b021101ce03b80fd00e60bd4009886319661f6c3fb878b05da19fc6788335229a222425d811b104501de0398077112e002c0bd889080ef03f403b87db0fee0bb433d88990cc6053a03bc07710ba16ac42d407780e601e403b85d91132002c0bd889480e7053407e815700e6042417688a082af055c0a6c0fd00e60bb40a6889882af06b407e807305da20ea0a6c073029a03f20a7c5ab10b905362d5927510b901ce42380730fea216c8698cb310c501d62d5819280e71fd43d8870f00ea01e403986c70bd2002c048814d05aa21ac26f885328d61e5c427414d907a002c04888c910c5042689f8d35196503f643588630d0a219c03a807900e601dc07e885b0bba175c0ab850509fe213c4258293012103f60848847001603f20a0c77906d5042600f88668207197c5f58dac819f0b94173404b8bd6468a014c00b22b2003c26885810392033a007c0b3059a012c0338029262a003c067c0b3007e089c76d400f80ce012c059865f019e04240078013260e1d1c5b688250b362c9a007c04f0ce204c40078c3c8053012c01480670166456406781030cde04240a0814d16da2094631935f213a0cec769814f1e8505360598012828340d409886e082132b8402d8b9702f62cea025c0b3059a02cc014804b00ce3424a158d1f213a3692025c11927a60b446d240298166012c12a80a30462012c084825718ce019c059802926260c844028812805302cc025810918ce040c007825504ae011c03d8067007e11b432f9159092e19bc354905b028212bc4a9832b00510506256896c821302cc09982d0809701ec03380b308da3afc08482d11a3e342404e82a1101e012c82d80290642497c2df41099d7e319c0598139019f048c02d8b5e819b33a4117409d93623422033c09d019a019c05982cf10d902fe8fa8236813b00fc05f8edb00ce02741aa8b5f019a033c0338122819f02cc02d40cd813a019c059846d003e19b49b2869f19e60e9422540b784364efa04ec5b91a12027403387bc813b2c3434f8067016602749b2806710de45640a0809d84fe00fc58686a910de34240598067046e0954051823080cf02fc437803f08da197c30180cf161a342433786a90d3e040c0a680670ff2033443c895b016e08dc04e881104aa19c40c940b78e0602dc633881116710336354803f06fe04241e682371022033443d406784fe11b4301886f2952033c58686a9016600fc183815900ce0e0c684866f029a004c2de82cd164e318c4d78169152105661d480678c3e033c68483b700ce06320a6d359206a43c41db80a70319033e067937104d221bc9918159029a033c2368603017e02cc01f865f02b606842f68ad082b702f4336815a82b30d241aa803f02b2231c4064159829a11b4301886f007e1aa456886a927c6081c0528800829b02fc1aa846d0c06197c40a866d10de09a460c80b3019e06941aa814d186605620adcce7059a0b047df41598ce219b4593886f178a0d5419a88f3164105369b88012819f21bc059816d029a1c04067414d82da21bc059803f029a227485a870105d635346488d6f062505361aa846d0c0621bc0598cf3216a35346488702819f42d46a68c911ade08b205fc86f016600fc23686950c8a1934328868b0d2e35745869323001a1c0485a80bf04aa05b4a1640bf8d164c8c006819902da3532059c46d0cea02cc03580bf0236033c32687bd1ab9033e05f865f00d6046c067867508da30e2067cd09009a328a012c06b037e02fc0128051009a3422012c46d0cbe00940358675102a02fa012c11b017e033c0a680bf023611b434b806b044a003c012946d0566518424e4025817e046c2368697019e02cc0358159004a0894013864d0d2a19d401f85a90c2251546448233093a0c0c0ad415988da1a5c97e864d0cbe05349dd91b3038d05363268675014e365400782b70c11033e34b846d070a125c23680bf0d2e4bf434a806b007e0d9406789e90c3e1fe2067c46d0c9a046c05986750672357205fc11b017e033c2368271017e033c4378675007e11b432f86a90d2e0272067c86f00d602cc33a803f08da197c679814d1a1235ec354869706ae047c3df855d038502fe05f8159053a00fc23680cf0d2a1a5c24e81cd039e) (ReplayFast.packedGroup 6 0x2b8413c897281b31a3c06785b715c229544b992a3035a1f3c3a6829b18f610240be40d78b62033e57380cf01ae04fc5b9805b025e2b643fa40d795ce037c00580cf95ce036457080e1192a03ac06780b318f9033e06c8ae101c2325457380e3025e1fd48478b7b01ae344407b80cf0535038e06c8ae101c22b9c52a86650cf61fd484780e281d74c2c0de930c81c732545bd907d1a21038657380e101b22dcc071812f0fea423c37f8a0b01d617844f840eb95c22e54509870d12e62e240d491f91a21038e5738ae116e6295433291bf0cf6282c3fa908f01c64c944b940e39a364b2c83d8a0d034a03dc13740e181b2007457040d995ce2dcc02d812f0fea1fdc06c86fb173a177452b80b31711036606c8ae681bf2b8406cd4b312e5035e27f8a0e819f06a44b940b782f62b22055c8330f9102a634681d4811b18c434388a9052d020625b81c080ff23042f08938805b02f40d2802c80c325142f08491137500162f785fd00c20414288800506b20c0203cc689283101d6975808c80bf012c05e40418cf21fd48478041040250040788a0280834a0c52f403593ce459c72e40218a1211bc8528c9700f22eac06f401d8b6e01b402f85ab001601d4005806d0b6e00d402f857b0aea06d40db81a50b7216ac00e804107720084593930716562cbc57b8a3b0bbe0502010c7110772069432e807b0fea423c3d88091052a0a6c31b82870c5603dc396871d02b243c481584e1014e2ba409d92bf04ea29c200ec01d004202a405581c705de21a405b82870469010600585b7006a017c0d285b90b5602cc03f8287052201041b680b701022f6c5d4933b038a3002040cb27052a1d243b98081143217dc59b8bd71852484c0ee40b79c4e01ea040c6670b121554595407f8b5600d402f857b036a00fc4b78575036e16e42db806d0be2197447182350d26425c03f8a1b031d01fe9ce807e80f704bc54a4035819e017c0d280b7006a15ec2ba81b5036e197401f80d7050e238c03d8081190e3d0206bce27025d033e2db805f016e00d42ba81b5036e06942dc800b0cba2b9c048886901664e3c4718b0503f60a1c25881c3162102de2db806d00be16ac0058075a3d20b340008013016e04aa02fc07501b2008c2f885ab00be26b406b80e10c3a00d432e8c5b007e03f40a4806d0ab6033c2dc85b7001620644458beb274604e2070c237045a1a8435681ff0c464a4c20540d780be035a06cc05f007e1cba067c075006a17c432e851106b2054202fc075011601ec0678a9319be047c02f40cf807e01d4201805f00f60d7403685b7006a16ac698861d0ebe36fc11a816d19c9017e03a80350cba017c01f918080bf16dc036801319ce0bac2dc90a100ea00d42d585f10cba017c8f9861d0452310435783fb059a3efc7e08bf11f7a0384734405f8b5617c402f8dbf0ebe3a9202fc5b700da004c03a85ab164e002c2dc801302f2033c99d8a7716664eac02f94e6819f244c095407580ea036c2db806d0016046c09140758b6e01b41668074816f2c9c07381cb02f629ca03ac5f1001616ac2dc80cf00ea02dca2190a101c5033e6df837503c647cc3af93d0816f16e400580db0b6e16ac03a800101ce033c05b40d78c3e038a067c001164e072c06c8a83152210fc17840b781b6002c2db806d025501d62dc85ab12b6078454985590b6e01b416680752142002c06d80d7019e00040738b270be202dc075862304523724a3580ef03962a0c3998d9881df25cc4858d9881d71874731817b132902de2dc85ab12b6078454985590b6e01b416680752142002c06d80d7019e000459389df016e18743af8e6303ea275c4d789db0bee0aba06bd0a10c3e398c09540cf8c22468416e40b79526002c03a864d0ca617c432e862304523724357849b0a2501d62f8895b01dd01b600585f10cba37d416a86c700ea086403680d7016e033c07585c0816f17c413f80b714d64692075c0b30a25035e2f8827f016e469403a80d71ac2022492b87190af6101a06bc2191bea01b4067937080db17c413f80b7234a17d410c85b90b6e1b1c16a800b0cba029c21b821b006a090c13b86af00da035c07582b526e103ae0d586b105b22b9c3e080ea843737e4a2a82078032023c05f40b78b7209fc16a800b0be2089c4ad80b710e6086c05382071bf102de113895b04fe1b1c16a85f10cba00d48c08719016e08ca10dc5b904fe0b5400585f108c24dc4068c0d121fd08669b8821b04b243ec10c92f5044e256c10d800b0b720b542f8865d0e3215f4326918110e6081a113c57b0e6e1c6210fd0a10e31086e13f82d50be20b84119821b257e42d49b8421b8be209fc32e82d5046600d48c091a5043316ac39a86d526e101d62dc86c70be2197416a868b0d5e03f413f821928ca0e8410d807484331b1c2f8865d05aa1a2c3579371032a09f407e8218843709fc5f282e084331bac87d89a0839f499c67c842505b60a243b1874d0dc60be4965906d018e057c0e741af835e0862108d425146105be287803502dd083e09787f50dfe493c96141c1897a2bf2097c12f1796084410d82ed041e04bc33f83ef0382323410f8b83174e14045c6421f896e2edc5ff887f24d9070600580b322b2070405e421b825e002c33f82ed15c2130c24f42118b66083e097800b0d8a19ec33186250c4e19fc1768c31186e))) (q (ReplayFast.packedGroup 6 0x372a027c6a50d36151408380cb023a040c09c860f009e043c21480550cba196c2764055819e196c32f83890afe168402a839d17d60a9c0998cca80ab030c02a865b1bae353c707803303e2370415a82cf059a049417a88d08273040c06580410cba1a9c32f836107fe0c8447692eb00ea06cc07e81f8820f040c067811d019610f4020865d0d4e197c6c78397020e360c1b0832103b2514422b807501f9043e70580411b26040c067811d0196197432f839d072e376c6f6836107fe10a40ec941707ba115c6558d27024e043a081c63b0c8212bc1d480ca809f032c02783a90281013e067811d0d4a197434d865b0cbe36b42a2839d072e040c6cf8da1009e04e2087c163021d0476065811d18da04b60208c510d4e196c32f86a3054e30fc07293631ae630ec11b8c45042632bc0a2845b019d047662a81332989032e08e80cb18d9047606580410d361a8c311863b0c82362c08e8e01025a010432d80cf02820e946c78e0b1b5a375c20b82cf029a00cc15a8d4f027e37020a0c63b0c8212ba09fc165047e07ac0f3413b808234f40f58d7c823b032c70080410236362c065813b23f6047448e413b80821a6c3518623019618ec320812d8736375c0b084ae823b382c20b81250266480466e844721764e92086c5990b7d032e020811d021a362c0658c50823b04741538cd8823b039432f812d27160472096c1331b51047602086a50cba1a9c32d865f0d4635cc9b18da91a424da411b82d303ca0622086c69b0d4a150432f810d18e204fc1538c3f02160104099891c821b04b408e853302761e443c988b30e120434092815f030104361cf80cf008218ec32f8641095e05046bc83d3292203946b98033021a343a0a0c0410d361a9c32d82d3132e0b3a08ec041073e1a6c35186230c76196c32f86411b2605046d884af059e0a9c0a6829d023e33846a98d73023a349a0a0c39f019e16cc0a08db1024a01046c9869b0d4604cc1618ce11d4a00bc4688d528283196c9d08db0825b010432d82f5025a364c6d882cd056a0bdc6e2412d85ea1a6c35285410cb6197c2998afd02761e44459813f073e033c2d9812d073e197c57e8c950cba196c032944b291e4e9414d825b0e9a307c0ab8b66827f197c2998afd18aa52fc0998101187d04ee29984170cba197c223844507160e7c1cc83dd281904b609284bb024504ae0808a9680f74c2c0e8807b2122062a093c127025631140f58d02825707b459141278082314468581e91a650316020865d0d4e1a8c0c880c4822701040a78c8f1902082c645410d83da5022083c04118a20e746c040fd819e197c040921481e70a9c65f40b98172365a077cc5d18c2311433e8c48817301046c08d831a1619f469940738082030c05c8c8e807b01cc62e803d188903163f781ba80a30144020865d0d4e197c35181bb079a31fc1b483ff017d01ce01980311a2d010607780410c7e03cc07e80c500e603bc090811b00821a9432e869b0cb6197c1c383830952033c13f85450376187c8388beb1a4a20bc413873d0346353a07ec07302360104352869b0cb6197c07e83830952138c2a28beb18d903f607780410c7e03ce308925a81df01cc062865d056e03bc1a98d0e81df01cc15b80ef024a031432e865b01e609fc081818917960af2079c5b3008103be039865b01cf046c04140b58cba196c0dd819e80e70314020863f022609ec14182e90b66184430f80e724b60e1c03980b481cf033c32e81bb0082196c32f91c10996168400c802706ce041c0c4805b13f606a44be40d799ce016c3ee40c5818a044c676865b059a19740dd8d0f128e08049bc81f705b6366a062cced0c76190c32d80c504a609449ec40c582264f6c85494d5023619740dd865b0189034e32e865f123611ac45f40418082034c06b81130d4a197432d865f0c3e316c30885bf03760eb40c683d3026a08541699369057a2c9c0c4876f1df503260c48cb480e71a9c32d811902420b3c35e4041808201cc32d81130cba06ec062cc99297e0b4c079812d1b5901ce32d80410cba044c0dd865f00e6020c0c48c45024e4b62039c11301ae196c32e81bb04ca0af41ee8073188a340ca288d0f00aa18442df80c505fe34ac1c58d13049603ba039c11301ae0104073865d03ee45fc089865d008203cc06b84bb00e6044c32e80f309760a7406b81211a9e044c32e80f309760af417a81e9019241143d58165049246e4390920305bd03260f48031049645d4392910723de1b9c352865d0cb61a8c30f85bf13d20e2c8388db729020e046f240738cba044c15e83dd0cb6312462a805705fe187c30885bf18b231a463a838b019213ac124807281df057403940e78cb619740dd865f059e315468780010312080407981e900b637cc4db40418cba196c2df865d022603bc0dd811b01ae0994352865b19fa01040c48d0328a2349429c80e680831974089805b057a2af432e867b0fea423c93d80f7054e0102077c11b01ae044c132861f01dd013e02787ea81e33124630858518e903be32e865b03760b34a6180011b52343c100803103d2251c8fd84cf21da07da06bc25103c6077c00c8023056e197c1e9811b0219033e06b80cf15c5036637f8691102e073a067c0d9019e25cc2db8ae1251a2b92071c57f061103860d692a681bf1bfc3a88cf481b31a3c06780d90b6e) (q (ReplayFast.packedGroup 6 0xac0d380408087007c588802b02de02f40d28b130cc20442015c0050056007c588812f16261a143fa806d1806295c0598afc8083007c5888b131736456a002c531003e2c44589802b0082083c64a80b309ba001498f89868083007c5888b13005601040598005161e1a3c34292b91471001600f8b111626198408881a5000a02f2020c68f0a62007c5888b130d0a056c95c85e1161601b43868a28807b177460b403b80ce033a018d01b239500ae01580310067016c58540318056007c5548c0d138e4b4c60b402b803e2c4458986610d0a01b400585b9019e00c4144930b01d60bb40cc81a900561fd2018c4991542278c55384bd22f500be2db89248057253c4e2800b11922702011c0c702be0732000c001004600ec017800100561b7401881b30d4e000401180410d461a6c8508031046e00cc32e865b0312017c07e402f800200bc6d480d509aa0002017c0cf00660e4c1cc8da1005e367a01dc0410d361a8c3ec4033800200ac06a83b5000201c48508dad0066054c654402b8046010434d86a30c45008e00086a30d4e008c015865d0376010c63f8041042a02fa015c03b054e00ac011800100821974353865b0d4634940c48215046d00ce0198000807700ac0118001026a0004020865d0d4e196c32f86a30296042c11b80c88063528c000402b8cbe17d401585150062411401d84e88063008c00086a50d36197c01880cf007a04dc66e8093010100f600086a50d46089404d80bc806300ac28a865f004617d400086a50d3600c466e803b208a0ed42a586e48077008c09a8000806704dc66e402b8056000431d8641075a12ba018c0010cbe04dc085402b8056033c307865f0102380490080c080571a9434d8544804700ac01180010cbe00c41e980e517dd00c600083b31b3e36b41da8da90d4a1a9c34d865f0d4614e457e848702620122011c60f1b5200c46d080231b5900c66d480cf00620e346cf403180021a9432e865f0d4601141b0836706464284205402f8002197432f948a8057183ca504023800205841d68d9f0732033a000c0410d361a8c02780550b6600bc000845b02290006027802f02e200ac02a80410d4a1974353869b0cb61a8c32080310c4610ac22e84531ade000415a86cb059a476418a808f1bf20ddc15e8189125500060208c551af2015401780230716034c6da80d7000100c6027802f00aa16cc034402f8062008c321865b005e08d4083402f808200c46be80231a7a08f462c80c3027601541c5865d0cbe0bd4139873b116653bc6238065005e344c0928329198d00c631d80230c86196c01893d900821a9c34d830e80631a9c020869b061e0312015c04f281e00ac02a805101960eda015c05500a200ac01e8023024e00ec027807d01960e2c020845d08a601dc30782390062447410490fd017100c60118127019601541c5804100e600c41e88d831a32018c64e402b80aa00cc01d80230716010432e86a723ce06ec1bb82090056013403d8daf1971014601980550b66013c020869b0d460142018c023024e01541c580411b0e351c68e8ca1047a00c4031c21321f900ee01980550b66013c020869b0d4600ec028c3af00a2188a01dc0550196008c2d98c650716013c62e803b024e03bc63a80518872160a01dc0cb18c20104628865d0d4e479c0dd8c3b06ee082463b83e5009a1bdc61f876b007631b2019c04f02d61a9432e8641006617d402880f1009e145402086a70d463114117810280a302d4028806280f701040798d8e80a301f4027805508ba01dc11c8453012e116c0b580230716010432e86a70cb6197c35180510fde049c03d87ed022643f44a8894d12b212cc6c740638d4e01542d9804f0d4600cc03485f502d61454020810f045e018c0818d0a80c7013c0b5807b00c6045a03dc02f006233bc65a4063847a010435386a3045e008c09380551b1616cc1c5804f0a2a196c03186e7220e040c03d8982822f008c0938055071634f4697823f1a0600c410590fc821f1a9432e864101e335fc197909c816b015406583b70c1e00ce027816b00fa015401180410d361a8c311845d00ee098c02a80410d361a8c311845b009e10ac011838b0a5e132405a80d30066356c6ba8d2f01af108c2b4403380aa010434d86a30c460ebc01180331b9e361c6fe8df71a8e07aca2740d3819637a4a6386cb1b4100ce020869b0d46188c02a83af00460e2c18e94110ee247bc93186f10f96365c6ef8d57006653ba05ac023019631846328c4d18ea03c42e683c8804702d402a810f08a6116c02786a50c8240b42d981e10046009c94f832e818b197432d80d6816b010435386a300aa16cc6df80c5045e043c22d811b056e36b406980b4821f0154027851500821a9c34d86a30c4616cc08b85f51d4a36fc1178103056e343a081c65d0cb6040a083c2cd1b35040e0c4904503ed032e254804e80ab013c254810700aa033c0658397073e040c22b8de4820f015406780cb072e013c153865f0cb62fac2548cd102663682065c055019604b41538c3f02663152065c055019e010434d86a30c4631a41c9839918c2058462e405598da013c25480cf0cba197c06580548207033c32e865f00ab0d8402a40cb819e01546f4865d0cbe266c0678395009e1a943208e0108ae0fc4197902c809f18ec320804f095d01561c8839d072e) (ReplayFast.packedGroup 6 0xb5413f8040800700fc0014041940216cc2fa8b45208a086c28a850f19fd000e2f6802d009a000c01b80cf00b61594031403781da33f2001c05b004206940018bbb064d000e36282ed0ff61c9c022800303e6099402585f50a4900b6048805b005a00ac01b84b300ce2bfa01bc01304fe0b5436385ed05da1fcc8088485000a1a2c01c850b017a4dc416a86c7216a065487d83a0805b00b403080050d1617b401f867508ea00dc0008259009100de13f812123a900b603080050d1611d49b884ff249e02cc33b8069005a0f3c0328041046a067401b856080cb17b4345803f249e02cc016850b0072231c23a8675051e0a44032813d028627b404580af03ae012431087ee80d3016c2598afe80cb493c01f80b30d160bb43fe8785005a142c6d5813d007214544f6808b0a7610f40eb406180c2016c031c0b315fd018625990870fea1ec43cf828a8043016c4be89850b72018c010812f0fea423c03281a5053603dc03086851a2225d428f817b128a01b44b84065848e018e030870d12ed018614f805b12f9017e2dc802080b7016c034805b00be018c0d2806128f62baa031c0bd00c3016c03080b300e6016c09787f521a601bc347806122061f1c678833500ca033c81f81b1066e423c1048c95109a03e4031406f80de01ce02d812f0fea423c03080b3011a295c581406f80b604bc24187f480d302cc030406580ca21bc02d812f0fea1f1c89f88a922690196437805b025e1fd43e387f700c217cc0d68dbb00d2177467886fb066a32545da8065009901a652b89ba80cb2d5411485d080c311ac2b1946300c2158c02d82bd025e1fd489a894504560cd407b810112fe27d2030c05b025e018423587f51bb222eca524063849e1d6a030c09100c217742f289fc80c3018416b805b025e1fd4031868b0089018e03c800480c3016c09787f5211e1f1c05e81a500c2178c1fb406180b602f40d2812f0fea423c3e383f70bca27ca02fc12f0fea1e7c84785670a061b0202ac68b26ba0bf201ec5f30a1e00f201bc5950b3e00da028c4d10009013e0cd83b7019d000600080cc809b000456240498002184a022c0010439010e00081da8083000438e403d8002410a01cc0010d5d00de0008658806b45ac90e8200804300ac067800b0042007401a8557010219fc64a80c1284a00dc9bb89bb2252253201ac02b0b5600ac00e8021019e002c2f480390afa06940408abd0cf21fd4847803d01824b2c01a896a807b020455e8679018200dea1280368073033c015800b0042020419a80c1003a1a0455e86790fea1e7c0058c9516a2018401b8101245100de3fa908f042e00dc54d88c913c100de3fd87730fea423c0e58927228e4c942908038804300ac01b85e9007a00841ac85111a22445c106913d08190086015800b019e0104015800b006e036c01088751832248a01ec0130d8e00ac01b85ab0bd2002c05280a305064e4431185db0662036c2bd802120b6173c009864905e60c641874037803a00aa01ac8c9128500ae01580128063031c0e6402b806a141c02d803d006a00dc018850b005633cc07b91471572279c7558b9f240900f601a803700b6033c25e8d1f01ee13449874037806a033c01b8507010100de01b805b0cca19e43fa908f015649ea01bc05b152e04aca11403580b6033c01e8043010200dc01a8a970256501201ac0cf00b600f4021808109f6302c01580351b11010e5e58030807b00c45e580310a22033c679803d008312f4048403d81ee016c8a38a5e80630af4015c05b019e00ac01880bd034a00f425e930b155500f605e81a500b600f49418ab8807b02f40d2805b210e1fd4847872925962aac5468a97087e09f42798004806f016c555916715f900c602d802b019e00c42888037030a2ae201bc0cf006e00ac018803d04fa001201ec4bd210e1fcc80884f3115e51a201bc0cf005600c4288805b030a2aaa018c0c10002020402d87e30be60b543868a97006e00c40024037a10e1fcc8088a6880631a2c2858ce280571b2416a805b00562ae4017c2890cca4c2c87181a501ee24b401880bc80571b2416a805b0056406c01782ed261a1fd484780f7239602aa017c05b14bd00ae02d8b9f017a06949858ab71d52088c3d240298d0a037a002cb13007a002c0148037181a00bc20480490b62302433589c303961b14027800500560b6c06e850d02aa1aea01bc03d009e001401780290082271c204896316261b4406f8bb5006e269a020c0410052001401e9333085e2f2c5e24041835a013c002802f007a10242d88b130d0a010455280d9209e069c5de4041807a00bc204800504f2296a015caa317be302408081cb01b90016014800500562d6c02680050bba2d62015c0290082011401540418b6e2c4c02089c30bba2712020c02f007a102452d80e1161500be0218083005e010c01e80830b7a099a019c33d019d00a60148033008a2c2c09787f516261a14020404f800a2b2a019c03d001600ca014c04f00b6001409787f5084200f433b802913ed013e01e800b161501362db8b56809316dc5514045801600f2021c00502ea2b2a020ca5715f5005e71c90bf00de01c44cc888b002e028ca33403d800a0b8a015c03d1819001600280910056007c5888b13001627dc98f8b0a8057007c5888041005602f40d2947b15d901060218b0a8057)))) (q (q (ReplayFast.packedGroup 6 0x14021404782660ac200dc01f002a0b2c11040199116385c0448828802b025c2db811b002a025c059808300320d541ac834f27e6061c04a8047003601a484983c100da1e6404c80551d21011e05080ad0b5601dc03c806304d61184057800d00ba020200dc30d012d00666848ca3012e16e43a0809706be006c0418015016611b403f80190096464c023805309390066059801900fe006c041846d25fa08943d680538a22001401f802100da03ec015805d0042019471a404b807e0d7c00c808300420814025877b0c3e014c07b802b00ba3874052402b8056178405c404b86be16ac2f4803f009601f4038805301ee02e2040c0211d2a17dc040407189c64f1403840a380fa00fc05c4015812e028c1af80150032006c43c87410169028e08d80a31d7e02d2051c11f1085025e05980970d3e13c428680050a221a24051801f06f202c405f80bd02fe4bdc5a6842c817b2cfc4a380bc817f2294239842c817b1a2421640b18146025c34f8379003e14345af40a3816602ac04b85110166023400180050d1213c48b58cb720a5025e6798b0d0236065a032c3bd01790116022827900c9021601b808500dd01ae8c2801f0077040401d400f807e45aa004c009001d00b601690390055012603580490d0a06ba049c36f019d017602e80ce811f12e4067408b871e033a044c39f019d01ee25880ce80eb1324297406d89920f62002c509000901a63458004809f19ac83b404b8a220832021cdd50a5d00fe04b803d89a213e40024039a4da0082013c33b019d00962ee8020802706a40b480368023267c010400d887e033a000c6c704fe37d4000800d007a115c02593712202022442b8542801b4dc4036803f00120d8404985ed05aa033c13f86c7001a188c130801301462e4c00882e1046616fc6338d7f0b32474c17988c30586022a008c27f0d8e17b431185f500da0044001401384fe1b1c2f6800d0c4617d4036803f0012024c00182d51bf200460fa87150041003600082d504fe17b422f8df9040e1baa000c03f00260024036800305aa09fc36385ed001a024c1b084d90072144c00886230bea16fc2cb847500421c1c0004011a6e2183c01f806d0b7e003400486c705aa17b41b080130126136401c851304fe00446fc93610c360fcc01280430dd5009664f84ee80230b5413f85ed01a100362f686c705aa009401f801300da09fc008800d0e320f34013850b000a1a240d28009192a000c9438020804f00e43459272801b113416a86c70bda0fd420080390d16424c006800523b21ee2012c009007e0b5413f806d0d8e17b403a802700361fbc30287370c16188a009c2d500da17b4009821e8023188c086804e801300fc012827d05aa01a476d8021007e4dc4004800505aa09fc17a85ed0412440438080112142463c26984590b5a08f402b83bf018e28fc0e4406984fa00fc13f806d0d8e17b49b880690c4616fc2cc91db00f501a613f803f05aa1b1c13e806926e101ee236925e80d3001438090b523b2118471190932202436485087b8807f0084363827f00f617b42298623011e02c4385843926e203d45c98581007e0ad4167403f800a046c01f8068811f09fc36385ed00f6114c31185b3276e4dc203dc27f05aa17b405f92f508ba37e40fa8a0100f616cc0368003011e07f205fc5b305aa09fc2f69391043501a6060806900da000c16a827f0bda030c032403f817e1194344806d000616cc0578c07007d030e28b8b42818316cc05740bf80ce00ea001c003164102f60018af68173000c07440b58006048a057c003164d02ae00181888153000c9d440a580061aaa04bc0030c59024e0018ace811f000c598408d80060dea045c0030edd02060018b2e80ff000c9a8407d8006293203dc003260d01e6001888480ef000c449407380062b52037c003152101ae0018a2480d3000c4e840658006276a031c003107101860018a4080bf000c504405b80062942026c003156101260018bda808b000c5614041800627fa01fc00314c900ee0018b04806f000c4f5402f8006260a016c003135d00ae00189588043000c5954013a1421acc0844003805a0084001806b0042004c0158003005e24d41208177012100be0108e030d1600b40018c97214a080a009c005005a13e401080130006060c0174021804200b602f80028043004c001802b192a008401b81a9015201b409787f5192a16e401680ce806f000c009806d025e1fd40158c950cee16e4067855304221a1c016c02d0dfd00be036812f0fea1a0452286fe802700ac009402d8aca27d42f08b028027004c33b809102ee039a015c00b0007000c0c9803b006e00b4001886f005e00aa01dc037005a000c9278a1f0a2200ec98e8003143e0bb43fa908f05362f2c97b403b943e21bc015805b02ee046c03f403789fe13e41568004805f04bc3fb805b173e059c37d402d805e000c0168041007606ec01b403b992a016c92787e2805f000c017805b147a178460e402f9796287a016c05b15fd000e001805b005a2fd4020803b007e00ba020c565019d00fe09787f5211e016c496829b034a00da017c0030076004c364805b157200fc02d802e8077016c6108045008212f401d404180b601146108b9f0c7235244378040808b016c3f14041804a00aa016c0b300ce00aa001c02d0bda000c015801308b6) (q (ReplayFast.packedGroup 5 0x1400140238bee008c002800b002600040128939123e00cc8e38ac6804b004c58f8b030a9e00cc07f8244804700040128175114d001e2ff86010cce00c401c803b05b6001c02b81cb004500ee01885f700820aa43e2803b0f5e0092020c1cb003500fe347848108fe04a414b403d83a64b2a01dc005001600cc0144039a5aa00c600985f7163d008e67a86e30ea620743b0908100460be2003c54f05120b6c33382a50cd2057c3a887550ea6423c3b987610f86163417c8059006100060008006802300440a34037802237fa01ac0110fb900061638000805f19b4000402d8d7e0002015c011131d00a60088ac8804f004447a40258022264a010c01116d1007e0088a6e803b00445b7401b802225c200cc10103720142001c003007a3252001c00300262bfa00ac0010b6e26da001c01515fa00640008409002201443448ac91796000c21785e302ea2432001c001134a16f42d880031371006600c801515fa0044564801b0bc62f2c54380e11349006e0088ac90d0a00a42178960803300042d88a9f137e2fec04381a10f85005600880b6802716dc0004011803e0002007c5b100010036019825a801716f400040079bf60002001c5e30005000600280008007009ca4940018076000c000807f0016325400380b88017000c035800b000202ac03f8007001d0026146809e800701cc0bd807f007e001c01d80910df6002c8398003053606b40174007800e00940014007803a01042f08020800b0024003803f000a000c008914c8013001c00280190012000c01f8049004e001c00280390005001600a801900263afc68885ab19e61a7c01580050d5a0074003801b066a0b340208689005a0134037800d207100b6344802d015e072c99287490e861c9c3a781ef009e099466a402b802633cc00286890d5a1a7c00e8019000e344400d80950af60cd42d580af1d7e0054016802b006a016c01b85170576038c02f4035860a06a40428ec480570134182806080373424009c013003602ea009c0070026007401a4013800e16ac05785e9007e006c07b8019002a0d6408289ad01060b3c00e802100fe026c0f0802b00ba004c724403581ee00d2016c0a9005900d603f80a28037001c288801d000a1a2427880f700fa02e200cc5b90b66001c057801510de019c0468003015600fc022868520a632dc01a40078b7a011c00d8cf3000a342475f85b10232001c817807524b1001e2db80470442006c08c8cf3000e00148998d09285650fc09a80a7013a0062003c04719e600142db91331a1250ac00d85b1023250fc75f9031000e496421580428037006c023c0150cda011c0df404380ea) (ReplayFast.packedGroup 4 0x1c001898512d204040184011800e0042004c0050052002400d800b00660972004c007001e0082003c013000a005c00a802b00520024281810128021d243a587730efe0014014801d000e002c0e5866b005d005e002802d005600a400a80090026007c0808001004e042c01d800b00ba005c40f402f8b16163c319848b0116123a015c0050006040400a8009002600ac0178001157219ac0e5803504bd00be0158013001205d449d402b800a000c0808503001200ac847879f28020a5c31b848b006e000401740378026297a015c0070cce004c00488170d7200ac0008d5e805f00ec120402b82ea090200ac009002a2614009802b12ce000401c88a68057004c015800711de499a00ac005002a002601281010012002c2a780330489002601b88a701fe00ec004868f001600cc89c87cd0efe00fc31b848c801300dc4538985005e002c07f80070cce153c019808f22121e8c3ce87690ee640442b685890b1606c40498e0500121ae201bc985000e199c342800114ae205c01b402f801600cc01e8c11000e19ac2a787d1102e16241b68173005e118c67d84ae807b00cc2a78985035a00f201fc033091a00fc702403b8016023a01cc175005500c642f907a8047003c55a40078016004c2fb8007004625ac55b8005153600cc0808ac6804b))) (q (ReplayFast.packedGroup 2 0x5d40044017800a000c00080190012001ca0087430e9e003c67a8c308023001c0048011002e00040ba801b801e24da00bc011000e002400b800f02f6306a00cc0070045005e00280070022000c00b80190045005e03d800f1796306a008c009001e2f2c0028c95000600440008015802a04040064015800a) (q (ReplayFast.packedGroup 1 0x240038011002e000c0008025001e005400291488007001400b801106c2042c0018503020200cc00688a7000a000c080808f1e49005e00b80070036) (ReplayFast.packedGroup 0 0xb0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38818 : (runProg 6 (evenMask 217) (s38818,get4 s38818 0) p38818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7827 u108 108),(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5234 u29 29) u93 93) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1965,(R Z5788 u127 127),Z1965,Z1965⟩,⟨Z2843,(R Z6674 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4528,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5450 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2143,Z6046,Z2143,Z2143⟩,⟨(R Z3120 u108 108),(R Z6859 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4839,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1639,(R (R Z5546 u29 29) u93 93),Z1639,Z1639⟩,⟨(R u62 Z2365 62),Z6292,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,Z7096,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u107 Z1796 107),Z5661,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2626,Z6502,Z2626,Z2626⟩,⟨Z3665,(R Z7590 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4024,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5842 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2924 120),Z6724,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4719 u117 117) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,Z5481,Z1359,Z1359⟩,⟨(R u107 Z2226 107),Z6078,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4866,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1689 65),(R (R Z5575 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u43 43),Z6382,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5134 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),Z5700,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2649 116),(R Z6542 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3710,Z7636,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4313 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z5960,Z2052,Z2052⟩,⟨(R u121 Z2952 121),Z6772,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4778,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1389,(R (R Z5505 u117 117) u127 127),Z1389,Z1389⟩,⟨Z2261,Z6128,Z2261,Z2261⟩,⟨(R u126 Z3302 126),(R Z6928 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4900 u117 117) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1729,Z5601,Z1729,Z1729⟩,⟨(R Z2501 u108 108),Z6418,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3551,(R Z7353 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z915 u90 90),(R Z5165 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨Z2722,(R Z6586 u108 108),Z2722,Z2722⟩,⟨Z3762,(R Z7736 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4405 u29 29) u93 93) u117 117),Z163,Z163⟩,⟨(R u71 Z1175 71),(R (R Z5426 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z6002,Z2078,Z2078⟩,⟨(R u57 Z3019 57),Z6822,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4820 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1577 u29 29),(R (R Z5526 u29 29) u93 93),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2320,Z6158,Z2320,Z2320⟩,⟨Z3337,(R Z7018 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R Z5092 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z5633,Z1759,Z1759⟩,⟨(R Z2556 u117 117),(R Z6456 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,(R Z7530 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5212,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1926,(R Z5764 u117 117),Z1926,Z1926⟩,⟨(R u62 Z2781 62),Z6628,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3820,Z7776,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7837 u108 108),(R u1 Z13 1)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨Z1973,Z5823,Z1973,Z1973⟩,⟨(R u120 Z2857 120),Z6688,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z289,(R Z4587 u127 127),Z289,Z289⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5456,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2154,Z6052,Z2154,Z2154⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6864,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4847,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1653 u80 80),(R (R Z5559 u29 29) u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2380 126),Z6356,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z7114 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R Z5117 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u67 67),(R Z5668 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2634 u52 52),Z6512,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3675,(R Z7594 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1116,Z5269,Z1116,Z1116⟩,⟨(R u71 Z2010 71),(R Z5848 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z6734,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4755 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5486,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6086 u108 108),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3207 126),Z6895,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 Z559 16),Z4881,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1698 65),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2434 107),Z6392,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R Z7154 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u26 Z875 26),(R Z5141 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u116 Z1850 116),(R Z5707 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2665,(R Z6550 u28 28),Z2665,Z2665⟩,⟨Z3725,Z7672,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4372 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z5302 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2056 u56 56),Z5978,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2956 121),(R Z6796 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4802,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1439,(R (R Z5511 u29 29) u93 93),Z1439,Z1439⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨(R u126 Z3306 126),(R Z6961 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5061 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1740,Z5606,Z1740,Z1740⟩,⟨(R (R Z2505 u80 80) u108 108),Z6428,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3568,Z7370,Z3568,Z3568⟩⟩,⟨⟨Z924,(R (R Z5171 u84 84) u127 127),Z924,Z924⟩,⟨Z1897,(R Z5734 u117 117),Z1897,Z1897⟩,⟨Z2731,Z6600,Z2731,Z2731⟩,⟨Z3778,(R (R Z7744 u28 28) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4416 u29 29) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1193,Z5431,Z1193,Z1193⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u93 93),(R (R (R Z5531 u29 29) u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2344,Z6240,Z2344,Z2344⟩,⟨Z3352,(R Z7058 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R Z5097 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5638,Z1763,Z1763⟩,⟨(R (R Z2581 u52 52) u58 58),Z6468,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3633,Z7546,Z3633,Z3633⟩⟩,⟨⟨Z973,(R Z5218 u117 117),Z973,Z973⟩,⟨Z1943,(R Z5770 u117 117),Z1943,Z1943⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6638 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3825,Z7797,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z5252,Z1082,Z1082⟩,⟨Z1977,(R Z5828 u117 117),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6700 u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z296,(R Z4659 u117 117),Z296,Z296⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u58 58),Z6060,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6869,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4853,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1657 u80 80),(R (R Z5564 u29 29) u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2391 126),(R Z6364 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z7129 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z5122 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u116 Z2640 116),(R Z6520 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3691,(R Z7608 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4171 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R Z5273 u117 117),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z5856 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),Z6740,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4762 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1370 75),Z5492,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2253,Z6100,Z2253,Z2253⟩,⟨Z3229,Z6900,Z3229,Z3229⟩⟩,⟨⟨(R u75 Z574 75),(R Z4885 u117 117),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u65 Z1704 65),Z5587,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨Z3524,Z7309,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5147 u84 84) u127 127),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1857,Z5712,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6558 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3735,Z7705,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4384 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5312 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨(R u121 Z2960 121),(R Z6802 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4809 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1445 u84 84),(R (R Z5516 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2304,Z6142,Z2304,Z2304⟩,⟨Z3321,(R Z6992 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z657 14),(R Z5066 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1749,Z5615,Z1749,Z1749⟩,⟨(R u57 Z2512 57),(R Z6436 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7497 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z938,(R Z5176 u84 84),Z938,Z938⟩,⟨(R Z1918 u117 117),Z5741,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2740,Z6608,Z2740,Z2740⟩,⟨Z3786,(R Z7751 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4465 u127 127),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5439 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4830,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1604 u127 127),(R (R Z5536 u29 29) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2348,(R Z6256 u28 28),Z2348,Z2348⟩,⟨Z3359,Z7063,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R Z5648 u117 117),Z1771,Z1771⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6480 u108 108),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3644,Z7551,Z3644,Z3644⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5223 u29 29) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1951,(R Z5775 u117 117),Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z6652,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,Z7802,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),Z5258,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2920 120),Z6717,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4691 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5468,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2185 u108 108),Z6070,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3199 126),Z6887,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4861,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2417,Z6374,Z2417,Z2417⟩,⟨Z3489,Z7139,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z849 65),(R Z5127 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5692 u127 127),Z1829,Z1829⟩,⟨(R u116 Z2645 116),Z6532,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3703,Z7615,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z5286,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6744 u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z4772,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R Z5498 u127 127),Z1376,Z1376⟩,⟨Z2257,Z6118,Z2257,Z2257⟩,⟨(R Z3233 u64 64),Z6923,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4890 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1723,(R Z5594 u117 117),Z1723,Z1723⟩,⟨(R u16 Z2472 16),(R Z6411 u28 28),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3546,(R Z7322 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5152 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6572,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3754,Z7715,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4396 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5421 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2072 120),Z5994,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2964 121),Z6813,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4815 u29 29) u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,(R (R Z5521 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2313,Z6150,Z2313,Z2313⟩,⟨Z3326,(R Z6996 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨Z1755,(R Z5628 u117 117),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6448,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R Z7518 u108 108),Z3608,Z3608⟩⟩,⟨⟨Z956,(R (R (R Z5189 u84 84) u117 117) u127 127),Z956,Z956⟩,⟨(R Z1922 u117 117),(R (R Z5749 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2745,(R Z6616 u108 108),Z2745,Z2745⟩,⟨Z3803,(R (R Z7759 u28 28) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4487,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),Z5446,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6030,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6849,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4834 u117 117),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5541 u29 29) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6272,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1790 u43 43),Z5655,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2599 116),(R Z6494 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨Z1046,(R (R Z5228 u29 29) u93 93),Z1046,Z1046⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2837,(R Z6660 u108 108),Z2837,Z2837⟩,⟨Z3861,Z7820,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7829 u108 108),(R u1 Z5 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5236,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,Z5817,Z1968,Z1968⟩,⟨(R Z2848 u56 56),(R Z6676 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z247,Z4545,Z247,Z247⟩,⟨(R u120 Z1228 120),Z5452,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2147,Z6047,Z2147,Z2147⟩,⟨Z3124,Z6860,Z3124,Z3124⟩⟩,⟨⟨Z470,Z4841,Z470,Z470⟩,⟨Z1641,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1641,Z1641⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6350,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3388,(R Z7097 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z811,(R (R (R Z5113 u29 29) u84 84) u93 93),Z811,Z811⟩,⟨(R u107 Z1799 107),(R Z5662 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2631,Z6506,Z2631,Z2631⟩,⟨Z3668,(R Z7591 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4047 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z5264 u117 117),Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R Z5843 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2928 120),Z6725,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4732 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5482,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6080,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3204 126),Z6892,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4867 u127 127),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u65 Z1692 65),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),Z6384,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩,⟨⟨Z859,(R Z5136 u84 84),Z859,Z859⟩,⟨Z1845,(R Z5701 u127 127),Z1845,Z1845⟩,⟨Z2651,(R Z6544 u28 28),Z2651,Z2651⟩,⟨Z3712,(R Z7639 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4316 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R Z5297 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),Z5968,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2953 121),(R Z6775 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4782,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1426,(R Z5508 u127 127),Z1426,Z1426⟩,⟨Z2262,(R Z6130 u28 28),Z2262,Z2262⟩,⟨(R u126 Z3303 126),Z6946,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5058 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1734,Z5602,Z1734,Z1734⟩,⟨(R (R Z2502 u80 80) u108 108),Z6420,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3563,(R Z7354 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5166 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5731 u127 127),Z1893,Z1893⟩,⟨Z2723,(R Z6588 u108 108),Z2723,Z2723⟩,⟨Z3763,(R Z7741 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4407 u29 29) u93 93) u117 117),Z164,Z164⟩,⟨Z1177,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1177,Z1177⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6829 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4821 u29 29) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1579 u29 29),(R (R Z5527 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2323,Z6160,Z2323,Z2323⟩,⟨Z3339,Z7026,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z5094 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R Z5634 u117 117),Z1760,Z1760⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3619,Z7539,Z3619,Z3619⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5214,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1928,Z5766,Z1928,Z1928⟩,⟨(R u62 Z2789 62),Z6632,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3821,(R Z7778 u108 108),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R Z7839 u108 108),(R u1 Z14 1)⟩,⟨Z1077,Z5247,Z1077,Z1077⟩,⟨Z1974,(R Z5824 u117 117),Z1974,Z1974⟩,⟨(R u120 Z2858 120),(R Z6690 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5457,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2159 u58 58),Z6054,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6865 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4848 u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1654,(R (R Z5560 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u126 Z2382 126),Z6358,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z7118 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z825 1),(R Z5119 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z6514,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3677,(R Z7596 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,(R Z4149 u84 84),Z35,Z35⟩,⟨Z1119,Z5270,Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6735,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4757 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5488,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6090,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 Z3208 126),Z6896,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z561,(R Z4882 u127 127),Z561,Z561⟩,⟨(R u65 Z1700 65),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2438 107),Z6398,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,Z7158,Z3519,Z3519⟩⟩,⟨⟨Z877,(R Z5142 u84 84),Z877,Z877⟩,⟨Z1851,Z5709,Z1851,Z1851⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6552 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3727,(R Z7690 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4379 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5306 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,Z5980,Z2057,Z2057⟩,⟨(R u121 Z2957 121),Z6798,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4803,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5513 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2297,Z6138,Z2297,Z2297⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),(R Z5062 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,Z5610,Z1743,Z1743⟩,⟨(R (R Z2506 u80 80) u108 108),Z6430,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3569,(R Z7379 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z926,(R Z5172 u84 84),Z926,Z926⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨Z2732,Z6602,Z2732,Z2732⟩,⟨Z3780,(R Z7748 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z4419 u29 29) u93 93) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1203,Z5432,Z1203,Z1203⟩,⟨(R Z2105 u43 43),Z6012,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4826,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5532 u29 29) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3353,Z7059,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5098 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5639 u117 117),Z1764,Z1764⟩,⟨(R (R Z2582 u52 52) u58 58),Z6472,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3635,Z7547,Z3635,Z3635⟩⟩,⟨⟨Z976,Z5220,Z976,Z976⟩,⟨Z1945,Z5772,Z1945,Z1945⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6640 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3830,Z7798,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5254 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),Z6708,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4668,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5465,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2171,(R Z6062 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3195 126),(R Z6874 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4855 u117 117),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1658 u80 80),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2396 u78 78),Z6366,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3469,(R Z7131 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5123 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5686 u127 127),Z1823,Z1823⟩,⟨(R u116 Z2642 116),Z6522,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3692,Z7612,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z5275,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z5858 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4764 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5493 u127 127),Z1372,Z1372⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3230,Z6918,Z3230,Z3230⟩⟩,⟨⟨(R u75 Z575 75),Z4887,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1706,Z5588,Z1706,Z1706⟩,⟨Z2459,Z6406,Z2459,Z2459⟩,⟨Z3525,(R Z7310 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z887,(R Z5149 u84 84),Z887,Z887⟩,⟨(R u116 Z1860 116),(R Z5713 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3738,(R Z7708 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4391 u29 29) u93 93),Z87,Z87⟩,⟨(R u71 Z1163 71),(R (R Z5418 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2068 120),Z5988,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4812 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2306,Z6144,Z2306,Z2306⟩,⟨Z3322,(R Z6993 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5067 u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1750,(R Z5616 u127 127),Z1750,Z1750⟩,⟨(R u57 Z2515 57),Z6438,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R Z7508 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z940,(R Z5181 u84 84),Z940,Z940⟩,⟨Z1919,(R Z5742 u127 127),Z1919,Z1919⟩,⟨Z2741,Z6610,Z2741,Z2741⟩,⟨Z3787,(R Z7753 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u56 56),Z5441,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R (R Z6844 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4831,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5537 u29 29) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z6260,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z7064 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1787 u43 43),(R (R Z5649 u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2589 116),Z6484,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R Z7557 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5224 u29 29) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1952,Z5777,Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z6654,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,(R Z7808 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,Z5260,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6718,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4704,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5469 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),Z6072,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3200 126),Z6888,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4862,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u1 Z1668 1),(R (R Z5570 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2423 u43 43),Z6376,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R Z7141 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5694 u117 117),Z1831,Z1831⟩,⟨(R u116 Z2646 116),(R Z6534 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3706,Z7617,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4187 u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5288 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6765,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4773,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u75 Z1379 75),(R Z5499 u117 117),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2258,Z6120,Z2258,Z2258⟩,⟨(R Z3234 u64 64),Z6924,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4893 u127 127),Z599,Z599⟩,⟨Z1724,Z5596,Z1724,Z1724⟩,⟨(R Z2475 u64 64),(R Z6412 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3547,(R Z7328 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5153 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,Z5726,Z1876,Z1876⟩,⟨(R u116 Z2706 116),Z6576,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3756,Z7717,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4399 u29 29) u93 93),Z141,Z141⟩,⟨(R u71 Z1171 71),(R (R Z5423 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2073 120),Z5996,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6814 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4816 u29 29) u93 93),Z387,Z387⟩,⟨Z1560,(R (R Z5522 u29 29) u93 93),Z1560,Z1560⟩,⟨Z2316,Z6152,Z2316,Z2316⟩,⟨Z3327,(R (R Z6997 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5072 u84 84) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1756,Z5630,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6450,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7522 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z958,(R (R Z5192 u84 84) u127 127),Z958,Z958⟩,⟨(R Z1923 u117 117),(R Z5752 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6618,Z2772,Z2772⟩,⟨Z3805,(R (R Z7765 u28 28) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4488,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),Z5447,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2126 121),Z6032,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6852 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4836,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1633,(R (R Z5543 u29 29) u93 93),Z1633,Z1633⟩,⟨(R u62 Z2360 62),Z6276,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z7088,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R Z1791 u43 43),Z5656,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2602 116),(R Z6496 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3656,(R Z7584 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z1047 u29 29),(R (R Z5229 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1959,(R Z5782 u127 127),Z1959,Z1959⟩,⟨Z2838,Z6664,Z2838,Z2838⟩,⟨Z3862,Z7822,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,Z7831,(R u1 Z6 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5241,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,(R Z5819 u117 117),Z1971,Z1971⟩,⟨(R Z2849 u56 56),Z6680,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4548,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1229 u84 84),(R Z5453 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2149,Z6048,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6862,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z481,Z4842,Z481,Z481⟩,⟨Z1643,(R (R Z5549 u29 29) u93 93),Z1643,Z1643⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6352,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3390,(R Z7108 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1805 107),Z5664,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z6508,Z2632,Z2632⟩,⟨Z3670,(R Z7592 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4123 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z5266,Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z5845,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),Z6726,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4751 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),Z5483,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6082,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3205 126),Z6893,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4877,Z546,Z546⟩,⟨(R u65 Z1694 65),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,(R Z6386 u108 108),Z2431,Z2431⟩,⟨Z3506,(R Z7148 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z864,(R Z5138 u84 84),Z864,Z864⟩,⟨(R u116 Z1847 116),(R Z5703 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2656,(R Z6546 u28 28),Z2656,Z2656⟩,⟨Z3713,(R Z7645 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4369 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R Z5299 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),Z5974,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2954 121),Z6794,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4799 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,(R (R Z5509 u29 29) u93 93),Z1427,Z1427⟩,⟨(R Z2264 u43 43),(R Z6132 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6949 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5059 u29 29) u84 84) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R (R Z2503 u80 80) u108 108),Z6424,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3564,(R (R Z7358 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z917,(R (R Z5168 u84 84) u117 117),Z917,Z917⟩,⟨Z1894,Z5732,Z1894,Z1894⟩,⟨Z2725,Z6590,Z2725,Z2725⟩,⟨Z3775,(R Z7742 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4408 u29 29) u93 93) u117 117),Z166,Z166⟩,⟨Z1182,(R (R Z5429 u29 29) u93 93),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1584,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1584,Z1584⟩,⟨Z2336,Z6168,Z2336,Z2336⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z5095 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5636,Z1761,Z1761⟩,⟨Z2570,Z6462,Z2570,Z2570⟩,⟨Z3620,Z7541,Z3620,Z3620⟩⟩,⟨⟨(R Z969 u67 67),Z5215,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1931,(R Z5767 u127 127),Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6634,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3823,Z7779,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨Z1975,Z5826,Z1975,Z1975⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6692 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4632,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5458,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2160 u58 58),Z6056,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3181 62),Z6866,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z490 u90 90),Z4849,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1655 u80 80),(R (R Z5561 u29 29) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 Z2386 126),Z6360,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,Z7123,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z828 1),(R Z5120 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5671 u127 127),Z1819,Z1819⟩,⟨(R Z2637 u52 52),Z6516,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3689,Z7605,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4151 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,Z5271,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R Z5852 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),Z6737,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4758 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,Z5489,Z1368,Z1368⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6092,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u126 Z3209 126),(R Z6897 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z564 16),Z4883,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2440 107),Z6400,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z7159 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5144 u84 84) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1854 116),Z5710,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2694 116),(R (R Z6554 u28 28) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3729,(R Z7691 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4381 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),Z5982,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2958 121),Z6799,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4805,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5514 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2299,Z6139,Z2299,Z2299⟩,⟨Z3318,(R Z6978 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5063 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1744,Z5611,Z1744,Z1744⟩,⟨Z2507,Z6432,Z2507,Z2507⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z932,(R Z5173 u84 84),Z932,Z932⟩,⟨Z1899,(R Z5737 u127 127),Z1899,Z1899⟩,⟨Z2735,Z6604,Z2735,Z2735⟩,⟨Z3782,(R Z7749 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z4420 u29 29) u93 93) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1204 u56 56),Z5433,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6014 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4827,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5534 u29 29) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2346,Z6248,Z2346,Z2346⟩,⟨Z3355,Z7060,Z3355,Z3355⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5100 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R (R Z2584 u52 52) u58 58),Z6474,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3641,(R Z7548 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z982,(R Z5221 u127 127),Z982,Z982⟩,⟨Z1949,(R Z5773 u127 127),Z1949,Z1949⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6642,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3833,(R Z7799 u108 108),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,Z5256,Z1089,Z1089⟩,⟨(R u7 Z1984 7),(R Z5831 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6713,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4671 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5466,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,(R Z6064 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3197 126),Z6877,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4857,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1659,(R (R Z5566 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,⟨Z3471,(R Z7132 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z5125 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5689 u117 117),Z1825,Z1825⟩,⟨(R u116 Z2643 116),Z6524,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3694,Z7613,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5276 u127 127),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R Z5859 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4766 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1373 75),Z5494,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2255,Z6114,Z2255,Z2255⟩,⟨Z3231,Z6919,Z3231,Z3231⟩⟩,⟨⟨(R u75 Z580 75),(R Z4888 u127 127),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨(R u16 Z2461 16),Z6408,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3531,Z7313,Z3531,Z3531⟩⟩,⟨⟨Z897,(R Z5150 u84 84),Z897,Z897⟩,⟨(R u116 Z1863 116),Z5715,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2700 116),(R Z6566 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3750,Z7712,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4392 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5419 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R Z5990 u28 28),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z6810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4813 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R (R Z5519 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,Z6146,Z2308,Z2308⟩,⟨Z3323,(R Z6994 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z5068 u84 84),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1752,Z5625,Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6440,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3577,(R Z7512 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z942,(R (R Z5182 u84 84) u127 127),Z942,Z942⟩,⟨(R Z1920 u117 117),(R Z5746 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2743,Z6612,Z2743,Z2743⟩,⟨Z3789,(R Z7754 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4472,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1208 u56 56),Z5443,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6026,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4832,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1606,Z1606⟩,⟨(R u62 Z2354 62),Z6264,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,Z7082,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1788,(R Z5652 u127 127),Z1788,Z1788⟩,⟨(R u116 Z2590 116),Z6490,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,(R Z7568 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z1023,(R (R Z5225 u29 29) u93 93),Z1023,Z1023⟩,⟨Z1954,(R Z5778 u127 127),Z1954,Z1954⟩,⟨Z2825,Z6656,Z2825,Z2825⟩,⟨Z3859,Z7818,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,Z5261,Z1104,Z1104⟩,⟨(R u7 Z1992 7),(R Z5839 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6719,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4707 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨(R u126 Z3201 126),Z6889,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u75 Z531 75),Z4863,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u1 Z1672 1),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2425,Z6378,Z2425,Z2425⟩,⟨Z3500,Z7142,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R Z5131 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨(R u116 Z2647 116),(R Z6536 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3707,(R Z7623 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4199 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z6766,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4774,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1381 75),(R Z5502 u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2259,Z6124,Z2259,Z2259⟩,⟨(R Z3235 u64 64),Z6925,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4897 u127 127),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1726,(R Z5597 u127 127),Z1726,Z1726⟩,⟨Z2482,Z6414,Z2482,Z2482⟩,⟨Z3548,Z7346,Z3548,Z3548⟩⟩,⟨⟨(R Z913 u84 84),(R Z5155 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z5727,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6580,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3757,(R Z7733 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4403 u29 29) u93 93),Z161,Z161⟩,⟨(R u71 Z1172 71),(R (R Z5424 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2075 120),Z5998,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6818,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4818 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1563,(R (R Z5524 u29 29) u93 93),Z1563,Z1563⟩,⟨Z2318,(R Z6154 u108 108),Z2318,Z2318⟩,⟨Z3328,Z7009,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1757,(R Z5631 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7524 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5210,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1924,Z5761,Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6620,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z7769,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4512 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5448,Z1222,Z1222⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6856,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4837 u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1634,(R (R Z5544 u29 29) u93 93),Z1634,Z1634⟩,⟨(R u62 Z2362 62),(R Z6280 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,(R Z7091 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1792,Z5658,Z1792,Z1792⟩,⟨Z2611,Z6498,Z2611,Z2611⟩,⟨Z3661,(R Z7588 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z1049 u29 29),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1962,(R Z5784 u117 117),Z1962,Z1962⟩,⟨Z2839,Z6670,Z2839,Z2839⟩,⟨Z3863,(R Z7823 u108 108),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,Z7834,(R u1 Z7 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5243 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1972,(R Z5822 u127 127),Z1972,Z1972⟩,⟨(R Z2850 u56 56),Z6686,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z270,Z4584,Z270,Z270⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6863,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4845 u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1650,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1650,Z1650⟩,⟨(R u126 Z2377 126),Z6354,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,Z7109,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z817 1),(R Z5116 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1808 107),Z5665,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2633,Z6510,Z2633,Z2633⟩,⟨Z3672,(R (R Z7593 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z5267 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5846 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z6732,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5484 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u107 Z2232 107),Z6084,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),Z6894,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4879 u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1695 65),(R (R Z5579 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z6390,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3512,Z7153,Z3512,Z3512⟩⟩,⟨⟨(R u26 Z873 26),(R Z5140 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1848,(R (R Z5704 u117 117) u127 127),Z1848,Z1848⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,⟨Z3715,Z7667,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4371 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),Z5976,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4801,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1430,(R (R Z5510 u29 29) u93 93),Z1430,Z1430⟩,⟨(R Z2267 u43 43),Z6134,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6955 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5060 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1739,(R Z5604 u117 117),Z1739,Z1739⟩,⟨(R Z2504 u80 80),Z6426,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3566,(R Z7366 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z922,(R Z5170 u84 84),Z922,Z922⟩,⟨Z1895,Z5733,Z1895,Z1895⟩,⟨Z2729,Z6592,Z2729,Z2729⟩,⟨Z3776,(R Z7743 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4415 u29 29) u93 93),Z185,Z185⟩,⟨Z1187,(R (R (R Z5430 u29 29) u93 93) u127 127),Z1187,Z1187⟩,⟨(R u57 Z2093 57),Z6008,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3029 57),(R Z6835 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4824 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1585,(R (R Z5530 u29 29) u93 93),Z1585,Z1585⟩,⟨Z2342,Z6238,Z2342,Z2342⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5096 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1762,(R Z5637 u127 127),Z1762,Z1762⟩,⟨Z2579,Z6464,Z2579,Z2579⟩,⟨Z3632,(R Z7542 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z971,Z5216,Z971,Z971⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6636,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3824,Z7781,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1080,Z5251,Z1080,Z1080⟩,⟨Z1976,(R Z5827 u127 127),Z1976,Z1976⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6698 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4636 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5460 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u58 58),Z6058,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3191 62),Z6868,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4852,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1656 u80 80),(R (R (R Z5562 u29 29) u93 93) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2388 126),(R Z6362 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3452,(R Z7124 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z830 1),(R Z5121 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1820,(R Z5683 u117 117),Z1820,Z1820⟩,⟨(R Z2638 u52 52),(R Z6518 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3690,Z7607,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z5272,Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),(R Z6738 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4761 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5490 u117 117),Z1369,Z1369⟩,⟨(R (R u107 Z2236 107) u108 108),Z6098,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3210 126),Z6898,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4884,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R u65 Z1703 65),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z6402,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,Z7307,Z3522,Z3522⟩⟩,⟨⟨(R u26 Z882 26),(R Z5146 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u116 Z1856 116),Z5711,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2695 116),(R (R Z6556 u28 28) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3733,(R Z7696 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4383 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2064 120),Z5984,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2959 121),Z6801,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4807,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5515 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2300,Z6140,Z2300,Z2300⟩,⟨Z3319,(R Z6988 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5065 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1746,(R Z5613 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6434 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7494,Z3572,Z3572⟩⟩,⟨⟨Z935,(R (R Z5174 u84 84) u117 117),Z935,Z935⟩,⟨Z1902,(R Z5739 u117 117),Z1902,Z1902⟩,⟨Z2738,Z6606,Z2738,Z2738⟩,⟨Z3783,(R (R Z7750 u28 28) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4437,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1205 u56 56),Z5437,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2115 121),(R Z6016 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z6842 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4828,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5535 u29 29) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5101 u84 84) u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1768,(R Z5642 u127 127),Z1768,Z1768⟩,⟨(R Z2585 u58 58),Z6476,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3642,Z7549,Z3642,Z3642⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5222 u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,⟨(R u126 Z2815 126),Z6644,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,Z7800,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5257 u127 127),Z1095,Z1095⟩,⟨(R u7 Z1986 7),(R Z5833 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6715,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4679 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5467,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6068,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3198 126),Z6885,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u75 Z525 75),Z4860,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u1 Z1663 1),(R (R Z5567 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3472,(R (R Z7133 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5126 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5691,Z1827,Z1827⟩,⟨(R u116 Z2644 116),Z6530,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3696,(R Z7614 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4183 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,Z5285,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R (R Z5865 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6743,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4770 u29 29) u93 93),Z334,Z334⟩,⟨(R u75 Z1375 75),(R Z5495 u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2256,Z6116,Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z6922 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z586,Z4889,Z586,Z586⟩,⟨Z1715,Z5593,Z1715,Z1715⟩,⟨(R u16 Z2463 16),(R Z6410 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3545,(R Z7316 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨(R Z1866 u108 108),(R Z5716 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3753,(R Z7714 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4393 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5420 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2070 120),(R Z5992 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4814 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z5520 u29 29) u93 93) u127 127),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2310,Z6148,Z2310,Z2310⟩,⟨Z3325,(R Z6995 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5069 u84 84) u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1753,Z5626,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6446,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z7515,Z3579,Z3579⟩⟩,⟨⟨Z943,(R (R Z5188 u84 84) u117 117),Z943,Z943⟩,⟨(R Z1921 u117 117),(R Z5748 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2744,(R Z6614 u108 108),Z2744,Z2744⟩,⟨Z3801,(R (R Z7755 u28 28) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4485,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z5444,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6028,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,Z6848,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4833,Z440,Z440⟩,⟨(R u16 Z1614 16),(R (R Z5540 u29 29) u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 Z2356 62),Z6268,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1789 u43 43),Z5653,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2596,Z6492,Z2596,Z2596⟩,⟨Z3649,(R Z7578 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z1044 u29 29),(R (R Z5227 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1955,(R Z5779 u117 117),Z1955,Z1955⟩,⟨Z2836,(R Z6658 u108 108),Z2836,Z2836⟩,⟨Z3860,(R Z7819 u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4004,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6720,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4716 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1352,(R Z5472 u127 127),Z1352,Z1352⟩,⟨(R Z2188 u108 108),Z6076,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3202 126),Z6890,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4864 u117 117),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u1 Z1674 1),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2426 u43 43),Z6380,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R Z5132 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z5697 u127 127),Z1836,Z1836⟩,⟨(R u116 Z2648 116),(R Z6538 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3708,(R Z7633 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4200 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5294 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z5958,Z2041,Z2041⟩,⟨(R u121 Z2951 121),Z6768,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4777,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u75 Z1384 75),(R Z5504 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2260,Z6126,Z2260,Z2260⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6927,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4899 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1728,Z5598,Z1728,Z1728⟩,⟨Z2488,Z6416,Z2488,Z2488⟩,⟨Z3550,(R Z7349 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1885,(R Z5728 u117 117),Z1885,Z1885⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6584,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3760,(R Z7735 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4404 u29 29) u93 93),Z162,Z162⟩,⟨(R u71 Z1174 71),(R (R Z5425 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2076 120),Z6000,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4819 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1574 u29 29),(R (R Z5525 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2319,(R Z6156 u108 108),Z2319,Z2319⟩,⟨Z3333,Z7016,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5091 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7526 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5211,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,Z5762,Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6626,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3808,(R Z7772 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),Z5449,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2141,Z6040,Z2141,Z2141⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6858,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4838,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1637,(R (R Z5545 u29 29) u93 93),Z1637,Z1637⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6284,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3385,Z7094,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z777 16),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u107 Z1793 107),(R Z5659 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z1050,(R (R Z5233 u29 29) u93 93),Z1050,Z1050⟩,⟨Z1963,(R (R Z5785 u117 117) u127 127),Z1963,Z1963⟩,⟨Z2842,Z6672,Z2842,Z2842⟩,⟨Z3864,Z7824,Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38818 ok38818)
