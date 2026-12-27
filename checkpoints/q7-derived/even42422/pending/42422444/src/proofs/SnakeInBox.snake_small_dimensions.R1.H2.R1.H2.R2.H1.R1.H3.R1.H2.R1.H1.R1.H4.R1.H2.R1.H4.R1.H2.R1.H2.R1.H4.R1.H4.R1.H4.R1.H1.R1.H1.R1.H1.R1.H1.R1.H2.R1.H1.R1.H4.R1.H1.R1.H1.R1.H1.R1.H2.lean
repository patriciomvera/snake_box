import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 85767544537116) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 13422805064) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992207350703931434) (lf 1103496269324222506) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 79791760605869319544422404) (lf 1026906486007955484) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 13422362664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 125359358771296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153058410315284712) (lf 101164196823048) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5436088337) (lf 13422911560) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 9150566939844758159404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449651839000) (lf 1130517864806744072) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3162383) (lf 7674737324360576057356) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 1035911484024455192) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028256) (lf 9150503897146556252218) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604253569890156580) (lf 1130525562327777302) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375425) (lf 855768595756744730) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1117004865827668044) (lf 110514274869385) (lf 110514274869385)) (node (lf 958563) (lf 16443621560) (lf 958563) (lf 958563))) (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 164929764360204) (lf 15435874344) (lf 164929764360204) (lf 164929764360204)) (node (lf 16040730831) (lf 8486511200076538052698) (lf 16040730831) (lf 16040730831)) (node (lf 2056381) (lf 7674737322161552801800) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270038) (lf 981890277923356724) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224362949183415074970) (lf 1103475376589717516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 1071941383641841684) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 109961363914776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1008908578226700346) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 138004682457114) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 891820483057057824) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 9150621000632472748108) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 1103509465343000646) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 119852807651339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 136347898544168) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1117015861346893920) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884831944766) (lf 8191020978444014092300) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 83418980840614172431630340) (lf 125352782102539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559979) (lf 125351037141044) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708908190) (lf 1103466581033435156) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 999900282278887444) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 119856968712216) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 119859653066816) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266164902) (lf 134705073340448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 130854233096230) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 83569997447179) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 981879282806915112) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 1117015860944044116) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 7453115184498247565320) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 102261695397899) (lf 1302667) (lf 1302667)) (node (lf 11678351504) (lf 9150503889449974857772) (lf 11678351504) (lf 11678351504)) (node (lf 119860928987282) (lf 134699301470216) (lf 119860928987282) (lf 119860928987282)) (node (lf 3350935) (lf 765688905285763084) (lf 3350935) (lf 3350935))) (node (node (lf 10671546515) (lf 702645111867277336) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 1117015860944044084) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668560) (lf 1103509461987557396) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375413) (lf 7674539171474529533974) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651824268) (lf 1026904286380720152) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736546106405347334) (lf 9150620994035402981440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047028777) (lf 101166210785318) (lf 7047028777) (lf 7047028777)) (node (lf 3318163) (lf 8191246189211708604484) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 85769020932124) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416069) (lf 1008916276150272072) (lf 5436416069) (lf 5436416069)) (node (lf 130307430383788) (lf 138004682588202) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 684626317392527492) (lf 1116978478823964700) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 981896874993221672) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 15033417824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410180968632) (lf 828753600028393480) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1187977) (lf 1026932871938015243) (lf 1187977) (lf 1187977)) (node (lf 12819308711) (lf 9150611975841031946284) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844703002650) (lf 1130531058946473992) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 8560199054298754662412) (lf 3293455) (lf 3293455))) (node (node (lf 828746454143238280) (lf 102264782405656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559289) (lf 1116994970223018042) (lf 17248559289) (lf 17248559289)) (node (lf 130307497435301) (lf 1103472078994309146) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506497) (lf 8560054946807259938842) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 10469670940) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 125358016593996) (lf 128107132035269) (lf 128107132035269)) (node (lf 974931) (lf 1130517868430622782) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 918828887084204043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 1008926169741606952) (lf 15906218155) (lf 15906218155)) (node (lf 14966972615) (lf 1026940568922259546) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 5534689831825006821388) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 16644104312) (lf 12013756563) (lf 12013756563)) (node (lf 12953526425) (lf 109956800512052) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1130507969470382092) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 101165002129428) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 8412634115505134338072) (lf 120409073885339) (lf 120409073885339)) (node (lf 8338874188302428700867) (lf 1116994970223198266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 134701583253536) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 936859778536783904) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 702645114081869848) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 981870487788011548) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 14630469716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 1130517869235929162) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 136348502523956) (lf 385041) (lf 385041)) (node (lf 1564847) (lf 1116987273641361452) (lf 1564847) (lf 1564847)) (node (lf 123709085556881) (lf 1117018060370149476) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303889002688) (lf 7453160222693544607756) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 702645114753925252) (lf 136347495776267) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029098) (lf 8456405044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610177917086) (lf 81372115107860) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424553) (lf 7305793440084505690132) (lf 3424553) (lf 3424553))) (node (node (lf 1279039888305635340) (lf 10201415704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907571875973) (lf 12885770304) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 134702523777060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211609) (lf 1044942878038360132) (lf 3211609) (lf 3211609)))) (node (node (node (lf 188423) (lf 85770967089180) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 426024) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920055308) (lf 125352782102612) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023543) (lf 6051198663690790535176) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 918839882200645643) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 94565114216492) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 1103473177297993736) (lf 8120967253) (lf 8120967253)) (node (lf 3178761) (lf 828753600296828940) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 10200875032) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893935505438) (lf 126452293746740) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181475939) (lf 134700240994326) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 936831191234117654) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 85765396955164) (lf 4228128799) (lf 4228128799)) (node (lf 127007486189767) (lf 112163608428616) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 1130507971215212582) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 8560226107782356140102) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 9150422815860589019164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899512329) (lf 9150620998433449492552) (lf 4899512329) (lf 4899512329)) (node (lf 16040706222) (lf 138001998348358) (lf 16040706222) (lf 16040706222))) (node (node (lf 900803498022609030) (lf 112159246352424) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 837764100167843978) (lf 688168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 15301853284) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 936849886690279432) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 688135) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 94566456573996) (lf 16577405079) (lf 16577405079)) (node (lf 122610379350171) (lf 1130484879725854732) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 828744804740546580) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 105563317338136) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 136351925076026) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 138001058578458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 891802890870751264) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 85769021194268) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 13691240524) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007667) (lf 1130512371275055172) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 1026915279751708683) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 123152416636968) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 119855224012890) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 6124985642184786214924) (lf 1941725) (lf 1941725))) (node (node (lf 29139004465171) (lf 1008926169741606923) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328261784) (lf 1117002666804314164) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 936825696562053132) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 828752501322055700) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 10201235480) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 8043681241621995257920) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 138001460477984) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 828755801064947750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 83572212269080) (lf 9463472261) (lf 9463472261)) (node (lf 56627600613411) (lf 1008892085552283676) (lf 56627600613411) (lf 56627600613411)) (node (lf 927853687049044106) (lf 868436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 1130525566220091472) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 900822184887795723) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 138001997799494) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 85772108734596) (lf 6346382606463792283672) (lf 85772108734596) (lf 85772108734596)) (node (lf 9224227823600260169882) (lf 15435874356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 1103475377126588436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 1071967771921301524) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 8412697165899917639704) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 8412697187890150195264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 1130514568150859812) (lf 7047274537) (lf 7047274537)) (node (lf 3359067) (lf 130855172767814) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 1237127) (lf 1237127)) (node (lf 1333122667058069512) (lf 102260219002920) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 121509793849541) (lf 8456585300) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 12886040640) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 123156845821996) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 134702523547656) (lf 8120868889) (lf 8120868889)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 8043555118842196099096) (lf 1677910025) (lf 1677910025)) (node (lf 106115691405471) (lf 105565599039546) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 1130496975025029142) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 1044936278686892054) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 981870486713860124) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278150) (lf 109958277005384) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108541542600) (lf 1130517866820010022) (lf 128108541542600) (lf 128108541542600)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 864776897476165660) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 981896874993287244) (lf 57729796874249) (lf 57729796874249)) (node (lf 3014760) (lf 138002669437008) (lf 3014760) (lf 3014760))) (node (node (lf 352267) (lf 1138728) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 8456405032) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 16643981418) (lf 6375989319) (lf 6375989319)) (node (lf 25502367860) (lf 7305793433487435923464) (lf 25502367860) (lf 25502367860))) (node (node (lf 5570256915) (lf 125351037141003) (lf 5570256915) (lf 5570256915)) (node (lf 16577454231) (lf 102261695397940) (lf 16577454231) (lf 16577454231)) (node (lf 120410684874907) (lf 137998104789004) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 6125012668180596998164) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 864774698452910104) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 8486484160886587736122) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 1130514567479771162) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 108863999754272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 123155772080156) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747592) (lf 9150593979034708475980) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 111830139851395718072385586) (lf 1130514570432561222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552835717) (lf 9060384820) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 1117018059967332392) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 1026943868799320160) (lf 5436448785) (lf 5436448785)) (node (lf 69826975096895) (lf 7231790286609372577804) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 46732801187861) (lf 123152416636939) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 1117004865827602484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668928030) (lf 1103509461450686476) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244321) (lf 882806691967041556) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539877081226) (lf 1035911484024717336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 918839884214009920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 138002265882656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211601) (lf 909828290939273254) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 83571944095768) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 9150611967044938924060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 119853881704532) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 138004683014238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 12482723851) (lf 1187975) (lf 1187975)) (node (lf 12953444525) (lf 900814489111822380) (lf 12953444525) (lf 12953444525)) (node (lf 1728595) (lf 1103463281693196296) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391))) (node (node (lf 1252017190694215686) (lf 8043483061248158040088) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12953559213) (lf 1035947767908483124) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 1130507970007253012) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 1071978767037743124) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 8486511163792654336024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 1103509463061299236) (lf 7047258153) (lf 7047258153)) (node (lf 3539291) (lf 1044957171689521246) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926082057) (lf 10469212171) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 12885426216) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 126458467762266) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147497) (lf 7231799291609604079624) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214731789) (lf 1116998270033264704) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 11543756844) (lf 12550824083) (lf 12550824083)) (node (lf 8120770585) (lf 1103490769484300296) (lf 8120770585) (lf 8120770585)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301))) (node (node (lf 2214797321) (lf 83568521281560) (lf 2214797321) (lf 2214797321)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 1130512368188047382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 7674755344256643710998) (lf 3162431) (lf 3162431))) (node (node (lf 10671579287) (lf 7084324429206577840156) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 125357748158536) (lf 4899528773) (lf 4899528773)) (node (lf 58830516477995) (lf 138001058709546) (lf 58830516477995) (lf 58830516477995)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 981870486713958428) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 981894677043822664) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 1130517867088445482) (lf 15906676941) (lf 15906676941))) (node (node (lf 79791760605869320014209030) (lf 1026906483658555403) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267570048622602) (lf 1026930672914726952) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 126458870415456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445854497302812360888) (lf 891787497707929608) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731940489) (lf 13690830859) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1008900881645305900) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1103503963624030216) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 8560181039900245147660) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 83569997676568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 21475368992) (lf 12482936890) (lf 21475368992) (lf 21475368992)) (node (lf 13134604255219358924836) (lf 1103509462121775126) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3408193) (lf 891797393312579610) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 8043699236229295472668) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 112158642438220) (lf 128107132035271) (lf 128107132035271)) (node (lf 958547) (lf 16846274744) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 7113867275) (lf 1663115) (lf 1663115)) (node (lf 11611234469) (lf 868392) (lf 11611234469) (lf 11611234469)) (node (lf 13893198023) (lf 1008926170412744794) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 8191246156226359771144) (lf 2105589) (lf 2105589))) (node (node (lf 10403111059) (lf 15033171979) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 105560230330420) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101305051) (lf 1130496974353940492) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 738671705165398036) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 8265042148516679974936) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 134701180551200) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 1044942872669356064) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 8265123215508996046876) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 1130531063107223622) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980976582794) (lf 123154631229492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 94563637559340) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 9150621013826612281444) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 8559955859918876213260) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657363) (lf 126450951569419) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015911276699) (lf 126450682986548) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373598) (lf 693635714730115092) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260711) (lf 1044936278552674324) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 123158187999296) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 138003608223776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 130854233129002) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 1116976279532273688) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1008900880973791272) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920104516) (lf 123153758814292) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958517) (lf 5534689829625983565832) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 102263910383674) (lf 1433739) (lf 1433739)) (node (lf 105564794618000) (lf 11543412780) (lf 105564794618000) (lf 105564794618000)) (node (lf 5704818709) (lf 137997836353544) (lf 5704818709) (lf 5704818709)) (node (lf 3449251) (lf 101164465258508) (lf 3449251) (lf 3449251))) (node (node (lf 711652314142883974) (lf 9150287705672744402968) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823350956079) (lf 123153758814260) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589652176) (lf 1130531059751780372) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391797) (lf 101165136347158) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1035911485635477528) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 1116998268758081600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500509225) (lf 134702523793446) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342687) (lf 8560226106682844512324) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 1116978477548339228) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 8486529204579442917448) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040902862) (lf 138001461477438) (lf 16040902862) (lf 16040902862))) (node (node (lf 7379382255801213173892) (lf 85770362912779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 1026932871938015272) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898083468) (lf 126459138850916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056315) (lf 882806691161735176) (lf 2056315) (lf 2056315))) (node (node (lf 14026940553) (lf 112157300195339) (lf 14026940553) (lf 14026940553)) (node (lf 12819308695) (lf 1026915281496997932) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844702937114) (lf 138004682309640) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 1071967771384430604) (lf 3326223) (lf 3326223))) (node (node (lf 101165338640520) (lf 8043618169236979400728) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151800) (lf 119859250413626) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041039229124) (lf 1130493676758532122) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 7674701303260138422298) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 981870486714220572) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 126457528238156) (lf 114912455598217) (lf 114912455598217)) (node (lf 974899) (lf 1130525565012131902) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 94563637493771) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 119853881704488) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9150612001129799385178) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 5682263784414951669772) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 13422362676) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 3326235) (lf 891794094777696276) (lf 3326235) (lf 3326235))) (node (node (lf 102815008776339) (lf 8486421091800106762264) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 102263037968442) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 138000118136864) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 83565568262155) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 15033172052) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 136347495333899) (lf 647185) (lf 647185)) (node (lf 1958063) (lf 837764095804915756) (lf 1958063) (lf 1958063)) (node (lf 123709085524113) (lf 126452293779558) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 7674521151578461880332) (lf 3162371) (lf 3162371))) (node (node (lf 85772108734610) (lf 9060728938) (lf 85772108734610) (lf 85772108734610)) (node (lf 9224227824150620029082) (lf 14630469684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 137998641659924) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 7674728321559367811092) (lf 3457321) (lf 3457321))) (node (node (lf 1279038238836817932) (lf 136349643374616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 136352327729216) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498665) (lf 138001058660388) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227993) (lf 130855038550084) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 85771235524636) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 123151745187880) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 126450951569492) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 828743704423596040) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 105558753935371) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1116987273641623596) (lf 3959857203) (lf 3959857203)) (node (lf 6510256153) (lf 1130494775062216712) (lf 6510256153) (lf 6510256153)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 6862963498122637312024) (lf 1677910037) (lf 1677910037)) (node (lf 11732696719070832476190) (lf 136347495776308) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181492323) (lf 137998775877654) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 828753600967917590) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 918820090991149084) (lf 6375612447) (lf 6375612447)) (node (lf 927851487757353094) (lf 8043699260418551283784) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835915977) (lf 1130512369261789222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 8560226109981379395658) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 105563585773596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 1117002666804592712) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 138002266783818) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1138699) (lf 112155286634507) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 119852807913512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 15435907174) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 999900281473581064) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 1106004) (lf 1812111379) (lf 1812111379)) (node (lf 12819259543) (lf 1116987274044571692) (lf 12819259543) (lf 12819259543)) (node (lf 122610245066955) (lf 1130485979237498892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 8043645190834743672856) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 12483280954) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041038983332) (lf 1130507970409906202) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227973) (lf 101166210138144) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 1116978477548601372) (lf 29139809902627) (lf 29139809902627)) (node (lf 936859236700815496) (lf 981896876067078220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 1103496271069052996) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 94565113888779) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218149) (lf 1117015860944044072) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395977) (lf 1117012562812010586) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 6272559594774731063308) (lf 1941693) (lf 1941693))) (node (node (lf 29139004497941) (lf 1008926172627337306) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 112155823800372) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1130517865075179532) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 981868287690965016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 900825485704495168) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 134703328296992) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 855785095410728998) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 837753102634795032) (lf 10000343173) (lf 10000343173)) (node (lf 56628003282983) (lf 9150593952646429409308) (lf 56628003282983) (lf 56628003282983)) (node (lf 981897982156300426) (lf 16643981396) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 1103509466014089296) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 918836583665713163) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 138002668888144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 7379400274593406222360) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 868404) (lf 12953559227) (lf 12953559227)) (node (lf 6510223393) (lf 1130496974890811412) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 8191291198819703324692) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 981868288764755992) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 8486484164185122619456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 1103496268921569316) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 1044946176573243466) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 918820090991050763) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 12482723880) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 136347898544212) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 1071938084301602824) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 981890277923356683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 8120967241) (lf 138001058430984) (lf 8120967241) (lf 8120967241)) (node (lf 3326217) (lf 8191120057635816423436) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 8264916047727113371672) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575599) (lf 864793390150582330) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 7674701301061115166742) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 1026906483658653724) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1117002666804412488) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425608) (lf 1103503965637296166) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 7047028745) (lf 1008918473160163404) (lf 7047028745) (lf 7047028745)) (node (lf 3014736) (lf 122058139721822) (lf 3014736) (lf 3014736))) (node (node (lf 614411) (lf 123154362794024) (lf 614411) (lf 614411)) (node (lf 164929764409380) (lf 14630469672) (lf 164929764409380) (lf 164929764409380)) (node (lf 14027448523) (lf 1032298) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 7674728314962298044424) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 126450682986507) (lf 10134659219) (lf 10134659219)) (node (lf 16577257623) (lf 1116994970222805044) (lf 16577257623) (lf 16577257623)) (node (lf 9224371956933029675210) (lf 1103472078054785036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 864774699795087384) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 981886980462428218) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335814) (lf 1130517866014703642) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3211591) (lf 122058139484192) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 125354795368476) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249731208) (lf 1008918475173527628) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023669) (lf 1103496271203270726) (lf 2023669) (lf 2023669))) (node (node (lf 112711552966797) (lf 5637570571) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1117019159478976552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1035951068054077536) (lf 6510223433) (lf 6510223433)) (node (lf 1720444884832141406) (lf 7305577262904345001996) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 46732801122309) (lf 1117015861950873696) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 688180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 138004682342412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 891813891221798932) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 83569997938712) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 9150503900445091135552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 134704133701664) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244369) (lf 936849888703545382) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 83572212531224) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794660253702) (lf 85770363551772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388921925) (lf 1117012562409111636) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 134706148212840) (lf 2007157) (lf 2007157))) (node (node (lf 1302673) (lf 12483387450) (lf 1302673) (lf 1302673)) (node (lf 12953428113) (lf 109962706092076) (lf 12953428113) (lf 12953428113)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 7674539165976971395084) (lf 3293443) (lf 3293443))) (node (node (lf 1252017190627065862) (lf 8264843990133075312664) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953559197) (lf 1117012562409111604) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1130512368053829652) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457325) (lf 1071984264595963924) (lf 3457325) (lf 3457325))) (node (node (lf 990895282651873428) (lf 1008889887871205400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027628456416746422278) (lf 1008911876761583680) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738601) (lf 134706147655716) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162463) (lf 130856783380574) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79790579942186610048679940) (lf 981870486713761803) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747488291) (lf 981890277923356712) (lf 32438747488291) (lf 32438747488291)) (node (lf 121510062301325) (lf 14630600794) (lf 121510062301325) (lf 121510062301325)) (node (lf 1693419988264583272) (lf 7305586267904576503816) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957261) (lf 109956800512007) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 8265123224305089069100) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054011318296) (lf 1130512367248523272) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3260685) (lf 7453340366678639755276) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 10200973336) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144299262110) (lf 8265042167208377647162) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604255219359170628) (lf 1130514567211335702) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277119) (lf 738675003700281370) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 8043555121041219354652) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 126457259802696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630370142498865226) (lf 1130507971483648042) (lf 1630370142498865226) (lf 1630370142498865226)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 155653) (lf 155653)) (node (lf 18143888220177) (lf 1026906483658752028) (lf 18143888220177) (lf 18143888220177)) (node (lf 4899528713) (lf 9150566955237920948296) (lf 4899528713) (lf 4899528713)) (node (lf 15906676909) (lf 1103503965905731626) (lf 15906676909) (lf 15906676909))) (node (node (lf 110511187370117) (lf 85769020735499) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 1117002666804314152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 15033253984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153058410315284664) (lf 936823494652723208) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187981) (lf 981896874993221643) (lf 1187981) (lf 1187981)) (node (lf 12416606375) (lf 9150593961442522431532) (lf 12416606375) (lf 12416606375)) (node (lf 52232909840411) (lf 1130525561388253192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7674755338759085572108) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 1116976278525083672) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575609) (lf 981886979388637242) (lf 12953575609) (lf 12953575609)) (node (lf 125909316706469) (lf 138004682424342) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 828753601236353050) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 8265060165114212745244) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 119860458373196) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007735) (lf 1130512370872401982) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 136348770959400) (lf 1155085) (lf 1155085)) (node (lf 12684992683) (lf 16643981352) (lf 12684992683) (lf 12684992683)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 8191291192222633558024) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 15301959780) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 1116998268757737524) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853197) (lf 134702523580428) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 747678904554356756) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 8043699234030272217112) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 137999715434528) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 936857579513495584) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642914) (lf 8412697168098940895260) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 112158642618444) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 138004682817606) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980775231620) (lf 125351036878859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433771) (lf 11543150636) (lf 1433771) (lf 1433771)) (node (lf 123709085556937) (lf 1035953267077333092) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 1071938084570038284) (lf 17249018049) (lf 17249018049))) (node (node (lf 86321931657349) (lf 1117019160754192486) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911211163) (lf 7114227764) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 1130488178797658132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 130854232948756) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 125354526933016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907840344261) (lf 125357211287616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 134705744511008) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 1071961176327831594) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 83571944439832) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104460) (lf 1035953265466703956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2040053) (lf 5682263782215928414216) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1116994970222804999) (lf 1695883) (lf 1695883)) (node (lf 12886327440) (lf 981879282807242796) (lf 12886327440) (lf 12886327440)) (node (lf 12544308434414017740820) (lf 1103472077786349576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 891789696731185164) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 702645113209454616) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 125351439925300) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 138004682407956) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 855766396733489174) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 1116976278525526040) (lf 2214846491) (lf 2214846491)) (node (lf 113812943986883) (lf 105561572851776) (lf 113812943986883) (lf 113812943986883)) (node (lf 108807751456828358694338600) (lf 101166210834470) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408225) (lf 8560199086184591867974) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 8043618171436002656284) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 9150611991234194735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902830) (lf 134703329247300) (lf 16040902830) (lf 16040902830))) (node (node (lf 900799099506311300) (lf 94560953106443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 1117004865827602472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 15301689444) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 891813890416492552) (lf 1040507) (lf 1040507))) (node (node (lf 1712273) (lf 1117004867103031372) (lf 1712273) (lf 1712273)) (node (lf 12416508055) (lf 1035922479409578028) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388194831515674) (lf 1103463281961631756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 675621310113693716) (lf 3178773) (lf 3178773))) (node (node (lf 101165338624136) (lf 8264979098121896673304) (lf 101165338624136) (lf 101165338624136)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1130494776270176282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 8560181047596826542106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1026906483659014172) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 13691076684) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007715) (lf 138004682752062) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 11543085067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 1117012562409111592) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1035947768177016922) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 666609712812425228) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1008916274136809524) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 1130514566540247052) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 936830091722489876) (lf 3375389) (lf 3375389))) (node (node (lf 120409073901723) (lf 918817893981454360) (lf 120409073901723) (lf 120409073901723)) (node (lf 42336097181763) (lf 1116994970625966138) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608413863) (lf 16443179040) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 1044936279626416164) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 774702701744422923) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642884) (lf 981870489130188828) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 15301640276) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 1103509465611436106) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 8456142859) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 136347898544234) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075))) (node (node (lf 83572884127876) (lf 8456585227) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 15033172020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338129) (lf 1103472078591655956) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 10201579544) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026932878649893058) (lf 12885934144) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121032807) (lf 1130512369127571492) (lf 8121032807) (lf 8121032807)) (node (lf 3277145) (lf 936857586492899398) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 837755296490422283) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 125351036878888) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301387) (lf 126452293746772) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 7231790284410349322248) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 94566456393772) (lf 3557187619) (lf 3557187619)) (node (lf 8120868937) (lf 1103475376321282056) (lf 8120868937) (lf 8120868937)) (node (lf 3227913) (lf 828755799320117260) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 7084324427007554584600) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575611) (lf 8456585268) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1103472078725873686) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7674611229068567592982) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 85767544438812) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1130514568285077542) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 1071984268219842634) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8043645193033766928412) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 109959619362888) (lf 7047094345) (lf 7047094345)) (node (lf 131407076245678) (lf 134704134553680) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 106507) (lf 5637472267) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 123151745450024) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 136354877866086) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 1044936277747367944) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 688139) (lf 1812127763) (lf 1812127763)) (node (lf 12013854871) (lf 102260219002932) (lf 12013854871) (lf 12013854871)) (node (lf 122610245066907) (lf 1130488178260787212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 693635708623208468) (lf 3326229) (lf 3326229))) (node (node (lf 50029859659795) (lf 8412580072309605793816) (lf 50029859659795) (lf 50029859659795)) (node (lf 6644359235) (lf 8265123232001670463546) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1130512368456482842) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 891803990382395424) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 85770363371548) (lf 29140078338083) (lf 29140078338083)) (node (lf 8560226109437932765320) (lf 9150566957436944203852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811059) (lf 1103509465208782916) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 102258474123275) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 123153758814248) (lf 15906218125) (lf 15906218125)) (node (lf 5436448841) (lf 1026943867457142880) (lf 5436448841) (lf 5436448841)) (node (lf 1810621) (lf 828743704692031500) (lf 1810621) (lf 1810621))) (node (node (lf 46731190542357) (lf 1026940568519524363) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 13690830900) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026382) (lf 1103503963892465676) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178785) (lf 7674593213570546450452) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539944263818) (lf 1008889885857841176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042086981) (lf 112163071557696) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 134703462531104) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 882806693175001126) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074084997) (lf 837753097467133963) (lf 11074084997) (lf 11074084997)) (node (lf 10846892702916925472774) (lf 1008892086894460956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 981896882577490058) (lf 1032276) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 1130531063778312272) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 102263641767994) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 864785693569187884) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 16846274677) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 10256524826167014998022) (lf 702645110390882328) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 16643981364) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 134702523645972) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 8560226080294565445652) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 9150566928849641881624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 981890278997311552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032805) (lf 1103503965503078436) (lf 8121032805) (lf 8121032805)) (node (lf 3473755) (lf 1044949475108126800) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 85770967351324) (lf 1630343) (lf 1630343)) (node (lf 25841543503907) (lf 981886979388424232) (lf 25841543503907) (lf 25841543503907)) (node (lf 121510062301381) (lf 123159932829786) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023655) (lf 675614713043927048) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 11543593004) (lf 1466515) (lf 1466515)) (node (lf 6510157849) (lf 1130507969201946632) (lf 6510157849) (lf 6510157849)) (node (lf 3178765) (lf 1071950179198124044) (lf 3178765) (lf 3178765))) (node (node (lf 2214797333) (lf 8486276976612030644248) (lf 2214797333) (lf 2214797333)) (node (lf 12953575583) (lf 9150449853951027707962) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 8560172038198548529174) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 1035913683047612444) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 119860189937736) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1130525563401519142) (lf 136355080093896) (lf 136355080093896)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 900805693018800156) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 1035940071327039564) (lf 114912455614661) (lf 114912455614661)) (node (lf 24696914000) (lf 138003608961118) (lf 24696914000) (lf 24696914000))) (node (node (lf 1155211) (lf 123151745089547) (lf 1155211) (lf 1155211)) (node (lf 164929764409356) (lf 15033172008) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448519) (lf 16644030584) (lf 14027448519) (lf 14027448519)) (node (lf 2056429) (lf 8191237149027105013768) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 7114227723) (lf 10403094675) (lf 10403094675)) (node (lf 855785096216887446) (lf 105558753935412) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029675162) (lf 1103473177566429196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 828747003763834900) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 7527172385566955733016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 9150566947541339553850) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238713586335782) (lf 1130525562596212762) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3227975) (lf 127555697704992) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 126454307012636) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1130517868967493702) (lf 2056437) (lf 2056437))) (node (node (lf 6346382602072256233604) (lf 9328820276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 136347495776296) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1117015860944126048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884832141374) (lf 7453151215494289850380) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 83417800140907063963435012) (lf 123153758814219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 119852807913524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195679) (lf 1103464382010146836) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 909828289731313684) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 1116976278525345816) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 12885590080) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8781695141208057757862) (lf 138002668584992) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342673) (lf 999900283486847014) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1116978477951549468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1026943867054456916) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 138004683096168) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 981886979388424203) (lf 1433745) (lf 1433745)) (node (lf 105564794618000) (lf 8265042159511796252716) (lf 105564794618000) (lf 105564794618000)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 1071941383104970764) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 8412417942723020161048) (lf 10268893331) (lf 10268893331)) (node (lf 12684992669) (lf 1026943867054456884) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 1130514567077117972) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506477) (lf 693636808134836246) (lf 3506477) (lf 3506477))) (node (node (lf 990895282651873420) (lf 8486529178191163850776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 1008911878103760960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 138004682539044) (lf 8121032777) (lf 8121032777)) (node (lf 3211615) (lf 130857454469224) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79791760533807327459983364) (lf 981870490002604060) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 1008911876090232872) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 136354072559706) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956300009) (lf 7674521149379438624776) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214731785) (lf 109960223162440) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 8412697176895033917484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248150851608) (lf 1130514566271811592) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3293453) (lf 7674701295563557027852) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462613) (lf 981868287690702872) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 900822187169611834) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170596) (lf 1103496267982045206) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309887) (lf 765696601867157530) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 5436416071) (lf 13422641224) (lf 5436416071) (lf 5436416071)) (node (lf 1630370142498865194) (lf 1130512369530224682) (lf 1630370142498865194) (lf 1630370142498865194)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 1035913683047710748) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 1130525563669954602) (lf 15906480301) (lf 15906480301))) (node (node (lf 110511187435657) (lf 1116978478555529244) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816082665643) (lf 112155823800360) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 136354475212896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1121531563521933496) (lf 828752500516749320) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14026940557) (lf 1008918473160097803) (lf 14026940557) (lf 14026940557)) (node (lf 12416606359) (lf 1008900882987483180) (lf 12416606359) (lf 12416606359)) (node (lf 12765696389844703002698) (lf 1103509461182251016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 8191264172823892541452) (lf 3260687) (lf 3260687))) (node (node (lf 101165338640532) (lf 7527109335172172431384) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559225) (lf 1008908577555513402) (lf 12953559225) (lf 12953559225)) (node (lf 128108474179749) (lf 137999044313114) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 7674611231267590848538) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 94561490010123) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 1032232) (lf 11611234445) (lf 11611234445)) (node (lf 16040714443) (lf 1008926171754922074) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 8560226073697495678984) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 868363) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 918844280247222324) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853149) (lf 138001058463756) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 765693303332274196) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 8265060162915189489688) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 137999849668640) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 1044943972181000224) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 702645113813434392) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 8486484144393913319452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1117004866230616140) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 1103496271471706186) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 7113965579) (lf 139275) (lf 139275)) (node (lf 1433767) (lf 1008900880973856812) (lf 1433767) (lf 1433767)) (node (lf 114912724066449) (lf 125352782151780) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 6272568601973985820684) (lf 17248821441) (lf 17248821441))) (node (node (lf 702645114753925252) (lf 126452293746699) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102816351084699) (lf 136347495596084) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 134700106776596) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 7674701299961603538964) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305635348) (lf 126454038577176) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112713432342661) (lf 126456722931776) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274597) (lf 16846274592) (lf 7047274597) (lf 7047274597)) (node (lf 3178841) (lf 936856486981271620) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 85764591550475) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 5637570600) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 1117018059967332436) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 666607513789169672) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1116994971229945914) (lf 1302663) (lf 1302663)) (node (lf 12886311056) (lf 1008900880974118956) (lf 12886311056) (lf 12886311056)) (node (lf 6510256201) (lf 1130493675550572552) (lf 6510256201) (lf 6510256201)) (node (lf 3383707) (lf 909804095509102604) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 83568521183256) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705567) (lf 1117018059967332404) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 891795194289324054) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 83571340296216) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 1116998269160849472) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 138001058676774) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8191291226307494019142) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 837755299711893532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047028805) (lf 1035937872572366920) (lf 7047028805) (lf 7047028805)) (node (lf 131407076245678) (lf 134703463465030) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900803497552822404) (lf 3489988619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 837765199746654346) (lf 112158642372648) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 136354743648356) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 909828288926007304) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 112158642372619) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 1116987273641803820) (lf 16577405095) (lf 16577405095)) (node (lf 122610379350219) (lf 666609718919331852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 6051207677487115059220) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 837753100688637976) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1130496975293464602) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 7674755346455666966554) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1035913683047972892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 136353133035596) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007699) (lf 1103490773510832196) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017453136398098442) (lf 1008900880973791243) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12684992677) (lf 1026943867054456872) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297862) (lf 1117012562409242714) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007229) (lf 6051198665889813790732) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 1032203) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 109958276907060) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008927827197264028) (lf 1103496267310956556) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3473693) (lf 130851816079380) (lf 3473693) (lf 3473693))) (node (node (lf 120409073868947) (lf 918817895323631640) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 109964048269376) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 16845832224) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 130854233079844) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630814725) (lf 83571943833624) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 15435874388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 138004682850378) (lf 2056403) (lf 2056403))) (node (node (lf 385031) (lf 864793387331960843) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 137999045009434) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 136348771008632) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224218816401005428890) (lf 15301640244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338081) (lf 1103473178103300116) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 7674755343157132083220) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 8265123213309972791320) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 8265123235300205346880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 1103492970386636836) (lf 7047274569) (lf 7047274569)) (node (lf 3342681) (lf 1044943977549987910) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122439) (lf 837755301926486044) (lf 1122439) (lf 1122439)) (node (lf 1333122667058085924) (lf 136347495333928) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082829) (lf 136347495776340) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 7305577260705321746440) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 119858310889516) (lf 3557187603) (lf 3557187603)) (node (lf 5704851481) (lf 1130496974085505032) (lf 5704851481) (lf 5704851481)) (node (lf 3260681) (lf 7010528436916257636364) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 94568200896536) (lf 2214797335) (lf 2214797335)) (node (lf 106115691405487) (lf 136347898544180) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 891813891356016662) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 1035937878814244998) (lf 13422461000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093924) (lf 1103496269055787046) (lf 136355080093924) (lf 136355080093924)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3539313) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 8412580074508629049372) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 13690896460) (lf 5436416009) (lf 5436416009)) (node (lf 24696914000) (lf 114361558327376) (lf 24696914000) (lf 24696914000))) (node (node (lf 221195) (lf 1105960) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 136347495596072) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 15436071014) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 130854232850440) (lf 2056379) (lf 2056379))) (node (node (lf 3422773267) (lf 123154362794068) (lf 3422773267) (lf 3422773267)) (node (lf 12819161239) (lf 981886979388424244) (lf 12819161239) (lf 12819161239)) (node (lf 122610245001371) (lf 134699569905676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 6051225691885624573972) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 8486367048604578218008) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 8412697184591615311930) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 909811794976522266) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 891806189405683744) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 119857237147676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044945627757707400) (lf 1008918473831350348) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 679987) (lf 138004682801220) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 105557411659787) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 1035953265466703912) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 9150612004428334268512) (lf 6510223437) (lf 6510223437)) (node (lf 9445858999802391134396) (lf 7010429357724455305228) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 46732801155093) (lf 119855223881739) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 1026932871938015284) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 1130525561656688652) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 7674611227969055965204) (lf 3211553) (lf 3211553))) (node (node (lf 8043618171440365453450) (lf 1026904284635758616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926090784102505085681668) (lf 8043699256020504772672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 138001997414432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 891813892429758502) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 918817891967762443) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1026906484061798428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1026940568519524436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 138004682899536) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 102260219002891) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 1130480481410842632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260675) (lf 7305604284502109274124) (lf 3260675) (lf 3260675))) (node (node (lf 10256524826167014998022) (lf 85772107743256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107357) (lf 1032244) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212113) (lf 138001058529300) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 1071971070456234004) (lf 3375405) (lf 3375405))) (node (node (lf 846763051944411276) (lf 8412724187497681911832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878649892996) (lf 9150566950839874437184) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258185) (lf 1130525563267301412) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 130855843856464) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 85771235786780) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 1116994970222805032) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323589) (lf 125358956118106) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 828744803935240200) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 105560230330379) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 8120967193) (lf 1103489669972656136) (lf 8120967193) (lf 8120967193)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149))) (node (node (lf 1677893641) (lf 774702707247513624) (lf 1677893641) (lf 1677893641)) (node (lf 12819325103) (lf 900822185693216826) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1103489670912180246) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674737329858134196246) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1116978477548240924) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 123158724870216) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080077512) (lf 138004682555430) (lf 136355080077512) (lf 136355080077512)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 112157300260940) (lf 128106595147973) (lf 128106595147973)) (node (lf 974965) (lf 134705745166440) (lf 974965) (lf 974965))) (node (node (lf 1269899) (lf 126452897726504) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 15301640232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 8412724223781565628506) (lf 14966989007) (lf 14966989007)) (node (lf 2056413) (lf 8560172030501967134728) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 8456405003) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 12885426228) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029609626) (lf 1130494775330652172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 7674539170375017906196) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 900803493995544600) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 981886981804605498) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 1130531060154433562) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 891817184522125344) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 10469851164) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 1026932873683042380) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 1130525565549002822) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 1138740) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 8456585256) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 123153758896224) (lf 114912858317001) (lf 114912858317001)) (node (lf 14093884496544902398014) (lf 7674512144379207122956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83418980732527781374738436) (lf 125351439925259) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 123151745450036) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269373646) (lf 1130485979774369812) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 83571340115992) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 1116998268757901376) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076843046387410583718) (lf 122053643190304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 1044936279760633894) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 1026904286984699928) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 94563637493800) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 123152416637012) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 5460866824533992112136) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 12886327468) (lf 9150485875051465343020) (lf 12886327468) (lf 12886327468)) (node (lf 14698569875) (lf 1130488177992351752) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 738667307118886924) (lf 3326211) (lf 3326211))) (node (node (lf 10671562903) (lf 8486204919017992585240) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 123152416636980) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1130517865612050452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 7010456384819777716246) (lf 3522861) (lf 3522861))) (node (node (lf 8117414155484147122316) (lf 1026904285038542872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736542807803314182) (lf 9150611986836148224064) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032745) (lf 1130496976098770982) (lf 8121032745) (lf 8121032745)) (node (lf 3277151) (lf 7674737355146901635140) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880637963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1116998268757737512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 14630764634) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956185273) (lf 828747002958528520) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703188) (lf 981879283881033772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956157976) (lf 1103496267042521096) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462601) (lf 1026904284635496472) (lf 101715094462601) (lf 101715094462601)) (node (lf 21475369022) (lf 918836585679126586) (lf 21475369022) (lf 21475369022)) (node (lf 107598678058756990325784612) (lf 1130517865746268182) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 101165404782618) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 9150359765465805717532) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 136352864600136) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630370142498668586) (lf 1130514568553513002) (lf 1630370142498668586) (lf 1630370142498668586)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p33106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442e39c86ed90361bb2884c06902a9434e03480d521a6056a883c2fd20c60cea882c83d0ed9401e0f381ed1b0d206641586f68c7318e434c900710311afe37386bea0db1974373906ca2073fc43f4510180b602f287fc82b0e9d43468688740a1cf01ac87350fd8952439287dc1e5037e035405590f98e0220a437a50f7813a014405e50f580e21a8434f90f3011605ec0ed50f38d421a7c028805303bd426624d90988dc31e8c06a86e10e1543c638280d4a1df03541ee870521db206c3ce50eb80d601b46f550e986163872873c21b04ad426604e869521310f8e1c983e2a1cb1a542a450e380660a4a126c09f049943868288e3ea1bf01ec0028154a057015481550dd80a6022286dc0a3093603ca86cd0d301a9435e85780d4a1ab206c38d50d38e36434640d8704a19f07b40f88d80a197025c04c8d8ea19320a438b50b182ca0222850c069008203f40b6909180f6421e06a90870dd11ca64048728a0e31a5c1128292a03b41c43664e238432026423c846f1c6e393c027839100311d0e11d8c808db3430c39a46cda142377436690c91bee1b6413382691a16388c72e806f00a20224046842d030210bc6e38e371aca395c80f855309c6312a36cd091214237746fb821700d61b3404e90c921621a5c16482a71c12026415f86d90e860dec1c282550e82206c859870501e6123406a4743a1621b341538e09057e026403582031cb2420436ac0d50e0a1b543a0908a8db337dc85886cd054e382415f90a10c9a19441178dc71bba085c04e90c901fa04046858e5700a240740ff81fb1b0a368408a806f00d609543a180890db2059438e8154a03b01bc16486970ca2193c326864506f603cc1c2849b093a407404483230752057482150a18d9a0ac4858473fa1421cfa85dc1ed02a9426e2f48248a11f20a439f46d180de0222366c6cd01c2426a366cd3b2162371c07c80950d421a7c34e90cb1c120aec84d820303fe07ec72c8d851b4207740df86cd02ca05b40b390ce8d9b04540349081211e42ec06a81550e2e1c6436686d10e6a1c94108819d033614cc13e8a5aa1370b2434b909aa19f3594685805f20a9426e84d837aa19b20ac39250cb9a7642c46e380f9211e0b2404a82950d2e1a5415182931bba00cc01b8047215236840df80a90dea1b34391909b06f603bc10181ff08ae39646c28e4f022a14140ce50c9a1621a5c06d80dd05b60dea863c69520a211cc2378e451c6e395c1c783f721823964862c4a50a91430e4148798a183124403681f101aa1c1436a879d07b542fe392882b0e0542c68588e22a17b1cd410850bb822a01a485750b98d2e0dec079837d091a083c06a90870e6942de34b8695216b027c0da5085a10a06fc04e8d3aa1671944322807100e60c8a858c69705920e141bd80db05b942be38290ad8daa42ae38d8156a15307ec83a50a78e3a20243a150a582aa01ec851c717214320a4374509f8e6e4276415870ea1370e14711509988de114a81dc0a320751b7636e8744a12f01440445095907e1ffe41887fea127041417050898e8a035436e8708849b1a5c34a9088848b0914010824ca123371c847c1e30d2e1a540f281e71b423614846c09f2111422e10d8254a113048c0dc508790521c02842c1bb037a06fc6b28d3b2107016405e50818d2a126424b907f9c8a4144727408f80de023a408c6190dcb1b94408507d8d3a193431e805500ae164283dc075072e0fba83cc023006e090a83bc057203920ee35e86e790761b9c416c82d0d3141d634b869520e7027c0dc4ff38cd63fca838c3091c4541be077837aa0c7418c3b64229844e08a432c506d8cd6419a835c81f0fcb20c43b145558d3215543f2882ea0d319cc33286c506561a12110c22100711e0637387808fcb20c43f250678d1a1afa371c76507021b8c3c250659076418e41e8760a0c30bfc111c69904461d923dfc8230f7d1f4641e87d0a0bf1a5c1a5834d05ee0a3282ec8230ec9416e29680b38166077282cc35b0d6d135e166828c899b133406f84d6a0af0d2c82680a1043e0b3c146505580de414e0848088a0430e7c81050518146128c1cf8456a09f171c2ea8c408d131b0c344434f8d2e0d541a7504d8d2e0d3a3bcc8290ef1412e1ac86b6a09301d41f5400180120014000849107fa0f6c0ab90478f3e4116404871c8b430fb42d085ab0cb1410e07280eb0071410632f8583207f1a643f68223904620ca110c2210446196281ec07509460faa81dc4a508ad40e603a86810ce20fca81bc4ad01e540d62948486a0671b1434450318ce21a1a817c035029d1f6e41487daa05b14a4245502b80de10bc04650298cca1a22813c06f02120232812c06f085a0232811c2cb0c25408605184a3089d407e34d869f0ac515662ac85570d6d405e67e85051a09150e0518399202d14fe2a180ef0a7d404e24e9012a03b01bc085842b0119406e037849d084a0fb280cc06f021610ac045501788d6126c2275015893a10941f55013884a1352808c69906fe20bc4188782a01f14b41ae86b6a01b14b435b500b8d22110c28390098d321f44803c83d1059401634884430bfd400e32e867b0afa400640f87eb90621faa7ffc29b1ffb1a643ad881310693fee3038ff98a521ada7fbc691088614327fac4c3099603ca7f9c67b0d7a20747f8c83d10753fbe25a84bb1871) (ReplayFast.packedGroup 6 0x1914345874b064e0d7c7f9474b95460bec2e987630eda2094409874b049e09ba3b6c65d22a106d6119824d036a027c03b86a10ca2191434e836703062e84193894b0eda0aea0dac23300ee0d9c0c18329174209343288645064e027c350869f0d2a1a5c16382dd01b604140da8b19a0ea04740f04acb849a19443228033043a42a41934821813e1a8434f86950d2e007c02f805b22b90bee2e987630cba2a8c136823300ee1a5c8a8882110461e141b382fb03060ca458c8b2310630d841bf4781858a0a4a3b1c23300ee0d9c3b18183065a2daa3b1c5d306ce08cc03b8183065a0ca4345869717c626645d442fb954608dc136823106ce08cc03b81830652198c2e9824d013e1a8432886450d3a1a5c8a8876310420bac17d882316e62b2c3c2837f06be0c9c4a58781057644d46a94763954609b4331823300ee0d9c2e99151103e20c43b1824d17b5252e34b8b448f031a743508d448ecb1d94411878507051db689a81848ba72a8c119807706ce060c34b8bab16da0cb4666824d0ca219145d08327049e0bac331894b013e18f4326869d0eda0bf43b388130e9609bc2e285e30ba6176c60a8ccb198e09842c6858b00c60f0401c811d03091db63458aa3046601dc1b381830d2e2eac1948be516da1e0412686510c8a2e8419382eb0d421a7411882372282333c41e876d067e351613982bb020a0a02667c6630ec22f6e17f812f03091e061758780974307ec164911a830709343288645030644841904a198c22371a3b7c8310edd279e8b19150905f20c4417869893cb019c07e81e7041e05544efd0d50e71263e83a811d049a44cc69f898382e635aa1b3c233139209341b3475381b60b921b3c07722b508ce1198d450ca219141b3806f00a604240468089030205ec6c3832113be0dd43a98d9d104f1a7c34a869b0a7e152426185628ea71a7c34d914e86cf337c3a9913d0ea608cc6678aa30ca2191434b8a191ace0c84194832b1b0e05b44f3898f13ca260c17582ff0ed61e34413836694331d4c1198d4500e2046c8ab8a1901da058a50cc753046635148ab811b15461a8434f8a191b1a099c6c5805f028e077452bc10522cd28661868d90941f1ef4504c77f0dfd1d4e4ef875287d701d424e839707d5277e34f869b0d2e0b246c3837b040636742ae91588ea708cc6a28aa30ca219146c9875305020c7c6c6913f04ce046c0be8d8b1377017c0a647538d3e1a6c34b810d1b36361c2b18553174232fc1b08bda85030b1c17242339b22361c11981e9200e0c2c6c942338d421a7c09781db1b2208cc19489bb223a21846c58105013a05943a98d9313be0c341638d6720e20b7403491191b1e432c14a871d05820864404828093bf08cc6c88aa31b1a44fc133817f19bd1d4e350869f025e076c6c88233065226ec88e88611b1604140b2830906160b246c68d6705ba01ac10b9119052a0a9c38e8d8f2196202415f82818ea60a024ddc68b0d2e282450c8a5b141e266617583610f01218604e810505624402119cd9110c2362c119812f0d2e266466f806f13be015488b8089223a037406d8a1914b6283c1bd83611b2526664cc82330d2e2c645b68b2313060d840b4914b1b2526664cc89bb19bd2666430823302ee1a2c34b89e7131e26641b0910690c308cc551869710c236444dd8cdf04ce3634184830d1b26359c0b489e7131e0d844cc49bb825e26ec4efc06f0d421a7c0ef90f3222d08ce1198861930605d46c342338466337c0978aa313be04cc4308d8b047601bc350869f0212076c044907d14ad2186119886119bd277e1198cdf13be21846c549df80de2a8c11d89df20fa414a5a2c225059a0a4a430cb4520a908ce6c8832b025e333c551869722d6279c4c78861130627941198831103e0d9e2ef915084670bac0338ccf15461a2c3b1876f05fa0cec19f8233046e099c1b28367050236343a8830d1036359c38d9118a2d705cc6c34b45825e1a8434f805b03be26ec4c18b45026a28224ddc9bb026604dc51849bb937604e44b051698a9614fa8b3c2b105c1459633d91638d32207c418882ea2c3204c3a5515f803e01448aec1e1036d456e8ad8d6b02f233728adc17102de338a8acc54f1909437606d80e721b9455e350869b02fa0e2a8aac2cb225d454e3088d84a2a319ac33d514d813e1a5434b81b9036a1a8434f8033003e04748a68242a29f153c298855d1909453615881e08fa720c43e9514b8616359a8a4c82310411c2638480d4a28f364c1268d74a28b09346c851438cc60bac17f51418d2e2b2c588836115a944fe3288645064d44f61c28d908f030cec1bf87810ed944ee17582fca273027c34b8291051e00cc0769074849b07e41265135813e1a5434b9134a26f027c34a8697007a00fc6948d59226b04740e781b6a26705b40b48d4aa2630b5c897c4a10c211c3e387882b0dd5405e80b8cdea25b12dc2218e48a25712b43085129894203ca893c3930031449608190f6a2470b5c3085121823a42a288fc21d0485420e06d80e12105447688e911f1a2206f468a511f838606fc6a2511d9a96361c0e08d18a2371a5c88d51078cc6441a88dc32906f5441e1759106a00f401c6b381e51ad544660aa8115022235123a6c8290e99445e0818088a22b080c2a451138d2a37fc8288dfca223206c3a0510f82d20552886c17f0111)) (q (ReplayFast.packedGroup 6 0x12848568dff1b561c5c051845301fa00f422c90fb057a1842856c4a117c9390e24c8505012e111434f86950d3a1a5c6e580a3094e114c22b8037071a0e6424580a51c86428438b82d10525428604b80ff08024302721c2bd1c4704140794dcb80ce1a5c6dc8dff1c9203f4050894b05a20a4c2008ded043e0b0c6e88b7f81aa099c02087050dda01fa50ccd3b2132395a410ce2b1c5234a4282914e8e2f381c6918e030a0a42646ff444594321c5c41080ef01da372c2228d9521f2459a222d11916fe0804101844510421c5c59190cb03c6019c7118d851c5a045419a81a10e4e42b46e34e23a2321c5c6e6cb231c112dfe38b8dcd223203b40778dcb203a2dfa6e6d1190e2e372c880844510422c8c86581e300ce035480e870310561d3c39290cb03c637340cf8e09066a38b26e6c1e301b638246b7cdc71c5a421419a82950342004c13f4d138e1603524cccd810a0a35ea222cdcb0e2e078c07780ed22e6080c10084451a26266487c8e2d066a36148688dc6933308041018dcb10421c5c59190cb03c636dc6bc899902da42fa689cb231bfa43e47044b7f96fe0b0471290f91c592dfe5918dfb1bfa43e48b149999af237f471281151331111668991191b8e1c5c5918dcb1c12208486580db00ce06fc069819103261a5c83f90851a76123c222843f052a0ac472b8b7f05063774711875110361b4a689d1730402080c38b8b231b9a344c69fd1631c59344e8b982030402373441087171646432c0f1806701aa1c0c382882b10361d3c38d8dc7032606ec10088210e2e2c8c86581e300ce06f40df85e31a7e344c4308d6e9b9b06ec6e588210e2e2c8c86581e301de03b430a90f91b6e35e46fe8e25037e0b0469588611c8642846e6510181de03b434a8611210238fc8809156a2e7372c88c91619cb2141483fc69520fd444e34a8e251c5641442828e26a107444c2828e069b97446480e9161223238b26b7cd711a2635bc84182191b95055e033816d02ad45c608d814ea2c31c5c59191191c1244648b3833510421c5c59190cb22c2078c033916301aa1c1c404877b01b603b4591916320e20da28b7c0db01da0b828b6c06701aa1c1c404877b0e0a206c3ce870310561d3c1fd838f07ba165413282151a8b09fc6a28368a2d700841324b938d2e2e4a8b3c8211b41458e1608e08a2c344641ec8717164620840f184990922454c6d08e09203a396472b90991c5a080469d83351b8e36140df90d182da43428aec4571bfd456e37687baa2b30b0419a8015002e06842238284a2af414472550ad82da045485649e582da27922f1c16d0bc5454e72284951c9d454638080d4a29f4264713514d861a382a38bc0ef01da184438b5133866a2e5238bc71703fe44cc8a5cdf7058638b2899d1410e2e07fc899882103c603b407080670d2e37dc6d08dc71c5a3964840809701aa1c1440d8741229638241498215043e37741338254a29720846d0809703c6019c84080d50e0620ac3a7872501de036c0708695066a086c13f8295210a066c0cf8015000a1414727905108a6115c7228459073243ec71b8d3b07f642648608e56a1c34384725514181fa371a852d08904ad1c5e38b90a4a2671944322820304020c9a38bd1330e2e036c0768bdb1b5d43ce10d83351b970a5413f47179b4a44cc38b80ef01da43ca38bc8210e2e36441c2826e8e2f078c0b680fd00ce04542f189e50e2e06ec0df882904de1ba489e83851b9544f60338267008201ea6e5cd2710c2372a899c153227d446e19a8368a23303bc0768610a1a3045404b819b217f1a54392882b0e6e45a41084da586fa09ba6a5ce0905223772410c6510c8a09340fd832703fa03bc0768b232232260c868882093071a7c34d8099012a026c6d58d231bfe42642af8e030aa2248a410c821164603bc07686111c11208685f81fb049a078c07080670d2a1a5c50c911b130605b46d891331a960b0401e811d01aa06dc38081bb10521bd40548295052e20846d2511b83f6078c07780ed00ce286488d80d50582184471651358aa22e3288dd0bf03c6019c88d8704a267346489a8d4a943303bc07680fd1431208610e88210485446e40d871b02b144660fe80ef01da441e3088e58a20303bc07684951c7e396487cc5b70c2943ce3088df6a1bf019c021841300f9434630890809c8716dc8298dcd04da390a85fc24d214b03bc0769152a0e30df4172505381de03b42d486148e8b019c82987e10e8a095400980072149414e03386f10e3e437a6c5d0d104b535161be8ccf852a0b72665d0d50e4d3056164831e8eab1f843aa4291843e0a425f2c2c50c211e4e40d879297c71dfc3d14bdb870a0b925d9c09d0d2e0a9c1474ba9859618425d0d0f901a92df610f824296e71c0c06a4b45866a035485f819a965f078c85b9006964702844a542918d2e02841518290930705a44c14acb870a0c9a4ccc33503351d8e03380f7015201f43a5c6ed0df1178e08a81548ba70cd413f43678d2e07ec17dc2c906f509be0768752849f026413f41b58ca21914119824d036a093c19381fb2299093e55182fb0ba608cc0da8acb0ec601dc1b3818306521d2c41082490c7a1a74326858b049a027c3458697049e01cc13785e3030a047401c83c116fa2ecc4cc8b2e84df1db4137916110491d2e2e282330ba61d8c32e824d0ca2) (ReplayFast.packedGroup 6 0x34ec0dd805d017d2826381882b0e4a07bc0c88097141137ae0f7848d01e2039404b8697094e12ac71c8deb058603543808703105220ac37a87250e9e1e9c7188449001245646fe86cb051e34ac14a80ac9c630b0c06f80e5012e116422d845d1c6234ac365805d1bfa43cc06047a38f462ea441087a31752452c248809700ce07bc06a8ba91a3f12c434d869f0abe064434a86971cb2371c6a5855122651e8e3d18e2b1bd207c441080f10922064404b8067094e389c1c98d1f1a531bdc0ca4d1f8f361e74415881b0f4e1c1422480d508ba0afc5d9cd290d9637ea3d1c491012e019c0f787a322960354382881b0f3a1c0c415872503de10042488191012e019c1ed8a09802a068419a8d4a8f47129c0f780f101ca1004248809700ce1a5c88080d505820b0c5d98ddf07261b2c14783db1a3e0a543d1845d14122e4a880c0670e061c14415881b0e4a1e741ed828383de064404b80150726068419a8bb28323064434a84450506152287cc0d50e021c14414881b0dd21e7403e800907b5401e0c781e5200e0c5c6d850e9820a4342867c69508af028c22b428385060644856c4ad10410a0e14180fd215a433a868c073058e03ca867cba91b8d431e69986cb1c0542b614180ff1b9a0642141c695032211148628282a143103425e508381461a5422b83990056114c34e82c713d603cc082902c850706442228695050612342a44e4b85aa43e2721d10b04250a0e1418191088a1a542a48e2d895212b47224dd781be252e07882e091c712b438bc2d50c210a0e0c88dd7058e0a0c8958e4e850701cc38b82c1012e07bc03380d50e0a206c3ce870310561d3c38088290f6e0cd40c884450d2a1a5c6e881951296165422c844308ba45ac47182830a920a5406f84ad018234ea6ebc1911bae393c6eec4ad1751375e38b82c1012e07bc03380d50e0620ac3a7870110521edc19a81911ba2111434a894b08860a142a4821b095a37da6e8c4450d2a15246e6c49f095a395a4a5c695080245a425e471783221c5c34a844521891c5e0c88717088a252c87e915292973824050894b06be452c6e5c1ef012e019c06a8d4b8e0a206c3a08e090142252c6fb835f2296019c6a58267042e09526c5cd8b1c7237f424790ad1c79362e24a84911bfe42b472447178d2a111438b4bb39bfe42b46e54a198d2a1c5e25685488d970b145d94191832239640c886cb0e2e028c34a80f108ae0e641c682bd20a242040f8809700ce362c50c80d49b171c1440d879d2102019c7228e3707f60f6a38bc1910e2e20824f5c0a30d2a27aa38bc1910d961c5c0f88097066a362c50cc0f701fe28626c5c2c12102019c06a87010e0a1c1c414881b10121edc3ce877b0d2a414472280a3210211141b58d8b1cae27ae24d810d13d6115a6c5c0670802028c34a853307b612f41c6845908a91c5e0c887171043407471647178e2e0b140c88e088e2f1b2c0c887171b9a208238bc0a3088a1a5c07a80f701fe1c5c149802901e6126c5d98d32904306441af914b0d9642040f8809700ce035438088290dea20825c9c03d015920860518097088a1a5434b8e09051e0a4c14a8037043e11546ee8459218e01040568d3a8dab362c06a46cb83221414727427b81be0b920c8c191059643020c8c2cb225e0b2c0c88610832b123c03383930329065e033819588020f720c8c1971c96394407284ab1c7e0e4c200827b1c560644703819521d2433a0cac401032e392c1c9848f00ce2084725848f01fe025c033879d0f3e206c40487050e3a035415f8df5062e370c2f1899883231a5c72880ff012e019c4a582931bea085410f8dd704ce010403f86e910521b2c00c819503221b5213dc197095638fc200839301ca123c07f809700ce07bc13d8e0705822dfe06a870510361e74410c3dd0def1654306427b80ce1a5c4a582931bea087c1618b7f1bad065e165912f032e1a7c34d8697172614cc2af8b8c833305940b14197832e064c0cc827b1042374416b86f71c5537466c084450d2e1bdc715837b06fa27946e14821859620824f5c02b01e5208686088210a0a09ec0cc8193088a1a5c4cc8e2705ae0dec1be89e51b71208628286950d2e0cd46e88029004a00ac07480eb0526457213dc199032e09ec37b90e91c551b567288097091e208470382bf0da92086728843d031e1a8434f869d176634dc24381dd08ba27aa37bc0970d2e0cd470380a112960b4485f82931bea392c10a821f0586375c13380410dee44bc72846f780ce03fc24790a501aa16543818615105612ac36791271c7d09ee0388dd104f6444c16b90d084f701c46e885050332064c0cb809700ce1a5424c90831c8612c425091311042389c07b803d0146114c22b8459071a02ac37c86f7103620ac3698703003209ec06a4e438a0a01c46e8869f0d2a1a7472180a3094e114c22b838d0732122c05290d1057a0b5c8508820a1a3141472190c1894e1842841d083094242b48918dfaa10701c4222869f0d2a1a7472180a3094e114c85f84571bf60e6416b8e230915390e713830b1c2537462828197012e1a5c19a8e43210602844a582d10526085410f90bf1c72374424e8610a17f1a5c05082d1052600dc34a84a708ad37460338e391c9237b46e884ab01fe124c16182670c2a16548524e43866a065c24c8505012e019c34a8e430962))) (q (q (ReplayFast.packedGroup 6 0x2e6c25584a7091a039414182c101324554165844500ce1a5434b80d50e0a206c38d8d3f1a4e366c12681b91afe043c08e910f1abd34fe08b844500ce1a5434b8d95049a06e46bc810f023a443c6ad4d27822e111403386950d2e27ac6cc824d037235ec087811d221e35723cec24d037235ec08790d2850745541658117088a1a8434f86950d2e349c3ce8b231c06363c141809f216e06e408e8d3f21a2351608281e09a7f045c6c7824d1ae21a5434b809f088a06e408e8d5302d200fc0da8067094e12ac66a8cd3088f111c0ccc401033201f268fd0c30dd11e765d48d270596045c07284a7095a12ac68f8cd319aa2e6c161879c9a4f03dc07f90c68f3b026c24682cb00ce0354382881b0f3a1bdc1f14cd3822e111434a86971b2a334c6fe4d1f822e111434a86971b1a334c6ef4cd5822e111434a86971b3237fc669d0e303712e6e0f981f71b0209346ce49eb8dee0646033809b0dc2065208bc191022e24ce07e8d2691bf205c3ccc78d0f160e0a0c8c1912282045a0c8d15503211c5e866879a8323045c07f80f71c52431c19a81911a511ae622c84d08bf307bc41041998dd220a43cc83da822f11140cc82c7022e12342fc86112102111472c90fd1c8917e6141848d058e0f6424a84990bf227ac5d491528bf31a547288e4921061512141c48d0d2a12442478e3120fe151472590831c71045e0cc8717022e0a0c0cc82c7164601cc0c884450c7218444108e090d2a1a5c2fc46399c5a12842558e3c822f045c6e8811703320c5c1418b230322407404b86950942380c6bf8d29022a31ec13e90d2822f066416381170c22208404b806703322c8c1638283022e184469f80d500e6064422286950d2e352c2fcc33511be03cc0868e56822f045c14181191b9a396208cc4ad0942394208bc28303322c8c0c88067126634fc410809700ce0354381882b0e4a037c1418199058e01cc0c886950d161a5c6a5833517362e7c8b681a10d7238dc08c811719aa395c2a18e4f0bf218e2499c0970d2a1a2c34b84a7094239247148cd31bd6380a141c19905061c5e0f790068bc7154449942838bc60664163835f050636ba2f1c2830e2e178c22286950a92396238bc1991646025c03387171a7e035441085311a3d1c5e14185e38e2e0662141c19905060c242f1901d09563842668c9df0425178e141901d0506066418484ad1c3a0a0c0cc84ad06be401c5918191012e019c34a8cd10bc60354694827d18f534a634a86971715178e253828303320c5c1af900700ce1c1440d871b1a5236e42f18d7a9a531c1440d879d03320b1c6944cd189621a6c34f855f0d2a36ac2a88c748507066414181ef03da45346ba4283850620840cc8b23050634fc04b806701aa1c1c404877b0e0620ac3a7872501be0b1c0c88d4b066a06840098d44850706645918191012e019c34a868b0d2e12b425384ab194e0a0c7128cd11bfa38fc71c8deb866a0b045cd8b9f01aa17e435c870310561c946f581a0994f07bc0f88e2a8b3312c434f869b0aa2157c2cc4283894e12b40cc8b23012e019c653828301aa36c41608daa994f12c40cc8b230322025c033869f0d36157c14180d50b32154471582c11c0d166634a8697172a329c651827d06ca37ea141c199058e1bdc382881b0f3a1c0c4158725032a065c1418e26833306642cc848d1ba116662cc81991ba30b241af8daf8c222082693c44505921a5c1bd83851b5d16662cc901d03311666222819905921a5c1bd8385094238640cc84ad0f4e12ac34b82c9088a0dec1c285991c211e9e0f881e51b8516660cc8697059211141bd83850b32379a3d1c2bf211516660cc84a70d2e0b24222837b070a025c2cc82bf0dee384c1c981950d2e0b24222837b070a064404b879b10561e9c224845d1bf21b2c693459980ce0354382881b0f3a1d042cc8197002e09722ccc2c90ded06662cc90e10332166471484a11041166622286950b3212342a487a3210239623d1c48d175116662cc81991ba116663d18ba91bee07bc04b806703321e8c5d4914b01aa16641ec8df0a1e7043438050ad88b2134a6f8c1ef012e019c06a870310561e9c3a7872503221a5434b8e571a9641fc08683350436456422488df033e09fc22c80a703760a540618d3a8b33193432285c31c8a1c0c415872503de064404b86950d161a5c72c8cd51a960cd45cf81a117321ae408c81170b3218e23d1c1990f46452c6f84e2d9c8a127472b4df183de025c03380d50e0620ac39281910d2a1a2c34b8e5919aa395c6a5849b1c9e0cd45cd8b9f034217e435c8deb8232045c31c47a381e207bc0cc809700ce129c25084ab1c9237c471e839305860354382881b0f3a1bdc20283dc833306643d184450d2a42b42a44dcb8f36282641587a6833306642468491091e2ea483f41998f46111434a81990a911c0605082c501e5114e051845283331e8c256914b033210047164199895a03ac04b81ef00ce0354381882b0e4a1c0441486e9032211146e583350342043c002811500fa06646c247a38f4628247188deb21c32ea44104e318d2a124c24790e09bd728245d4914b012e07bc0338d1f01a928263d18a091c4a12ac4104a09891a1e8c0c8809700ce07bc6f5914b01aa2824381882b0f4e1c940f7848d01be03940c8809720fe352c224833508b2116c22e819f1c6e) (ReplayFast.packedGroup 6 0x1852223c06f00aa0232148c4a90b8509fe38380d4808f011c13f91191b4109fe3288645064e011c148827f033203bc06d80e702be193432280890122008c21385bb07e50a4688c8046850b1a6c34f855f022e1a5434b90171a0a34046718551172909fe02380ef17522084023827f01de2ea4727427f8c8a1944193804701de2ea407680e701c219443228697040206641428e0904fe0a4a147c42701190a0e086849d01e5011e3288645008e0c9a13fc10904fd06d60868119893e03ca023c0470d2e046405082c5052606640848282808f1a5c08c80a1058a0a4c08b86510c8a2f9406f804719be0a0c193404782322f9425584ad0d3a1a7c3659155090e09cc34a80471c4e38a45d98e2b08ba14146124047812e06d48aa811901420b1434b828f052a0a4c365829104e643ac5d48d8b01be011c141913e808f045c0238cfc85071944322827f863e00a4010910c808f045c6758d0119ce335c161804708ba03ec5d080ac823304640da85f91b4106d60da8d931bba2e6a0dacddd194d04663288645064e0a0c08c8da1036a12bc0cc88211b420cd487e83d902121a5434b8dc722c209fc21290f5088e28340df8d3a84ff396434f869b04fd12be0cc88211c9e01c434a8549050b191432685c302121a7c34d8e451cb2141438985f104ff157c38d8e56836b04647278119219601c41418199095e43f424f81b5104243ac24680df066a395c13f8dc702020354381882b0e4a1d3c6b7819e84ff0cd4875848d01be01c46fb8dc70436040406a870310561c943a7827f050a0a5422190850336001408990fb1aca34ec02c817b222d12be25783d9093a393c34d869f0abe3964282863910421c6e34a8697066a2e542a88dc6895f037c32686450b8612bc25885f11c9e3964322864d0b86141431c88210e271a5434b8335173237dc2cb8e5c8be310bc2f8907d0119066608b8d0a823345540da81191b36361c0808199175104665d49155050606d425681990e0a1c6c3898dc30202046238dce49020236e2389c3350a0a34a2382ce29020236c237bc11719c604046804283850638222f1c17b0111111e028810900e20232141d1551c060b2c08b8cef0212363c6ff8071036a1a7c34a869b1b5604040cc8a1901e6157c70385050bc506d60da82c1057e37a20dacd4b1bf5066625590eb095a12348aa90cb01aa1c14383881b10121d043bd8199036a0a0a222c5051c390a0e06f827785960b920dac37d095643ac13b911b036a363213bc4ab21d637a40dac2cb04361bdc12e41998e0e20243ef848d1bfe363c7018e071b5614142a88536822f1e740cc871d088a1a5c169837b06fa27ac08b84ad2039060e4048712822f1a5434b809f088a06e408790b70376093408b818313ca07d46e141839ad607ac6c041178332045c38e844505a61e744f584a72039045e0cc893303321c74169831706122c8c22386950d2e0a0c04f84450372043c85b81bb033244841bd837d022e06d403b86a10d3e1a6c4f5898f03061c6c0f0827d04ee40744c5896b22aa12b405d855f130e44b44c64283822e06d41418d8f04fa45543088d9b1b0e1a7c34d8697095a36742af9134888f1c743ce86950d2e027c22281b9021e42dc0dd819905a60c5c1bd837d164601cc03389eb131e1c6c06f848d013242e406a84471ad51e760cc871d0612045c6c84367849a0d9c1c283228e3b066408b84450ca2191434b82c906f60e148a28322888f019c8574199833220840cc84450f3a111c16389eb0505111e0cc914b0f3a111434a828313d61524162811717361a5434b809f088a06e408e810f049a019c7048e59088e0264840871d10121c1c8a080d493d71a8434f86950d2e34fa3cec1990506093434a869701ca11140dc810f216e06ec06f80f105ca0df46c289e51b8d1c6e6b889e51b55111e0338d85221e35921b2c24d227d0a0e08b8da08333045c22286a10d3e1a5434b82cb22aa1c6c1418d931c52027c85b81b9004e04746938117228e364c34a8697013e11140dc811d1ab205a489b8067091a129c2558e271c4a0e4c0cc42838596184414191550e36045c22286950d2e039424684a7095a2e6c3ce84471b36392412681b9013635fc0878c7f17160d94869479d822e12b45cd84ab091a03948aa871b0596111403386950d2e334c6ca8099058209340dc80d51af2043c08e87051ab6206c0b490aa888f045c2568b9b094e123407291550e360b2c22286950d2e111c66a8d9901320b043ce4447888e2c8c08b84ad1736123407580e522aa1c6c165844500ce1a5434b89eb049a06e4019810f023a09942ca819503221e7c16088091ae2354c38e910e93d7111c5918117095a2e6c24691550e360b2c6c782c113d5111e08b84ad1736129c24680e522aa1c6c16584450d2a1a5c2238ded19aa366416180990f39111e08b84ad1736123407282cb088a1a5434b8447037200cc1498d450582352e1618dde9a8b455438d82cb13d5111e08b84ad173612348aa871b0596363416189ea8507455438d82cb022e1114350869f0d2a1a5c1418d931c52027c85b81b9004e04746938117228e364c34a8697013e11140dc811d1ab205a489b81b500ce123425384ab1c4e111c7124d3f813e42dc0dc8027023a349e6a280f285070b2c8aa871b0506184238dc0fd01fe36f2141c117095a)) (q (ReplayFast.packedGroup 6 0x2e4a3fec05f048501fe033807e80f7019c03d408180ce020203ec06700f9020e03380828bff1a3c2ff46018d1e18022fec68f0bf917ee34785fa8a171a4428545078d22141a2bfc65f0afd160632f858084ab01ac12a40ad812a02b20cec0970339068604b81a087bf01b41ef43dd80da0f72054c09501510f6e03683da87c301b41f0419f812e067a12cc06b04b10976035825c84af01ac12b425b80d6096a0adc06902b5056603481588893026c22440ab812a02aa057c095015d1fb625b84628603198c18042ff8cc60bfa181c6630605139633084e485fb198c17e467b8cba19ea35dc68d0d750ce634983388a1b1a4428645098d22142219fc693067d0cf6349833c86771a4c19d46bd8d1a1af2360c68d0d81160e32f85828af7197c2bd457d8cbe15f22f1c0710bc51d2641187488fcf208c3f646d390361b4a3e5c81b0f951c4640d87108f4b20a48a8478d90521e923c5c78d0f151dde3c687768ed71e343b5475f8f1a1d7a399c78d0e651f5e3f387d68f871f9c3e147b38fce1eca398c7e70e611fee40988028feb204c3fa47b190261ec23f7c8130fdd1fe641e87fc8eff1dfc3fd47e38efe1f8a3e7c77f0f9d1ef63bf87bc8f2f1dfc3cb47e18fc21fe23e6c8090f991cee404873a8d9f20ac367479190561e4234cc8390d3120d641b8698906720d434c46df90661a6200cc6df00311b6e36d80188daf1b5c00c46d38da60062367c6cf00311e8e03587a293cb045403490ba833707940cd498f82060144368498d8cc644ea26bc0a109ad1a2633286889317199481849878cca40ca4b5c075202924ce0859012889f028c22740c5813a0312060c09d01811636333858c88a3028c228445581461152132c07304c90a4e0508292851b0284146434b8d2e0d2a340c6650d01147634a851c8a3f1a5428f45218d2a148228dc6950a350fb603a83ec811701bc045409180de024205fc09d017d02f604e80bc81870274061416380e2058a2c5c6670b15164e33385928b1f199c2c745918cce1642046c06f01191a0e33286828d0f199434346858cca1a121a8c69706a10d3634b834c86931a5c1a441b3813e06ca0d8c09f036106de04f81b687df01d41f743f180ea0fc206ac43d01a91d06050874090fb12447184827873e40f23efc055204d1eae085902a8f4f045c680479d822e33f23bec11719f51d6e08b8cdc8ea7045c684470b85ae44a2366c6030d6d1b2e0bc82108337025c08981bd033511163b381d990261d6a0ebc1d90d6a075a1f9c6c706b23fea1f2c60709010f462c383d086cf01640a3424d80ea0fca119c7e10ef9035602386510c8a0d9c023835f0d421a7c31e86510c8a1a6c12690b3064607fc1b2810901aa0284365874103ba00842f1808d223a1a144138233088a3642119c6950d16293450189f11496198c2ef8ff281ab0d9402386450ca2093419183e501aa09f411986a10d3e077408490b30d2a178c88e844514910f9608486450ca20c8c85986a10d3e0f9487b85e303b50f9602381ff0592042404e80f300a21a8434f86510c9a193c15885e3222e023411781db02ba00e405f83e5077e0ea206ac04701aa09f66ee901c81ab1a8434f81dd06ca04243228651049a0c8c859869b0d3a03546c38d9d1b4234548aa84871b36157c2a8845d0d9a289206ac04706ca0b243228651049a0c8c85980d50d421a7c0ee81090d2a09f4282887d0d9b178c88e427d81ca441a06ac0470f4e0d9408486450ca2093419181ff21660b2404d80f3091a09f46d38dc31b56346403582bf0a0a1b348aa84ab0dee36f46db80d508ba0e4c38584490e3b1dfc3d5427d808e1e9c1b286450ca2093419181ff21661c7402386450ca2093419181ff059242cc1b2810901e61a8434f81dd01361a5434e86971bf21b348aa84ab0dee43ac2f1911d141a09e413e89fb21720aec0b2872380aa41522f1c0530bc51c76164810901e612343d3809b0a0a110c6fa8e071a6e01ac15f81bf01f243ec85c803b21610d96392824d808e1a5c16483850ea60dea0dcc8290e450556088816702a9011e1b280470372382c08b8cf50e3a0226039810901120b1c3a741b9808e0934328864503720c823c0c2bb0ef7041417241b986ca0b1c03980470372042438e80890e9f0ca417241b986ca011c08b8cfd0372342a2ccc09f03fa06d20dcc11719c607a404d82c7164601cc04f86950d2e18e48aa87070b32165430a826501de00cc0dc47418d2e1e02392c11719e50d961b280468e3b014c04f86a10d3e1a5434b915e850b08ec8014047850a36640238b231b4218e46ca8393092a0b546c98d8f0582432c8aa87071b36367c1ff8d8700da07a40808b7e8e370b1c1704713806e0f52383c2c70b521832382c21d049117e610e8246850b0a14023819902120b1c2fc4285850a238c02346f78dee36f407d8d188def040407c8d328b33045c67786f71a0233ec68482c1091e01b41c983ff21dd0a160238b232196329c1428e271c5614144108e2b092e36c459191550c7238a43828e250b321544036870381aa1c1c40487df0a6d0a1602382c7050a1c0c0cc4285808e0b1c5919155050a1c0e08485f98bf20b9231cc4ab1c9517e6350869b071617e408482c7164601cc34e82e105760ca484b45f980aa0ca482a4285822e33bc19a82848be3015c80c44af85a2) (q (ReplayFast.packedGroup 6 0x45b21fdce891f6a0fec7db49458fce203a452c9450ba222928c3c671230b1b143414db99b7201fa8c1c5e90b154606051809f0a4e147a8bfc2bf0f4945f62628562a2f714b42434f1d9e523c740df8eb4a2f31fbc3b3517786b6451a8bac12f03bd45ce79181bf1d5d415e82b8698a2db088c4c6516b903e1f944c64f278ad215f278dc0a11e3645ac0df81c11e4d45ae78d809d01423acc0de8ee0917b17142c64877888617ea42dc5d90af9214622185069093212443b88510272216a43bc135026622f2424c84910d604dc43b5169888618023e2c76b0f89167e2cf8658a2cf37ec15d5163902220ca7bec8330fde15ea78dc09d0142027c7688f7d03863c6a8b0c7fb0bf9457e07180d705c9384624a8e10a2bb00740178248a2b339442fe515790661b9430d51538d2620ba8a8c5d50af90ce63498338a29f1354243514d85d641828a5c5330a111d2e01e807d0e96200a8a3c09d013e14ac0ee4edb838606f476d514581c6035c1705141859a0894132513fa1be44ee8519108a26f0b1c896513580ba0302899c663105d0ce613c882d220a0ce2115c22b045a1962898c659045a4132896c21d04c944ae06d84d29b3f0e5c6cf51278136125c3d2511d858607dc878511b8a9e154c75245398a9a14e288bc105054e0302889c1fb068a06c2887c66f0d79443625583f0a20f0b14170510189b61422800c5d50b06400433d50fd8ad2160287dd0e101e6027c82650f788ba116c75c50f58c321b944124df59bea0f6a877c1711d5143ae01e845d0155438e282844899df013467750e181420b3c07950dd8a863af286cc4e309f51c3e20884e30e1e01f286bc111022a3aaa387c70f027d432e0949072a18f01a486b50bd80c600e285dc219052e093a85cc6750cb142de2c886030c0a0312859c0f101be0994010808ca163079c86c8158a15f17f4855c35f04e60d22852c7d710861f543fd85fb2143189c35d434386f60d0c6c242e7820a030216fc2e701ba0b7a3c2d05d0f09425e1b682f10691422e29680bb03c142168418a6f0bb22d9a841c5df0baa29b2840c5d10c3141fe6b58562928f159c2be41518d8a1ada0a5c151003e052a4a1c7fb0bfd246e4a3868d013602644a185ff0ff6246c83ec661106541b608384d2a0af1ccc0e5503d8af61f9c40043d78cc620ca1e6c3cd00460f5a81cc8330dca187281bc107018140ce1cc83cea0631a04323858ca05f1f0c41a502b86c20cf2812c82d20331fe42ff501790661fec30050158ca616342c5806307360f3a3b8c77120ba450a803c527200d404e3fc87aca00f06a428e4ffb8ae200e27f9c5330a153c26167837a9dff15c42b780389cb30d5435b4e578272072a728c7fb1065393e41682eb220a0cfa725c2eb067d392604d80951c7938fe04d80991c6d38f625b84649c73025c04a820b039138de2b486009c63136c2864e2d8f621cba715c06b0f4243b436e90f1001e095a714c01f0485389e29285209c4b017405f4e1d90321e6a708c393080e382e1ee8d1f00fd382603483e3208e056a701c04500d203e46fe815521921bd26fec1c3015137ee33382489bf314ac0f04df780860fec1ee8df59a3e01f26f8c5230a5206cc00f80be9bdb014405f460f859612843074deb83f2048c0d84de98c0e12222b0c0df01ba18422adc5610d4e156a6a9c0a91aa608426efc10900ae40926eec1f32211374607d804908c202b26e6c0590299371e08682e09b87127c2a345b3806a047c090824d0b5f16bc2d9865887470e8c1d08658968b02641608b449b731cfc12b4db185920e146d34daf873a0f3a669c2b519a536ae02888610562030429681db06b60b9a66bc21719ae44f26d3c10d05c9367e20f83ec9b3b124c3d24d9b80e207fc07947fd80be2e643fe4d93870e1ada6c8c07d1b1b1d2c0554d8b821233aa6c3d0c9217933ae0298cea9b0b0dec6b8c3571ae136060bf87229af70b2c16e4d7985960b826bac10d09a135c6178904c9adf0e1416482e486e30dc40794d6b8592080c0da4d65840635126aec5530979356e1c783da8e1707fc038870a9ab308440558d5390321cda6a5c4a90499351616b90369a7f12a41f84d3b8e221be2699c1ff107134a620b85530106442c1084d27872e346625490489a2b11840554d0b9dfe165c7844d09893a4122682c553042134062d3824c9767161c5d94cfda08a1b5a15cc49d099d0ade15c82b70d6d33ee882882c99eb0e5c82449df8a9e08444ef910899e71e9485e4cef89c604fa675c1810da1332e8848ccb0339339e1cb824c99c700a41214cdf895633761cb83ec99af1ba4847825499ab0e3c1ee4cd388fa0302653c4ab01e52ece1cb841f07a52ea63db84bc974340fc2c04b9b8b0e0f4a5ccc033029d2e5608a81e50df22e4e86a91089717041c23c80c096ff0e5c1e94b238d3229363c58380873b0e741cd8658949307c43d24a2580f6286685189e493e31b9c35d49eb80a61b424c1d0dd02c520f63d988349073046c0b1432582da279218ec31d0c960c9241bc023205d20ae03590a48dab01ac36a46bf8d1a1afa2d0c0750b41064624a81908ba702642e9482981fe4282411c53113050f8e24b83e290371a348364763812a1d8a409c6652071202634b905682ab079c0aa428f80ea0a3a141c0750505055e0f38156832f12440cb4803812a) (ReplayFast.packedGroup 6 0x6ca1e8c2430b210cbe3618562822f045c0b5832e875b11dc75180eb01d203646d384d109aa0b8423a904a86d311ac26842dd83ea4422119c46b079d01961578ce2805738bc08b807500e639dc7cc8f9500563e0c15a806505623e4413380d9003602fc03a8db500de1df41fa80eb19ee224429584cf113612cc7d240659f060ad403a8db500de1df467b847b08fe0b72015c07500e23d9c08880731f2a04bc795803f07ea0194015801b1dca025407b823306d21be405480ab052a11646718f91227a085c37586cf075a0f3c7d0436980ea3b9407b80711ece04440398f95025e3cac01f83f50dda435403d913d1bba09ac7c88f9f1f4e2e6c6d882dd9f4210347d2423380ea3b9407b80711ece04440398f95025e3cac01f80e901ce036401381bb1dae06c419986fd1f3e07cc1618ddd0e8a1c7c13382331f220da41be82dd052a0a8c1e88f968dfb009c07381b1066603a406c8075070a444c7cb8ccf07a301cc03a8f9504360afc07b809507ea0194015801b049e1d443aa86ed0da61bf403d913d100609ac7c88459075a3e9c1e88fa099c7006c6714e77822e38bc0b9832f80de04bc038832e9c5f38bc08b4e6d838639b2737c09904361b3a736c0f9015538be037807500e239ec0b5812f065d364e38887269ab3070c6ac4d3b808a03e469d4cf98ada162a67bd1a907130e246c949178ed60c0a08bc11707ea00ac00d89170a5214ac1e780270036053c03a806f19ee39bc2088f4899ef10141fc8e6c91ff19ec83582fe865f061442e4117822e0cbc67b8fe711fd33de354853107ea03ac06c855d09a90cbe038806f065e39dc03a807100de10147b781710316217247fc0751d3a101420b8fcc865f045c197838923510cbe29883f501d6036403a832f1d4633dc2ae84d5080a38ec2068e2e865f24ec29886b70aba46a41fa91d700de3a0c47f83fd065e482467c4e8387ea475c03a8e83242a482419788fe9d0714c403a806f1d06446c4904cf988061014753411799f2101408b4cd7843620aa08bc91719f243941fa8075022e104420b8ea51fbd155e15f90e6822f01c403781170316477442e447781d6036490c438784ce335a08bccf90822245c7f0855721ca045c1fa80eb01d2036403a84d108ee38bc6d38387244111de06c83f501d6134448b8cf91fc2155c8728ea308ee045c35b8fe7870e46a27f0d0e507ea01d420884171fc23f9c90d855c99f3245c1fa807500de33e49118ea10812484c74c522380de0fd41fe83f91d36484e75290e58d8e46a2752c5630056006c29483ce9d3b01d40378e8d07fa3a4267cc07100de33e473bce771d02062c9094cf987ea03ac06c84d1122e3a7475290e519ef01d40378cf907f233da872d0e501d2488c2ac83871b4d488e07480d9243d488635b921f8c0e0b82872c0eb01ce4392752c3f51d4611dc48b8e9d1d4a24ec1c38558a43b05bc0f382129d4b03a46d34ea38056006c33383d29d3b0fd4074807500de3a8c1fe83f91d4a3a7490d855d0d8e369a90dc02b003611d41e7521988ee13427c1c0e901b20b8249dc0eb00e601bc01590cf0f3b03543ce49179f0647dc49d84ed122d485e31582fea42b105c20d8fe8a42705bc42e52118cea170a907c79f21da4114878800d221148362b6858ca41717dc2fa856d0b21482607480d90bee1814170520585861d122e0c7e5060516f62e086470b793e0e8fb9204973700ac00d8b9a9a77070c69d4ed79dae3e0c0e08ee49daf070c0de8ed69e5701d40388f6702d23caa903c66b0d7548162798928a407181c05d848aa4030e4c22451ff8fca0bf2732c1bf1cc947f611e85829a7702ac69d813e8dc71b8c8a14e0b802e001c70551fb87721e4437551e980e201bc8f44e1d9c3a02aa8c2c673065646128fcc6050d6d47de83491a8a3eb01c4037832d031547ce3c183829bef0e3c6fb51f1928e47be8bc82fc91ff217449084f511fd47b6196885ca3d33d8c8f48e6b00e201bc8f5c1671ced47a60388f6300de3a027b1cf6302da05cc7884f639e5205a47b150a784ba429c0ad51e79cfa059c73851e586fe478e3c58844a1170d7484551e182da05cc78951a981d2036417251a7a34e46a28efc5270d6d477603a807100de3dbc746816d1f31476e3028592a3b315b42df51d781d6036426a51678d5e459a8eac6ef0f3e10041ed800900f9474e3298657045d4746149828d239f0bc48e6c3550695472e29381e0a3930e3c1fc83daa38f0144081808a8f53123c22d8449076e1e4c3d451c5a0860fb28e1c4ab07d947062d6912ca37f11cc8dec399089d46ee28a9072a01b0d5c80651b98a0a06828dbc06903ea1c228dac3a70cb146ce28b9020a3630afc12e51af820602328d6c43d0a3d46ae41987fb0bf5425e3fd87d4940b0d4c84b497f92fe28144ae8137145928160998139136d25fe4bf8a05026a2d028d4c84710b204e442751a7a34a21a409b8874a34b04d409988b8a34701cc132802f01e5468640f87eb0af5467e34b83530d6d412e363904aa33b014c047519b8ad215ea8ccc52b0abd464e29991930c6618a42fd9197a12a1aea8cad01d05ae18328c9c533214a20f28c8c80d0c39463e35986b103ba076c02c80c0a30715b48c1503d8ad240f42fd483d8a66141a3f6c83d0fd946362b585faa3170f041e48038a3130174062516d8cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x20ba947d03f2335486e346866115fe486c5814c338d1a198461b921b18654a3634686611952486c65a51bb8ae246ea945ccaf09d2328a942c76b25094a2633084e92449403634b900ca50f08e480152858c560bf2941c18f06994a0611e9252a4ff18ec31f85b8a4fb09cc502527b85e228141b686730656135c18f52798d1e49aa7fdc5930b1a0f2c7fd4a5f8476297a93bd179060549d62ed8a98a4e70d5c29281a90a3a194c32b88090b2211cc0ee527189da2fda937d0ab0d7949b6331868d105e207c3b685c5086149ae1da8661106a1b7c82b87b30fce119c14b8e829213149c1ab8908a36b0e948da4917922e1a62934c8330ff64632933c4e919014996454835724c706a40ee526186a60bc41b6834aa4bf029c41a87b308cd49761058b22a4b704e441a862f05fe1f0c31b84e4a4b3126c228462f8ed21dac3e186990c5e139292bc39f09461142526ca4d108949561bc8348a4a71a3c2b4903f0af946ae34785692355396634b8e58a4a3126c26a524f8416081c4eb524d88ae126c245511ba236285a925c35902a1492640087e72335491e1628292a48b00cc01a829301e2115a916c0ed01de48b2921c1fb06f54906085808c9c97063c725523f806a008c0a644c7898e03ca91ec6650d861ada91dce31025e063c0ef52398346077291bc693229b198c8a6506ba28641ac3b65235894e0b44916493f927e18843118601212e143249fc82d202e1f4449f5233a01238c2918c3a70732162a917c22d043e1632916c293006e115a915c4ed17f9419683286bca2cf1fec1af9166a4530f148c1522783f2048c0d949e78d1a279a912cccd195e1a3490d5217905e1b7c40f905d242e19ea911c3ab09c9480e2f3856d240548862b385c71ef933e62f38cf8a05f40bc272521ba012475a90cc7ff2321485633786baa42715a442d520986f20c82901c6710b713d0609c8f40a3e3417418149a189d626828eec4f317dd475e26d883c850b176c14251d5804609220a8c66502a1418e72590631319470e1b08ba4a377087c2c851b98b8616ec2f59048a363139c5fe51af878e122a8d0c5ff0ff6459e42086bca27b0f2c1208590a23f1a34812511d8cba19845a350b180d242c280bc68f202d304e27384e91825446e104899491fb3cfc79485511e8100ae01588fca1f3197c82b42cd844a0b3414950e78846170c2f750e5823a053a85fc4e709d22ffa4d0c4e7134137062a685531b81415e34790569c9f1a4c72750578ad2405a80cc6610272415a7f3c4e916a93f8627384e916612db6346868f16d93e9e2a78f2c99ef24ec67b4f918b8e47c26a9c0f91aa5277e0f589de968b07bc5a24d2981fe34a26d5c1051b551b860268f908b93126437043ad8b920eb2259c0f909653e8635591668b3719bc2cd4f9f81fe47523d4c3910f513e66035911c8d9703f43654539892614e2704c1f51c1116ce25585b2832303fc0c84d45813a3512737c06b1cdd3e5e0f891b89a2b03ec68a4df18a5637c26fec0451bf9174e16085d287c701b41f14763807a1d8a48ec5271239091e03182469123123c448460d83fa1832736c1fd08ed39460228e6c9b4314b49014d998b8e251a669c10719a505560348154851f04241474d8f812e026c6cc80991b1e42fc6d04ddd8d2a1a5c0db8035216a03bc22b81fb008d1df60fe8ddc8b47168c3be4e3f80a246ba454c8a901820084011828d01e2114249fc6330a1924760d4851e921306a428e86572099231604b80991c9522a606e80df051a00dc228488d895a0b4407947af8eae1ebc44648a3839604e448e488d9152026c44686b10d4a02547248465118a24e23dac68d0d2224da3d7c7af0f6a1ec43f3875f114522ce33186931065228e4548663106618b4451809501320a7445948a39152242442d88a29213181449f48a9813602642ff868f0cc63942449c8330f621192446c663012a026444686050c06242c44988a891633ff414e488d911a198c04a80991212181c458893f11270a743478ffc911b3e5c4468607121638fc2b488010fce216c4494f978132025411e829f0eb31d6482e875f0cc60bf43188698911b22cc71f856910021f9c42d888c918f0bc418f485b8476216a462c4b10ac5223e3479024902b1ecc40a4757918e223c46288a70136025404c829d20321d5a462c605118a231c71f85d90ffe3e5640686189f23138c0a04f6f8066007c1244f67a1f2000c0088df49c17382c12c4f4982da4812795c65706453b96374807c9daf015488f4ea5871e0f7a257c4a7095d3a8e10d91b09d3b017c0a74e83876a43f26f6c5d71bd939f62eb85cf0bba330a73dc6750ada16e273cc10905c939de82682a3101138be6f68c0d0bbe2a0a6f6c5e10bba2ae2608c5c70bae17546084c0b981a17346054ddd825646ea6a2c06f020635126acc051085e46ba671c21705860952667c1031bd92e6e029811b02f60522123c2a30b0e087c123489b8aea00e2448c39108b61122401c5a72385135e11284d68817013c20585790771183625285170a89182e30580f10c191df6323863f0c9a194c114875b858e0992370c09700da07c437091c88ea3015c216808a875b19b42b391a10cf5045e48984e9124100ae0158117080a01c4037875b07ea0ff41fc8e7d075a39e237ec52d03c112ce0228d5888f70e2419844778a2e) (ReplayFast.packedGroup 6 0x1f5c64284db06ae309c2218ff7031e413413990170c4e18d41ab86630dbe452433d90610b8a04bc955922e907b306c6078c510886315433183571079306e60786631836308a95ec20d0705306e348882d1fe219ac29986ba981f1a443318c1b106a20b43eb8ff10ff2318c62f8357181d4ade8049100a5571ac40ed529f89b63fda5dbc021006e0f3a5d8cbb1075e2eda917d22f1012163285cc6670ada42e23f6c68f0fd9452e26d914aa52b18c417e4c598d221a3c62c525b8a5a180c01180b7079645d2917c6550ae24a8a8eec14d24b53f865aa91dd1fc213cc59451dd965a13b459f43d186ae0f440d491dd24e614b4301854701ca03ac22584a9095a49c471383c3078a0f2c32486530cae137c01c904d09ae48bc2e185f4a4e703845dc5271893e112c24051dd8c0649cc48e514f813a028c06b80e5229d0f461e883c5217d009604f8025249942fe93890bf23ba314a946d21b06914a2e014822f051603ca938cc4b24e2321a914d0490b7946ee04f802f25450f4630183d114b61b24296860322ea027405b8a05237603a4145922887a300dc011856f07a14a0e2b585fca4db12942a3525f96ae14cc5a5525b86ae076a849c349058a424a926c34b069a028490d523b813e02841a6522986ae486c01c9225834a4a8a90dc2f705f200e28d8c571045d41863319060a3131a443478caea2eb493424450fb858a0a32857c13f213e084282fc82d0fa23fda698c39908a132c6221883c995b110c8c94c6b8ad642bc8874c458c520d7c2fe8509188709cc9414c378bce1a1a619d1e50d79304e1b682f12529303e2219005112617ec139835f0c660d340c78ff6980743d43b64bf18b7e16ec5eac4ab20912ee6076820320bd2aae301922894b7199c301900c94a30d7c5134a318b8a186241ec68f105a1f4441987fb0a663fcc41e818f0c6618a430086bf04e64a7a513c67305e20d5c95548938bf6189c35e47ed8d1a1a4465845818cc61b7c419905d03b20c0414f80a522e905466428c510fda28c41d2900702a210f42c08893251a0ed46194893998e0ed462247ed8a5a0d5c3f681a91212112c28e865706964a8c167802901660de487d47ed887a05446428c510b02303c3318a5b0cc61a3494686df105a08f41d987e70fa236648eb8cad2516300c3f6927b17a91fb62f586630d1a20b43e891d7177208344e986c5865a262a2c0c151087a303c21e86c50b0232c2362c6630d1a4a34416823d0fa241048eb85d915550736338852d03522424226844b0a3a135c5f2865323710546362815107320eac331843d144e4624228849b14a2224c3f681cd1622311425b8d30839b13a40e64a51960632fc5288c370d1a497a513c6c502a20eac1e28a272362198c6388bf10d1a12ec8ab4a3f901a186a513c66318be32fc528868d24b51b160a883991462180c9398a270732115c25390510cce180c80683c5147e310c3628c1298870e6422b80df183f03c41714c0fa4362c425dcc66315d31a3456ac82f23e528fe6388bf109e631aa513c151073228c43318cbf0d1a289a518c4550a4e49944844a2798be0d5c1d5843d0c0611c423992731946136c36f882d0f7e1f4491d84e482a3303c331843d190a054444984e919360736331843d0d1a20d43d981cd147e49ec57441cd8cc61a34417880d106a1ecc398843d144e04e40e68ad514622ee20e6c20b039a2bd40538c2c95d32c3c6218a31896e029c2324a27944e12dc30d489395d231c460f8a310d1a12dc053889282a3054464d49e7a24a10d20a8d225190a149430189e70d2e49b41a98151193149b66428c0f244a149462886630d1a20bc40688350e62180c9368a3f1792082c0e680a509164abe258861aa4db04e451f5225981e4894229845501be129c01a8023017a053c95b92af08a6126c828926ca56f317c5818a51186e04e40538ec4a44b180c642843d13ce198c95e922519f24adc52d52bd98e231bc67c92b6a5770d7c8084c0f981e4a26293890924ca180c9394c0f990a303c9448453094e4aba635c68d0cc61b9c63552afa0a2198c21e92af0cc61a344168ff118d6489490192b698d731bc9018c6aa51332141ab86670d2e180c29692890d6d4aae1a583490346069426b92aaa51310f495d86c5251231ba95dc663087a1b2467c92af256f198c346882d1fe21f4463591d718f531ae62c92b718d5303e64292bb13ce114c22a80f1006e0a3450249e78cc6279c2748c7093cf180c4f385cd181e13a49148c6aa577321482892bd0a5a4aea95ec357190a19dc82886670d2e1b2435b86032577114c24d926ca55f31c452dccb109b64aba3f6ca2714b61a343f64d318fda029c6984c0f8b8a17742e6858b0ada303a2c0c6910cc64abc36f86330fce323457a823d0b014ae61cc8454a56f14cc90a52af8d2220d43eb883d193549b6957926d193547fe3b69003a006207c31a91fea00308f42ea900123fa4ad631591eea567016405e52b18412071a957c4f317f94ab62998c76a5570c9c463832d02c5298e11e823b14c54aa633a85750cb14a9e11e823b14c94a962998c86a543194c32492a0a54741341a582cf05194a8613085c2a53f0d7c1a6529d846e2ad294dc2f106ee0d2294cd18d212a443a94bc6650d2e0bc43398658a37746ec1465295918e0c9c1948162a5270bc41a852918cc2)) (q (ReplayFast.packedGroup 6 0x1b1632f9189105a1f4434c875f06ae2dbc659823d0d8a311c29685558aaa063c5dc8e308aab41341398af8845b054411680b381662bda116c65715e502ce0a891890cbe1a643af81a906ae413413980b315f22daa059c1a906ae4134139834b06be054432f9189212a1b7c3df852721fa02cc5b681db0a6204bc61783b50d7e18a427240b382a246241ab91bb03520d2c8268273254643f411684d706be202429380b306f24a2c225891d0a62155287ec65f16de428611e8ffea12b05446294a0f941e12f2713c5d5196b197c8b14c8da4920a7a642c23d21fa138c1814c2d84e60a6a5aeccbd194a2c143628c3894a313c44e147c58f8a13920a8d27b02a20b8c6168cb50d1e2f645ae866314a24042616c151185a3212362c68f0d8931162ec903e985b49ec0a88a2706be30b2618c35700664892616cbc30d1e197c8084b65816e1bf20a8d27b02a12b160c781da8aab0a7c84a86c082a305441718ac50aaa31dc6488c29185a198c6568b64985b0d5c6588c8c95f308f414d4683865a1a0a362c44324d5155656281510fda389c8508af90a66197c1ab8c45105e20fc90a8c2d096e155481c820d0b8a324c36289c895f32be46188c9b088649e462a50a182a22b143f6865f22ae12dc6124e2786ae1fb45e68bc1188a2f22621c5330cc220bc621883f2141311632f882f105a20fc3e887f90a6615a43608c450d75310e299882f105a20fc3e887f90d82452c2fe835f188531ee09b891698cb176430c4bb9887a197c34c875f0542029441987ef21fa0eac9749156958b2b14171815119220b8c95687ed169e198c7134ac59772063c0a88ac50cbe1fb463d8c651c4f1b9c7134c7b8cbe1fb463d8533105e20b441f87d1237131ee32f852d0fda20bc41f8e270cbe1fb441981d90fde497c63d823d054243f48d59157014a0eac21e92e8958b2b1457c8b570cbe326c94091dd8ce60cb42e286869c4f29443604ac59c4e197c5dc818f02a21fb456287ed105a1f44417878323ba47f4284862914a21afa8fec82f0f064af44e051dda57a2c42562cac50cbe20bc416883f0fa22f048dcc5090c521aea898cb7314122242713c65f02a22f343f6882f0f060e0c10689cc977305441ab8665177131962998aee8b0308f42c04bb985e219cc9294b118a662702562c53317810a7e2b485fc82a3054429381a906ae2bcc32b92a3209a00845b692730a8e037c06081dc839b1a5c89892a282a30a7c29381a905c60d5c713865709ba4a8c01083d3251205449398547162249c20a8c3570352389c32b852706960d7c8268273053e0b8c28f843d039a05445dc8ac509ce2fe25dcc5270352147c21e90f8958b31a494c8c6482a305445a9429f853e149c0d482e306ae2bcc324865709ba4a8c8268ac50042135c0ed83d516da49cc96e8547065a12a4191817b08652db629381a924ca147a579c52703520d5c803852124e649b2562c5270352477214fc29f05c62bcc56292891c4e2c4414f83570352195c1a5904d059e09cc95180290a4e02cc8dd86490cc60b8c5b690e1097e0cb42258687123a121c2f58531014a2ee4663868d11612ee6347882f107e322c90a8c9096db06a41ab8e270cae413426b82732376192426e86530cc6149c17180ef17722f9428f91b9087a054480b868f0c6a15ac2c08237156d2c4632486a5161b0cb4342429f86ae06a471386570696413416792890c92149c059835f04e64a8c01491bb158a2db487084bf065a112c3438685123a17142f586a50a6249c424383ab014a0a7c331905716222c3433786bea0af1a3c947429f847a47f414f875f0fe12db60d483571c4e195c826827323762b1433185271772147c21e905702a12b1656282e3169d2b161ab81a90a4e4a241788673065a46ec951904d06961a140148273059e0de435280b3097e03cc2258487014a2b145b6865f11614a269448e2783520d5c7139007089649cc2a351efa3de3c9a46fc8df0c394bae96d837e928b251430e52e98962120a8b0c8330ad24582973c13713214b963c282fea3bb0d5c8ee92a2a5c712942a044c7894e46d422b44bf897e131a970d0970bf5329e03a8ca688c7110c23152538d2e4a8c826803324a54b7e1d1824ca4a700dc270822aa07f197c9294e838d1e198481f8e829b9b076c6e681dca59b4b345f752dda06e0772967d2cf17ed4b6e3728786a44704bc9114b2d89de2cb2969c619101a4b4c40552d9894a114a96bc49b08a54b5684e879aa5a71ffc7f88c6aa5a319848b152cf89de270a966c4f513614a260d4852706ae4a22965c05d03bd4b268c5858aa58f0cb434352c586120d22961c5c52583198c8b152bf8d1e458a8eec02100664772944c65709be4a8c01091dca3af17148b142e385c649ec16f4cc1968e3f9c5b043d181be151a171c3d1035249841e882e319814626346868f19990b8e1ab81a924e60bc4826834b059e151c06f82e2a0cf12942284cc18352149c944851e961f1a3c41743d187a22d541e8883d969a13a459d43d187a220f463e8c531932136c3318b0f231220d43eb8c2f0886475c64e4b0f98723304952900a957b2c3c178834b06be419c31582fd046e2af241ec83d18ea4aae2748c48a1f71a942c94c0f843e43ea41ec3d1107a13a4607522f8462163a611c56d0b1d306e22e861a981f0bc43488663106a) (q (ReplayFast.packedGroup 6 0x431a08bd1f5022e01c4037818923d2217208bc117124224a448984eb23d947d6013801b029a248448984e923ea24a295ec07100de062a95ac35706950cee175833aa55b01cc03886550c8e0c8a915c07500e601c433a92530caa0c9a907c5df18050b46168822b23a144f62db8ba69f3f12447cf4c31817630c2563c529158d425e303913c9a8b080c6a24dfd81f237f257ac52715e94076302922a973f1a345cf4bab8d1a2eaa722c697212d2c3633986c3161937d634a8e45203a41440234b9382d62e4a242c069241d120e24286b109051036206804300f9055e0b68f9f080241140ab8015000a37d23b2c76522854aae16d82d901e54a6609c9142a51f01841e75289850e0d32943d2e507014a0615d82d90525023e02b808ea4f70d846194d85813a028c244402586ae027c05080e101c6361401252798206030293ac6550c8e0c82939d0cd0dd549c62da8658a4db0d6c6fc526b89b61392932c20306f5494e33a85bea4933c240fd81dca45715c411f858ca44b04840ef522383c2077408e89baa3d700e40d2924ca0cb0d84832898c9ec70c4432c4e8184f20a6a735cf631d0247ac73551ff85d646ea5d5c6930d1e2eaa5cfc6910d262e7a8fec09f014241328f1c6a903c12dee0518b7aa3770d8419d51b99b86147a57ac1a715e92c6635b8b1903b946b62a3851ea2d707e40b1515180c6162a68ac0491a2944860fd90729c5300cc7144b87927607740f0809f212e04748908061008e2dee1cc803896ef2ddc5bd84ed170d2dde2748b76a23b11542b783990b2143f60889108a1530b3c1494b6b96d62b2284bc03700661a5483990a901de42568678046a1270e94227505fa54a31f21d4c6570caa0ea2800c66322390e061b0838097d7149c26f81a717d6419c2904beb8a4e2fac28e8451034e410a7f3c675171619627b3c2eb06712dde2798b769d0708dc4c64e4f977e0d845c44be197160c7a5b5cb1b04f22daa56ccadd09d22b625c5c2f317c12c1602e8b8a95bf2b7c58284e715d538de100818a9c4f05740c24be185ea00e2267c49f099d2e9e16a82648d771aec360866f174e0d845f04d2982f234a2666c0bb22f532f63318e4e96232c444e149a193424b32659c06d1ecd32c6030814c98e3080418e4c438ce6310a628c52b2479311608f81210cb1310e17a831e986314b46f44beb8a4e146a5b6d16b0ed92cc61b0910e960712d481c4af589be14722e0c5c11019289e3368c9692df12ec25b8bea86e30dbc1b8491d98aa300427789cc89831374228402b960602cc29584c115ea00ac64c8c71098a45f42ad86a516be15242528481075640045a944c1944e247457b8b03016614ac36186730d0a0cb42608ac712dd13062608ae4923b00ac48e4b0385e22c0a48ec68f123a31145984a278d1e389a48ec2f10166131448e91890cbe14ac1ab8c7d0992314c36f87bf22fa156c352853116be152495b84a5031e120491181da923b0d5c0d4904d2546310c145891c80570d5c17891bb01661b0c3398a270d021a141bc83770b8a0cb4658802b16da3142015c65f00564a04618402b8a5600ac1718562996302cc2958ac6990b13142ad4c71a4563142622c65f2502175c5ff4c4381660d5c939855a98632cac277897a96db2db44e4496f92de13bc56d4b6d89de2ff2598cb6d16610ea61d4921a985b0bc461880b30d8e0d5c502836d07160b14194828d212600840a68df8982719d42dd4bb98d1a1a3c6384ab1876a2ac252fc23d14bd2db62eb8cb496c708e46224b5f86ae068c9394b5da3c61af23dcca090f712be63388af896070d5c0d4834b06ee0de448e4af98d862bce2f5868089831a4457986710982313a579c69101661b0c65a85c50d012b1e361917c957b20fc35e491d86ae46ec05981a92546416c01480f3089614ec48e4ab187662fb2264c4db18a513062e38cb485c7132426080f282a3425c7fb40b3816605441718a6ba4ce313244dd0ab06fd0546178815090371a3c82f4581a56a15f22aac57311351426194838a82a305442848555160608f40598cbf0cd647fc2ed8ab08aab14240a880b30b0215a42aa45818d1e197c6318b070dbe41743f38c848aab19ac1428a9c82a314245af8509158e05442aa866b157a29aa2aac50916c50546284815116c11426059881b0b020d5c2aa853315e619ac348865f047a1afc36f883506be41743eb834b05fa063c31b8508957b15a455e481b82a23f9c59d45818166155440d92ab01660d5c0d4904d04e61604579c4e915c5160611e852703521a3432f83570b021b7c31a87e722a1206e2aa8b4b01660d5c0d4904d04e60d2c1af85270d1a197c419881b0ff614c45a991ad1c6d2af62ed92868aab02cc274865d15da31c45a49275250102ce059815105c6323a059c2f1016508b60d18c12816705441168b0516c208f465e90950cbe46241ab80b3194a2d7434c882d0a5a1d7c3e885548167054405946c5985a2812116c15115ee0bc40a8865f2312425441687d10d321dac417883f045a0d5c3628ccd16d632bc299914b031e2af2362c1512312425411683570d8a2be45798c4318692bce0a89095045a1b1432f9189105a1f44579818f229631f2579c151212a08b4362918915e52be632f8cb11d0608f45ad4af38cbe0d5c826827306960d7c2968c7d0a661afc315858116a9) (ReplayFast.packedGroup 6 0x3fea5aec6030b152a8e1aa82a7059241340fd80f28bb7176c9984a958916121c1d5843d2079298e1aa8a6305124a32531c039035e493251dc2bb138b041405f42ef86c22d741c0413185de04c417f48158cba17348b144698cce2a521d6cb47076a2ce212cd0d10b75012e10b826704b100664e29341025e00640c681850096138c23488150d461ab42ae82010ac601c4333863f0c7619941868b4f16aa22fc2768b2b269a3fd41d68b510596170a40ac04b08d220542748b4c902b19942348b548b0308ec4fb4469809604e4271934108d227bc2c08a3a88d3012c27193410cce199423484e9154a323c2c0c23b0b0511a6357812f0d5a0784052804b09c64d0433386a30b0220543a18563096211a402584e32682196c11d905715451d0e3a18a9c902b1abc35681e10cce422c40a8a631901205635686670d46199461485628b031abc35681e1014a199c35186650b02158c40a8c29a2fa11e42fb8e34902b1ab435185630962199c2c184699852187440a84688b03199c3328c810b02321a54ac2b104890a1631a82fc80974d040258b3b0cce3134332858118a500664e2816526821ab4351801909c60a1454a8e1f1c6a05fc83b8d830ac6394c0aa81e70aa6435439c933b1a092a569a089c50032138c14281650d5a1a8c488842d085e3834719856302fe154c6bb815503ce2d3486a81390e723412488c6670cca17da142c6ad0d4619946e28db3085a41dc2b190be80330064025c6671522313411d8b3a8033012c4e28165268200641428dd91b9205fc6b6811102aa1c64390909d0f9e244471f8d1b008a070c09f491187ea10bc27d85531ba50a164e2816526821f7c1fa89111c3e05fc6c1811102aa1c643908791213a2f8c3e784fb0aa6394c83b84251c6a39041c7828507bd24463ef866700aa092410a87ab051e27140b283f5085a24440bf8e0d1c2a383c2a9849109f6472448ad0c30f8d244648889151896154c7198e3b1afa01341c7811119fa055200cc6670cca36b46e28da302fe1eac02a8d691b7609240348111042a087c6d48099051e36d485f842d1b660134972838f0031012e9a086ad0d46152c2b1804b152a37143d58da2952b042c4e281652082111c71f808d1b92346c01d817f01f2070c8578d6c80971ab435185630a9627149a086670cca012c54a90411c7e17dc0b28e1f1a7205fc07c81c3215e360a820c9c502ca4d041fa842f09f6387c3e3817f219205546c14a958cce19946e2842f0bed27169a086ad0d4619b40b5817502ee271427884f71b5a35a46e28ce11b0204246d18091152a10bc2b14a958cce317454a823b167d27160bb8175025e410435686af138a0782820d355268927164c78ce08cdb199433689ca8b07160c3f8876b252a4102336c97b138a19b411d93410b01271633389c49a3f347c96e53558cca13c409b813514154d4e2a584d2a6a3430c3c7534f88f238929a6c41d084638d270ec0fb25ba117470e534b8ace3df29a4c0ff081928ee3338a3b169d4d1e3338b7ea68b19945a389bd026628ca9a1ca33026e282a51dc13914754d06333866526822a942ea8a9ea683199c33285df0bb2323a99fc4f1138919b63328969152213c455242858cca138c026838f07761b846298a910ace19b4142533d8d5a1a8c265856292430134490533b969a04e46254b119622273219fc675064d09e61758279067d4ce608e8e6ca66f1a4c8085335988a00e2999c289069d031602c80c4a66308ec2c0532f8d221b7a996c6050b194cae4a2858285db0bb417f5329806e00bc014802106ae4a32857c11103ce42ba93cc5230a5606ca8fdc05124f13dfe02d9036998742541cc804692f31984331897895773dfc55d8cc29f13180c2c94f7f8386330a767c1c3037a3b3a792c2c304b5210604c80971f111b9e021839108be47ec07b807e8d7b1a3c35e87fb0bf6224c31086e68d7b2104419861f0d793c662ea90569dc73ac4769cf19037e3c92661cee3037a3b4a55dc1c11efd2ade55b8cc31572171c55d5327957229bc11e8a64a64b08dc11c8b66956f177c2ea85cd156d330e2ec85d119854c8e020807ca64309941878228a63f04540ce531d86b6077298dc4a50a2e46f298cc4a523794c5e28181b29ebf07a47af5315883a0faa989c03d00f94c4606d80ef09a134c624d8d30a61f026404b8ed099a3079c6689108a61b085c12b530b8f2e1bfa984c0550492090c983c6050b1534160808d04a60b15b42f3858c85030424140516b824645aa981c05302994c06251839f049938ae212808c802f38ac1ee8011002e20aa8f2d1e5221d400e165827b2045168e2d191370b2135761fe8d5c8e270e6483345818e26189c2c04713a00619ea125c0630e26092a97fc26104854bf6329851d0a420e9c83352fb8a6e067486687dc8feb1fd44205103a21e440c6cc5219a43217ea97cc06316f541b6237906ca5ef1b0c34051618cbe458297ac071249a048c01c52f3850e02ca978c391009e1b5a00ccbe300314bbe34484d4a4e700fc08981bd01fa0674939807c8817116c20552ed83ea43f2974c49923914b9624891c88233042c037820302314b7624a839307b54b3620e8d26a3eb044c0f2819c9b23104422f8d90a3db153c0f586caa3d3048c736470f807e1c3a494c1f502b524861c783f91227138c1db485d8922)))) (q (q (ReplayFast.packedGroup 6 0x8963988789070502260778d111a1a061c182830f044a4b841d19357011108960c381651d523ab41928ebb1d2a1c845f182251d8212642a791c90ab62a72112c30506120c9407681fd0ea208948e8475183fa3aac75b8eb306a20cd45394325a35a1d4472f8f15064920ae3908be307c11d463a8882b04c2054c044475181b603b413280210da23ad41948280864b03b472f8325225a3abc9a28ea91d6a0c243a84325864a3b0c415c5a91d891d466598eac864b3ad418683091d520c9475643df81da09942d48ec3227a3aec2ca81e3080625a40af8ea902b21c848228be30dde0f7c75283e100123ae424880811d7e41dc72f45c99cbe078c10e8eaf008217243a88eb703fe07ec7568ea921ae03f489d807a8ea33ab41128eb305820d7c72f821d0b920264757804100ce078c07e90910ea2414c7608ec304020c947544751893218e475d45c99d5e09b48298ec2840b3ab40b78ea91d6a4cec78a8e5f1d5a05bc75481f91d56025c0eb816501b61b4402a8eaf00ae078c16182170b923b0c6be82690ea220ac10289f3184627d23a8cf151cbe059406d86d11d5a05bc75481f91d560b0c2e48ec3004603bc2ca8597049a3aea2e4c1791cbe05943a88eb90122109c2178ebb1d7e04042e44f1582f23ab2659c3251d86414c76243259cbe03f475b81e301ce03846888d0d1d8a3c541368eaf1d6a087489b9361061e0c142ca85b11d7619642038cb31d8207f475590d7064a44fc39090451d722f8c37790bd00fa137c004819707ba3afc24a90dc9e2b397c07e81e326c63abc020807b0dd2432478a53639d8a397c07e8eb726c23aec2038cb301063b0437481fd21920c94755536181da16dc8964cb381fa078c06d80ed080e126465982c11d664d7615182e09c1745cc75b474f880e09ac2cb8e0a8113042416382650e9e1b4404481868e9f3aa408482c700ae3ad49ae874f02120244218935f8b6e3b129aec0571d72165475681091d86103c0b7935d0122109475d8e95208e3a929aec1090e9d429e1c983dca0834104268400f83e601a400790f121a64444009825c801f003400790a6a61b099c986535b8e7e01fa9acc30b1d694d5e21385ad21660fb29a3c01d0146035c19b8ebd1d8602342178ebf084e4cdc75d50f380de042407950df9d663fee15182de9e4b06ec0d84be181320b04878411982323c924b5c2bf21e63aca08ccd111a1a2f8475f8ffb1d6e0c4c18c896b1d76046416b8ec492d70e8c4b54be182fe01c4248848f1d763af476280a3073e4c0441393470cea16dc0428be09e4b12346888d0d1cbe06341868311060e0c2c7588eb71e4a3fec1358ebf1d86124475d8ec50b4e4b7a792ce5f02ca032c2468d111a1a0634188830706163adc7fd8ebf0922105c75d808325be1ba42ca8f249ff704340af807102ca032c2468d111a1a3fec72f818d061a0c441838eb126ae3aec96f83a30b2a342420e84231d723b0c86f826b0dd23c968478f24a6af123424a93559d7a3b1405182cb01e54d361cf896aa68f1234051849109263aec7608ec5073e41240438d64a68b099c75a933b861a3ac285ec39d217946b68d68eb4a0e341c410953379bbe43dc75c8101091e3574998c7bb21da4b9298cd0ed25b9470e1ee85971d85089e112821d1d7e124403682951d5a0404140835905761a9435881e1044e3a1e1c28eb4844f08947598099044e08540198eb706920e2c8e182c103622dcc7438eaaa5c300dc130824c8233126408c8ec0a393472483b8eb8a58f10bc048528781fe01fa8e1c1f3235b0c3475451ab861a3ad28b9c3091d69453e210889899af026466b4d3188d634c208cc49509223af475f80a3023141062358eb89b73000c0078db8a07b3aa487787448dfb0d5c37e500fa2823aca7fdc17f1d6916961588b048b3f16942cf4f7b883e200a62ec4f109ee317278ecabb1e393c6e8e18bde9e2305d40b78f109e1b05c40bb81791e192efe5df8a1b02722c9278bcf171e9e117c75f4f1788c2116c75e4f1582da056259bc9a9026e2cda76fc6670e093a560f381589d0f43fc2e9474b81ee1d2a6a1c059029d281e030814e92bf450489b82ba925b11bc92b48f180ba4d1a46dd0c7090a230e00a83da917f22fc7d68fbf04ce3a5245fc8bf04d609a474348bf9f5609b4744481392be28bc09b8a068a8b151440980f28d0719cc34148a58212226602b808c8a1f0424048447188e2143c98c486f86c24cda19bc3370bbe2262435c13920c1071e10388350e62071a424c44325c2141a19bc3371259204e07280e10146027c8d64337914a0394018824d0b8a461433885c5258e204c76f88f1003a00b40a6809d013e075c424886f117e236c17588c310d6082c78d83371e2921be04e809f03ae1a4c6a18d0f1a9206fc43748bf813a027c00e802d029a075c4249061117d204e45285c5124a039401886a910253b7e45280e5006224b48248af9049939961a991fc9c77197c8d54e338c0e403a707c2eb250d36ee8b98f169b6b3b7c7bd81c11e4536ce1058ad49b0b180c8a783c51b09249617891fc914b24944524cfd8142027c178834e914b038c06b85c505ca46144524925924a171467e8e7a9b5339947334d7d9d5e15e475c4925913217644924d77837e084238bc0a1013e0d541a643e387c61c5c7cb4cfd81ca038c3084c298c06) (ReplayFast.packedGroup 6 0x3c13590f31cbd0f8e75e8f97066a0b421cecec50636048c75581ef23563ac40358097024e04940668d111a1a09fc1ce8491091e3aec75e85af26010e7676281231d5607bc04b80cd23563ac4035831b04fe00b4013800f091a03cc1ce8ec1036a3afa1cec493042d0c6e013802d001e03d412980f309423afa168ceb3051b0a4c8e6828c842f043475f40cd819a3b120adc2d102b503360878217094212ac25684a71d7e3aec7608ebd07fa0334754892905a3411c96e40cd819a34446868123024e0c6c18b8eb705a20e721a0ce091d51085e06682bd0066085c1498eb30582382a10bc02d057a009c0668035003e00cc6888d0d2436085c13285b124e1085e01a8333019a0af4087800f09be04ac22b8eab1d7a18542ca85b71d760f8c2a48ec0819b0af476286111d620afc75982bd00660a4c76284a71d7a12ac75d8393095a3b0401386f11d7e0afc75982c31d6e034c06780cd021e00d400f802d0666486c1a283411d5614147cb87270e5643b438e88911d7239dc75782170da6010472f8ddf07fa470a378cec5001e12844b5463983ee0c2c75b45d38846342229cc2f325424aa21cec2c11d65065e0f9806904a605b429c839d0dd21bb486190c92212005476286391d7612440cb8be10b2a403a1cec2531a2234342068eb9073a01f41fa840108323aec76185ad07dd14e60f98009000a01048848eaf0e4244dc5f18595032e4d7c75d440b9d6e07a4756425b8dd636c421184291d6e3aec75c82c3071e096c759821b1cde043c205848585963b12205c25b1d6636c475b86ef0e761ba43a6800f1b4e371c1be82951d5a093c2e9817903d20ccc7558f25041d096e162825a87bf0bd40938f62864b12ac00782cb21e6007419b828f1d85087e756810d001e01bc9a38ec5040b0b2c89441e381fa05e403e4017890a0f6a007c1e31cbe003c1fa80171d7e036c44c84091d71078e0078017082e3afa044c40d1d71003e00b8ebf001e124c76082011d523ab40fe90d704a6154c0b78da519a1003e00b8ebf03c6343c756800f1d6e07fc0fd82031d52435c760855102de442439087cf0fc613fc27d8539252219ac55e400f802e3afc129821f001e3ab40448eb100d6078c161827f0e760c9475482011d8215446d2821304020814760432581123ac403580171d7e094c00781e3058643c4888825d002605bc863400f802e3afc12980891d62025c0668eab03f207ec754800f1d6d094e0808eac843f16543a38ebb002e3afc1298e5f1d5a0c9421384211d863ae42a983df0e8e3aec98080171d7e0224758806b03c603b475e8f17072212f43dd87b70f261e9420582bf1d5e3acc10f82a305190c963a38ebb01de0fc2129c6f101123ac4161825306491bc62ca87471d76022475880ef1e2a205475c8d9f1d8609ac378800313e5205678a80171d7e0224758806b03c6103437490c90f4a025c0068eab221207e475443df81360f7a3a3c815002e3afc3a38ea91d5a080476085510ab60ff45fb4815802e3afc24887471d5207e4755809703c60224758806b1d5a04040ff8eb7058643c487680ef01da0fd41f087898b2a184e3098ec48e8f3ab400b8ebf07fa1244687855302de200c3908be30f9e0f8440a84fe802f022475880db002e397c75687891d861d1c1348eb51d5e111c6c089f51d521e8e3cf904510051d1e75687a30e421d1c754880382de3a523a3c0171cbe3ad43a387891d86022475880db03fe36040bf8eb71d5e1b4416182170046200c12b47478e8e1e8e5f187a313eb1e2476180171cbe022475883f5084a10ac75d8eb90b2e3a92401c5950b2e406c75d47a3802e397c06d808d0046007c22387891d8641dc6be8eb901ce03849888c29081e2a0a3c4c0171cbe344468683f3885e03bc06d80ed05c2369c26a83f32621005e00b8eb71b623ad200bc0171d86022475881e301da0b0c3c48ea903f208047558ec11d5a025c07e8f150fc2200c39a87a290070224758806b03c6449c3d28ebd09323b1475d8423073e200a3f0c37d1b4d1e8e2a782128f133c540f1815901123ac407780ed0e3e1b743c482671d5e371c1518eb31d4616548118ec48f13022475880ed19c61e8c7578eb304b70a8c6e34017802e06b607e8eac802f096c0448eb104d6078c0d68ebb0b2e101c00b82c3064b3adc3c483252146020a0d6cf1503591e260ff90ee835b06b475e809b04b61bc60448eb104d61e24760841b01061ba437690c91f320c9475b41ad81123ac4135878904b6209c1fa841d1e2a3ae404180430dd21bac37881b90f221f8476289f3057e3acc0d6860e93e73c540448eb100d6078c84880971d5607e481e41ad8b2a107475c83f524ae414422c84c508da2aac0d6821f1afa179493383bc835b140c0f180ed05260a3419981ad1d5614740d08657022a47340ff8ea8845708ac149425b81123ac413580ef01b6032c3c48ec1092e3af412d83f50826410212dc0cb0f123b0424c8ebb04b61ba478a80828f13022475881e30402080c75489f51d6d096e84780d301123ac43c4859504b51e2606580891d62078c4f98eb70f123b041008ea913eb3d2475649f384063b043c4c49707bf4c0475e432583c607fc0fd8ea921ae4422044d1ab1d8a0c9404483df0ea33aa42e4c16f1d59022606d80210b92022436845c99d5a397c754816d0b91)) (q (ReplayFast.packedGroup 6 0x3ac416385ad063506561ff8ebf019a01d40078255032a123c9aa419584b6065475982bf0132022472f83ff1d7e094c10f80670b3d096e75a8d6f081509562e480cc832b022472f819504ce1bc20cac0cd00ea003c0ca85c90e01065675a83ff1d7e094c0668075043e06b476180891cbe019c0078eb301320afc2ab86dd090a0654079848d09521c247608639236e3aa20cac8a10b4e3b12066c1ad04da03320c8c42906d103360668ebb043e003c75f83151d7a065475980a10e024344758839d00e23aa40448e5f04b60644161825484b7079c75641959d76087c0448e5f1d7e0c5475e81950f421b7412d8ea31d61096e06681ad1d86003c12d8ec4862b3afc1a08314873b003c8d487008683033400780a321a23ac475d821f1d8a0d045f28eb2868312440448e5f04a6019c75a83851d6e102c0dacbe122223a8a066cebb01e20334172848d043e06b40448e5f06823ac475680fd1d8a12b425381b51d823af4876809b1f3209567438eb6836b022472f81b5094e095475f434192961ad435881ad043e1234761895f05a23afc75680891cbe03f435a86b1000e003c130839d1bee3ae42148475099a49e493083cd0b0e4a02168c0891cbe0b4475640cd81e20d0417080f10112397c20c82e505520acc7598eaf04ce3ac475a83851d5a033475b441981e20b946888d0d08310d0610f8ebb0112397c6888d0d07fe3afc7628d7904ee129c75e819517c61bcc1a080411d5e0acc20cc3891d690ffe0d6826c86831004943431584ee3b12136c1b51d89087e2ca860b1d8906b60448e5f066e087c2ca826d062a3ac42369137035a3abc02083411d76101c762807f094e1ba475e90c325b90d0616380890636397a18ac21f066e003c2cb8ec51d7608a61658ca6843f022472f821f00e63ac41358229113d012e025804126b508a675a821f045203a45ed42298b8a48aa10fc21f1d89089e1148264835b02240d6421f866e022472f800f024a0b2c75f80f304a6123425584a71d763af40ca87a10dba089c1368e1100823abc89b821f1d6109b60448e5f04d609b475891371d5d089e0078337024a3afc0448e5f094e3af42558ebb032a2f8c37987a10dba12b4760848d0832094c10f8eb10b6a089c8d590ef00f9089e0448e5f000e344468680050086010475c8eaf043a42f418a8340843f02243a78e5e811302242ca810907fd022608480891d76087c76182271d62165c1ffc0891d763b1410f8ec3066e3ab4037800f024a0b2c36a82e51d7e03cc75e837d04a612441ff84ad07263b041ee81eb0aa21e7c876873b0f76084c25e816521ee0b5602b86d0844f022475d8ec5043e3b0c19b806f001e0b545d3810901e6128411382e08e3b01545be46f19d5e0b149ae40178922079c0b783fd002e004446d401782de0ff400b4325884e16b485983f0843f3ab49a38ec5043e3afc756800f064a1b5475d93371d791b5625382cb21e5005e0f380168c2712441fb8cd486370c6c2e4c4ab1d890c6e18d800f2345166600784a9058e0c6c8d1446d801e0c6c86840cd9d6a0b0404c839d01fa0c340cb8ea91d7e42c4086800f091a43440668ec4873b05b48d6431b9d5a043475f82d19d6a065e1868309061e0c1475481971d6d096e16a85a9234508161cb8f7a836b3b0c2508d111a1a0434165860f040a13440da8eb5021a369c90f8388840b16a4758821f1cbe16541fa84291d72010c75a8db11d5a3adc07e81e305861ba412d908f261a3aba0dac4d10a5213520abc1eb224d0496086820480cb3ab472f816d024a01d475d84951d7a032c06980731d623ad407480d9091a344468683871d5e0b8403282b319ee156423684d2824b033400782cb03690336003802f003a00c405183371d7a3b0c24a8ebb0b4e108c8e24007806a001c75d82d11d5603342468499092a3b0475e851708ad033618d8ec1090a0e741688eab000e3aec0928ea9019a043c00f8027005a003c2cc8ebf1d5a079c0ab8e5f21e6042425286d11d7a059404d90c68b4302642cfd0891d450e76013802d001e03d412980f3093e3afa18dcec5024a3aa40fa80cd021e0b2c18d90d305a23aac01a80330132026c7598ebd094e0a4c0d7845685a33b140928ea903da025c0038ebb019a043c013802d001e0b2c18d82d101e643cc0868e5f1d5a3afc0b6885c85a33b140928ea903da025c0038ebb00d2033424684a70942344c75e8ebf17c60e4c1fe83da84ab065475e4007824a3aa4066810f000e123425484a3093a3b0475e8ebf03ea026c12990d2800f00d482480071d6200cc16382d0800f022472f859f208a1bbc38f86dd000e032c1ce4089864a3b12003c3f5024a0334003826b1d86108c20f90ef01123afa003c07f000e09522cfc59f01a20e722cfc1251d52043c2e4910887c709ac6dc86d4873b12140928ea9019a043c01a8027005a003c6888d0d01e60a0c87980f51d7e397c756816d03ce44248639045012e000c3778eab00fa04a409583f50832168476142d19d8a16dc1324125890a04920d6c1ad1cbd049609281a1a6b23ada092c1231d560494087803306be3b141ce8729034212b425383e31d8106861ce87291d8a0c6c0918eab06be46ac7588127024a00b40198d111a1a184c2ca85af0b3e3aec76186d305a207bc066810f006a0cd466b81a1092a140c22b8ebc8da7) (q (ReplayFast.packedGroup 6 0x176446f4b2d92f63a1c5968b3e9d0f13d45954e7d8cbe415a4a9c4eb09ce254a73bc65d242d39be2f4920c9cc715b412a4e5f82de398a1bdc2d706f52ece80e92c892fb25f439c49bd80c62eca4bed0d513c90e761ce89b3027225f203fc3f500fd261608592c692c7258c9a1813502662d1a4b1c9bd12c604e44c24e2386c21a3441686bf220a18ac8dd4b1d8cc2198c58e42d38caa0b4a708c2eb047647ba705c6610cc6299a704c65505ea4b226fbc2c305823ec21c0c1bd070136e622e874a9a030794680455785ea155a3f1c1e50fc51cae021872a97d712641f040178202005a019c03317d52e1e34b8b869b63125490049f5821a27d2593c6c7164d142e196850a8dab028c36a4d7b821a35ea6d2c09d21d1367607b93129b33126c8364d81894e2f926bec16b25d900c60de91f4804b00c40124d79812a4c3a6bbc1f9211935be322864d0c1616fc255869520a2448c0234d13a0ea04743508ddd0d3e24ec04f8035212a07841648e22820f041c9a74d11a1ce17da35dd2070d750bde17b928a927f1a4449f4b9382222e4a687c35723d518be330862e97d7007c5f54b878d422e1a012c01d0049289e3358a269a1b14a48be43eb904e0fac2434d098cba198c5ad422180be0882680c0f91aed33de13282bd218d1ee624b845b0aa222443dc882899c714a42b186a509010fb691483ec86d3126c1b44cd780e2027c0fc8ff499ab145c81d49df82de277a668c6491e553336666840507fa0fe474d4ccd999a10442048ea0999b3f7c20b8e98999714a430184c5078a1202659c0b3194f181c8064c7b8876339c21c4c1186b61422605d1410691238e2b691d911c616e2117c261045d2f862e292f697b72c340b142998d8e14ac83f8298965343d433d4ac5825e2b12593c52b0ab92af63038e589507199c8fc4a738bd6262a528c5e7230928962928603089a0f0c24449f5894213524f9c0a71ffa0a824a2c945233526e64d092cf18951fd63c188308b3b443c3fa859c86030bac1804947a4ee251a4dac52b0ac5260693b8d9892d708ec93b885a85a70c8419182d3044d257e7c98f6b02da3a224a5cfb1066a3eca0a8c44302a217ea494c65d22c9237e11d857c8fdf01241db930b015515f633188330d321fbc3b5857c91b708f43f587e50afb0a142be48a18cc631ea44fc2010a8d21760f38210902b05d4682481382ea33ba3f1c17324e51f3e1e28f888f430e8c8244789806600dc5db8c2907a51d9659383b516511d464098751026a04e44c04751937204cc5a1474f8916149422b84828e9b1b1c8cf471d85461c72065c4fb0f8e1f2c861873907b6034406582108e8f12642a783db122a13ea3a2c4970a9e14da395c4110e3f47b488581e28e1305d4682909f19dd1bc6089870e8dbb125c87146d381de44aa31cc1dd00b2076a2bdc6df0c5a15ea2e4c11d036516d602c80be808339f4020459f896a237a206c23b081a0c0a2ccc4b70c2d0e9e1d384548aff198c8084557a4c228141b6812322820c9a285c6730d0d135e0af82f1241112161da857a88eb1a9c245446d840e04cc3b2441986ba076a206d1790afd102e975861887ff12c42ad43e389ae0cfa1cec39d145604cc59e439d826a04dc5014315862a13c427b8c4a8683126c2378452862b0c54643431b898a40b218ac4eb18a50c461a9838a85a31ad41c542a593960a9452889b4854b13a44d842998d8e0d6c1c5426d8886429428541ad80e606b212dc299088a0bf212ac6050b21094e08a8cca848f0eac21e8c30843f08ec55a42178406151a0dac607016506863488661256d065e3038ccc82331a348b140cd88e64ae2044c6a723c501960808d9c808330446054013820a0a9c883400f88e644d2003c2471d6a046475480891cbe3ab40b680cd01ea065c757804100260b0c75b8385057e3acc0328007001e0b7c1528a251d560d1488991cb20e5065e00982c31d6e0e1415f90de80cb004c0448e5f043e3ac416182bf04ce3adc7598eaf1d6a0e147fd40138026019475d80d102323aa406680f501be037406b80891cbe065c75881b5091e3b1475e839f1d5a05b43a286d31a023b0a0cbc0cd042e019475d80891cbe124c7608ec50b6e1662032c1191d52022424884991d7e3b140328ec08027065c75891730025065e0cb81a102323aa406680f50112397c75681e70e89068608c8ea9019a03d406f80dd01ae022472f80670da6099c7618eaf021a3afc756816d03ce06843d286e904a6001486341a182323aa475681e70112397c0b681a084a7033407a80891cbe105c03e40138026091e758821f85a206d610b80cc835b087485e401382323aa475b81f3019a03d406f80891cbe019c0cb9205070e09ac7578ec3021a3afc0d087a521e2431c3749111000a004c206807d04ba3ae420085951b3e3aea0d0c0cd021a3afc08c8ea901ea022472f8099001a3acc8848247208a3ae4377840c832f1d4408cc1a1019a065c75d8007001e058c08c816501be03748d58eb10f12033407a80891cbe0b0c1c38eaf1d5a07a40868ebf0802019c6fb83e31d723b0c12381b51d65065e0668217000e003c0b18119019a03d406f80891cbe344468684171d8a3ab40c6819706160c441838eb11d6e4b7c16181e90b2a169c1f18ec2832b0fd4413419189360642066c0891cbe06b476180cd032a) (ReplayFast.packedGroup 6 0x51c003807300de1c6a42cd1a9127601cc0388853a096190c31d8aca908306ec07380d900e601bc013801b24f214a405f871b000d0c6e00d80270376051c8d4893b01ce0364039806f0cce181482591a724f214a405f831b000d1c6e77182671b5100a600d86f723520ca40138f831276039c01482311bf60924302904b24f2498438d884111ce13c446a48419056232427888b890571a4c8b6471b90a6213c42c86931d5d1bde8d4807300e24af437b8231063a0db438d886310a621942ef8b6d109d1c6e95e81bb0e0b006c038806f004e051c73546f7837601bc03988bf0b8a4af48d48071004e006c18e836d028e39ac4318853109e21948d3906a863736a47698267063518de24883da8c5f140c0ce46138ce64bda2fcc7eb0fca0a1442d45b986ba181462845b183d608422c2c061259515ce32f922085ff18bc17f86310c6e40ba289c5ed21f617b434086470b1d08762b8821d0b190c96029808c863736ec6da81c3037a3b32132c28120920c948c2849d09520992187cef903863e72180c75f1d010bd617a85d51c5d0bd66f68e2f0bb22a12152c3d3079e180c906400980121f7a13ec46100920fdc1c7861326a20ee2132c55b217d07be04a809b1db1060628984a52125056e1aa834882872a342ec8c3c815b0c541524009a26e02b4004412d89c61d1a090c4e3009a0eea056c21d0eb6015405641038d2a1964057c4df015d034e2958418815f137401c40098012087402a82490ada4c22056c21d2135021e303831a80131c8c10e875b043a015412182b1043a01bc21680af066e1c148c5810f00aa108413282630b120f041e281030b6216540ad816520ee0fd476f8009025a0604184812101a607bc04380ac825b002410e842d015e0cdc3828055084209941e085b10cea056c83b8edf1c323a8c0c340ad9e9a3d3c24a85728013015410e806f20ee10b4057833702b619d421082650e0a0f048c58b8b04860a541318589078a040c2d8850b02ca0fd476f82310242050c0048ea305e9002680085950c9e1a5c345901f165e1bdc13e812d025e002425b86990ed60c042ef8a9c801321f434a8c250b0a056438c8721061e20645f18009015a34ac5f58d368b0b26646b3412182421a7c5c38ddc8ae720ac88443dd89d22a72069c15b20ee034c789430f8e4243545f1873907ba36dc6958d95037e3412132c21d1cf609220adc42d015e0cdc10e805500de09240ae918a81a710b40578337084241dc1fa821d00aa01bc0848723226e0b1c38d82b304ca16541248e7b052a0f041e2918b020605747bc8f771d961254853879b103237f47b4408781a601bc02a821d08420c3c3918841010e41dc1fa8111058e1c6c15982491cf60f0408181ef1f4a056c7d440d380de015410e8421061e1c8c420808720ee07bc2b980d302220fd410e82c70e360acc1248295078239ec70181031e02056c78240d3a0ee0c3c76d842100aa01bc7b08d7f1eee3b2c7b9871d022601b407c80d31eda2d1424a8f788ae71c8c0438264861f41dc18785731abe015476f821d00de09242c281208ae708745d38f56861f02bc19b907700aa3b7c10e806f0b7209242c283c1231604ac18786d11b7a03747f3912c861f087403780af066e0154124918b025204ac2c285b90ae641dc76f8dbd030e0c3c32c45b99dae15cc05783370842015476f821d00de16e41af85f90da2037406f912d19862e542d8812104912e5673d87048bf33b7c10e8249030e16142c483c51c12462c187812b0cb21a5495c80468b7315cc83b85b90612061c39145b9852a3dcc70182b11df915ce0578337043a015403781231d650996158871a8207099425390ce815f02bc89b810305eb015410e872304920f041638e790652061c0ae90430c21099605184a7089e382413241218782027c8c5812b1fcd040e33a842100aa39ec75885b90bf2181c2b983d481a708745bd82f51dbe09240c38585078a0c3c32c84df257102be83b8eb51d7602bc0b780d3020606047ea41039caa048417a821d00aa1b4406e8eb72259034e057811d021e3ad475d81e708420fd410e80552212435439c80d31f1a154c6828d0103763c0c08185b510830f1412440d3821e079c884872117c6040408e821d0922034c2ca83e081a745044208cf6815f01bc10e92f91d763ad4210907707ea015475e8eb301c644b42ca80af1fd23fac24a8b94815f02bc6758ebb1d6a108400b8fce815f038c8968595013a027c02a86d102ca3aec75a842120ee0fd40698b951fd202bc14a8ed6972b1e8c1f040af81923c0c7f28f8d08ba06fc5ca80ae9d7b015410e806f1d793aee02a821d00de3aec2f1811b1d7b035c7594ebb9b163dc275cc1211d6f42e4124498382f6046c4c14eb58e4606047ce4eb3a3160922758ceb10e0b01543824eb19cf610848c14ba39b4e03c474c427d84fa011a5b0ce9d140e164223fc47f1c490c065b08301174507ce3468693175907be0f781ed03ce07cc7c041ef9d6207940f78f649d633d7c7ae4eaf8cc604e448b426580e600e413284df21713ab62538450911b02844464a49812e2922755c53318013aa622d85fa9d4b0d4c1a44add89da13a456e4ea380de014c99a41438286075a750d04713c93a6608684d49b9736c46e592dc949b29348874e9583fa129483a8035219d3a1e25391bc967f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43126d4c60324163e226c8c71b04a935be1048ad29acf491c15d4d65a38e46740f04d5d9b42214c0cb4a17942e493c88d8bd895bf197c78c45dd81ee2b7a016c02d0bb9157e291855e80e346040384745805e1d1256cc10115b11fc619f87f09a631b1c4da4ceb8a560cba019c03500652e1e34f8b86867f15bc19f41ef812e07ba3a0c6a10d3a1d0415d4ae78d1e45622bdc65f0af521f604e887c95bf01246c84add83e24bea17bc02f05ed1e2634791608e8b00843c446f183d61d120bbc1770de101960f580648097099c0254ad989223572527c09b25e11c3e0bb870e90eb48ec97a44f389e62b7a38bc71710e9218e91d8862942f285c4ae820d149d13ce56c8add09e62b9a51cca3909d228a25bec023017201848ba4b7b980213b462a4a718ac602b2534c52b24da047498e49e78e020d22471c273069d0b9e15882e691731b1c2b14851831a046c0c5467998aa13a464445dd86aa00d400f886310820a1c0d580f28b9b136c42845afa4ae34c421b4589a602279a2b0c53107fd14560a5800688770d74541433f87862d72183c05b00be078216bc56d23b20e5c5f84261a25a0c9a121c52b0d8e4162057c0af0a3508761788c6a82fb181482540298bbe00a42e68aa0810b0e2c2ae86e30ac500a62b08da916f6087430290790b121acc35885dd155608c42b683dd066e1714042843b09863dfc183884f16fa090c130802905ae448c194833f069205f45d58a6914f2078433c88b8860f36a45bd821d0c0a41e41ee85dd1c521a741188aab0b12021402f85af06520c1c85c84e10cf200842e2843b1efe1acc35886a50aba078428a92a314d229e45d588b99b6e2a648328a70860f0c1c0c245af9b52017c5bd821d0b121774042818c843b08742b0ca9109e2359a10ec3370bba2dec8c183c11b52018c42785c50ada0f7410e901d117219d467b80631c4e3ae434d869f11c6407a10ecda90bba33ac1ee833716f6460c1e08063109e2aac118856d0cea199c2e28e2916fa090c10e80291aca47646b7841d0b5e13842ad85150ac2448c89a833f06a205f45d58a6903ae2a446dbceaf13dd33ae19b8b7b23060f04031884f0ada17146db901d19d622e26dbc33723060f04031884f0ada171416b82429b6b483435886a50ac536a65bd85c50cea0f742ee8acba41a1ac43528c230ac6238e2ae841d11c517762ee8a8085af19d4130802915960b5c18f4d7f806e35fa6cac605117135fe01a802320f2181469b4d6b81ba03c42694d678bbe25a21eec5df02ff0f7454840858b8a15b42c78675066e021400491d90b760fa41f39123109e05fa6b2c56d0cea087401484ab23b1157e29e855e984f13a46134d37866e171438d88650b1534ae0af83790639035606a8e129a1f0ca41ba815f063933de210800923b133ae0ae8675064600240c487251d710dee0fd837a998f0b1c9904c29a67e3132612c44324d1304e29186b6981b061c0c5805324810f4606d83d087c70bc41b69261140a489c1f14bf78a361ab432c417f863e05fc1934beb86ee0de40794bd5863e0c8c1bb8d9a878f11541e380b922e92ece1cb8bd4886b018c21a4b7b8baa2dea5d3c39b0ac50c461b68310972b26343c2c78510612e2e194829896f7177c54f4b45a2d60c9a41dc68d10752cbe346868f198d2b2e33a85bb24a60fa43084ab186ea03ca551c11d02912a160b390ae8f8b136c3e2914294c714a42b1499997ea14cc5fb493b86ba242605d852d03b90a668bb8299164d239e913832691ab197c7be47e98fd21fe414f48c9a0e64c7208bc35d022d22368b581da81870414061401b80362232081c01b020502be00d80ae8443006c11048b980362eca14cc01b05311e2600d87888aab006c2aa48978036436a443c01b2179220600d92f8824b006c092487d80362a8a43ac01b14c521a600d8fe690cb006c77f454580361512431c01b2519217e00d92aa90b3006c68743a980360ea2429c01b16f50dc600d837085c7006c171484f80362e2a25fc01b097d211e00d921a9083006c92647f1803630a238dc01b23151c0600d87008e0b006c87046f780363592371c01b1ad503ce00d80f28737006c7fa4039803600e218dc20b07050c0610383828567110c71d41b1840e04cc371414da62246620a3c607249503ae0758f26822f181c05d82ba81d70c043f840e98a0a2fd2073c68d180103665f98ab1181901d61c192db0c3101ce144852d017601cc1cd83a51bd101ce00d83571a1e00e41a2922480e3006c4849007051202ba037c675049900a61308c12804f0434868401ba3ee225c08b91a901d20364014806f0652009c00d82e0804f14ac423888709e221d200dd1a900de24ec039807110a646a403783290052009c00d8605056a01d40a6926c80eb221c44085db10d101be8d486c7127601d47c1835901ce1adc302806e81cf4af4014852b0e0a211a03ac07300e2190c31d832280df4ab407580e900ea01cc03782b30c2222fc90885ee80531bdc7c191a9065200a418d80e710be218c2ed884e81cf3e0c37b91a9065200a400d80270376051c038806f234a039c7878e6902da3c8a073c01b23520ca401381bb028e24ec06c807300de210407380bf0c0e412c66c82671a9d039e00d91a90652009c0dd81471082039c42c871b03620aa4502471b803646a419480270376) (ReplayFast.packedGroup 6 0x2fe45958b3f15010aae11d8b9484c7236c7ca407380e617142f38bff04c6203c8a4876d18010a96331915284c728c4039cb2b0cea15b433387a1120230041528adb0c0a4cb480e858b046209041d582d704c600243a98be9067e3b6c6658bef02062fd43e28b790d2e21a4622812b239e0d3c1848379098e0aac0398e69143e266429f8f408f8b1f1409781392116287a3a9c4590ea62ffc5288baf0fd62e545bc47eb8cea199c34b87ea8ea719d4333802916da1d4c5bc87eb85e236ba152cc0115020a54595866301ce08dc9078bff14a22ebc5ca8b7905e20a945f489f3143e0d5c80890ab1ffd0a9633a856d067e2d741e58bf125fe0a923d0ca811bea1e845d78bfd16563004766861917fe203452887eb24262fe26fac7a1175e17140148bff0656461a3d0cbfd165630047668bff1d0217142ec8bf90ada1e845bc8b95088a08c49968ada8f432ff46008ecd17fe3a042ec8bf924060f646fa86710cca0df43d04e818ce21994595837d0c32203440b87eb0f16484c4188bf916f2480c34b87a185e209ec3d04445846e3a042228e8287031e2c3b5877707013d96120823f00713d8e33983309ec337b403e43278c8e19541939274947328e45204f5f94fe29dc1b08ac088eb1a9423a4f5d83c2077408e93029e9f0aec1628e78811f10b40474abf957e460a7a4c6a90d4a0b7c137870105753a4e2f3932c9d1f018c02e8d669cff3a3c74985051cfd19ae014866b12513cb633186930d7a454c416883f220a1b0428291fe917b3ffc8b1823111793c8e3338f22922f198c48b4f2b85460912786c5a7221939d6247845b1051399e04c917e91874324861849911860b720b5cf0d1cbe05ac0ba8e749cbf3c3472f8e6684f703c413d43d3803e0f4a793c2c902b529b632f8a6c9e4b024408585629e47180c7fc4e859e5a3a140b48f689cab19cc72a4291895a0a4278dcfb709323ef278cc6631ecd08be144822e9e2f182c0cc4b1986ba181c05d852d16313c563028d669e2718142d14ccba03a00e412087f08ae318142b8823f0b211676337859c8b132aac2628ccb0c060f142c4902c9e1f454c40640c5a24a0312781c56b15cd3c062e891629dff17b42854efd9c8a3732536c66314d93b8e296860316311b3629686cc9db70f0c1e5884e9db319843318b4090a7214c24340c5818a0632760c5d913ed3ade09c8a9693ff2bac09c89fe848f251412392189d373a6c266488d9072223273bc3b3166533de32f8eb696530d6c5944cc78d1a40e2613c82707d612220afc15f03150b4635382d0982f309c60b4cb185124ca2638d03f16a52ea605d835d0a5a422c5d481dc984b14b405b91ae975304746584b65a47e32c48ba4b35a23204948608196965305145b24ac5806e475219dd143158a0cea15bc2b7244505360fe814c9597197c8504a878f1a2ea22edc65f105d15d60148c030aea2ca22bdcc711acd15d62bd8029166a28842ed857502722a1a312c4e30ae915ee01486250bb600a42bd83b518062a62312cc03159615ee32e857b0c4e18947be48ff8d1a1b7a2bace770c4a18c447f422f8aea08ba2afc6c70abd2fde34d869f0d2a14fc2b184c525ae011c2619114968b1a3c6124adf81ae217a1e3c023078d2afe2168cf6951f1a545fb4073814201ca1cec1bb073921f6082887c864f331c193467b80522d14601867b151e2a6455f83b515bd19ee33d85db168b300c594c5e9192119ee33d8b5695970ed45a4431186520c4233dc5e92106300a33cc35d0cf517a65bd8b290bd219d40148c03159619e2057c853015d1d6e1788b450695097e12f875a903f207c2b14c7180b23b0210bc547042e31c2594ca2700522ca276bc0f120dd3b4e0148ed285a7194c32682d29da7300c33c4b7b96f63b360148c0285e731145b0422f85e608ba765d11d008d23262958a6911913b162f48aca90b30f241e088589d8707f4079425fa282097c3c04ec1947616d406e829291cf239c8e64ebfa2824b12609c6c718253af66d38519032d1fa63f48f269d7717645464c67952e176463342e780b60b9a75cca770bb22e9275bc3b526953ad657b80a7185d05fe0bf8aa49cd30b8c81a40d99cd203625d0c65f1741332678d8cc89d67110c49f4eb195d630840538a329d5747848f349a798ce13ac65b499d934e2672753d24324ca14724fec20d040e27f2751c65f26953a7e05388b09d3749442444e7b8d2a477a4f8c68d13e139a67348c67075e0ecc61e4e6987620ecc61049a39fde268a72ac6c30d09304e34a8c129c5f1a443498b9c9bf7417c64e4cc38d3e1a5434e8047198637ea713c5f705ea1d4a70cc49f09a1301e05382a0882b301c20d840f082a3a6a709c3712151301e603841108123a9a603ce9f082e3f8a1e9c03507a52fb67d18e9f02da3dd24d1cbed096e301a4cec99d096e268a4d3c4bb096a269a200c4011d11165e7e085971fa138267ea8fc908c23be2701c02307dd10067db84011f7516de2db910c852f3eac77482971f610b0e15f82c31f8937ee2458452981f11843a54c098546303a4ccc99917ea3aac6044ded807e00f4003481f893e157233dc6950a4e2a0a2aac55510d10e068ff8381228515862b092068af719ec40f91490fd615ea6f4c63309c936f6050809d0575185e71f8e888ac3158430b4dbb8886119a6dbc51703fa)) (q (ReplayFast.packedGroup 6 0x379c39c87370e7a43b440c87bd25ca12f47db848f1f823ee436a916f052a374477485b31a8526e60f38fbb104206ec68287390e6e435440c8d151dd226660e7896684ef079c7dd810105720fd424480430c8a0df413b8fc091233a8497247c582021544461873510b916ae244845908c216d4774432594ae22fa17bc2bd05c90ae685f82f71f6a122415c89b90b563eec192853f0a06208474493490dd21e344488fb9094a38dc2a342b985723ef23dcc3251d110ae633b8f9305ee3ed441084890a9e09d47db88271f720e4424b87c51d12010c20880fd00fa266437485030f1a1ee42248fbb08b20ae23e2c2f71f6a24cc7dd83ed881201ca17bc48900c20bdc1f68fb68db30ff403945ab9b86080460644f3a1ca3e1223cc82108f211ac77489ed1f71120e36c92dc87db01cc2028a2485ef01846f18de716fe0bdc503907b0ada311433890be85ef01841cb83cf16fe14b46c2806116fe0e5c1e7814705ee38a40308b7f07da15b466f8fc087db01845bf8397079e180c6f18de7188a16342d583ee85ef01845bf8397079e120c7c2803910ca051c1f687451f56122417080ed01e20b1416482f71b3e3ec47d987c5066a13cc7f08b77046e29da1f6c397091226f417080f105960fb2241c06116fe0e5c1e78603013e04744328b6100c22dfc1cb83cf0c0614b40e783ea87cb120c1f29124966b154c7c94a95884a3a22543c489122b126c26944fd922a13f2512c08d1d11283e0bd85f093db10144af496793ca3e124afcd1f1b3920864108f9292134c547db482182ca12240bc8e8910423dac0b389eb1e651fbe23087ee904320840ba8f32904305e474484890bc51fc622e84bc8f5711845078d148cfb014c0a7464f822a3daa324c7e31f0919162a981791c86078a244c67d09123e4a2d1c48f1f7112260848e89007a1224324810d1f76154c0f181790dd61bbc37988190e761ef46808f850c8a3ed42d1845908ba193a2d1c649021a3eec07a80db1ca202ac25e8f33091e168a322c1091d1200f432481e30de61ef43758819021a3eec2a9848901b6118468a8e751ca219123d0cfb90a06123c54388908d9b3e14327d31b1f7112260868fbb1f7a15347de81051dd23e4c3278fc1021a3eec249864901ea12243dd84bd08b211742308fb91f6a0e64756448980ee192406d86ed09111a867568fc08d3f06fc7c2467d820a3ba2327c1091d1119260868fbb01be0fd420483fd1f6a33d47db46459e66168e23b8fb88b17070c6c381548a73104420d84051f6a3efc1028fb688ef06ec0df8f85023a11da244cd9d02ca257c0b988391e65115e32f882c878b358c6b086b6848f15a405d8a950962091a131c5c704c50d9633386cc81d708e42ec80ea83bf077c1398e4a868f15c480e85ed176d0cfe2dd85bf09562f9205bc0b707961222183c9ed14ce04cc4b3422b86c23cb2066c64d0c0a033419f858b078a229434a836508ae129c0cc40cd819a0a8c34b80cd059a1a54328864d0c8a193c1838ddf0f3a48d40cc40cd8c9a425c3508695028e181411582bb216e03346ef80470f3a0d7c383882084571a7c30285870456051c430422b891645543d58198828f199c1ae80bb028e422c484811d0456329c71986791dc6448407680ef1b4e330a115d08b06ba242408e809f028e02ec1158117048208fc7b28d5d04de28946d3929b20e508ae29c869b21160d74484811d013e02ec333822b1eca0f0c5128c31236a0d1c91690ca8457422c1ae8909023a027c0a3822b24b6219412a83c300720a242d1422b858a0d7448485390d36051c33381a91d7a08aa29cc69b21160d74484811d013e199c3248647212e14e43f882550cfa0f141e188690be9168e13790728a7314e4845835d1212047404f80bb1eca0f0c5128c310b4648b483945a3a1160d74484811d013e3d9419f867d0176289429c814703461e8436445398c8e425c325908b06ba242408e809f028e02ec08b823f1eca09bc6ae8a251b4e3c9c8394147828e0d748458909023a26ec0a38bf517f2161c6188da10936181429c8aab0b46343c42f453998620d744848da1093614e2594c697245a41d229cc85f1d3207ec3638c10828f2fe45fa852d0cce02ec1ae8605022e0b1459a908b121204745d48b2910ca16441e283c3170e00e40a385f50a5a309c29c4ba9a1160d74484811d017614b43028ba916ca15c40d48f1497f32fe45fac0a301ae03948bb8bf497f30cfc1ae8ccb211604744844bf5832e30c41e284d497df0d7c0c791ce97d30a240154baf88861af25cac35d0cc61a4c5bcc82d0d3244145bc47858f0a450a17fc66105fd2de63b5833a897f181c25f8c251ab91f0e3e18de8854b0a9451f4b6d846e0a6a595c6630d1e2b9c31a906081cf0db4073469d81fa33ca183c6670b221a7432c42b79ede0c1c15b8efd04910ade15b8244935f26bc25b89da84eb0fe4974879f0f9a13fa11ac6fb092e026c07c8dfd04fe08d413a8ffe9613197c76c4adb833a140c29f4ac98a0a2b72540cc41242a311a528c9ff1591287e1228dd911b74c9c46d9325254e2b22480c10d14e11446288853e91b72ae49928b088fd7080c38247c58ce230da3d0c2870512496c1718d5c8ea71a64942892880e701cc59540e786520d4c2634073950201cc5fd866301ce3c02263c2f11d7e1d6a039c0e700e6) (q (ReplayFast.packedGroup 6 0x3ed45078f6b03762084000854b08ee10ac7c9885d0e6e206439c90d503ce122414c9109000a354c055829508b2307c268404988ee122402f8f6b009205140a4cf850002152c41084111b3a1bbc39d80819a023e4a024c05f1ed606ec2448f9301023edc1fc804908b2118422f8fbb1f72178c744872b1f7a145c96b4049809220842448437028b178c74440819f26027c02f8f6b023601240dd80010a9620842448de31bce020422c80ab0df61cec10881eb03d23ef47d984a91a660c4c18c8beb028a4b7c1d1877d0aa902067c9809f009206ec000854b1042122404080ab0df61cec10881eb03d23ef47d980d18dee3f02040c46108be3eec0688fb880bf000414c804903762084040879f0df6017c68a80ab1f6e3eec22c845f1f72408428180d11f0a07b412940d1893a06ec24491b31f7a3e4c3958a9509a102060dd80010a96208439d885d1f25017e1c783f90092152c41092e507b63eec0688fc11f26354c14a8d7a8003208424482b907ea00040a48fb500be02040dd83dd08b211bc7748049086e3a2421285e31f6e3dac27980ab0df21bd486a88c313ca3ef43068f8489e700041ee805f08de3ba423bc0f91f2510de6ce80f71b190f760008a8700bd0bde41e8cc08103017c0008489010211bc2da408181023a242448f93057200042178fbf00be126c0a484d305ee0f7421b85d90ba2323c5558c94886f29cc4c386870c8e2d7421b85d11906082c51e4437978e172c5e242f793de05fc54e8987041629e2040c2b91dd2000402f849b01020ae41fa88210002017c24d848909a611643a582950ff902061fa8ee91042122426984590e960a5414b916f0e01017e0a48fb50912017c2f18e8900860ae41fa808108ee3ba4244805f0bc63a240a48fb51f720e4437486ef0f1a1cec17b820103f23ef47c98f8523da1b740dd84590b690bde23b8ee900be120c17b84890002017c2f18149057210dc24e8e891f6a06ec7c9872b0a8e3ef2241c11b1a8511de17b8fbf066e122402f85e302920ae421b8e891f6a3ee400088210bba3e4c0df8f851f8207e4165828285ef122402f85e31d123ee400082b907ea20842118fb708ee3ee415c800108463edc24a81491f6a122402f85e31d12010c033809b07ea027417b81bb039e3e4c7c280fd03c61cac0f286e91f7a1e9424f820108f30af407942f780b245c402fcfb902923ed400082b907ea017c211842f1f6e3a2402192dd17c61bcc040c1e31f25017e7dc81491f6a0ae41fa8fbf01020164029805f1dd23a247d588bf0af21b9a040cf6b1f72020415c83f5000210947db92dd0f3e41144018f9281033dac7dc81491f6a0ae41fa88211d12010c17b80810dd243244f284f281033a2441080811b3a22fc4308ee885ef05247da804305720fd441081bb0bba3ba40e78f931f0a28640f1414980020ae41fa8821085610747448fb702923dac17b8fb912be4b74774879f020e41144cc42f79d123edc23c8a8682930004244814908d624520a4c489057200047c9841d1f6e10ac74483f510423ee40a481f9090606ec0e782f71dd23ef46ce849f0dd215043c68503215a36c2241c821020e11de4af8ee882930ae400084291f26046c0308f8508ee041c0a48ee9037e142c51c4477857200047c9841d1f6e3ee42158e8907ea06ec17b8fbd093e227a17bc48323d900067dd8b350001056622e8ee8800305647da8fbb05720fd441084891f26040400084210bc63edc7b58491002e079c15e81f50e6a48741be8e7883eb430c86483db002a4422000cfbb1f2604040008fbd02b23ed403082b907ea208474481f50c8a3ba417b8d9d04ee062c37982010f7a11dc7dc848f0fe119160808821091216d422c84731f72123c25e81b38f761bb499181b283eb3a247dd8f9300023ef40ac8fb505720fd40dd827703ea3ba213bc101104200f46ce86eb0dde206439d80ab21d6340422c86cc83eb06ec74480011f7a3eec15c83f51042073c7c281e51a0a1ce439b86ed219a078c0028ada800305647da8fbb0572122413b81bb00023dac2f18e891f2615341fa882103d647b469487390e761f2c7cf84ff1f6e177c34f400184ee06ec7dd81591f6a0ae41fa882103ea19147448001219244247c980050e3d191613b81bb1f7605647da82b907ea20842108fb70f8a3e4a13bc2771f2500061fa8821000219147db869f883e3efa322c0ff0a9a1ba43e386450105000607f81f50002230c77242779f7615340ac8fb50572208413b89c31ed615341fa8821031610842168fb71f7e230c54e87c70c8b177c27f42f790422a8c34f895a84ef07ac7dd8101092615340ac8fb505720fd441084890bc63a240338277097a11647128ee9012a00f46ce86450dd20df417b806484ef040441087bb0dda36749918ee9036721847d541599f760ae41fa8821091206cc7de854d09263e4c0ac8f6b0bc63a249a4872b0de606ec3de85ab105105660f581010926153441081591f0a04544f289df0e4206ec3de85ab0979056641082770b5612f43dd90d502b109de0dd81cf0f563ba20d9cf9307560ae424481b31ed608042f184330952151a0d9cfbb0aa6040415c83f5137216ac13b8f85023a07f473687a1036509de41086d51f76154c6808ee904ee3a240a98fc11a8a0c7236acfbb137216ac15c82771d12154c08083f51bc6) (ReplayFast.packedGroup 6 0x45432b864b0caa08847d588bf0b1e15d42bc8ab8822b01247db84251d1212240028001098a16d477480f708463efc19b80670dde1cec374849d01163dac2a588211f2634047c292271bd6335c15e81491f7a04540ab85191f7105266a5867517a904560458f6b0002046c0fc9279000a489c0248fb70846109426285af0a35022e04580491f6e378c6f385b31f81022e00b8fb50912022c1fa84110f71022e0a9800501163e1408a867d1d1104567c980171f6a0014000854b104201dc041818b0dde1cec68083671dd1043e00288211b3a03a66a18ee88117022c0a980491f6e001400084890ab603a40c5814a81d3014c715408b813e054c03480491f6e005c7da8005091212a40fe8e6d0b9203cc7dc8503057a026c0a58f930316079c029808d084a3eec24781012261020e02181e2809300140248ee90106120c7b540838106122400280491dd24acc30380010a52005c7da83f9104201cc2628fbb090222447c2811d1cda156a024c083002e3ed41fc800100923eec26280728107001441084890b6a3ba40418fb901163dac5cd89ed1d11022e0418fb9092a122400285b51dd2005c7da845f07f220846ad895f1b961e7c7448503208a27ac4f28f85023a172469581b68107122400285b51dd20f64000854b1042022c7b580831e363e4c07493391f0903a64be8d008117005c7da83f9000a20845cd8e891b3a1ba486192e91f7a47a40a44083800a005c7da83f90002152c4108d5b0f3e41143e689e509fe3e142ba811d1d39012600b8fb507f20014000854b092216ac07d93310979005e00080170a4601247db808b01063ee42a184710ab5022e0248fb707fa101415c8fba8107122424a839301063a242f18f6b1f261e8c1ed4083800a122400b847f1dd220844f64017802e3eec0248fb720ee3a2420280171f7641dc7448005020e3ba403088211b3a1ba4864814f023604744b38f6a802f01247db80051042122424883fd002e1eec3db86ed01163ee40418ee91b3a3a242f18f6b1f26079c0fa408388e616d200bc0491f6e03a41fe84910962018400280010a96208400b8e8901fe020c25e8ee908b2367494783d50dde10e43e685870aea13fa00bc0491f6e12c400084890bc63dac45c8f93002e0af473c40e987fa1244002848907323ee404587bb01d23a2444c83bf1f2638940ac8ad881d300042a580ff0106056425e408b87fa4c62024c04901163a22024c049262a3eea024c0e91dd20124000808108b211747dc80a3094640847e084b109120b2c079855f04dd020641084171b3a1bcc3de86ef0e7603dc00280010a9612f4249848f1f7a3ee473680811f0903a60028821020e3eec0458e8901fe105c0d980828117018424484210119012600280010a962084244810f023604747b58f8500d2025c0f680491dd216d40838fbb00b2442439087bd010622647444083800a041c7dd84890b6a00042a580ff082e09da02cc4731f72123c41083f50842107c74480ff04ee1eec3db86ed0f4a020c15e83248093046c7b5811d1f0a07b408780010a96208488490d50e720202002c001000a3ba4045882100923ed402c8fbb1f26073c7c281e50a9606ec08082110e721cf43de90ed0812045407492e51f6d03a60749021097a116c7dc4115904201247da80591f7600147748f93039e3e140f280010a9606ec08082110e721bb49a48e890e6e43342448503263e094a074c48f24ae3ee2045c82100923ed402c8fbb000a3ba47c981cf1f0a0794000854b0376040410887390dda4d24744873d0f7a1cdc86684590ab6338c56c8fb71f8235146c08fb31f620cd40cf850320a101660248fb5000a3ba47c981cf1f0a079400081bb0a96208402c8e89008603f410887390dda104403e4059800a3ba40e78f8503aa01640dd8001091203a424e8425011605ec7b584d1022a152c6f18de708de11f47dc85591f7a141424b8adc81d301247da80051dd2073c7c281d5000214ac6f18de71f6e0fe414c846f098a11f47dc85591f7a147c074429980923ed41c7806d000a3ba40e78f85012e075402c80010912378c6f380c119a60ac488b85591f563ec47de804f04324ba43cd86cf0bc6193a024c0051dd23e4c0e78f8503ca06ec0008049262a0a6415cd0771d110a667db854b104203f410887390dda16947d58405264501260028ee91f26073c7c281e5037600042a588211f76040410887390e7a1bb43de804905323a2420082b886270b9c7d542999f7601247db84911f2600042a588210376040424483fd053101262448049229e3a22024c0051dd23e4c0e78f8503ca00042a5882103763eec08082110e7a1ef439c86ed00920ae69918fab05ce09de22c84730b4612f2024c4171f750016000852b0376152c05280491f6a00147448f9305723eec13b83f5136a1004352839707d64a3a13bc0f71042367413b86ef1f7a1cec2d842b985723e147c980051d1201247da8001013e03dc0dd854b10424c547db84051b3a1bbc39d821123da07a47de86e31f650ae67c980051d1200f407b80a5000214ac0dd854b104212240c78d0103ba1ce439b86a90dda20646ce80ab07ea11644da8e190ab900167c980051f7600040248fb508ee12240dd854b1042156c02f8fb707fa124414cc14504a7178c7b5414583ce21740fa873480bf108469340058092)))) (q (q (ReplayFast.packedGroup 6 0x1be03d80451dd2016c05d886080b700040228ee900f611cc7da84891e6601947c2811308b211bc7dd805b00de02f202dc0011e66138c02684091042014402d8e891f564d243758791213a0ef452f86e080f701ec011906680f71c4c7da80451dd2122405f806f83763e4c0008f3300ca3e14089882119de1c440f287091f76055c100814880cb011477480651f7a3e4c28b84a5237e3ed403d8fbb00de116466a840900023ccc271804d071a0e7c1db8fb70f261eec56c406f80ca3ef428b92d880cb01ec7dd80451dd210f40008f33104215340378f9303d6032c08082110e7243546be8f6b03f201947da847301161142032c1010a9a20840f582110e721c4439a80a3087a000479984891026002c006808b08f20192037c0451dd210f403d8fbb008601442a684930146000479984890376333c22c84731f6a0134271840901ee12f43dd90ed21aa1e4c9748d7d076e3edc7b5838d094637ac037884f17a903de03d8fbb02023e4a021ce8901fe010a03dc0451dd2122424d846f00f606ec05f802308a101ee0228ee900f63ef4237849b1f261144065c54f00023ccc410838d07320e7c7da8fb709c60fe4065407b8a2e0d02022c0011e66122405280451f2603e40e1807b01f63ef407b8f850a2e07f42a188971f6a138c0878f6b150a152c306410f8a2e47a40ac8d7706ae37e46b540f79f2601ec7de80011e66070c07d811303ca052410081570e22204c0a78fb50e6e150c866862e80f710f403d80011e66208407c81eb0386153c07d821102a61ce47da90ed25d2046a03dce8901ee010e7dc80011e663a2401f882100863eec20b854d092601f437486f321861ef425e8459011601ec7da92e924ae3eda045cfb9094e3f0203dc0431f7615347448417092620840008f33007e01f437987bd097a116437490c91afa3dac37787cd0146019c24491bd0a0601ec07982bd14923e14091808b079a2edc44085e909fd022e7448fbb082e00047998821007e01f437490c91afa3dac03d87db21861534249808b1f6e10e42e2863707c214dc29a839503ee1672045c08b0d3d01ee0008f3303f219247c940439d12122424d804309a60004799803f10421164237846b1dd23ed4208843703863e4a021c0011e663a244108043098a11ac7da841109c606344cf40438a9600047998e89007e2084087807b0dd21bbc86190c90fb61f346be8f6b022a3ed420884e325d214047db839f0ba6010a08ac54b0a86140c29880a309120da420e8f1b0a6e3f040fb870b1f65043e7448489036606441b488bf083a0b9c7db8ee9022a043c7c241b38a960004799803f10423ed420884e300fa1ba437790c30f9a4ba42808fb7073e174c2ef8fbe83370004799803f1042126c24e8fb91f6e10140bdcd1f00f903ee0bd8fbb00023ccc022882103360e640ca80fb1d1210dc3b18459052a06dc0d9806304960f3c2c38438836f0004799804510423eec0cd819501f63a2421b845924ad06ce14a80a50912441c14b40fb82f612248a7819b02f60e6407d84590d4103ee7dd8fb701f60004799804501561bfc3de819f95b23e4a0cac3fd032a3eda0cdc17b1f7600047998045104212247dc845d03363a240cf83f51131067e0bd882100023ccc0228fbb1f7211740cd8e89091238748a78fb68337105c21b417b9f763ed42048fbb1f6a20840008f33002b345437c871101f6138c67780150fdd056691386fd1aed04f60f380011e66044403481c301f2011404d8821091237846f281550b161c64822854b10324274728813d08b2117c7da805708560f3c267838d1f7a08d436b414f80023ccc0de81131042053c6778e8902a63ed20abc489112e126c0008f330e4e066c38082c91295054e1cc8057085608ca0a7c0011e66079440a8fbb01fa47b40bb8fbd1f6a4b342a18fb70a0610143f1414983ca000479981131ed6052474480fd172605dc3938fb5033a140c2a141498002061c7b58f33022620842f88fb519de1c34864815482374d347db41158a963e4c04a849900da00047998821091207ac07c81c319e6084415e8739112e43540fc90fd1ed5043e0008f330a960704074c0011e66044c24c882115ba140c2a18fb501034ba496a8cee800b1224002914f000a0e5c04090490952156a040cfbb1d1203fc0008f33007e20841fa841f00fa3efc377873b0102022e19b848904523f02040c54b0ab601260008f33104208040fe8f6b1f263e140de885c808700a47df4017a692456c73a400580023ccc7da804d1f76138c20480051ed604447c9855b03ce12a438481bd1f0a07f400b40059f6a3eec20480011e66138c026855b09520804002852b0ac61aa40ed80178a92140c28b87a91f7100162ad8f931f6a3eec20480011e66138c002818d002e28742138fbf0d1200a45194017840200047998489038606f47748f8500a202fc6f891e907c900160008f33104245ac4aa81bd1f09000600280171f6a022c7b5811b00023eec2d58b9b1d12020407440018002022c7b5811b002e3ed40028b9b1d121044087400180923edc24e80012092001441b40018dd61e440248fb7002e3ed4002800109120fd421284c508463a242da8fbf0d12010c7748115071a0e7c1f38fb908be413c1dc411580923edc2118fbf066e000434484c5084a022c7b5811b002e3ed40028de31bce) (ReplayFast.packedGroup 6 0x1d1c7db405b80363ed400580011e66138c2a7882100b61f1c03283f509f5019602d87c700023ccc0028fb90016006c7da849709c6153c1c8882109121bc427d87dd07f228247db8449093a1ae202dc0051f72002c3ed86f08063044c0de85051026364c018404381920004799801b1f6a01340028fb91042010c744805b00ca3edc1fd817a80cb12741f8807308263efc2d38fc080b70004799801b1f6a0134005882107ea01f437787cd0a9e4362021c0051f72006c7da839100160004799882100860fd4212812d1f6d010e0218f6b057a006c7da80011e66016c0898f85013e07e41418fb700bf0fe4039405b80863dac3ef8fab019e032400d8fb5001607ac0028fb900023ccc410848900b63ec46fb82191f663f04527870b13ea1cec04f809d0a963b3c108405b80863dac0508fc1000a3ee4005849700023ccc09289f503f2152c7c281bd1591010e0028fb900363ed40008f330016055402d8e89027a3ba471f80011e6604440028fb9092e20841fa842500863eda02dd0450dde435439c80c9057a0004799801b1f6a013400581eb1042122403b807d07f60fd424e84d50a961f84109401b801607ac0008f331042006c0328f6b02aa435439c805b057a032402f405b801601947b580011e66044402d83f5000a3ee424b81eb0136208486380fd114a3a22032c01b20ee3a240328f85013e07e407e8067000a3ee4005849703d6026c41084890a9e066c23c869c80cb3a2407e80011e66019c00d80051f72002c24b81eb0136208428280310e5206e413f8735057a017e3f0820e80b7006c00581eb00023ccc2a782b9007f00fc0f1910b0d95006e0008f330376070c0838ee8801700147dc8fbd001612542478fb71f76006c9668fb480373ef40028fb9001612547db8fc100360004799805b1d1200fc0f186eb0f22123424484e307220edc22f843f1dd21f8c04e80ca80b73ef40028fb9001612547db848f1f763f0400d80011e6610946938fb509c634fc786898b1f7e00a45f9404980023ccc27180051f7220847b581870222471c0408ee880370fd46938fb5081e006a005cfbd0016012402d8fba80933f0400585391d12012483b8fb480933f0400583f507f2103c7db801b9e1a3efa005cfc100ca3ecc0f48fbd000a3ee404d80011e6612240058e89007e03f40f180a90dd61bbc6fb88190e76006c05f804903fa3ba42a98f85054e3eec0de8177160a3ed2005cfc100ca3ecc7de80051f72000479984891bc6379c068800b00f637dc00d871d03fa08047d58f85030e044c0de805f07e617c47df8fb50af20e44409812100d31e5c38a405f80023ccc7de8fc1091201947d980d1001601ec6fb801b03fa3e140de811304023dac0f488211f76154c38481451f6a017c7db400b9f7a00147dc80011e6601a4005806d1ed63edc0748fbb00be3ed4271845b010503a60368fb700023ccc96684251f6a138c47d40d19f7a00047998821020203e47dd8ee9013a01440928d5919a607f41008fbf1b56061c83b8fab0b263ed42bc84e3136d01ee7de8fc1095a01947d981e9000a3ee404d80011e6612245b987a510321cd405f8ee9013a01ec0de80cb9f0a07f416580f280f707a40028fb901362dcc40c87a50e6a02fc77490f10f2620846798d050a963eec4fa8d5908563efc03d8fb4817f07a40008f331042070c0228dfd041e0a541be8d7a8153019c84381e2811706ec13b8e24810700147dc839100023ccc0268821076e1e3c3ca878d0306112409f8503037606f49138f848103117c69d407b800a3ee41c880011e66138c0268121076e15e422c831280df019c20880fd210e020a032cfbd000a3ee40008f33091201bc7da804d09c60e4403d8e890822020c3758791076e117c032407b80023ccc0378fb509c63ef40028fb9104212247e08d450dee3ba404f845f1a76044c7c2406f80de0ae4037807b080a242203dc0fd00023ccc01f8fbd00de078c375881900f63ba40e180a9052a0b246e3407b813a1b8a037cfbd09120114032cee9013a034202dc3f508120ff47da8d271f6d01160008f33038603ea021c2dd0e422f8c6ad4005808a3ba4021805100de00147da8473084240ca002c005037601bc1cf84a300ca3e1402d8fbd03e200047998113008a3ba44108cef0e1a06e40ce8503089e11bc7dd87091f25001603780451dd2010c028805b1f7a01947c280011e66208424480bf08de11cc7dd8fb508121534271807b0a0219dc002808b147101ee0008f33022620843e4909d011633ba037c0451dd2010c02880011e6612247db806f017e116423784731f763ed49729351124101be02d8fbd1f6e3c6c02180011e6601947c28113008a3ba441081bb01023ed423981531f7606542a6807315ba10b42818fbf1d0e165c2de855b1905010e02d8fbd00ca3e140228ee9087a122474480431f76126c237892d05ce3edc202806f03764d4c074406f80023ccc41081070aea3ed427184fd25d1016e0008f3300ca3e1408980451dd201ec23784731f763ed402d8e8901fe022c387405b80f6011477484731f6a11bc7dd845900023ccc02d8fb712421e4c3dd819e80b701ec0228ee900b602ec0008f3308e63ed4271804d08de3eec204845900ca3e14089882100de3eac0658cef143a1c5421387971f7e15e41de40cb80023ccc045c1bd1f25)) (q (ReplayFast.packedGroup 6 0xcc0c08293054e3e3c7c38f8b059e3c2475380ef09810a9e25b8902852702ec14984b7052f243c1b088d28527025c04c82a71f0d0a2e6cc86d32371060604b8099119e32f445b40338a4e024c01992fd0466137494b40718a4e074405a80bb127a0a2c149807125fa060494b4293927a23d404b809b01322e3481587730ff617fc49c428b91ea024c04b809b1b2e148428f84df09ba14c41198e231719074649180bb03a20a1613f892683ab07440d481d3812e026c04a80991c7a1eb4882827f11c223dc815894c83a3025c04d809911d2243c48585ff2326201c4828777035240ac469400583a200141ae8296833748b49229072800b026c04a80990d2e1a546c780051a46066c69640059b1e391434a86970176074c0028293008e03c422941d39b1e026c04c8dff10463a5470341d18d86026c04a809903a2363c89c8d231bfe426474a919883a31ebc158828b15f2246c29586c30136025404c8c5106ae33ac261855d03aa07440e981fd05ba0ae421784250a92145c77882cd05090b760918bda83ab14ac361855d06ae2be416e81d523f640dc00f82b904022f6a15cc18502d60ae44bd42dd812e025404c8ed103de12bc76e42b18d863434145c28b0eae229c6288357116a0b7445d428b852e2c341ab82b9056204dc14584ef11a10ac61ab82b085bb1a4c33082d3812a026445842b9812a02644268855118a1dcc0ec829c8563025c04c88ab11ae418c11b8894833749140cd42999bba363a14bc7af18a10a2e3b888c4850b026c04a8d0b1dd50a0e4a1877284ff026c04a80991c7a404c2ff4277a0d224aa12cc3731561094e4bd91431311092e05d8e9b1b41091e08684cd0c0e3a6a11aceab1d0908ce01c8847266508a65cf8b4d229a2e32111c69920c21dac175830314ee08dc5664221996202ca02ac06300aa10ca10ecd551aae1ada10cc5d10bb2277210ac14b0427263c7ae42118476172c4a3420f866a26220fac68d1e0107c67b789ba83db170430c4149829200a40f88c0316ae324462a86251cf905267698029029207b45ab414996f63b4c014814903e300a46018c9a82931a3c49481490cd2289c1188ec483db1db4412881d0dca3fc42b041e78baa32520f2c26f0249078e0f1895112da082c4b941e393fa35bc4fc41df8d322e843b58284839f04dc17f41c38ce22bca0e0c68d167e25a20dec26f04f6151a0dcc6c30bda1a047b19028836f08ec181840d0f861da20cfc19f12f506ce11b882a833f08ec4b44135860e04d409b89e8833b14ac21d403d807a10da03dce6500f502de29680b683371a545944195957e39ba0c8c06b1ccd05de3238176830735fc562417d823e3a720bdc56d1d2505de31f82d282b30c1475f415798ba269a0aac0db15bd054e09992b0829f179c61141498cba1d4a0a2c1391d5e0bfc11883ab1f1104fe33186df05fe41741d5922f060504f633186df046e47c2096c56b10ed048630f8c3282370f048c141159c7640e422d88d48227044c11e82a10cc6088c18181c315a9044e11e875882232fac4f3410f84f609bc0868da70e024a6a083c27b1ae904064b5862d167d03f675a8a4081f711642ba40f7a07212c419740e98a522af2068c3550439033e09c82fe8197275462d84ef180902fe8a8858c817b0bc447340af8d6a0d241a682f924f102a62b785908117038c072861481070a2c94d408184ce3eba03ec8db1b9101ee1b88ea480df1adc321834880db0a1c25f40658a5a181c123405d92c6145202dc66702f90166296835d0176077c08b404d902222ca024c68d167d01168348c5f0d1e31843358c62808708ec59f86311f2100fe7608a58806315f4638401b94fe2c9459f8bde802f174454b400b81ba0b2c12c400180023e4a002c3452151000600d80451dd200c400080670c2d0006005801b1f76154408080051f72125c0f5809b00023ccc410803f21e22dcc67990d521fe06ec0de8f850092005c7da800b00023ccc1cb80431afa3daa021c4890036011477480171f6a017405e8295013a048c9138deb00721c5c1998345042a093c7d8403f802e3ed4018803f1ed6010c0248bb31f81012600d8fbb1f6e0ff40028fb9072643b400d86371f75010e00d80451dd2005c7da805d013a002c7dd8551020207ac298800500023ccc41084890e7208440dd81bd017a11fc7c282a70562048c91380af23a6146a01fc2bd0036002c7dd8551020207ac4108489007e435439c9070807f000479981110016208416e40178062006c0228ee900163eec2a880051f72208400b86168063002c00d8fbb0aa204040028fb9092e000479983f500623ed4026839108b612f43dd8793122500c60218fb707ea006c0228ee900163eec2a881eb000a3ee404d80011e6612242108e8900ce00fc02c803080870fd400d80451dd2002c7dd8551020207ac0028fb9104212241c980431f6a18dc3cf90ed0e761eec0458d04808700147dc83930016006c7dd85510202125c22d84bd0f7643b431b40318376389200dc043000a3ee400d8fb50016125c0f5809b00de3a24032807307f23edc499801b1f6a00147dc80011e66002c0188f8500ca026c24b81eb008601bc744804900b6140c9138d7700e6103c7df83571ab237e2032c0051f72026c00d8fb50016125c0f5804300de3a240008f3309c60e4441083f5084a) (q (ReplayFast.packedGroup 6 0x117c79e4089931e0b6c368805300421d0405c850f008a461404481170282421409b8134828305d47ce41358bbe319a08bd1851e863ca47988d55210a09a411d8f1100020c5c168904b02ad02268c2897b139619ec84580890bbe3d0a044c97f0bbe08ec7d640879e863cc479c80071e7e2adc13485790b2a000413e8f3b227a3d12022d18512d2263c08b82db0e4602e416a86d100a642140438045026e06048458134808b3cc479c8579157219ec27b84f1098a0112043c359066e25a4044838b02823cc479c80071e7e15e42308f4515161bdc04388fd155d05064b481370282060633d8a968283181c612813481131b1c23a80890aea27dc559813304123ca208bc9691f3a0b6c368805302ea3d0a05cc2db0e460b548ed409ba65a36442fa40999d6e29ba04bca9318ae316459f4095893e3b0a038c52b0d8e4c740a688c880d302ec9364059825e0162008c6610d3100362e892d2800b22c483e888f0dca306a001c14904ee23bc001800d114e01c4001800d000a07444574005801a01c40018097012a00144268207026608940e2400d80e2045c04a8099053a1d740ec87310f0e38e41c1820700d2026c00680108137045c11b801080d32274586884a801b198c04a8099001900465a68b0d12f5003612d863105a5001658681168007003400280970136025400189371116247c71887d90e6601a2001c011000601c40068c4b1262025c04d80951c621f643998e571699000e04b809b0132249c001893f001a026c04c90f91269000e0068071022e1b0c3da80b9100a249c3d988070eee1ccc3fd8005053209dc04b8099028223cc815800311ba24141aa8f22828300343da80b9100a1f5c3fc809701361434311882c8173026c04c85ff124d01c6002887880230014008888b110a0014006807110f50046497800d0f6a025c04d80111c721cb439987d11fe6230433186988023003413b80970136025445b88f31fe61f64399801080e3026c8c9400d801a24ba034ce571199018632f86988023395c475400d801a001404d809900220184442828300d1018604b809b0132018471c872f0e5a1fec88285ff20562382030c277030100460068061002101a60028277012e0264436902b10e1018604d80990bfe201c3bb8005012e01a4815806110d901a613b807080c3026c04c85ff100e1ddc3998117012e02548158b8d161a22d44c482070369004613b800d000a025c04a8099110a238447b902b0eea1cc44518b52801b045c002829906aa02e40cd8061001a24e429187af247900361aa868d022e001414c809b013217fc40388050ff61ffc39987b3101a074c001887f0d86148c541888318ca219a001c011001a000c04b809b012a0264233907d08ca0f5c87c81cb039212d410383bb00d205020e9c355022e001414c8097012a21cc4838523247a2c3442b82070eae06d609981c480c31a340da827f00c221ca0dac885121638e47168e4880c3026c04c8e390e5e1ccc3fd8060833709dc47740b98d1a09dc04d8099017223dc2ff87fb07ae22da05cc0b90ca61374493809b013217fc3fc868d0d7a43e4416835f0cc21c5c84b891881730d5405c86270c3e045c29280050532181c91e868d0136026480b819a817302e429881170a4a001414c83550c0e48f4002809b0132074c8cb85fe8173045c292800505320d54303923d0a3606d405c81d3910a24e40e8c20b044a38e20dac525000a0a641aa81170c0e48f434680990c3e189c573819b800a221449c8e390e661a6205cc44d0a4a026c04c85ff23421ffc3fc835f101a1c5c30380b90d1a4abc24583cb161220b208bc9490136026434790250cc6232a019c0f3050e4a6a002c92b04ee001401940ef8ce60cb42634093826e312a019c093006602ca063c76f0fe9024e01988ad11b203bc04b8099067a1dcc0ec80950539018630086210d3100ce04d8093012a00cc7858033012a026c049806103de0dec0778efa812701840198093018e35e404a809906f603bc77740c7812a00cc04c8ef4812701840e89235033600cc04b80951db901860e8803303a6075404992e300c1024e0d1893a80c3074c49d80330376031c0068095013201841a28ef31dda0c2c77089df1d8d018665881a5006607440e981d5028e14b40da806101ba4bcc08b888104920f1c1254061834a00cc0e986651966024c6d08d5d00c20222049c093034a12fc0ea852d08d6091a0eac1b50136025404c917b1de20a1c8978f0a83a700cc04d809503a607541968ef683ab07440ea41d383a2074c0eac3a708aa0e9494b41d3806602540e981d106ba026c0f781d503c23b9c14285111e0d0a1604b809b012a026478584a11e0a1544498893f12710756019828483a700cc0e981d5050b025404d80991de22f9478541d5806607bc0e881a50346037c04d80951dce058c29f8ec91e0e2c440b689eb1cc1074e0e8923f08a90746019835d0a4e498c0e881471612074c0ea80970132238465e8b5283ab026c04c911e83a7026c04c894121f225320e8c52700660d7404b8095013206040e881d51da2492476a81d3052d07560c081d503a3025c04c893d171a312c346902b0cc233ea077c8ef125e0d8446c4071919e231445b4033925e00cc05d892301360a144829193121500ce0e880bb0a4e01c41458527016a02ec04b809b0132) (ReplayFast.packedGroup 6 0x4763338665139625ec08e896880a71ab435784692445011601e80450296199402981258292258a029c6ad0d46199466c898514e1011602280530cd9047611d8c2880a7052c35686af0d461aac0298d47043a05b41868d3c80a705a40b981ef1b590116332825b00ee199405686ad0d46052c2b1803d0d5a199c31f863b0d4619942ae816b04020494688403d829200f201fcda30d5a1abc0b981f11a9a07e40b08052807b00f4117816704de19944e581bf0d5e1a8c08e803f008a0e2c0ff8224807f19944e5826f0d5a1abc1c2803f032608540b78d6902e233820b7c665139605bc0bc8cda82df19940b789ca8327199c3328c671396421409b8d4702de34f201fc6650cce319c4e59085026e1ab431d86af0c820c340fc820102c21d6c6e6851d1d72052c01f8d41032631f20b3c66513961ab435786a30d56371470f81671b0607e40b08dcd0296258c1e2422f807a06fc117824701e619944e586ad0d46207c18a42478cca0b1c16c8331049508be01e811d037f199435686a3120101f60f881731072353201ec03d037e09740a1825d029200f435686670c7e18ec3328641156e42142df927f00fa128425384ad1172146c6fd822f1baa002421a8ede845f199c3328c8f047605fa03ec25d029201f20dfc109021a10e203ec6af0d460ca403e82db04b20e2a0a1c3291c3d00f60a4803d0cce19941f4822e807b09a40b2803d028500fe3338665007d050e08e82d901e60dd435786a30a110476333863f0c7619948b78dd705c2091c0058ab6807b0fd4333866501b6037c084810d020a0b6c12288db048e374c6728da31a362adc1f3803d24ae050c22e8dce807b346c6ce86eb10321aac22c874f007a39440dd81bf1a9a362408e8a0684d305941fa825d02120434082933d04d2495c22c82df04fe0a54683874b1a7109fe3328667191e17640bf42698d5a1aac24386650cce0b7c14a8269210a319c0a1827f19fe391c697845f019e1d8a13fc6670cca12dc55985d9196d050e3338665028509f63b1874b04ef118406742699a0e394c7268db91a71097613d826f0cce18fc31d866501e6002c117cab7045d0916333915d10be09120f8c1650cce05cc0b68d3d03e235b2112c2251ae5096e0a489ca82cf1ab435786a30d5605b40b38d071b160f1203ec6670cca091403e424b8c76190c60a42478cce199450f422f8c16396a112ccf102da36b2104c6671e5507be1868d6883ab0e0c2ed878280bb1a5c02e80b283a32cc41c08844822b15a408a419d8bb2384209ac0cd0d8e19e40ce82e70269073e60b8c2e821715bc80e86051eca00e47478592820f040c08581070d1e324a083c1d5020e08c45a881d1178e20ac5c783550afe0d7c077410b83aa041c1188b5103a22f1c4158b8f06aa325c346857f06be19cc46382f11815041e0ea81ef1916089451e81cf020e042c9964107844a28f40e781d116a2198c1048c2b03de322c2e285ed00e612d458181071c2d08961048c2b189e2d440f78c8b027208942f68073075e0bfa112cb5103aa07bc64586050b260eac06741cf989e2d440ea81ef1916181411285930756073c19689c6844b07541ae8b510cc6082461581ef1916181433385c50bda19fc0398e7b18f21a44581420996a207bc6458c4f044a08246414225844a1b0c081422583de322c0ea8147147a313c0e88bc70cce08946418529157a2e3c23689c71a1a01cc2768b0d192908960f78c8b041313ac27484e7138e325477f807283df325c5a880491541075e2f692f683ab0b7c0e8d0690207052464a400d801a09cc5dc81d1105e188408141d1977244cc5a941038ffe17f2006c00d05e233f41a781af03a20904432810283a3056c1aa8605057609ec43e400d85e231640e88355105e198c7058b4316a600345a441038292040c339900103a72ee4417410383a21ffc3e982f119fa075433181d305e233f433383470206316441741d58cce1a5c32c84d9168e2ccc5a18b53068e15ac0818b3d1fee45a40c788e283a32cec0a4866303a209040bd81d3961e31ba0e8c2f1039215b433a8cfd0cce040c62c913282af216c8bc815682a315ac0a841cb8fbe22942c941c9847e08ba0e2c73f04b9033629480cd00b506d633382f28007000c34e419b800633ca0c4c0030e05060600186da82eb39ac0c489ca82af2cfc11d9294828341a42f741358c0a033476541178eca0ec473b410b8c8e1a1a07dc237180d03c6085907709a2111c6d440b9817208241038bce8173264c10589ce811332946d98bd6810f2a241da8a9280bb0d5c628401980323552029cdcd029500ee1c482de802b0424048808d1132014c7e48f4300ba3f6400a8fcf071e059427183f90e8e3e7200ac05d1fb20234029803b1132111c0488e3f002a05947e48f4309c63be47ce830f03d6153c2598d5308b2382407d8295093a4bbc7584015811a008c00a904880bb0234011805d1a323f3a02ec89900be3f2200ac08d00a638fc0eb81bb01e202340298f4311323f2400e8e3f1df201747e780151faa025424d8fd91fa6117c04386f91ca23e72043d0ed25d1005644c8fc9011a014c7a1809102ca38fc77c83f7002901762558fdc808b1c8c2878045131e46141ac82db01720b5436880210046014c04486b10c0e078433d896300ba3d0c7988f39010e421411d9259187a))))) (q (q (q (ReplayFast.packedGroup 6 0x52c1ce80c3000d00ee031895900c205244e5804b13a20a541ce86030a5225ec33186c300de00ec81885c50fda03da037c0630292018472a89ca8077000c11889170d1600ea025c06318fe1a342bb804b12f501ae4c480571349012e025896880cf0ecc039406382920104035807d00ea2c84033807d008201d4590813300de2b44031807300c201ac57c8bd3047a260203ac07d040e01ac03086130b8a01d203ec06f00d627ec031807300c22be45238a0304c6291403bc5ed0c2501be031807300c201ac57c8c7f02ca01040dc806f148a2854523865f0cde01dc5068361107501de035806f008201840b2806300e631fc57c8a47037229142e386c30d1a015c5118cf7145501be020806100c601cc57c8c7f00de2c845ac82070cde2934177835f162e0d543398e5502b202f2037c04100c20594031807300ee06e4099866318fe1a3403382071c1e01bc5cb406780c631fc346807300822f442f6806680ef000c03081330d8631fc346867325ee171462482ff246e237c04380e914e901be1038b2317de071a035cc7f00822f5c52582071a122ba2031c16500c60fd427c80ca80c728dc54d806302660184361804109de2ef4103846d070617845c287830b3e1f9460c830300ae08dc572406389de2cf2030c0631696018451b8c7f0cc61a346d9406180c201045e78b4d171a01ac64f8c7f05562aa2035cb4d008201845c68bcf148631fc1b081d1036232840a489cf0cea32941968c3680c328dc030806380822f02030c14900c60bc40208061194a2bec339806f193e01ac8e6815b244e328c1398321053e0cb440380b90f3101ae0358c7f06be1a342bf406f8292018c0308afb194a01ac3318c7f0d1a4aec03e406180d6198c0a4806318fe1a34020806100de01dc1af808900fb000c178815b05124734913860519fa0d5434b8673017a0c840ac9305217233e4095888680ef1a3492e406f84160e0c3c18b0f15fd018663f868d00c22bf459f8a6080c3082c3318c7f0d1a0bc4037845700c22c8c3fc873306be47340ad818f244e09cc0a9829f195e274c339832d064101be3318ca9161e1e0c18d406b80822c845a6820b18fe1a3456a8b4d0a7e497c6df406398fe1a340208063169a2c846d986611679018e020868d0cc60224417880d00c628c4331882f0f06010403383830a1602e2033c04117a22ef40a28eaf019e08c41d585131761018e0208b3f022629ea02bc00301d1014e11d85f8808341a40a4804080972cfc4e8404196b601045ce82eb1c5e292c4358c5a8083012c1b68caf16b6292c178815b04e60104595404b98fe2ab45808d0911fe41745ad81f51d0632541f18b9c808b292c5ad8c5b0272040455640418272316a01fc23904e100f6032802a806305fc2ec8044805300a42f2402f8b8e079a00ec4e3246d006654b83b51519000e9a080030cce19942fb8003007a00bc2db80310032341c72081090fbe024471f814303ca0072017c031000618fc31d803f005e2fc46838023204d00fe01e80310006199c332910d0be639046838e3f0fbe183c00e403d8062000c03986670cca00f42f980411a0e0424452808d1c6a008c1f783f91c8100f601780310006199c31f863b0cca16ec93f803d05ea341a01ec109011a008c1324031807e000c018891100e64c5401e4031800600fc41386ad0d56012c0188c26809700bc001807700e6199c1e68414807f000c488800300e600fc2028e40807f000c20d8072807b106c2088e34806323c4240402f8006244200ec0730d5a199c3558e531a0e0fdc71a83cd07a61d1402b88528007000c00cc01d014200bc04e8fa12289000e001803f0652006401e8667028216a471040198032000c01e86670281006631d864300c600c408483230bc60062018c0630b2a000c1fa803101b6037c07a8245000233c40258dc88063019c01f806300a600c435780030d460e2c31f863b0c8619040c58d9b07d20a442e184a7151e0634188812f1b5a38542a9822880cf1abc00186a300c60e2c01e803f0cce18fc31d8665021a3444385818a80c7000c194803e80a7000c01f86af0d460b2428440318d5a1a8c0af8ba680071ab4351826f00060b1c5d3803d00060b1c6d38665007e05942e283f50d5a199c357863d0d461aac73c85ef05be1dec2d4829500a6376c1048edf00c6019c184806f029200c2033cd251c2a33c46078e0c8063199c332865b03e61a64018876b16ce26345d24003807a01f46d3803f02ca0fd4333866505be0a5473c85ef05ca1dec2ca80f5267a0f4408e8209000633846748d0319fe33b40f5806b09260afc2d040038cce3dbc0b080031be638140338d3482c337bc7008d2f00cf086c15f81c51b39000e6e08493169a312c001827d1a2d000e03381eb02c2000c3b18d1d057e34820b0c1bb02723a746a78d511ec20644374411d807e01f416f82e5267a0f443bd8e79052a369c0b283f5023a368c6728dd51ba6346c2a8874b0ec62d3413b8c4a823b01f4172933d00a501f601e85c502920b2433286af0c860b141a48bab0cce196c00d901119923d7c018823b16a9014e333866505ee05fc11d804594d6323a01fc6ad0d5e0114109804500a6199408e8ce504b6368c01f807c823b0114332811d02c22d54332823b154905863338665191d0476029811d0cf61a8c3328d0d0629) (ReplayFast.packedGroup 6 0x8a619481fc802b00540c64099813208a20fed069024a0146593812f00a105ae10e8209046e05ba028cb8b24da34c4295835b03b607f4363881f1a26044c669805120d2096c8b5816a83bf197c0ef432f856208ec125432b8b8a184c55b427784ee07aa193c27325250bde17b81c50d1a0ffc8ab402987ea00a2039c40500e50c962038072864710440394319880601ca03cc07900e50c5e2098072862b13bc0394313897601ca187c40f00e50c3620b80728617139c03943078bc201ca182c5030a5d0bce281854885d3140c27042e78a06114a172c50308a90b8628190b485bb140c839403b8a3a00ea16dc51f00750b66290803a85a7112c01d42cf889a00ea166c53b00750afe29e803a835f06bc01d41a9835200ea14cc4dd0075072626f803a82ab149c01d41418a4600ea088c695007502860508e1281bf0bc4088400b81da002a036c1c900d902563268094816f180c05b40d581be0552023c7070596430402386970c223b5c1c280d4817b02f40a04111a3fa0442005c0e300150216363808482f315b433a806881d70a640b482210d26400410e817901d6001415882430c063ffc8b18f03046217149068102857349ec1b0861f0c560ce215bd26f0bf903ee07d8172834f175c039401985621fa400c8c8c8293069c01d4071829201c215ac1491d750ac60a48c8e82eb05240ba409982920262111c149044503f60a480fc802f052400b42ab8292294200dc14900350a9e0a48f5e853b05245404275829209d214cc14916d50a5e0a48ec0852705244ff42918292319a145c1491d710a1e0a489a281b3052406c41f3829207ca142c149177d0a0e0a48e4e84ff0524264427d8292462213bc149254909c60a4890c84d305244444265829223e2131c149129d097e0a48c5284bb05245c842598292321a125c14916a909260a48b74848f0524610424582922b82121c149167108f60a48c2e847305245dd422f829230e2114c14913ed089e0a48a52844b0524592422182922c6a10ec149168d08560a48ab284270524560420982922baa100c14915ad07fe0a48b1283ef05245f341f18292311a0f7c149175907ae0a48c9c83cf052463941e582922e020e8c149159907360a48b88838f052447241c582922dba0e0c149143506fe0a48a108373052453b41b1829229720d6c1491519064e0a48af683230524552418b829229920c4c149141505e60a48a6e82e7052453f4171829229020b7c149152d05b60a48a3282d3052464c40598dbe20b482e910500b1059e09b9236805705240158a5b191d058694480f28153180c1e180a882a72bd401d40698d2e0bc4034400788c2001a0a6c32902ba05da0a2c52d034a06a45b241358a3600ea04ac653028901c62c08a0a80c314ac030805b0c0a051c04a8b8b01d21b1c33c8071238e04d41c2872480c3018404ac09517ee2c9a04ac2d905b645dc295835b01220ad40ee8d31012a2c9a030cb8b0a560d6c6b28061029a0cac030852b17160d6c6b282b51c4e044a0a6c52b0e4a0ad40484061a0d201845c5835b0a561b1c0a9867b079a07740a68a691aca272c17a85f701b2058c5f64019846219ec64783ad04760062036c60506aa0bc411f82892362281412f40418a5a02ec020869702b20d541a4822100d905663038529012104fe666843300e5017658f805d178a04fc316815714f104fe58f805d178a2cfc53c405d82c22f243478b1f0cc601745da8a79177a059c5e184b702b217142e881070ada04fc09b850b1321059e5e681610d8601745da8bbd14f22c7c3318bc90d1e23b483e87fb0dca059c083856d0bce04fc34192e682b31a3c81c405d963e29e402e8a1317921a3c0ac405d8c062f240b0814700ba2b3c2228b7082cf2c3c41f9283168a46342e88cc7221e485416084410b3212e40fb818882b32ef409c815880b326348a1823100b105860a48bca82bf2be4083415982022f1417f923707562dc41eb8eaf027a418494887fb04622b3c174883f1cc60d540838bc918d62f32001c00308f5054e00182b6828b000c193414380062c620a0c003044d047600183de8227000c12140f7800632ca07ac003157903a6001874c8197000c0d640c38006221a05ec00310d102e600192de813b000c0e6409780063962048c00320950226001855880d3000c32c40638a4a00ea030c0030a561b1c1ac860700ae01a471980bb1276304c5be8e450492359a01dc06320d22f045a5806100c6477401d8c7f00fb1a3465a40758bb2014c8c8406b8b9e01ca030c06b0076018404b813702022a6a037c4f500e501ae2bb803a80c331fc0e0803b80d601bc63b8aef18ea01f403984f518fe01f4039803b028e13344b7868d0cc6018c03a832d00c225a203ac06300ea179c043c60b1fad01d603a8fd480fb018c77f89c109d6312203ac5e1153501be14a837d05bd01ae63f868d0cc6475c3098063829231f2030c5e120710116330811880830d5c91c403b82920104525803b0cc631fc3468045186a20b43fc8c5b019e21ac31a8caf1d52455a025c4b500e5011663f868d02920104525803b0cc6316c0228cab23ae051201dc03b029201845868b5a808300ec58680608077018c4d98063008225ec030804b13a205244e5803b12e206e403986c312b204e40679237075e01aa01dc06312b200ec4d280a7052a)) (q (ReplayFast.packedGroup 6 0x30b2018c2f10cc21a44808835f069209cc56582b10062040c7818168806315b445e400f8352003a012c697004a044c059400f8d2e055400780a301ae038407180e5004a00c40898544801f00b41ab800f0ca61954323809c801f00cc032835702aa003c01882d90cae07741a5904d020a1faa007c03300ca1a5c089835702aa00b4007803b16be077431c8071209a014442380dd059e0302038c3571152416c16787051081003e019806502aa00b41ab86570532413440492a308a22fa482d82b103ba003c2c8406586ae055401682cd007600c432b82d3209a22a40ee403d805a0b7a019c0b3005b092c016835f007a06a4348803300c201062bf805c805b0bc40ad8273005a0ac43c48168807b473c019804100c2080c01e827b05e5010649d80330a560d5c0ee8419025e0104052802d007a0ac4178834f02d209cc2b485fd100220143df87b324d636ec123404180660de40308025005a03641bb839b0ab500f6019852b06ae07740198061004a14ac1ab80b5016200f41668041057e0582020c0330a56018401280b5007a0b340588bea807b054c01d8299046500ce01981a924c200cc0aa86c9012e00cc0aa81a906ae00f415681dc807b06a46b84033806624ec0f5802d056205a401e82b3045d00f60b48cad047900ce0198215005a0ac42ec803d00ca05a201ec1eb031e00cc117827704da05a2019c02d056200cc0f5868d0cbe4022019c03d031e07ac0198168807b0bc40d2818f013e07ac01682b106ae01c407b86c902d20db402081a7007901c61788533048e44043ea87d70ff6210c0b4829f21561b02019c4431fe60962016c033005a05a40a383570496181411e84430cc61a3c9978835105a41743eb87f90bf64014319863504e63fdc17e818f04620d34164878080a30d5c826834d04060d0a019c02d004a0d5c34b81a902aa014454186c9057e0b340ee80b1006500b601681a924c100b60308147005a01c403d806d010901ee0a3806100e218148c1810302d209fc930818f02a2073a038c64700e24c1c33a85f480e30a1c03d8168805b018403e8103140a4984604814702d201c4016408586ae0db4492885880fb165450292610aae4504116407b8756073c13f844308c61eb43e882770a0d01c6139818f1d6500b601681f080a305540d483570062054c01d80a30ca60e9430282331eca16142c8402d855209cc346802d0c322034899824a806306a40aa82da805b171490682b10bb20a7c15a82150ffe12dc51f40218562421416f82f50cbe0a44018802100e200b413e82b5076a20b417f87d1025e034c0b4818f00a101c6018829105be0a2c34982b1210a0bd4010852b06ba00b415a83b50022077c3b5877704760a9c19d402d898a24ec6428db7032d00861588297210a09f47578579019d005e03e802d0496198c01080cd031a12c4302808503fa040c00a8169011603c400b818309b6022403d8647260e0eac27287c10f7e1ec423180708113465484a407b83fa00840c684cb011603c403e8605005a08fc1208d3701220184066807b010a0d6400a80890c1602540c380f301da37ac0fd8260812b06d40a6814a812301f43028085019a0d6400a86510252047c044860b01e501ee17c807a811707f403e8605010a03341738061004200b4120818d09960d6400a8587084610bc789879d0112024403d817d0752027c04580f280f70a8c03d4091804201f4302818d085e00b42e2808503fa01840c48e9d02960ca4428402d831a0084265807d0c0a02140fe80cd06b201843638dbd005a164c2b882550b8a191c048857b031102461b880e7071500b630283591b7a0f2421483c11c4a28ec80e8d670e36028442f81ab10810086016807d0c0a04b404281fd00c203340818015204600840d6824703ca174430c86611e1d00861ac816905ce110c7a8857b00422e62042c111012100b606a81fd00fa18141ac812d1b7a03a4066806106e2021401680951476495401086550135025603e860506b204b46de81fd01d202140768371005a0a2404d8655051a07e404a409182820242096c07d049608c406680151172156c0a08531060605a408187670ec21fec7f8812d053907f60fe818d0986156a0fec10302d215ac03e80cd0a620b3413f88490479063608185f500d603c20c4c07d019a0054305816905ce3d442218243009a07920c3c07d00c20334305801505c203ce1738f211eb214147a840f180fa03343028061002a182c72e809102823d6c13e8169106e0b947f6844325a2091a03ec2b1156e01f408180150422092a03ec07d042503165b1816e815f063c16d407191fe07c2028d29f035100560289069024a00543638d0d20d201c4028816d025e0ca41888187031a37ac6678aba80e3014483481250d8e0c44038408581e60dbc16280ae80e3014400a90690d8e04946868071010a0ca4028812f030e03146f58f1c810b0144834809900e20aac0c481b3037d01c6834824b00e241a402881390cc223fc0d840718272198482e801520d2014404c86c7010a08c403882b10c0a39bc08185d1023206c2042c125131a0c440df401580a207f48348099060e04bc1148269065241a4363818d002a17dc04286b5103e03c42b14085810a1f7c45286b1241508a602881fd025e08a40c3818d1c7e3c7404f81231bd607e41a992790109) (q (ReplayFast.packedGroup 6 0x13c2fd8391149e06043948755217618ac72b8f9713e10086330883b0c5621aa00dc169036206fc510836123fe08ac35e86c1031e018c21e80828033010416f4011800a05a4347800f03ce2ef40b6824700220104104816f018a0ac480091631b6617141838589189500160b480050d1e079c00880410412003c0b6900102d627ca008cbbd039a0a0c090886e800b006412e80110cc205a4347901102d2092c02084590d1e003c002818f01fa40640b8400586be003c020800505260224949400586be1a3c33083270009004600c8169001e1a3c12481c100820804008875f01f6089200cc00f0032198447f905d10de070494c8224803305a434781b100221dac00c81ef2532092a00cc1f70cc201040ff80a71d3e09cc33082f120220d7c1a881c5031e4062007c02b001e07dc0f381f10cc205a413e901106be00640f7835705e2019200cc01903fe0ccc0458212803301040f781c5246e04bc415823106ba00c40f98661105a1f4413181e103b602d40c78169253e052400c82b110ca4cb42e2804c80330674109400f82d2400400d800f00e200ac018801904860794122835d06c21a345bc401980320ac4800868d0042045200cc00f00e200c400c821d039a08241418b948033400400d800f00e200ac018802f048607941388245003208ac8ff8361031e00ec2e2840a8077181400b803b24620b62017c68d006220b47f891050ff201140178361112620ec5d786c1087a18ac29880af237500be19b868d20fa1b94008876b0f1601c40dd8221038e0744017823105fa0c0c31a813707060dfc2fd861b03d20d8c22084b70972066a00dc00f00e21a340158265177a080411c82490cc241f441787fb0dca20fc112882b046205a400d8605005e40e42cc84b100962f0c2ad8e6f0a621aea017c60506ba1714996920d0aca042c35d8877005d003e02e800f0cc6014401e803306ae016c0b44051801e1a342bf836104b9003e14a800f005618240b486b300a200cc800805b85e21a3434c882f1066458c8ab8085107e1fec2e284b1046231ac6da810280a30a54075400f801e088410e88310f161a34008402ba002016c0158051049500ae0b4805b005601b40c9808b82d21114075406d82e6084c15c818a80b70b7c0a382b1005608840dc81f3167d01660f4883303b2245c7ff82a102760b0407c80ab06d61de437a40518d260162015c02b001d00be2988152803f04ac1744019818e08e200bc6050ca607246ca9014800741a4036906902d2281413986970006056400c906900a20d54492802f24c2007c98b86970006056400b86750116052c0928a0503f2446412d82890ada4cb412a8d911bbe4c4411a805b00f239ca02dc04b0359000e8348051002e19d41aa8925005e022c34b8a0505520db41789261003e4c5c0fc83210006092c182805b02f202a4174405b84b6016c197821509d605ba00fd06900a2005c33a8355124a00bc045814b024a498400f812304b6415472f408b86da4984178832909ae0c840ae9316802f005c194906906da2814028926106aa24948a08d0f063a057498b8c09005d005e8348017015901b60208c091409016e092827d122d00be0208697005e050402d816902b228141398019856215a414f8019100201b4148402f85e200ba01dc2d920ce00ea017c24b03d605a4016802f01160ac4020927d0f11022e34686630c0a48347318e6f0b8a40e41d58313044e033c625402f82d200b41aa81030ad619bc045802f05621864302866f06aa1714035901d0f9e476c1e4871b147606bc139834b22ce4a0a017c1030ad619bc045802f0c3101b63f38191047a1764242404180da0ac40b4827d05e20102045c80d10161ffc7f882b68083092c3c4827302b60d7c020406d849600b4331816904fa20bc416880d107e1fe404581b101a2040c518806c811709f40458eaf019e08c41d592c323b501b62b686970c0a00b433a81b502f201b41aa892505e2483498380c30256049c8e7904d067e0c240048174811701b413e8169005a198c30283550d2e05b45de81e7161e20b43c1883f0ff20344081856d0cea05bc0da916320220c042e2830706be096c05f8195023621d40c2408984e62caa041c53105b501f67388f55064a3d3203dc07b1f9a0c34746407b8db201cc7484039837e04e40e6403180f605543489001105a1f4401c807d00f6400401c86b1001e05540e68bbd03ce0d84018407d8b9a05a203dc1550d22400434c878b0d62003c29681e5047220c40f840318d7e18a401840398a5609dc0aa4031a01605a2012c0250352003c01680b30056022435886a500f900961ab802d001e02cc8a3802b01121a9417892a301060e6c4da400f86ae0bc4012904d04e60d2c1af9261001e097c330869100e24044348883303b20242012c18f00620094016807b007900960d281a3031e097c330800f0d2200b4012803d06ae1a5c0458365185a1b240d092330a6210f405b803901060b8c2ad4091844a2db40b9408b831e00c601686970166044c0b4800f04be136c330807106ae206c11c8031048502163c5875f010900f601e80328113036c0d1918e80fb01f42ae403d807a00ac0168608810b226c14d403d8d2e044c01e407d903e0bca015c6a5005a00aa03dd079015101c6016819280cb0d2c1a4818f035209cc7594051805a) (ReplayFast.packedGroup 6 0xec01480410d4a1aa404880092282017c2d6809501320224013807a8013024415d8009012a02641638027226e470401c805f014d02ae2b3868d105e331c75187f309620eac2cd83d9027d027604c809c801f02ac0078099012a01e4553804d0062151c0578b69198a32ec59f80750a9a386a057caa7015e010c5ab40af801e0134648400f8062003c0498313007101e602f8078813b04243ef8e3f013902b61f6830d1d1502ae01d804081531984331803c814f0c3436c8e8c814b003451740a38cc60012010c4eb00dd0056010801480230084008400381de000a050c021021d027e0bd8002813b00847a4409b80423d8a04cc02104f50256010826e812700845d140918042457a047c021142d02362dc80028117008417d408980420a02043d2f700050216621800281072b1c001407f99f2000a03ec0211b4d01e64c5800280ef1a0400140738cfe000a038c6c3000501be0108bbc80db00844ca406b8042266a032c021132d018e2f3800280bf17ac001405d804229f2026c5ed00050106343800280531a14001401f80422b4a00bc32d0005002e0018021002e002c2f5804c8033184c001400b8006008401c80411ec64bdc00581bd1ea5002e7aa8017003e002c7d385d91902174400c401f8006005c00f8029153a01dc54f4029800600e454884eb0051007e00b8f550b8e3e9c54e801982be000a00bc0030072005c7aa801f1e9a01cc7388019065a023a00fc01f003100a61968968803300847a580171eaa0c8c738805f1e9a0a3c011827b2091005e00b8019003f008413d8cf480330c647a64017861e3d2a005c00300423d5402e86710ada002c00b85bb059639e4738831705ae3d2a00bc021001601742b6828105be09ec03e8cf5260d002e010800300ba15b433885950aee3d5419b8d5f00722aac16f827b0c0a4cb46ca800b032a046c05f82af1812295c7388f371bda006479a8309017a3d1c431832d023a005c00f8235041e3c7a00cc26b04360064014405d8042018c02e827b18f5018e001802100ba357c01c810905be09ec031832d05a9018e98386550c8e02e4218405d804201740e5860505bd01760108f551ce201f418b8f4b04f63372027cc4b19d6000a01fc003009e312c01f867300b901865f0800280bb000c5f0805b8cc6331a02cc00d1451014e0068a2c80a300344aa404f807200fc001832d136200845de820d005f00845de8663005e0e0a025c2f1256a063c8a581a88083000c1968038807f00fc02084eb16750116010805c8083000c01c832d12f500fe0018039169a0cb44bd804b007e0c54533403f8006012c0208039065a25ec01f804f008a0c5401e40458006008402287a70b720b7a01fc003060e01e4361861d101e205c3a4878b007e20c418a8ac3162a015c5a981171289013e4bd83151681012e0018ceb000600f436181c30ce6075c195804a809b400c7ab404b8d1a1874948880c808b000c29586c31e490106010800300720cb44bd8673177a2c7418a80030d86070c0eb832b198d00f60068a008073000c01c8a73010d00ee33980028073000c01080390ce21a1435286a9007638fc3ef8f4f005900ee001803913163a440398fcd06463f1c1028fd6807300ec01e80391d2100f6084803b1c06023201dcfcd063201cc748805f1faa377c7e34039864641ec7e34033862a01bc62540319caa000a016c02105bd003e016803318962d34331800f187600c40028ab4801f00c40108bdd028e2c1c22c81bb0cc61a64808878b07064a74007403398962d3465c8067034e087c2c1402d969a29540068139005a32e403382fe805b04e417f8033075608c401640339d5e00c63478cbe805b000c331814f197e32ec347806b05fe0fb481c4005860e0012006c02d152231340018021177a2cec0188c4b0d862c3462a89b10d1a04cc2368301027a2e0c3c18ae300ae0032018c0210cc62ef418d802f83a61e0a016c02d18962cec0018c550d1a2c3454889b1047604cc48b402d804200b45de820b00422ef45a48a9900a647ca016c0210d1a2ef410581d48057019c0db40258cde041a010d0690005006e0498b4c80331fdc3bf908f0de6095c064807e802b0d541ab81e2802347948818bd8800b012c81c400384960064001801100720052001c0050006064c0b4868f003600443318005106607640108099046e1b12010c917046e064200dc29500320044331803904450066008869305d6097c43581708023004400c801b10560cbc0a3823d000a00440308021096e0962010c2a500370044016825c80330044002806102fd005691b825c802300140088033004a01c400a8191060e08dc0f64011802205a40f98663000a04bc00a882f105a006c406910500420124158802b03ea458c30d8103060e2aac00c402b888a064a010c00506b605bc0c581b902ce09e478c825b031e0d7c19482d103b5006e0ff8213036607ba008c1f3002100665c684b703c900468008222801f198c34c876b131a0162002c16900220014007868f0382089414286610d321dac0b9813d253208040208248800b003c00280110032006c0b48661038a0884587883f06c21b0429882f6803719840b4868f0d321ddc3b58b0f107e006c010929903dd0086330868f0d321dac09c830310661fec399802106c20d8c0e3886b019e04c41768b2b0c6a)))) (q (q (ReplayFast.packedGroup 5 0x7e00085c50cbe4afc5a9401d80be000200dc04d00010066000804d0629005655380010b8a382c08c4001802e006400d89cd005a1a3400d8045003a25e414a8605003e2c3c3c1802f10de458c1c1837f13120cdc00a835f0d2e0bc48e780010eb605e404f807f0256032a00fc01b13910076016801f0c0e007405d801b12f6422c0979237127605144c4401f803625ec4b4801f00d601b4346819f0bb215f200fc01b12d200bc00e897912f600dc00f89e1135e01d200fc68d0afe20b44378b3f06be1f444c489b70096021c4eb401d803601444bd801d027225e44b4810113c201b43468007011e2b5200ec01b12d2006c013897a803700ec043801f003a04dc037801b041a00c434686630049007e00f801d8076021c5a68021003a2d3200fc019006a01bc275803500621a3402e8039027a007a01cc03500621a3401f806e806b006401a801d00621a3401c8af1007f228417f82310e860eac8ed4039953a08dc4504037805e021a01ac01d0032312a00ec20d003900c662a801909d63222001c07100ad00060018000805f026c0004017802e0002015c073000100a6007805b0079009e4ae804912c9009656a806e804700fc4df401d89d600bc59d4011862a0162005c68d0009001e006814b0152001c1038d4915a9001e0008095013200b404d896912f600440679237131204041aa80a101be26a40058105000d00464bd80710a5203d4041898904a600443f287f513c1004e14a802c80230184015400f801a28d2004c0670b0500060168099004600a47ed803b012a002400e801100fa0b2418e808502c605940208027084600a40098429001e3f2c15e810d0e0201e40128001052a3f449748275008a041c3cd854f04a243fc177824f1f8500760148023004e00ec020842f003a00e2014c02700f2182a00ec0270076010403c8031001200a40bb8cd100d23f6c216854d169a312c5c6801d1f9500a6013803b008210b4018898300f6312c7a284e31f95008e0188009042d004e01d8041004e013454f8a6d00f2171400780ab020d004601c803b0082009c026807900521aa4353869b0d4a00240008031012a182c2a380112602339c12680b9090200dc01a802307422b1417881351ace022c16e8013138a0c747d78e7f0586223407f8165070d0046018803b012a151c01380790c1600e4020804d01220024000800f027e0eac04480931fb63a5c2a6808104ce2b1402a884f063e0d7c0084093804e01e4083408980760104013804d00f2003c3468a9f0ae6041a013c03b005200c4013407b8aa615347cd40278132024c04e8039015a33d405340098012025404c8da48013) (ReplayFast.packedGroup 4 0x7c59f80148017001c00f8663000200542e2811918d201d42588313009d00260128142800f001c0078014800f005c0038053003e198c00a83151352002c4f04007800e00240298315002e2572003c00900a60c54185801700a6007c09c8045000e275a004c025001200042e2801f002a298c2588029047600042e280672655002600085c5003e005411d800918960c4c03a400f803e0044024800e8023007c11d80010b8a0022006c045002e007c010802f001a004400c801b18d213ac65c401b8d1a009496180768033003400f80210b2a2cbc19592c080230034010801f0b2a00544f0868d04324b02006c00d003e005400c8663003600440188033028e267426680230616009c4ed403380a2254c4ad40318036143c4ab85950061004600c801b0b2a00cc287801100633c5c046401180360042013c0250d1a00042e286050036479400292bf06c2262404b89610a5a26b2006c01f002e003400d891d00021714015400d802e06ec0a5800d003e04e40108595000e023c3058f2e8033005c013802100622c2c576801912ed00c600f8015046e00c400f876705fa18c41eb40318dca4202015c68d2581009e00085c50d1a4b0400f402580560002010c01f0086005200fc02d0002007c5a7804d002e25ec596850f062a00f404680470331)) (q (ReplayFast.packedGroup 2 0x34636868d014a007c00a8663028e001460e4009800e0004031800d002e0024625831513b1002600b89a0800f007c00a80070c5a055c59740078012003c00a800b000e007c3318005005a04bc8458017166d00260078001002a1714003801f0cc6001409e8011005630fc04a80088023198c08c8b0a801f) (q (ReplayFast.packedGroup 1 0x1403289e30016003c4d58003028e26243a88784801f0034003800100c600144f1868d003e028c00a400b801a004c4ba4005862a00b4003800100c6) (ReplayFast.packedGroup 0 0x400e800d020d000600b8009000e0004031801f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33106 : (runProg 6 (evenMask 217) (s33106,get4 s33106 0) p33106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h43 h44 h46 h54 h55 h56 h64 h80 h84 h88 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R (R Z4942 u90 90) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R (R (R Z5679 u43 43) u107 107) u127 127),Z1825,Z1825⟩,⟨(R Z2744 u54 54),Z6474,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z165,Z4098,Z165,Z165⟩,⟨Z1046,(R (R (R Z5129 u43 43) u84 84) u107 107),Z1046,Z1046⟩,⟨Z1971,(R (R Z5796 u43 43) u107 107),Z1971,Z1971⟩,⟨(R Z3118 u108 108),(R (R Z6783 u28 28) u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4480 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),Z5290,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2268 44),Z6012,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3382,Z7017,Z3382,Z3382⟩⟩,⟨⟨Z586,(R Z4794 u90 90),Z586,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5540,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),Z6224,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3614,(R Z7298 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5003 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5715 u106 106),Z1848,Z1848⟩,⟨(R u57 Z2935 57),(R (R Z6566 u28 28) u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z5160 u43 43) u84 84) u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3199 126),Z6864,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4594 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1390 91),(R Z5344 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2346,Z6054,Z2346,Z2346⟩,⟨Z3430,(R Z7067 u55 55),Z3430,Z3430⟩⟩,⟨⟨Z625,(R (R Z4840 u43 43) u107 107),Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5568 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z6292 u55 55),Z2642,Z2642⟩,⟨Z3649,(R Z7461 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z5027 u43 43) u107 107),Z909,Z909⟩,⟨Z1874,Z5745,Z1874,Z1874⟩,⟨(R u121 Z2952 121),Z6646,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,(R Z4283 u90 90),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z5852 u127 127),Z2058,Z2058⟩,⟨(R (R Z3235 u55 55) u64 64),Z6898,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z464,(R Z4691 u127 127),Z464,Z464⟩,⟨Z1475,(R (R Z5376 u90 90) u106 106),Z1475,Z1475⟩,⟨(R Z2449 u107 107),Z6106,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R Z7134 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z657,(R (R Z4868 u43 43) u107 107),Z657,Z657⟩,⟨Z1741,(R (R Z5617 u43 43) u107 107),Z1741,Z1741⟩,⟨Z2664,(R Z6338 u80 80),Z2664,Z2664⟩,⟨Z3712,(R (R Z7596 u28 28) u55 55),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4035 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z958 91),(R Z5065 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6725,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4407 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z5266,(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5970 u80 80),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3328,(R Z6934 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u91 Z531 91),(R Z4747 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1557,(R Z5401 u90 90),Z1557,Z1557⟩,⟨(R (R Z2505 u80 80) u108 108),Z6162,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3563,Z7183,Z3563,Z3563⟩⟩,⟨⟨(R Z704 u80 80),(R Z4893 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1790 u43 43),Z5645,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2685 56),(R Z6409 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3756,Z7800,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R (R Z4948 u90 90) u117 117),Z771,Z771⟩,⟨(R u44 Z1829 44),(R Z5692 u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6492 u55 55),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4116,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1054,(R Z5140 u84 84),Z1054,Z1054⟩,⟨Z1975,(R (R (R Z5801 u43 43) u107 107) u127 127),Z1975,Z1975⟩,⟨(R Z3123 u108 108),(R Z6808 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4531,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u91 Z1372 91),Z5301,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2318 u46 46),Z6024,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,Z7025,Z3388,Z3388⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4817 u43 43) u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u88 Z1650 88),(R Z5549 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2605,Z6238,Z2605,Z2605⟩,⟨Z3618,Z7341,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5012 u43 43) u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,(R (R Z5719 u43 43) u107 107),Z1856,Z1856⟩,⟨(R u57 Z2940 57),Z6584,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,Z4211,Z268,Z268⟩,⟨(R u88 Z1106 88),(R Z5165 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u71 Z2021 71),(R Z5824 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z6884,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4614 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1426 91),(R (R Z5353 u90 90) u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2388 126),Z6068,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R (R Z7072 u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z635,Z4853,Z635,Z635⟩,⟨Z1706,(R Z5582 u117 117),Z1706,Z1706⟩,⟨Z2646,(R Z6302 u80 80),Z2646,Z2646⟩,⟨Z3665,(R Z7474 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5032 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R (R Z5753 u43 43) u106 106) u107 107),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6656,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4306 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5206 u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2071,(R Z5862 u127 127),Z2071,Z2071⟩,⟨(R (R Z3315 u120 120) u127 127),Z6911,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4715 u117 117),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1495,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1495,Z1495⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6111 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3510,Z7145,Z3510,Z3510⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4872 u43 43) u107 107) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1754,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1754,Z1754⟩,⟨Z2668,(R Z6362 u28 28),Z2668,Z2668⟩,⟨Z3726,(R Z7746 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R (R (R (R Z5079 u43 43) u84 84) u90 90) u107 107),Z974,Z974⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5778 u106 106) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3018,Z6734,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),Z4427,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5273 u106 106) u117 117),Z1235,Z1235⟩,⟨(R u44 Z2254 44),Z5978,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3351,(R Z6961 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z548,(R (R (R Z4759 u43 43) u84 84) u107 107),Z548,Z548⟩,⟨(R Z1574 u27 27),(R (R Z5411 u90 90) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2512 57),(R Z6174 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7197 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4905 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1797,(R (R Z5654 u43 43) u107 107),Z1797,Z1797⟩,⟨Z2695,Z6416,Z2695,Z2695⟩,⟨Z3775,Z7825,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,Z4977,Z780,Z780⟩,⟨(R u44 Z1833 44),Z5700,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6544 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4146 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5148 u43 43) u84 84) u106 106) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),(R (R (R Z5806 u43 43) u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4553 u43 43) u106 106) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R (R Z5309 u117 117) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2325,Z6032,Z2325,Z2325⟩,⟨Z3415,(R Z7043 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z606,(R (R Z4829 u43 43) u107 107),Z606,Z606⟩,⟨(R u1 Z1666 1),(R (R Z5557 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6256 u28 28),Z2611,Z2611⟩,⟨Z3633,(R Z7404 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5017 u106 106) u117 117),Z864,Z864⟩,⟨(R Z1865 u108 108),(R (R (R Z5724 u43 43) u107 107) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2944 57),Z6604,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,Z4231,Z287,Z287⟩,⟨(R u88 Z1114 88),(R (R Z5174 u84 84) u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2030,(R (R Z5834 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u126 Z3207 126),Z6888,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z446,Z4623,Z446,Z446⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5361 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2401,Z6083,Z2401,Z2401⟩,⟨Z3456,(R Z7085 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z646,(R (R (R Z4859 u43 43) u106 106) u107 107),Z646,Z646⟩,⟨Z1724,Z5590,Z1724,Z1724⟩,⟨Z2652,(R Z6316 u80 80),Z2652,Z2652⟩,⟨Z3675,(R Z7568 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3988 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,(R Z5038 u117 117),Z921,Z921⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5757 u43 43) u106 106) u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),Z6680,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4375,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),Z5926,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4734,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1499,(R (R (R Z5385 u43 43) u90 90) u107 107),Z1499,Z1499⟩,⟨Z2463,Z6122,Z2463,Z2463⟩,⟨Z3521,(R Z7162 u55 55),Z3521,Z3521⟩⟩,⟨⟨Z684,Z4877,Z684,Z684⟩,⟨Z1761,Z5626,Z1761,Z1761⟩,⟨(R u56 Z2673 56),Z6380,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3733,(R (R Z7753 u28 28) u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5105 u84 84) u106 106),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1955,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1955,Z1955⟩,⟨(R u121 Z3046 121),Z6743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4436 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5278 u43 43) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2258 44),(R Z5990 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨(R u44 Z555 44),Z4776,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1582,(R (R Z5512 u43 43) u107 107),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7255 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z4913 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u107 107),(R (R Z5668 u106 106) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6432,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4987 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z5709 u106 106),Z1837,Z1837⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R Z6552 u28 28),(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4156 u43 43) u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z5156 u84 84) u106 106) u127 127),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1995 7),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6856,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4567 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1386 91),(R (R Z5336 u90 90) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2339,(R Z6044 u80 80),Z2339,Z2339⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩,⟨⟨Z618,(R Z4834 u117 117),Z618,Z618⟩,⟨(R u65 Z1692 65),Z5561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z6272,Z2629,Z2629⟩,⟨Z3642,(R (R Z7446 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z877,(R (R Z5022 u43 43) u107 107),Z877,Z877⟩,⟨(R Z1869 u108 108),Z5736,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2948 57),Z6632,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z292,(R (R Z4274 u90 90) u106 106),Z292,Z292⟩,⟨Z1121,(R Z5181 u84 84),Z1121,Z1121⟩,⟨(R u56 Z2046 56),(R Z5842 u127 127),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3230,Z6893,Z3230,Z3230⟩⟩,⟨⟨Z459,(R Z4659 u117 117),Z459,Z459⟩,⟨(R Z1469 u30 30),(R Z5371 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u43 43),Z6094,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3471,(R Z7129 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z651,(R Z4863 u106 106),Z651,Z651⟩,⟨Z1735,(R Z5604 u117 117),Z1735,Z1735⟩,⟨Z2660,(R Z6328 u80 80),Z2660,Z2660⟩,⟨Z3690,(R Z7591 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u27 27),Z5045,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1924,(R (R Z5764 u106 106) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2964 121),(R Z6708 u55 55),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4387 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 Z1210 88),(R Z5248 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z3324,Z6926,Z3324,Z3324⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4743,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u126 Z1541 126),(R Z5392 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,Z6136,Z2488,Z2488⟩,⟨Z3530,(R Z7171 u55 55),Z3530,Z3530⟩⟩,⟨⟨(R Z700 u80 80),Z4884,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨(R u56 Z2679 56),Z6394,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3741,(R Z7766 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4087 u43 43) u107 107),Z161,Z161⟩,⟨Z1032,(R (R (R Z5118 u43 43) u84 84) u107 107),Z1032,Z1032⟩,⟨Z1963,(R (R Z5791 u43 43) u107 107),Z1963,Z1963⟩,⟨(R u44 Z3079 44),Z6756,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u7 Z336 7),Z4464,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5284 u43 43) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2262 44),Z6002,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4789 u90 90) u106 106),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u91 Z1591 91),(R (R Z5523 u43 43) u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2576,Z6208,Z2576,Z2576⟩,⟨Z3606,Z7278,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z742 71),Z4924,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1820 44),(R (R Z5674 u43 43) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2738,(R Z6456 u28 28),Z2738,Z2738⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z4944 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1826 44),(R Z5683 u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u126 Z2815 126),Z6476,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z166,Z4099,Z166,Z166⟩,⟨Z1047,(R Z5132 u84 84),Z1047,Z1047⟩,⟨Z1972,(R (R Z5797 u43 43) u107 107),Z1972,Z1972⟩,⟨Z3119,(R Z6786 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4519 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5294 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨Z3384,Z7020,Z3384,Z3384⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4795 u90 90) u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5542 u43 43) u106 106) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u54 54),Z6226,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3615,(R Z7300 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z5004,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,(R (R Z5716 u106 106) u127 127),Z1850,Z1850⟩,⟨(R u57 Z2936 57),(R (R Z6568 u28 28) u55 55),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4175 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1103 88),(R (R (R (R Z5161 u43 43) u84 84) u107 107) u117 117),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u71 Z2016 71),(R Z5819 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z6866,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4595 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R (R Z5348 u90 90) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2377 126),Z6056,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7068 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z628,Z4842,Z628,Z628⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z6294 u80 80),Z2643,Z2643⟩,⟨Z3651,(R Z7466 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5029,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6648,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z297,(R Z4288 u90 90),Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z5198 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z5855,Z2061,Z2061⟩,⟨(R u126 Z3302 126),Z6899,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z467,(R Z4695 u117 117),Z467,Z467⟩,⟨Z1485,(R (R Z5377 u90 90) u106 106),Z1485,Z1485⟩,⟨(R (R Z2450 u107 107) u127 127),Z6107,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3503,(R Z7135 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R Z4869 u43 43) u107 107),Z663,Z663⟩,⟨Z1744,(R (R Z5618 u43 43) u107 107),Z1744,Z1744⟩,⟨Z2665,(R Z6340 u80 80),Z2665,Z2665⟩,⟨Z3713,(R (R Z7651 u28 28) u55 55),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z961 91),(R Z5066 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5773 u106 106) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6731,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4408 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R (R Z5268 u43 43) u106 106) u107 107),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R u44 Z2151 44),(R Z5972 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3333,(R (R Z6936 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z541 u107 107),Z4749,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1562,(R (R Z5402 u90 90) u127 127),Z1562,Z1562⟩,⟨(R (R Z2506 u80 80) u108 108),Z6164,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3564,(R (R Z7192 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z4897 u127 127),Z705,Z705⟩,⟨(R Z1791 u43 43),(R Z5648 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2686,(R Z6410 u28 28),Z2686,Z2686⟩,⟨Z3757,Z7810,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z774,(R Z4950 u90 90),Z774,Z774⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z189,(R Z4119 u127 127),Z189,Z189⟩,⟨Z1060,(R Z5142 u84 84),Z1060,Z1060⟩,⟨Z1976,(R (R Z5802 u43 43) u107 107),Z1976,Z1976⟩,⟨Z3124,(R Z6840 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z367 71),(R Z4539 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1373 91),(R Z5302 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2319 u46 46),(R Z6028 u55 55),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,(R Z7026 u55 55),Z3390,Z3390⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4818,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z5551 u43 43) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2607,Z6240,Z2607,Z2607⟩,⟨Z3619,Z7365,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5013 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R (R Z5720 u43 43) u107 107),Z1857,Z1857⟩,⟨(R u57 Z2941 57),Z6592,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4215 u106 106),Z269,Z269⟩,⟨Z1108,(R (R Z5168 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z6885,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4615 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z5354 u43 43) u90 90) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),Z6076,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3449,(R Z7075 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z637,Z4854,Z637,Z637⟩,⟨Z1712,(R (R Z5583 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2647,(R Z6304 u80 80),Z2647,Z2647⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3979 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),Z5034,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R (R (R Z5754 u43 43) u106 106) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4307 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5231 u117 117),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2074,(R (R Z5865 u117 117) u127 127),Z2074,Z2074⟩,⟨Z3317,Z6912,Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4718 u117 117) u127 127),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1496,(R (R (R Z5382 u43 43) u90 90) u107 107),Z1496,Z1496⟩,⟨Z2454,(R Z6112 u80 80),Z2454,Z2454⟩,⟨Z3512,Z7147,Z3512,Z3512⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4874 u43 43) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1757,(R (R Z5623 u43 43) u107 107),Z1757,Z1757⟩,⟨Z2670,(R Z6364 u28 28),Z2670,Z2670⟩,⟨Z3727,(R (R Z7747 u28 28) u55 55),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R (R Z5081 u84 84) u90 90),Z980,Z980⟩,⟨Z1951,(R (R Z5779 u106 106) u117 117),Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R Z6738 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4431 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5275 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2255 44),Z5980,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z550 44),Z4770,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1579 u27 27),(R (R Z5413 u90 90) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 Z2518 57),(R Z6176 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z7217 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4910 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u107 107),Z5655,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2700,Z6424,Z2700,Z2700⟩,⟨Z3776,Z7835,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R (R Z4982 u43 43) u107 107),Z783,Z783⟩,⟨Z1834,(R Z5703 u117 117),Z1834,Z1834⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6548 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z194,(R Z4147 u84 84),Z194,Z194⟩,⟨(R Z1075 u117 117),(R (R Z5149 u84 84) u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4554 u43 43) u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1379 91),(R Z5312 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z6036,Z2332,Z2332⟩,⟨Z3417,Z7048,Z3417,Z3417⟩⟩,⟨⟨Z609,Z4830,Z609,Z609⟩,⟨(R u1 Z1672 1),(R (R (R Z5558 u43 43) u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2612,Z6260,Z2612,Z2612⟩,⟨Z3635,(R (R Z7413 u28 28) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,(R Z5019 u106 106),Z866,Z866⟩,⟨(R Z1866 u108 108),(R Z5728 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2945 57),Z6610,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R Z4239 u117 117),Z288,Z288⟩,⟨(R u88 Z1115 88),(R Z5176 u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2041,(R Z5837 u127 127),Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z6889,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z452,Z4624,Z452,Z452⟩,⟨Z1447,(R (R Z5363 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2404,Z6084,Z2404,Z2404⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z647,(R Z4860 u106 106),Z647,Z647⟩,⟨Z1726,(R Z5594 u117 117),Z1726,Z1726⟩,⟨Z2656,(R Z6318 u80 80),Z2656,Z2656⟩,⟨Z3677,(R Z7588 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5040,Z924,Z924⟩,⟨(R Z1921 u117 117),(R (R (R Z5759 u43 43) u106 106) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),Z6682,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4379,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),Z5934,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z493,Z4739,Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5386 u43 43) u90 90) u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2472 44),Z6124,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3522,Z7164,Z3522,Z3522⟩⟩,⟨⟨Z686,(R Z4879 u117 117),Z686,Z686⟩,⟨(R Z1762 u106 106),Z5627,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2675,Z6382,Z2675,Z2675⟩,⟨Z3735,(R Z7757 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R (R Z5106 u43 43) u84 84) u107 107),Z1023,Z1023⟩,⟨Z1957,(R (R Z5788 u106 106) u127 127),Z1957,Z1957⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6747 u55 55),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4439,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5279 u43 43) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2259 44),(R Z5992 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3359,Z6979,Z3359,Z3359⟩⟩,⟨⟨Z557,Z4777,Z557,Z557⟩,⟨(R u91 Z1584 91),(R Z5517 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7260,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R Z4915 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R Z5670 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2716 u84 84),Z6438,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1838 44),(R Z5710 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R Z6559 u28 28),(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z5157 u43 43) u84 84) u107 107),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),Z6858,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4571 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1387 91),(R Z5338 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z6046,Z2342,Z2342⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z4837 u127 127),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5562 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u55 55),Z6276,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3644,(R (R Z7450 u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z879,(R (R Z5023 u43 43) u107 107),Z879,Z879⟩,⟨(R Z1870 u108 108),(R Z5737 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2949 121),Z6634,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z293,(R (R Z4275 u90 90) u106 106),Z293,Z293⟩,⟨Z1127,(R Z5185 u84 84),Z1127,Z1127⟩,⟨(R u56 Z2047 56),(R Z5846 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3232 u55 55) u64 64),Z6894,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z460,Z4666,Z460,Z460⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5373 u43 43) u90 90) u106 106) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,(R Z6100 u55 55),Z2429,Z2429⟩,⟨Z3472,(R Z7130 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z652,(R (R Z4864 u106 106) u117 117),Z652,Z652⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨Z2661,(R Z6330 u80 80),Z2661,Z2661⟩,⟨Z3691,(R Z7592 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u27 27),(R (R Z5053 u117 117) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1925,(R Z5766 u106 106),Z1925,Z1925⟩,⟨Z2965,(R Z6710 u55 55),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4388 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 Z1222 88),(R (R Z5249 u43 43) u107 107),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z6927,Z3325,Z3325⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4744,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u126 Z1542 126),(R Z5395 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6144,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3531,(R Z7172 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R Z701 u80 80),(R Z4888 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1787 u43 43),(R Z5634 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2681,(R Z6398 u55 55),Z2681,Z2681⟩,⟨Z3750,(R (R Z7767 u28 28) u55 55),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z162,Z4091,Z162,Z162⟩,⟨Z1034,(R Z5119 u84 84),Z1034,Z1034⟩,⟨Z1965,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1965,Z1965⟩,⟨(R (R Z3093 u28 28) u64 64),Z6757,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4473 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1296,Z5285,Z1296,Z1296⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6004,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩,⟨⟨Z574,(R (R (R Z4790 u43 43) u90 90) u107 107),Z574,Z574⟩,⟨(R Z1603 u127 127),Z5525,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2581 u54 54),Z6212,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3610,(R Z7293 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),Z4929,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R (R Z5675 u43 43) u107 107),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u55 55),Z6460,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z769,(R Z4946 u90 90),Z769,Z769⟩,⟨(R u44 Z1827 44),Z5685,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z2816 126),Z6482,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z182,(R Z4107 u117 117),Z182,Z182⟩,⟨Z1049,(R Z5136 u84 84),Z1049,Z1049⟩,⟨Z1973,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1973,Z1973⟩,⟨(R Z3120 u108 108),(R Z6788 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4523,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u91 Z1369 91),Z5296,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2310,Z6020,Z2310,Z2310⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4797 u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u88 Z1637 88),(R Z5543 u106 106),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2596,(R Z6232 u55 55),Z2596,Z2596⟩,⟨Z3616,(R Z7322 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z5005,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R (R Z5717 u43 43) u107 107),Z1851,Z1851⟩,⟨(R u57 Z2938 57),Z6576,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z247,(R Z4184 u84 84),Z247,Z247⟩,⟨(R u88 Z1104 88),(R (R (R Z5163 u43 43) u84 84) u107 107),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),Z6875,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4600 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R Z5350 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2382 126),(R Z6062 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R Z7069 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z631,Z4851,Z631,Z631⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z6296 u80 80),Z2644,Z2644⟩,⟨Z3661,(R Z7469 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5030,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5749 u117 117) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2954 121),(R Z6652 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z298,(R Z4291 u90 90),Z298,Z298⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5199 u43 43) u90 90) u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2067,(R Z5856 u127 127),Z2067,Z2067⟩,⟨(R u126 Z3303 126),(R Z6900 u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z477,Z4704,Z477,Z477⟩,⟨Z1487,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1487,Z1487⟩,⟨(R Z2451 u127 127),Z6108,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,(R (R Z7136 u28 28) u55 55),Z3505,Z3505⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4870 u43 43) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1750,(R (R Z5619 u43 43) u107 107),Z1750,Z1750⟩,⟨Z2666,(R Z6342 u80 80),Z2666,Z2666⟩,⟨Z3715,(R Z7659 u55 55),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u127 127),Z88,Z88⟩,⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5774 u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6732,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4413,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5269 u106 106),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R Z2161 u46 46),Z5974,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,(R Z6939 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z546,(R Z4750 u127 127),Z546,Z546⟩,⟨Z1568,(R (R Z5404 u90 90) u117 117),Z1568,Z1568⟩,⟨Z2507,(R Z6168 u55 55),Z2507,Z2507⟩,⟨Z3566,(R Z7193 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z4899 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1792,(R (R Z5649 u117 117) u127 127),Z1792,Z1792⟩,⟨Z2690,(R Z6411 u28 28),Z2690,Z2690⟩,⟨Z3759,Z7821,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,Z4971,Z777,Z777⟩,⟨Z1831,Z5696,Z1831,Z1831⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6538 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4123 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1072 u117 117),(R Z5146 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4548,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u91 Z1375 91),(R Z5303 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2320 u46 46),Z6030,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,(R Z7038 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4819,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1659,(R (R Z5552 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2608,Z6244,Z2608,Z2608⟩,⟨Z3620,Z7381,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z5015 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1860,Z1860⟩,⟨(R u57 Z2942 57),(R Z6600 u55 55),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R (R Z4219 u43 43) u107 107),Z270,Z270⟩,⟨Z1112,(R Z5170 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z5828 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),(R Z6886 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R (R Z4616 u43 43) u107 107),Z436,Z436⟩,⟨(R u91 Z1430 91),(R Z5356 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2394 126),Z6080,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,(R Z7077 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z641,(R Z4855 u117 117),Z641,Z641⟩,⟨Z1713,(R Z5586 u127 127),Z1713,Z1713⟩,⟨Z2649,(R (R Z6310 u28 28) u80 80),Z2649,Z2649⟩,⟨Z3671,(R Z7529 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5035 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,(R (R (R Z5755 u43 43) u106 106) u107 107),Z1902,Z1902⟩,⟨(R u121 Z2958 121),Z6666,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4311 u90 90) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),(R (R Z5871 u117 117) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4719 u117 117) u127 127),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1497,(R (R (R Z5383 u43 43) u90 90) u107 107),Z1497,Z1497⟩,⟨(R u44 Z2459 44),Z6114,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4875 u43 43) u107 107) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1759 u106 106),(R (R (R Z5624 u43 43) u107 107) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2671 56),Z6376,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3729,(R Z7749 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R Z5082 u84 84) u90 90),Z986,Z986⟩,⟨Z1952,(R (R Z5782 u106 106) u127 127),Z1952,Z1952⟩,⟨(R u57 Z3020 57),Z6740,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4433 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z5276 u106 106) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2256 44),Z5982,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3353,(R Z6972 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z551,Z4771,Z551,Z551⟩,⟨(R u91 Z1580 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2535 121),Z6178,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7233,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4911 u84 84) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨Z2706,Z6428,Z2706,Z2706⟩,⟨Z3778,(R Z7842 u55 55),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4983,Z811,Z811⟩,⟨(R u44 Z1835 44),(R (R Z5704 u117 117) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6550 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4151 u84 84) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5150 u84 84) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5809 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4555 u43 43) u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1381 91),(R (R Z5330 u90 90) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2334,Z6040,Z2334,Z2334⟩,⟨Z3420,(R Z7053 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z612,Z4832,Z612,Z612⟩,⟨(R u1 Z1675 1),Z5559,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6268,Z2613,Z2613⟩,⟨Z3637,(R Z7416 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z869,(R (R Z5020 u106 106) u127 127),Z869,Z869⟩,⟨Z1867,Z5730,Z1867,Z1867⟩,⟨(R u57 Z2946 57),Z6622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R Z4259 u90 90),Z290,Z290⟩,⟨(R u88 Z1118 88),(R (R Z5177 u84 84) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u56 Z2042 56),(R Z5839 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3209 126),(R Z6891 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z453,Z4627,Z453,Z453⟩,⟨Z1461,(R (R (R Z5364 u43 43) u90 90) u107 107),Z1461,Z1461⟩,⟨(R Z2422 u43 43),Z6090,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3469,Z7102,Z3469,Z3469⟩⟩,⟨⟨Z649,(R Z4861 u106 106),Z649,Z649⟩,⟨Z1729,(R (R Z5599 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2657,(R Z6322 u80 80),Z2657,Z2657⟩,⟨Z3679,(R Z7589 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u27 27),(R Z5041 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1922 u117 117),(R (R (R (R Z5760 u43 43) u106 106) u107 107) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),Z6684,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4382 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5243 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),(R Z5950 u55 55),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨(R Z514 u27 27),(R Z4741 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1535 126),(R (R (R Z5388 u43 43) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6130 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,Z7165,Z3524,Z3524⟩⟩,⟨⟨Z695,Z4881,Z695,Z695⟩,⟨(R Z1763 u106 106),(R Z5628 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2677 56),Z6390,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3738,(R Z7761 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4082 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1024,(R Z5107 u84 84),Z1024,Z1024⟩,⟨Z1961,(R (R Z5789 u43 43) u107 107),Z1961,Z1961⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6749 u80 80),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2260 44),Z5996,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3372,(R Z6981 u55 55),Z3372,Z3372⟩⟩,⟨⟨(R u44 Z559 44),Z4779,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u91 Z1585 91),Z5519,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7270,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z4916 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R (R Z5672 u43 43) u107 107),Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),Z6440,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4992 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z5712 u106 106),Z1845,Z1845⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z5158 u43 43) u84 84) u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R (R Z5816 u43 43) u107 107) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3197 126),Z6860,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4575 u106 106) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1388 91),(R (R Z5342 u90 90) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨Z3427,(R Z7058 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z621,Z4838,Z621,Z621⟩,⟨(R u65 Z1695 65),Z5564,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u55 55),Z6284,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3645,(R (R Z7451 u28 28) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R (R Z5024 u43 43) u107 107),Z882,Z882⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6636,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z294,(R (R Z4276 u90 90) u106 106),Z294,Z294⟩,⟨Z1129,(R (R Z5188 u84 84) u117 117),Z1129,Z1129⟩,⟨Z2052,(R Z5848 u117 117),Z2052,Z2052⟩,⟨(R (R Z3233 u55 55) u64 64),Z6895,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z461,(R Z4671 u127 127),Z461,Z461⟩,⟨(R Z1471 u30 30),(R (R Z5374 u90 90) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2431,Z6102,Z2431,Z2431⟩,⟨Z3475,(R Z7131 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z653,(R Z4866 u106 106),Z653,Z653⟩,⟨Z1738,(R (R (R Z5608 u43 43) u106 106) u107 107),Z1738,Z1738⟩,⟨Z2662,(R Z6332 u80 80),Z2662,Z2662⟩,⟨Z3696,(R Z7594 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4014 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z943 u27 27),(R Z5056 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1928,(R Z5768 u106 106),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6712 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4391,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5251,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z6931 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z522 91),Z4745,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u126 Z1546 126),(R Z5397 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6148,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3533,(R Z7173 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z702 u80 80),Z4889,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1788,(R Z5637 u127 127),Z1788,Z1788⟩,⟨(R u56 Z2683 56),(R Z6400 u55 55),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3752,(R (R Z7768 u28 28) u55 55),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z163,Z4092,Z163,Z163⟩,⟨Z1038,(R Z5120 u84 84),Z1038,Z1038⟩,⟨Z1966,(R (R Z5794 u43 43) u107 107),Z1966,Z1966⟩,⟨Z3102,Z6759,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z339 7),(R Z4474 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5286,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R Z2266 u43 43) 44),Z6008,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3378,Z7004,Z3378,Z3378⟩⟩,⟨⟨Z575,(R Z4791 u90 90),Z575,Z575⟩,⟨Z1606,(R Z5528 u117 117),Z1606,Z1606⟩,⟨(R Z2582 u54 54),Z6214,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3611,(R Z7295 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1823 44),(R (R (R Z5676 u43 43) u107 107) u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6468,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R Z4947 u90 90),Z770,Z770⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨(R u126 Z2818 126),Z6484,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z185,Z4114,Z185,Z185⟩,⟨Z1051,(R (R Z5138 u84 84) u106 106),Z1051,Z1051⟩,⟨Z1974,(R (R Z5800 u43 43) u107 107),Z1974,Z1974⟩,⟨(R Z3121 u108 108),(R Z6796 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z364 71),Z4527,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1370 91),(R Z5297 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2316 u46 46),Z6022,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,Z7024,Z3386,Z3386⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4815,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u88 Z1643 88),(R Z5544 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2602,(R Z6236 u80 80),Z2602,Z2602⟩,⟨Z3617,Z7338,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R (R Z5718 u43 43) u107 107),Z1854,Z1854⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4191 u90 90),Z267,Z267⟩,⟨(R u88 Z1105 88),(R (R (R (R Z5164 u43 43) u84 84) u107 107) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2019 71),(R Z5822 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z6876,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z5352 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2384 126),(R Z6064 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R Z7070 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z632,Z4852,Z632,Z632⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R Z6300 u80 80),Z2645,Z2645⟩,⟨Z3663,(R Z7472 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3974,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z5031,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R Z5752 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z6654,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4299 u90 90) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5201 u90 90),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2069,(R (R Z5859 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3306 126),Z6905,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4707 u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1490,(R (R Z5380 u90 90) u106 106),Z1490,Z1490⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6110 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3506,Z7140,Z3506,Z3506⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4871 u43 43) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1751,(R (R Z5620 u43 43) u107 107),Z1751,Z1751⟩,⟨(R u56 Z2667 56),(R (R Z6348 u55 55) u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3725,(R Z7743 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R (R (R Z5078 u84 84) u90 90) u106 106),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5777 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6733 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4414,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z5270 u106 106),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨(R u44 Z2253 44),Z5976,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3341,(R Z6940 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z547,(R (R Z4758 u84 84) u106 106),Z547,Z547⟩,⟨Z1569,(R Z5406 u90 90),Z1569,Z1569⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7195 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4900 u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,(R Z5652 u127 127),Z1794,Z1794⟩,⟨Z2694,(R Z6412 u28 28),Z2694,Z2694⟩,⟨Z3763,Z7824,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,(R Z4975 u117 117),Z779,Z779⟩,⟨(R u44 Z1832 44),(R Z5698 u117 117),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6542 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4127 u84 84) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1073 u117 117),(R (R Z5147 u84 84) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5805 u43 43) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,(R Z4551 u127 127),Z387,Z387⟩,⟨(R u91 Z1376 91),(R Z5308 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2323,Z6031,Z2323,Z2323⟩,⟨Z3413,Z7039,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4822 u117 117),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5554 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6248,Z2610,Z2610⟩,⟨Z3632,Z7383,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R Z5016 u106 106),Z859,Z859⟩,⟨Z1863,(R (R Z5723 u43 43) u107 107),Z1863,Z1863⟩,⟨(R u57 Z2943 57),Z6602,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z271,Z4227,Z271,Z271⟩,⟨(R u88 Z1113 88),(R Z5172 u84 84),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2024,(R Z5833 u117 117),Z2024,Z2024⟩,⟨(R u126 Z3206 126),Z6887,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,(R (R (R Z4619 u43 43) u107 107) u127 127),Z440,Z440⟩,⟨Z1439,(R (R Z5359 u90 90) u117 117),Z1439,Z1439⟩,⟨(R Z2396 u106 106),Z6082,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3455,(R (R Z7081 u55 55) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z644,(R Z4858 u127 127),Z644,Z644⟩,⟨Z1723,(R (R Z5589 u43 43) u107 107),Z1723,Z1723⟩,⟨Z2651,(R (R Z6312 u28 28) u80 80),Z2651,Z2651⟩,⟨Z3674,(R (R Z7530 u28 28) u55 55),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨Z1919,(R (R (R Z5756 u43 43) u106 106) u107 107),Z1919,Z1919⟩,⟨(R u121 Z2959 121),(R Z6672 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4371,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R (R Z5238 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,Z5890,Z2078,Z2078⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4732 u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1498,(R (R (R Z5384 u43 43) u90 90) u107 107),Z1498,Z1498⟩,⟨(R u44 Z2461 44),Z6118,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3519,Z7158,Z3519,Z3519⟩⟩,⟨⟨Z683,Z4876,Z683,Z683⟩,⟨(R Z1760 u106 106),Z5625,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2672 56),Z6378,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3732,(R Z7752 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5086 u84 84) u90 90),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1954,(R (R Z5784 u106 106) u117 117),Z1954,Z1954⟩,⟨(R u57 Z3029 57),Z6741,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4435 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R Z5277 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2257 44),Z5984,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4775 u43 43) u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1581,(R (R Z5417 u90 90) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7250 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4912 u43 43) u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1815 u107 107),(R (R (R Z5663 u43 43) u106 106) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6430,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3832,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4985,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1836 44),(R (R (R Z5708 u43 43) u106 106) u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R Z6551 u28 28),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4154 u43 43) u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5155 u84 84) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R (R (R Z5810 u43 43) u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6847 u28 28) u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4562 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1384 91),(R Z5332 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,(R Z6042 u80 80),Z2336,Z2336⟩,⟨Z3422,Z7054,Z3422,Z3422⟩⟩,⟨⟨Z615,Z4833,Z615,Z615⟩,⟨(R u65 Z1689 65),Z5560,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6269,Z2623,Z2623⟩,⟨Z3641,(R Z7427 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R (R Z5021 u43 43) u107 107),Z875,Z875⟩,⟨(R Z1868 u108 108),(R Z5734 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2947 57),(R Z6628 u55 55),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,(R Z4263 u90 90),Z291,Z291⟩,⟨Z1119,(R Z5178 u84 84),Z1119,Z1119⟩,⟨(R u56 Z2044 56),Z5841,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3210 126),Z6892,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z456,(R Z4647 u127 127),Z456,Z456⟩,⟨Z1464,(R Z5367 u90 90),Z1464,Z1464⟩,⟨(R Z2423 u43 43),Z6092,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,Z7113,Z3470,Z3470⟩⟩,⟨⟨Z650,(R Z4862 u106 106),Z650,Z650⟩,⟨Z1734,Z5600,Z1734,Z1734⟩,⟨Z2658,(R Z6324 u80 80),Z2658,Z2658⟩,⟨Z3689,(R Z7590 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R Z5043 u117 117),Z940,Z940⟩,⟨(R Z1923 u117 117),(R Z5762 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6688 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4383 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),Z5956,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3323,Z6925,Z3323,Z3323⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4742 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5389 u43 43) u90 90) u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2482,(R Z6132 u28 28),Z2482,Z2482⟩,⟨Z3527,(R Z7166 u55 55),Z3527,Z3527⟩⟩,⟨⟨(R Z699 u80 80),Z4883,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1764 u106 106),Z5630,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2678 56),Z6392,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3739,(R (R Z7762 u28 28) u55 55),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u106 106),Z141,Z141⟩,⟨Z1027,(R Z5113 u84 84),Z1027,Z1027⟩,⟨Z1962,(R (R Z5790 u43 43) u107 107),Z1962,Z1962⟩,⟨Z3071,(R Z6754 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5283 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2261 44),Z5998,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u44 Z561 44),(R Z4783 u127 127),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u91 Z1590 91),(R Z5522 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3596,Z7273,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z4919 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R (R Z5673 u43 43) u107 107),Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6448 u55 55),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4993 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R (R Z5713 u106 106) u117 117),Z1847,Z1847⟩,⟨(R u57 Z2933 57),(R Z6562 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5159 u43 43) u84 84) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3198 126),Z6861,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4587 u106 106) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z5343 u43 43) u90 90) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨Z3428,Z7063,Z3428,Z3428⟩⟩,⟨⟨Z623,(R Z4839 u106 106),Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5565 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,Z6288,Z2640,Z2640⟩,⟨Z3647,(R Z7454 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R (R Z5025 u43 43) u107 107) u117 117),Z897,Z897⟩,⟨Z1873,(R Z5742 u127 127),Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z6644,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,(R (R (R Z4280 u43 43) u90 90) u107 107),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R (R Z5849 u117 117) u127 127),Z2057,Z2057⟩,⟨(R Z3234 u64 64),Z6896,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z462,(R Z4679 u117 117),Z462,Z462⟩,⟨(R Z1472 u30 30),(R (R Z5375 u90 90) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6104,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z654,(R (R Z4867 u106 106) u127 127),Z654,Z654⟩,⟨Z1739,(R Z5615 u106 106),Z1739,Z1739⟩,⟨Z2663,(R Z6337 u80 80),Z2663,Z2663⟩,⟨Z3710,(R Z7595 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z954 91),(R (R Z5063 u84 84) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,(R (R Z5770 u106 106) u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6713,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z5256,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R u121 Z2128 121),Z5968,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R Z6932 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z525 91),Z4746,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1553,(R (R Z5399 u90 90) u117 117),Z1553,Z1553⟩,⟨(R Z2504 u80 80),Z6152,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3534,Z7179,Z3534,Z3534⟩⟩,⟨⟨Z703,(R Z4890 u117 117),Z703,Z703⟩,⟨(R Z1789 u43 43),Z5641,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2684 56),Z6404,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3754,Z7798,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z164,Z4095,Z164,Z164⟩,⟨Z1044,(R Z5125 u84 84),Z1044,Z1044⟩,⟨Z1968,(R (R (R Z5795 u43 43) u107 107) u127 127),Z1968,Z1968⟩,⟨Z3115,(R Z6769 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4478 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5288 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z6010,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨Z580,(R Z4793 u90 90),Z580,Z580⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5538 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2584,Z6216,Z2584,Z2584⟩,⟨Z3613,(R (R Z7297 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z4935,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,(R (R Z5678 u43 43) u107 107),Z1824,Z1824⟩,⟨(R (R Z2743 u54 54) u55 55),Z6472,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33106 ok33106)
