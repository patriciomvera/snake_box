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
private def s25328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 8191246189211708604484) (lf 90117)) (node (lf 15235080355) (lf 11543085096) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 112158642618444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))) (node (node (lf 7379382255801213173892) (lf 8456405003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 9150422824656682041388) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120967241) (lf 1117015861346893920) (lf 8120967241) (lf 8120967241)) (node (lf 3277079) (lf 7010528436916257636364) (lf 3277079) (lf 3277079))) (node (node (lf 3422773267) (lf 774702704428941336) (lf 3422773267) (lf 3422773267)) (node (lf 9224218816401005428890) (lf 8456405044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678058756990325784612) (lf 1103496267982045206) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3539277) (lf 8560226080294565445652) (lf 3539277) (lf 3539277))) (node (node (lf 85232590957989897410068490) (lf 85765396955164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878649892996) (lf 12885934144) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040902862) (lf 16846143582) (lf 16040902862) (lf 16040902862)) (node (lf 774702707851493400) (lf 999903577189629984) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1204359) (lf 7113965579) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 105558753935400) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1117015860944044116) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 122054918258696) (lf 2007277) (lf 2007277))) (node (node (lf 81000833945388945089052676) (lf 1026940568519524363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1103486371437723656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 1071967771384430604) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405487) (lf 1035953265466703924) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777095) (lf 16443179040) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 91269531746326) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 864776894657495068) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 40136939708425) (lf 13422461000) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 1130517868430622782) (lf 974931) (lf 974931)) (node (lf 85764591550475) (lf 111061680865316) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 4630618117) (lf 102263910383674) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 125351037141032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 14630764634) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 385041) (lf 1117019160754192486) (lf 385041) (lf 385041)) (node (lf 12819308695) (lf 1035922479409578028) (lf 12819308695) (lf 12819308695)) (node (lf 123160269373646) (lf 1130517865075179532) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391797) (lf 738671705165398036) (lf 3391797) (lf 3391797))) (node (node (lf 10268893331) (lf 8265060162915189489688) (lf 10268893331) (lf 10268893331)) (node (lf 140750441906360) (lf 1116994970223018042) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274597) (lf 1130514568150859812) (lf 7047274597) (lf 7047274597)) (node (lf 3441009) (lf 1071971070590451734) (lf 3441009) (lf 3441009))) (node (node (lf 2214846487) (lf 8412580074508629049372) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147973) (lf 1008916274808094792) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023603) (lf 1130531063778312272) (lf 2023603) (lf 2023603)) (node (lf 85769020735499) (lf 108863060230186) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 188423) (lf 13422911560) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 1035953265466703912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 8412724223781565628506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 1071941383104970764) (lf 3326217) (lf 3326217))) (node (node (lf 1695903) (lf 8043483061248158040088) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 1117002666804314164) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942032) (lf 1130514567077117972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 108861583835156) (lf 3506497) (lf 3506497))) (node (node (lf 101715094462601) (lf 126454038577176) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 109964048269376) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608659657) (lf 1507451) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391869) (lf 108861986488346) (lf 3391869) (lf 3391869))) (node (node (lf 35736342732825) (lf 10469851164) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829174317131) (lf 125358016593996) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523817079) (lf 828743704423596040) (lf 8523817079) (lf 8523817079)) (node (lf 136348502523944) (lf 122059079008326) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 155659) (lf 105562444922932) (lf 1071971073677459524) (lf 155659)) (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 15301640276) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007675) (lf 6272640657369000624136) (lf 1007675) (lf 1007675))) (node (node (lf 1138699) (lf 15301927012) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 8412580083304722071596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549291054011318296) (lf 125352782151780) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3195163) (lf 12349177868) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 8412490000317058220056) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 15435874356) (lf 12685107357) (lf 12685107357)) (node (lf 125909316706469) (lf 1130496975293464602) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 693636808134836246) (lf 3490133) (lf 3490133))) (node (node (lf 120409073885339) (lf 1008892084880736284) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027736546106405347334) (lf 981890278997311552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407076245678) (lf 1949813) (lf 131407076245678) (lf 131407076245678)) (node (lf 837753102634795032) (lf 909835981346619424) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 1335435) (lf 8456142859) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 1117018059967332436) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 891813890416492552) (lf 1941693) (lf 1941693))) (node (node (lf 112710479126669) (lf 123154362876000) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532083) (lf 11543593004) (lf 1532083) (lf 1532083)) (node (lf 9224362949183415074970) (lf 1130531058946473992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375401) (lf 828744804740546580) (lf 3375401) (lf 3375401))) (node (node (lf 86321931657363) (lf 8412580072309605793816) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819325103) (lf 136347495776308) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 138001997414432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 104463671476246) (lf 3457381) (lf 3457381))) (node (node (lf 1279039888305586188) (lf 1026906483658752028) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4899528713) (lf 1117002666804412488) (lf 4899528713) (lf 4899528713)) (node (lf 1007667) (lf 1103509465208782916) (lf 1007667) (lf 1007667)) (node (lf 837755296490422283) (lf 891813892295540772) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 9463472261) (lf 918839882200645643) (lf 9463472261) (lf 9463472261)) (node (lf 1333122667058069512) (lf 15033172008) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6510223433) (lf 136354475212896) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 1071938084570038284) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 136347495776267) (lf 1187979) (lf 1187979)) (node (lf 12819161239) (lf 981886979388424244) (lf 12819161239) (lf 12819161239)) (node (lf 123160269275294) (lf 1130485979774369812) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 101165002129428) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768341) (lf 918817895323631640) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 136351925076026) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 16443031590) (lf 7047274569) (lf 7047274569)) (node (lf 3539313) (lf 101165404782618) (lf 3539313) (lf 3539313))) (node (node (lf 4228112411) (lf 8043699236229295472668) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 1035937872572366920) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859795) (lf 5682227753418909384712) (lf 1859795) (lf 1859795)) (node (lf 94560953106443) (lf 13154844740) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1237127) (lf 1026932871938015243) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 126452293746728) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1008926171754922074) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 101164465258508) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 702645111867277336) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 981896874993221684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1130531059751780372) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 936849887495585812) (lf 3195205) (lf 3195205))) (node (node (lf 828746454143238280) (lf 8265123213309972791320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 918839884214009920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 16443277380) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506557) (lf 7674755346455666966554) (lf 3506557) (lf 3506557))) (node (node (lf 53330676293649) (lf 8486484144393913319452) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410282221763) (lf 13691240524) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040055) (lf 675614713043927048) (lf 2040055) (lf 2040055)) (node (lf 94561490010123) (lf 127556905664586) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 548899) (lf 9328820276) (lf 1071971073811677254) (lf 548899)) (node (lf 29139809902597) (lf 426024) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912724033677) (lf 1032276) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105595) (lf 93467615510536) (lf 2105595) (lf 2105595))) (node (node (lf 614411) (lf 868363) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 12765696389844703002698) (lf 136347898544234) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3473693) (lf 1044936278015803404) (lf 3473693) (lf 3473693))) (node (node (lf 12013756563) (lf 10200973336) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 1008926169741606964) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074085041039229124) (lf 1130514567479771162) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359067) (lf 7305604289999667413014) (lf 3359067) (lf 3359067))) (node (node (lf 8043618172539944263818) (lf 1116978477548240924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8486430125394151096454) (lf 1008911878103760960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3014736) (lf 134703463465030) (lf 3014736) (lf 3014736)) (node (lf 918817891967762443) (lf 130857453813792) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 1597603) (lf 918836583665713163) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 1117002666804314152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14966989007) (lf 136347495776340) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884832141406) (lf 7674728314962298044424) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 112711552835717) (lf 123153758814219) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 8412697176895033917484) (lf 12550824083) (lf 12550824083)) (node (lf 15101305037) (lf 1103472078054785036) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 693635708623208468) (lf 3195179) (lf 3195179))) (node (node (lf 85771907383428) (lf 900803493995544600) (lf 85771907383428) (lf 85771907383428)) (node (lf 21475369022) (lf 8043645209526441345082) (lf 21475369022) (lf 21475369022)) (node (lf 131407143297191) (lf 122053643190304) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 114359276273686) (lf 3391851) (lf 3391851))) (node (node (lf 846763051944411276) (lf 85770363109404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047028805) (lf 125357748158536) (lf 7047028805) (lf 7047028805)) (node (lf 111830139851395718072385586) (lf 1103509465343000646) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 918820090991050763) (lf 104464745218086) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 32438747488291) (lf 16643981352) (lf 32438747488291) (lf 32438747488291)) (node (lf 123709085573321) (lf 136354743648356) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 136348771008632) (lf 1695889) (lf 1695889)) (node (lf 1107989974287270038) (lf 1026926274868150324) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510338081) (lf 1103472078591655956) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 999880487445200916) (lf 3473723) (lf 3473723))) (node (node (lf 2214797335) (lf 1026904284635758616) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 981886980462428218) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 16443064362) (lf 7047258185) (lf 7047258185)) (node (lf 3408249) (lf 999883785980084250) (lf 3408249) (lf 3408249))) (node (node (lf 6375858207) (lf 1026906483659014172) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035209) (lf 981896874993287244) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 7305541231908302716936) (lf 2007157) (lf 2007157)) (node (lf 5637472267) (lf 15570763880) (lf 5637472267) (lf 5637472267)))) (node (node (node (lf 40134926082057) (lf 112158642372619) (lf 40134926082057) (lf 40134926082057)) (node (lf 164929764409356) (lf 864785690750517292) (lf 164929764409356) (lf 164929764409356)) (node (lf 5704818709) (lf 1117012562409242714) (lf 5704818709) (lf 5704818709)) (node (lf 3260687) (lf 999876089398689804) (lf 3260687) (lf 3260687))) (node (node (lf 5435957257) (lf 83566373699608) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559963) (lf 112158642372660) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789635) (lf 1103472078725873686) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975))) (node (node (lf 32437673631771) (lf 9150566928849641881624) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840344261) (lf 1116998268757901376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630370142498865226) (lf 13288562758) (lf 1630370142498865226) (lf 1630370142498865226)) (node (lf 3408255) (lf 891803990382395424) (lf 3408255) (lf 3408255))) (node (node (lf 2617548835) (lf 1008892085552283676) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 981896877409255500) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1693419988264583272) (lf 8559964864919107715080) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 94567060373548) (lf 1044943977549987910) (lf 94567060373548) (lf 94567060373548))))) (node (node (node (node (lf 1204357) (lf 123154362794036) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 8456142888) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132620) (lf 119853881704532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105589) (lf 107761266884616) (lf 2105589) (lf 2105589))) (node (node (lf 1663115) (lf 1106046) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1035922479140995116) (lf 16040452267) (lf 16040452267)) (node (lf 122610379350171) (lf 9127763976) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211553) (lf 1071965572361142284) (lf 3211553) (lf 3211553))) (node (node (lf 29139004465171) (lf 1035911484024455192) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956091) (lf 1026943867054456884) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074085041038983332) (lf 134701583253536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539291) (lf 891795194289324054) (lf 3539291) (lf 3539291))) (node (node (lf 18143888236565) (lf 8043555121041219354652) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 1116998269160849472) (lf 1646665) (lf 1646665)) (node (lf 958563) (lf 138003608961118) (lf 958563) (lf 958563)) (node (lf 10201686040) (lf 12349374500) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 1409359877) (lf 12483387450) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 112158642372648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 125358956118106) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 1071965572092706824) (lf 17249018081) (lf 17249018081))) (node (node (lf 7527046280383705464964) (lf 1117018061242564708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461588500) (lf 9150593961442522431532) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 1130507969470382092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 828747003763834900) (lf 3457325) (lf 3457325))) (node (node (lf 10256524826167014998022) (lf 8412616101106624823320) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115624304824) (lf 9150503897146556252218) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076843046387410583718) (lf 16443015204) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539307) (lf 909828289865531414) (lf 3539307) (lf 3539307))) (node (node (lf 8117414155484147122316) (lf 9150422815860589019164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436416009) (lf 13422805064) (lf 5436416009) (lf 5436416009)) (node (lf 2007219) (lf 138004682850378) (lf 2007219) (lf 2007219)) (node (lf 10470121500) (lf 127554489745446) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 13221666949) (lf 105560230330379) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 119853881704488) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085524113) (lf 15436071014) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 7010456379322219577356) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 7084252369413516525592) (lf 1302663) (lf 1302663)) (node (lf 12953526425) (lf 13422362676) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212113) (lf 9933119508) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 93468420816916) (lf 3350935) (lf 3350935))) (node (node (lf 1677893641) (lf 83571340115992) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 8121032745) (lf 1130514568553513002) (lf 8121032745) (lf 8121032745)) (node (lf 3539321) (lf 7305658335394219212826) (lf 3539321) (lf 3539321))) (node (node (lf 12819095703) (lf 85770363371548) (lf 12819095703) (lf 12819095703)) (node (lf 1044945627757707400) (lf 1117004865827668044) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958517) (lf 666607513789169672) (lf 958517) (lf 958517)) (node (lf 125353386082344) (lf 127556100358206) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 79791760605869320014209030) (lf 123154362794068) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 1026915279751774252) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510256153) (lf 1026943868799320160) (lf 6510256153) (lf 6510256153)) (node (lf 3326229) (lf 7305658327697637818380) (lf 3326229) (lf 3326229))) (node (node (lf 14026940553) (lf 1008889885857480728) (lf 14026940553) (lf 14026940553)) (node (lf 102816351084699) (lf 125351037141044) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 16845553686) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 1071965572898013204) (lf 3375437) (lf 3375437))) (node (node (lf 50031738707987) (lf 8486529178191163850776) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026932878649893058) (lf 125357211287616) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676941) (lf 16443375696) (lf 15906676941) (lf 15906676941)) (node (lf 702645113813434392) (lf 15570108448) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 11476967587) (lf 1116978477548781596) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445854497302812360888) (lf 101164196823048) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 1008900880973791243) (lf 8560181067388035842110) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 155653) (lf 102258474123275) (lf 1071965576119238724) (lf 155653)) (node (lf 12013887651) (lf 981879282806915112) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920055308) (lf 1117004866230616140) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1040507) (lf 90169080578056) (lf 1040507) (lf 1040507))) (node (node (lf 900799099506311300) (lf 14630838362) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674276) (lf 105564659515436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510157849) (lf 9150621013826612281444) (lf 6510157849) (lf 6510157849)) (node (lf 3293463) (lf 7453250294686092181516) (lf 3293463) (lf 3293463))) (node (node (lf 5570256915) (lf 94568200896536) (lf 5570256915) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 14630469684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604253569890156580) (lf 1130525562327777302) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244369) (lf 1071971070456234004) (lf 3244369) (lf 3244369))) (node (node (lf 102815008792731) (lf 864776894657396764) (lf 102815008792731) (lf 102815008792731)) (node (lf 12027628456416746422278) (lf 8265123235300205346880) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040902830) (lf 16443572328) (lf 16040902830) (lf 16040902830)) (node (lf 774702701744422923) (lf 936856480001851424) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1335431) (lf 136348502523956) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 12885426216) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 123153758814292) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 127552476479496) (lf 2007261) (lf 2007261))) (node (node (lf 81000834017446539126980612) (lf 119855223881739) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 1103489669972656136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 675621310113693716) (lf 3211559) (lf 3211559))) (node (node (lf 46732801122309) (lf 864774696976515096) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405471) (lf 125351439925300) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777063) (lf 134703328296992) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375461) (lf 93468555034646) (lf 3375461) (lf 3375461))) (node (node (lf 1279039888305635348) (lf 85767544537116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5436416071) (lf 981894675970031688) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 1130525565012131902) (lf 974899) (lf 974899)) (node (lf 774704907143184412) (lf 114360215797796) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2483200005) (lf 1116994970222804999) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 136347495596072) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436448841) (lf 125359358771296) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 81373255860236) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 126452897923174) (lf 385055) (lf 385055)) (node (lf 12416508055) (lf 1116987273641803820) (lf 12416508055) (lf 12416508055)) (node (lf 1008928926708908190) (lf 1130525561656688652) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 747678904554356756) (lf 3424565) (lf 3424565))) (node (node (lf 10671562903) (lf 8412634115505134338072) (lf 10671562903) (lf 10671562903)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1103496268921569316) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457393) (lf 738675003700281370) (lf 3457393) (lf 3457393))) (node (node (lf 4228128799) (lf 9150449837458353291292) (lf 4228128799) (lf 4228128799)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056419) (lf 138004682899536) (lf 2056419) (lf 2056419)) (node (lf 1116978478555529244) (lf 111062083518506) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 319495) (lf 13690830859) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 1117018059967332392) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1008921229322158224) (lf 8486511200076538052698) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 738667307118886924) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 8264843990133075312664) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 109959619084340) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668560) (lf 1130517865612050452) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 114359142055956) (lf 3522881) (lf 3522881))) (node (node (lf 101715094446217) (lf 10201415704) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505183301) (lf 8043681241621995257920) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835915977) (lf 2056376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 114359544709146) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777241) (lf 136349911810076) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 126457528238156) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 7231790284410349322248) (lf 8121147495) (lf 8121147495)) (node (lf 136348770959400) (lf 127556637229126) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 548875) (lf 109960223064116) (lf 8560199086184591867974) (lf 548875)) (node (lf 29140078370853) (lf 94566456066088) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 15435874388) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 91268592222216) (lf 2056411) (lf 2056411))) (node (node (lf 106507) (lf 15301959780) (lf 106507) (lf 106507)) (node (lf 1062952877763625100) (lf 864785693569187884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549304248150851608) (lf 1117018060370149476) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3277083) (lf 108861046964236) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 8486276976612030644248) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 868404) (lf 12953559213) (lf 12953559213)) (node (lf 130307766132901) (lf 16845586458) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539285) (lf 84672461881366) (lf 3539285) (lf 3539285))) (node (node (lf 120409073868947) (lf 1026906483658653724) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007083520195) (lf 9150566950839874437184) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407076245678) (lf 2007278) (lf 131407076245678) (lf 131407076245678)) (node (lf 837753097467133963) (lf 1044943972181000224) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 1597579) (lf 864793387331960843) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 125352782102612) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 1044936277747367944) (lf 1810621) (lf 1810621))) (node (node (lf 112711552868493) (lf 123152416636939) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 136350985551916) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 138004682309640) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 7305586274501646270484) (lf 3408169) (lf 3408169))) (node (node (lf 702645114753925252) (lf 8486367048604578218008) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819325087) (lf 8456585268) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 138002265882656) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 107762206408726) (lf 3539301) (lf 3539301))) (node (node (lf 103914386186389) (lf 1035913683047710748) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 109959619182664) (lf 57729259986953) (lf 57729259986953)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091)) (node (lf 837755301926486044) (lf 1044936279626416164) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 10000343173) (lf 105558753935371) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 15301640232) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 15033417824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 136348770959466) (lf 1187975) (lf 1187975)) (node (lf 16577257623) (lf 1116994970222805044) (lf 16577257623) (lf 16577257623)) (node (lf 122610177917086) (lf 693635714730115092) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 891794094777696276) (lf 3359035) (lf 3359035))) (node (node (lf 13745439023113) (lf 10201235480) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 12483280954) (lf 13356277955) (lf 13356277955)) (node (lf 7047274537) (lf 16845684774) (lf 7047274537) (lf 7047274537)) (node (lf 3359091) (lf 855768595756744730) (lf 3359091) (lf 3359091))) (node (node (lf 6375596059) (lf 918820093004709916) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035269) (lf 1117002666804592712) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859763) (lf 630578716770140168) (lf 1859763) (lf 1859763)) (node (lf 3489988619) (lf 13289062470) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1368199) (lf 1035940073810214988) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 136347495776296) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1026940568922259546) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 891789696731185164) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 9150287705672744402968) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957843482) (lf 1008918473160097844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 1130488178931875862) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 999900282278887444) (lf 3342661) (lf 3342661))) (node (node (lf 101165338640520) (lf 8412697165899917639704) (lf 101165338640520) (lf 101165338640520)) (node (lf 97926681115941660810297348) (lf 9150503900445091135552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093896) (lf 13154345028) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539325) (lf 11006148640) (lf 3539325) (lf 3539325))) (node (node (lf 87045020344130017658339344) (lf 981870487788011548) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8043708269824413548682) (lf 8486484170782192386124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023655) (lf 82472499068936) (lf 2023655) (lf 2023655)) (node (lf 837764097751072812) (lf 127557308317776) (lf 837764097751072812) (lf 837764097751072812))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105972) (lf 8560226109981379395658) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 123151745187880) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132676) (lf 1008926169741606996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 7305676339897124077576) (lf 2056429) (lf 2056429))) (node (node (lf 1155211) (lf 16644104312) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 11543412780) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002650) (lf 2056309) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490077) (lf 7453340366678639755276) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 981868287690702872) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1035947767908483124) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1130525562596212762) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391835) (lf 10066591766) (lf 3391835) (lf 3391835))) (node (node (lf 8043618171440365453450) (lf 774704901304713244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035937878814244998) (lf 9150611986836148224064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 24696914000) (lf 138002266783818) (lf 24696914000) (lf 24696914000)) (node (lf 83571944095768) (lf 91270471270436) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 7158066364012550996100) (lf 102263641767994) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 112155823800360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 8456585300) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884832141374) (lf 8560172030501967134728) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 112711552966797) (lf 123154631475296) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460461703204) (lf 981879283881033772) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 6051225691885624573972) (lf 3309867) (lf 3309867))) (node (node (lf 85772108734596) (lf 109961363914776) (lf 85772108734596) (lf 85772108734596)) (node (lf 175926223028256) (lf 9150449853951027707962) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394310) (lf 134705073340448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 122055857782806) (lf 3441003) (lf 3441003))) (node (node (lf 990878240020267148) (lf 7379535384781250838556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899512329) (lf 126457259802696) (lf 4899512329) (lf 4899512329)) (node (lf 2023669) (lf 138004682817606) (lf 2023669) (lf 2023669)) (node (lf 85770967351324) (lf 107763280150566) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 11074117765) (lf 12886040640) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 1032232) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556937) (lf 15301853284) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 6051225687487578062860) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 702645107438092312) (lf 1302667) (lf 1302667)) (node (lf 1107986675349635222) (lf 1116998268757737524) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332689952801) (lf 1103473178103300116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 1044916484389994516) (lf 3506491) (lf 3506491))) (node (node (lf 1677910025) (lf 1035911484024717336) (lf 1677910025) (lf 1677910025)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 7047258153) (lf 16845717546) (lf 7047258153) (lf 7047258153)) (node (lf 3424633) (lf 90170288537626) (lf 3424633) (lf 3424633))) (node (node (lf 10671579287) (lf 1035913683047972892) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747652) (lf 1008918473160163404) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 991349) (lf 7453115184498247565320) (lf 991349) (lf 991349)) (node (lf 1105960) (lf 1949880) (lf 1105960) (lf 1105960)))) (node (node (node (lf 79790579942186610048679940) (lf 688135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351104630041640972) (lf 94563637559340) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12544308434414017740820) (lf 119855224012890) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293455) (lf 90169349013516) (lf 3293455) (lf 3293455))) (node (node (lf 5436088337) (lf 864774695634141208) (lf 5436088337) (lf 5436088337)) (node (lf 103916399583387) (lf 688180) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7453376399873705295892) (lf 3260743) (lf 3260743))) (node (node (lf 32437539397651) (lf 8412724187497681911832) (lf 32437539397651) (lf 32437539397651)) (node (lf 112713432342661) (lf 105561572671552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630370142498865194) (lf 16845946950) (lf 1630370142498865194) (lf 1630370142498865194)) (node (lf 3473791) (lf 909818389160312864) (lf 3473791) (lf 3473791))) (node (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 1008918473831350348) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303956300009) (lf 693629111553441800) (lf 141303956300009) (lf 141303956300009)) (node (lf 94563637493771) (lf 130855172767814) (lf 94563637493771) (lf 94563637493771))))) (node (node (node (node (lf 1335429) (lf 123154631229492) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 102260219002920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854107422429315212) (lf 1117012562409111636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 108860778528776) (lf 2105581) (lf 2105581))) (node (node (lf 1155085) (lf 1032203) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 94565114216492) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 16442785800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 7674755338759085572108) (lf 3244321) (lf 3244321))) (node (node (lf 29139004497941) (lf 83569997676568) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956079) (lf 123152416636980) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 138000118136864) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 999881586956828694) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 8264916049926136627228) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 112163608428616) (lf 44535120453701) (lf 44535120453701)) (node (lf 958547) (lf 134705745166440) (lf 958547) (lf 958547)) (node (lf 1026904286984699928) (lf 104464611000356) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 2483101701) (lf 981886982408585274) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 688168) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 126458467762266) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 8560226073697495678984) (lf 17249018049) (lf 17249018049))) (node (node (lf 7527046286980976582794) (lf 125352782102539) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416606375) (lf 1008900882987483180) (lf 12416606375) (lf 12416606375)) (node (lf 12913153249393756454942) (lf 1130512367516958732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506477) (lf 7305604288900155785236) (lf 3506477) (lf 3506477))) (node (node (lf 1252013892092182534) (lf 900803496814116888) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1153027620231151800) (lf 12482936890) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 11006861348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 999900282413105174) (lf 3285391) (lf 3285391))) (node (node (lf 990895282651824268) (lf 864776895999770652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729796874249) (lf 8265123239698251857992) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056439) (lf 1103503968455868496) (lf 2056439) (lf 2056439)) (node (lf 981870486713761803) (lf 15973269542) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 13221798021) (lf 1116998270033264704) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 1117012562409111592) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322191048) (lf 16643981418) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227913) (lf 7305604284502109274124) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 7379400274593406222360) (lf 1433735) (lf 1433735)) (node (lf 16711688377) (lf 981894675969933364) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 16845537300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 12349243412) (lf 3408193) (lf 3408193))) (node (node (lf 2214797321) (lf 119856968712216) (lf 2214797321) (lf 2214797321)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 7047028777) (lf 1130517867088445482) (lf 7047028777) (lf 7047028777)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 119857237147676) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747592) (lf 112158642438220) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2040053) (lf 6051198663690790535176) (lf 2040053) (lf 2040053)) (node (lf 126452897726504) (lf 108864805060676) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 110511187370117) (lf 125351037141003) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120868937) (lf 9150621011627589025888) (lf 8120868937) (lf 8120868937)) (node (lf 3162391) (lf 7453232280287582666764) (lf 3162391) (lf 3162391))) (node (node (lf 1204243) (lf 1026904284635398168) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 126450682986548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139018789) (lf 1103489670912180246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440973) (lf 7674755343157132083220) (lf 3440973) (lf 3440973))) (node (node (lf 85231410240267290920763402) (lf 1026904286380720152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 918844288368394372) (lf 126456722931776) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676909) (lf 13959651408) (lf 15906676909) (lf 15906676909)) (node (lf 702645114081869848) (lf 1949728) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 12013838499) (lf 85770363551772) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1026932873683042380) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153058410315284664) (lf 936823494652723208) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 1026915279751708683) (lf 7674755366246876266558) (lf 1026915279751708683) (lf 1026915279751708683)))))) (node (node (node (node (node (lf 286725) (lf 102263909990452) (lf 8191291225207982391364) (lf 286725)) (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 14630469716) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007723) (lf 828752500516749320) (lf 1007723) (lf 1007723))) (node (node (lf 900803497552822404) (lf 15033491552) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 8043645201829859950636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120967193) (lf 1035953267077333092) (lf 8120967193) (lf 8120967193)) (node (lf 3326231) (lf 8191120057635816423436) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 8043555118842196099096) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 15033172020) (lf 12953559227) (lf 12953559227)) (node (lf 13134604255219358924836) (lf 1103509462121775126) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3424597) (lf 1071978767037743124) (lf 3424597) (lf 3424597))) (node (node (lf 102814874558611) (lf 85767544438812) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217785703672605851654) (lf 8412697187890150195264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 15570264168) (lf 131407076245678) (lf 131407076245678)) (node (lf 83571943833624) (lf 999906875724562464) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1597575) (lf 136347495333899) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 981890277923356712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1035953265466703956) (lf 6376005711) (lf 6376005711)) (node (lf 2007229) (lf 15973023752) (lf 2007229) (lf 2007229))) (node (node (lf 81000834017453136398098442) (lf 1035951068658057312) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187619) (lf 125355869110316) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675162) (lf 1103490769484300296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 6051207677487115059220) (lf 3260711) (lf 3260711))) (node (node (lf 83418980732527781374738436) (lf 105563317338136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575599) (lf 1117018059967332404) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 138001863180320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 7305676347593705472022) (lf 3391845) (lf 3391845))) (node (node (lf 1279039888305635340) (lf 981870486713958428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120453641) (lf 1008916274136907848) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007715) (lf 1103490773510832196) (lf 1007715) (lf 1007715)) (node (lf 85770967089180) (lf 127554355527716) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 4630683653) (lf 1116994971229945914) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667058085924) (lf 8456405032) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6510223437) (lf 126458870415456) (lf 6510223437) (lf 6510223437)) (node (lf 3252619) (lf 828743704692031500) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 126452293746699) (lf 647215) (lf 647215)) (node (lf 16577405095) (lf 94566456573996) (lf 16577405095) (lf 16577405095)) (node (lf 123160269373598) (lf 1103509461450686476) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473717) (lf 765693303332274196) (lf 3473717) (lf 3473717))) (node (node (lf 711652314142883974) (lf 8486421091800106762264) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4765294659) (lf 123157785346106) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 1130525563267301412) (lf 57731273498665) (lf 57731273498665)) (node (lf 3482023) (lf 765696601867157530) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 109961632350236) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035271) (lf 1008916276150272072) (lf 128107132035271) (lf 128107132035271)) (node (lf 2056403) (lf 138004683014238) (lf 2056403) (lf 2056403)) (node (lf 1116978478823964700) (lf 8560181056392919564330) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 581639) (lf 981896874993221643) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 125352782102568) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229187940496) (lf 1008926170412744794) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 765688905285763084) (lf 3195149) (lf 3195149))) (node (node (lf 7600842271574581133446) (lf 8412417942723020161048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 112155823800372) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589652176) (lf 1103503964429336596) (lf 140752589652176) (lf 140752589652176)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567))) (node (node (lf 84122707067016) (lf 136349643374616) (lf 84122707067016) (lf 84122707067016)) (node (lf 55531042054213) (lf 112163071557696) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 16443228222) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441021) (lf 7674701303260138422298) (lf 3441021) (lf 3441021))) (node (node (lf 53330676293661) (lf 8265123215508996046876) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 13691076684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 7305577260705321746440) (lf 8523800679) (lf 8523800679)) (node (lf 9060728872) (lf 15973531718) (lf 9060728872) (lf 9060728872))))) (node (node (node (node (lf 286739) (lf 9060384820) (lf 8191291226307494019142) (lf 286739)) (node (lf 24741763391493) (lf 105557411659816) (lf 24741763391493) (lf 24741763391493)) (node (lf 121510062301381) (lf 868436) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056379) (lf 828753600028393480) (lf 2056379) (lf 2056379))) (node (node (lf 221195) (lf 15436144742) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 126452293779558) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 114358605185036) (lf 3326235) (lf 3326235))) (node (node (lf 10403111059) (lf 774702707247513624) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 16643981364) (lf 12953559197) (lf 12953559197)) (node (lf 128108474179749) (lf 1130512368456482842) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178841) (lf 828747003898052630) (lf 3178841) (lf 3178841))) (node (node (lf 6862900449933387776138) (lf 1035913683047612444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127007486189767) (lf 8412724209487914467392) (lf 127007486189767) (lf 127007486189767)) (node (lf 24696914000) (lf 2056430) (lf 24696914000) (lf 24696914000)) (node (lf 837753102903230488) (lf 130855171833888) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 1335443) (lf 864793392365174842) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 13422362664) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027448523) (lf 126450951569492) (lf 14027448523) (lf 14027448523)) (node (lf 9445858999802391134396) (lf 130854232850440) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 11543756844) (lf 1466515) (lf 1466515)) (node (lf 14832853197) (lf 666609718919331852) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 7674521155976508391444) (lf 3457321) (lf 3457321))) (node (node (lf 85772108734610) (lf 864774699795087384) (lf 85772108734610) (lf 85772108734610)) (node (lf 864796144299262110) (lf 136347898544180) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 134704133701664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309929) (lf 108861718052886) (lf 3309929) (lf 3309929))) (node (node (lf 103914386186381) (lf 85769020932124) (lf 103914386186381) (lf 103914386186381)) (node (lf 5436416069) (lf 119860189937736) (lf 5436416069) (lf 5436416069)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059)) (node (lf 864776894657298443) (lf 93469628776486) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 11074084997) (lf 12885426183) (lf 11074084997) (lf 11074084997)) (node (lf 58826892337187) (lf 15435874344) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912858317001) (lf 126459138850916) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326211) (lf 82472767504396) (lf 3326211) (lf 3326211))) (node (node (lf 1302673) (lf 8456585227) (lf 1302673) (lf 1302673)) (node (lf 855785096216887446) (lf 12885426228) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1843297) (lf 81372115107860) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 909808493555613716) (lf 3391803) (lf 3391803))) (node (node (lf 1677910037) (lf 981868287690965016) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 1130514568285077542) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 891797393312579610) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 10469670940) (lf 4228112407) (lf 4228112407)) (node (lf 114912455598217) (lf 109959619362888) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 6124949611188743929864) (lf 1728691) (lf 1728691)) (node (lf 109960223064104) (lf 13960151120) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1630343) (lf 112157300195339) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 8456585256) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 909804095509102604) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 702645113209454616) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 1026932871938015284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 134700240994326) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 1044936278552674324) (lf 3162439) (lf 3162439))) (node (node (lf 101165338624136) (lf 8486484142194890063896) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907571876035) (lf 12885590080) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080077512) (lf 16845930564) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359103) (lf 765703198936973344) (lf 3359103) (lf 3359103))) (node (node (lf 87046200935750735069642768) (lf 9150566931048665137180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 927853687049044106) (lf 981896876067078220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039929) (lf 828744803935240200) (lf 2039929) (lf 2039929)) (node (lf 837764098019508268) (lf 15973613648) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1106053) (lf 1138740) (lf 8560289160376162697290) (lf 1106053)) (node (lf 55528088969221) (lf 125351036878888) (lf 55528088969221) (lf 55528088969221)) (node (lf 8117504253868195217548) (lf 1026940568519524436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056413) (lf 12349145096) (lf 2056413) (lf 2056413))) (node (node (lf 1269899) (lf 16643981323) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 981879282807242796) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844702937114) (lf 1103463281693196296) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522845) (lf 7453376395475658784780) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 1008889885857579032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 119853881704500) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003056068993060733092) (lf 138004682457114) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473755) (lf 101165136347158) (lf 3473755) (lf 3473755))) (node (node (lf 8043618172539877081226) (lf 7084324429206577840156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177416278150) (lf 9150620994035402981440) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 24696914000) (lf 134704134553680) (lf 24696914000) (lf 24696914000)) (node (lf 83572212531224) (lf 828753601907441700) (lf 83572212531224) (lf 83572212531224)))) (node (node (node (lf 1089541) (lf 102260219002891) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 981896874993221672) (lf 15503515811) (lf 15503515811)) (node (lf 13893198023) (lf 136347898544212) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902398014) (lf 7674737322161552801800) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6346382602072256233604) (lf 125353386131556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461703188) (lf 9150566939844758159404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832738461) (lf 16442818572) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 6125012668180596998164) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 8043681219631762702360) (lf 1237015) (lf 1237015)) (node (lf 21475368992) (lf 109963645616186) (lf 21475368992) (lf 21475368992)) (node (lf 9076870068535266394278) (lf 138003608223776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 127553416003606) (lf 3457387) (lf 3457387))) (node (node (lf 990895282651873428) (lf 7527109337371195686940) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259970569) (lf 13422641224) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267)) (node (lf 85771235786780) (lf 108862791794726) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 1008926169741606952) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724066449) (lf 15435907174) (lf 114912724066449) (lf 114912724066449)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 1433739) (lf 6346382606463792283672) (lf 1433739) (lf 1433739)) (node (lf 1107989974287171734) (lf 918844280247222324) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510223393) (lf 1130494775867523092) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 90169885884436) (lf 3522875) (lf 3522875))) (node (node (lf 18143619751945) (lf 83569997938712) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 981886981804605498) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 1130507971483648042) (lf 66527500738601) (lf 66527500738601)) (node (lf 3449251) (lf 6272640667264605274138) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 85769021194268) (lf 12819095707) (lf 12819095707)) (node (lf 936859236700815496) (lf 1035940071327039564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 958565) (lf 5534689829625983565832) (lf 958565) (lf 958565)) (node (lf 1138728) (lf 108864402407486) (lf 1138728) (lf 1138728)))) (node (node (node (lf 79791760533807327459983364) (lf 1106004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 164929764360204) (lf 11543150636) (lf 164929764360204) (lf 164929764360204)) (node (lf 6510256201) (lf 1117012562812010586) (lf 6510256201) (lf 6510256201)) (node (lf 3326223) (lf 6272640659568023879692) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 83568521183256) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 119852807913524) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 7674737328758622568468) (lf 3342663) (lf 3342663))) (node (node (lf 50031738724379) (lf 8486511163792654336024) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 119859653066816) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630370142498668586) (lf 16443326538) (lf 1630370142498668586) (lf 1630370142498668586)) (node (lf 3506559) (lf 13153894432) (lf 3506559) (lf 3506559))) (node (node (lf 2886000675) (lf 9150611967044938924060) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 141303956185273) (lf 84671522357256) (lf 141303956185273) (lf 141303956185273)) (node (lf 11543085067) (lf 1044949475108126800) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1597573) (lf 125351036878859) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 981886979388424232) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 1035951066443415636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105565) (lf 111059801817096) (lf 2105565) (lf 2105565))) (node (node (lf 42334217805837) (lf 1008926172358901850) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1116987273641623596) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 16845438984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 8191264172823892541452) (lf 3277089) (lf 3277089))) (node (node (lf 46731190542357) (lf 1116976278525083672) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732696719070832476190) (lf 1117015860944044084) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 57731273252903) (lf 2007072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 1044917583901622294) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 8043699260418551283784) (lf 4899528773) (lf 4899528773)) (node (lf 1007735) (lf 1130512370872401982) (lf 1007735) (lf 1007735)) (node (lf 1116976279532273688) (lf 107763145932836) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630585349) (lf 981886979388424203) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 119852807913512) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 14630600794) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 6051198665889813790732) (lf 17248821441) (lf 17248821441))) (node (node (lf 7527046286980775231620) (lf 126450951569419) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606359) (lf 9150611975841031946284) (lf 12416606359) (lf 12416606359)) (node (lf 123710025195727) (lf 1130514566540247052) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 7674539170375017906196) (lf 3522861) (lf 3522861))) (node (node (lf 1252017190694215686) (lf 918817892505059352) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 140750441922748) (lf 981886979388637242) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870067985174806694) (lf 16845668388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375473) (lf 7305766419586253045782) (lf 3375473) (lf 3375473))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 7047028745) (lf 981894677043822664) (lf 7047028745) (lf 7047028745)) (node (lf 2023651) (lf 1130525566220091472) (lf 2023651) (lf 2023651)) (node (lf 1008892084880637963) (lf 1044936279760633894) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1105927) (lf 109960223162440) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 123152416636968) (lf 102816082649251) (lf 102816082649251)) (node (lf 8265082710607389065360) (lf 1032298) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260681) (lf 7453178237092054122508) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 702645110390882328) (lf 1695879) (lf 1695879)) (node (lf 16711622809) (lf 1008916274136809524) (lf 16711622809) (lf 16711622809)) (node (lf 123709958095056) (lf 1103490770289606676) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440961) (lf 104463537258516) (lf 3440961) (lf 3440961))) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 8338874188302428700867) (lf 102263037968442) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751456828358694338600) (lf 1130525563669954602) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3219847) (lf 7674611231267590848538) (lf 3219847) (lf 3219847))) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249731208) (lf 119860458373196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007269) (lf 6124985639985762959368) (lf 2007269) (lf 2007269)) (node (lf 9060565032) (lf 15973515332) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 110511187435657) (lf 126450682986507) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 94566456131628) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704851481) (lf 1117015860944126048) (lf 5704851481) (lf 5704851481)) (node (lf 3211543) (lf 93467883945996) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 774702702281457688) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 7114227764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604255219359170628) (lf 1130512368188047382) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3457357) (lf 1071967771921301524) (lf 3457357) (lf 3457357))) (node (node (lf 85232590831888008332066826) (lf 1035911485635477528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026930679425286276) (lf 12885770304) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906480301) (lf 16846028880) (lf 15906480301) (lf 15906480301)) (node (lf 83571943735320) (lf 108863999754272) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 11476983971) (lf 1116978477951549468) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 9150621000632472748108) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1121531563521933496) (lf 999873890375434248) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 1035922481624170540) (lf 8191291221909447508030) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 548869) (lf 105557411659787) (lf 8560226106682844512324) (lf 548869)) (node (lf 8338730055520019054755) (lf 1026915279751708712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 15033172052) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007707) (lf 7305649318299359805448) (lf 1007707) (lf 1007707))) (node (node (lf 900803498022609030) (lf 15033171979) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763674252) (lf 8265006130714777223212) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8120770585) (lf 1117018059967381604) (lf 8120770585) (lf 8120770585)) (node (lf 3162395) (lf 1071950179198124044) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 15301640244) (lf 12685107373) (lf 12685107373)) (node (lf 128108474425509) (lf 137999044313114) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473749) (lf 1071984264595963924) (lf 3473749) (lf 3473749))) (node (node (lf 120407060603027) (lf 10469310492) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736542807803314182) (lf 8486484164185122619456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040706222) (lf 16846225512) (lf 16040706222) (lf 16040706222)) (node (lf 83572212269080) (lf 1044942872669356064) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 1204363) (lf 136348770959412) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 1008911876090232872) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 125351439925332) (lf 5302214727) (lf 5302214727)) (node (lf 1941725) (lf 882806691161735176) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 1035951068926492768) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187603) (lf 126455380754476) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029609626) (lf 1103509461182251016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 82473304375316) (lf 3309863) (lf 3309863))) (node (node (lf 83418980840614172431630340) (lf 8043645190834743672856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953575583) (lf 125352782102580) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 134703462531104) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 12349259798) (lf 3424613) (lf 3424613))) (node (node (lf 1279038238836817932) (lf 1008892084880834588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047028807) (lf 109958277005384) (lf 7047028807) (lf 7047028807)) (node (lf 1007699) (lf 1103496271069052996) (lf 1007699) (lf 1007699)) (node (lf 85771235524636) (lf 15973253156) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 4630814725) (lf 1116994971498381370) (lf 4630814725) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 14630469672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436448785) (lf 15033253984) (lf 5436448785) (lf 5436448785)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 136348502524010) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12013854871) (lf 1116987274044571692) (lf 12013854871) (lf 12013854871)) (node (lf 1008928926708908190) (lf 1103464382010146836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506485) (lf 9932374036) (lf 3506485) (lf 3506485))) (node (node (lf 1253401) (lf 918817893981454360) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 126456320278586) (lf 5033730115) (lf 5033730115)) (node (lf 8121032807) (lf 1103509463061299236) (lf 8121032807) (lf 8121032807)) (node (lf 3506545) (lf 10335027226) (lf 3506545) (lf 3506545))) (node (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614601) (lf 9150611991234194735176) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056371) (lf 138004683096168) (lf 2056371) (lf 2056371)) (node (lf 85770362912779) (lf 7674755355251759988778) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 1122439) (lf 1008918473160097803) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 1117019159478976552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 9395503116) (lf 3244301) (lf 3244301))) (node (node (lf 1187857) (lf 8486204919017992585240) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 13690830900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1103509461987557396) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 15973122068) (lf 3178821) (lf 3178821))) (node (node (lf 101165338640532) (lf 10201579544) (lf 101165338640532) (lf 101165338640532)) (node (lf 55531042086981) (lf 8043699256020504772672) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093924) (lf 16845881406) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473789) (lf 8560181047596826542106) (lf 3473789) (lf 3473789))) (node (node (lf 53330676293657) (lf 8412697168098940895260) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416455883) (lf 136353133035596) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130791) (lf 8559955857719852957704) (lf 16712130791) (lf 16712130791)) (node (lf 94567060111404) (lf 114362765934666) (lf 94567060111404) (lf 94567060111404))))) (node (node (node (node (lf 548883) (lf 5637570571) (lf 8560226107782356140102) (lf 548883)) (node (lf 55528357437477) (lf 5637570600) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323589) (lf 16643981396) (lf 130306155323589) (lf 130306155323589)) (node (lf 25502367860) (lf 1071947979906400264) (lf 25502367860) (lf 25502367860))) (node (node (lf 352267) (lf 1106026) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 109962706092076) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 1117019159881777254) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 909828289194442764) (lf 3375389) (lf 3375389))) (node (node (lf 14161207443) (lf 83568521281560) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 1032244) (lf 12684992669) (lf 12684992669)) (node (lf 130307497435301) (lf 909811794976522266) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342681) (lf 7010456384819777716246) (lf 3342681) (lf 3342681))) (node (node (lf 8043492070650799079562) (lf 85769020833820) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 927851487757353094) (lf 1008911876761583680) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3014760) (lf 134703329247300) (lf 3014760) (lf 3014760)) (node (lf 864774700667502616) (lf 130855843004448) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 1597587) (lf 900822184887795723) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1026930672914726952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 126452293746772) (lf 14027448519) (lf 14027448519)) (node (lf 69826975096895) (lf 7305793433487435923464) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 112710479093893) (lf 123154363039840) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 8265123224305089069100) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 137998104789004) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 8559964871516177481748) (lf 3522857) (lf 3522857))) (node (node (lf 83572884127876) (lf 7527172385566955733016) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 138002668584992) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 111060741341206) (lf 3359083) (lf 3359083))) (node (node (lf 103914386137229) (lf 1116978477548339228) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 1130525565549002822) (lf 679987) (lf 679987)) (node (lf 864776899690758172) (lf 12349390886) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 868392) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 15301689444) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))) (node (node (lf 1433745) (lf 136348502573176) (lf 1433745) (lf 1433745)) (node (lf 1107989974287270054) (lf 981890277923356724) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510338129) (lf 137998641659924) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 936830091722489876) (lf 3440955) (lf 3440955))) (node (node (lf 18143619768329) (lf 1008889885857841176) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 1130525563401519142) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 936833390257373210) (lf 3375481) (lf 3375481))) (node (node (lf 6375596055) (lf 981870486714220572) (lf 6375596055) (lf 6375596055)) (node (lf 128106595131529) (lf 13690896460) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056518695862450) (lf 76974940848136) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112155286634507) (lf 14899675230) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 1122313) (lf 1117004867103031372) (lf 1122313) (lf 1122313)) (node (lf 164929764409380) (lf 136347898544168) (lf 164929764409380) (lf 164929764409380)) (node (lf 119860928987282) (lf 1035947768177016922) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244303) (lf 936825693675978764) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 774702701744554008) (lf 2214731785) (lf 2214731785)) (node (lf 105016045559979) (lf 1117004865827602484) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504023779) (lf 137998775877654) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 1071961174851436564) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 981868288764755992) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 105560230494272) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830516477995) (lf 16443293766) (lf 58830516477995) (lf 58830516477995)) (node (lf 3383707) (lf 11140382752) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 9150566957436944203852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147497) (lf 7305586267904576503816) (lf 8121147497) (lf 8121147497)) (node (lf 918828887084204043) (lf 15973810280) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1138821) (lf 119852807651339) (lf 1071984268219842634) (lf 1138821)) (node (lf 29140078338053) (lf 136347495333928) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707800064226900869260) (lf 1035947767908483156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056381) (lf 104462731952136) (lf 2056381) (lf 2056381))) (node (node (lf 1400971) (lf 16644137080) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1026915279752036396) (lf 12819226795) (lf 12819226795)) (node (lf 12765696388194831515674) (lf 134699301470216) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178785) (lf 8560181039900245147660) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 1026904284635496472) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 1117012562409111604) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074083391570215076) (lf 134701180551200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 855766396733489174) (lf 3490139) (lf 3490139))) (node (node (lf 1286173) (lf 774704903452196892) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 105561572851776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974965) (lf 138002669437008) (lf 974965) (lf 974965)) (node (lf 10201653272) (lf 93469494558756) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 872488965) (lf 12482723851) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 1117004865827602472) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 123159932829786) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884831944766) (lf 8560181037701221892104) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 7526974222789667537028) (lf 125351439925259) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716796102272647188) (lf 1008900881645305900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 16845471756) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 6272586620770541846548) (lf 3440941) (lf 3440941))) (node (node (lf 10256524826167014998022) (lf 8265042148516679974936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691421881) (lf 8043699252721969889338) (lf 106115691421881) (lf 106115691421881)) (node (lf 8781695141208057757862) (lf 134705744511008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506539) (lf 15973138454) (lf 3506539) (lf 3506539))) (node (node (lf 990895282651873420) (lf 8043618171436002656284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047094345) (lf 136352864600136) (lf 7047094345) (lf 7047094345)) (node (lf 2007251) (lf 1130525565817438282) (lf 2007251) (lf 2007251)) (node (lf 10469212171) (lf 114360350015526) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 11074183301) (lf 1008911876090232843) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1026940568519524392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 136354877866086) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761))) (node (node (lf 1695883) (lf 702645108243398680) (lf 1695883) (lf 1695883)) (node (lf 1107989973884518550) (lf 109956800512052) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1585320401457250336) (lf 16442884116) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162431) (lf 91269397528596) (lf 3162431) (lf 3162431))) (node (node (lf 2214797333) (lf 1116976278525345816) (lf 2214797333) (lf 2214797333)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 1130512369530224682) (lf 8121032777) (lf 8121032777)) (node (lf 3473785) (lf 91269800181786) (lf 3473785) (lf 3473785))) (node (node (lf 14966579355) (lf 1116978477548601372) (lf 14966579355) (lf 14966579355)) (node (lf 8560226109437932765320) (lf 112157300260940) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 958549) (lf 5682263782215928414216) (lf 958549) (lf 958549)) (node (lf 123151745089547) (lf 114361960628286) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 79791760605864921497911300) (lf 688139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 1008900880973856812) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120967253) (lf 1026943867457142880) (lf 8120967253) (lf 8120967253)) (node (lf 3195157) (lf 91268860657676) (lf 3195157) (lf 3195157))) (node (node (lf 14026940557) (lf 10200875032) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 123151745450036) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 16442900502) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 8560181044298291658772) (lf 3342667) (lf 3342667))) (node (node (lf 50031738740763) (lf 1008889887871205400) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 123158187999296) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355992207350703931434) (lf 16845979722) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3539327) (lf 13288128544) (lf 3539327) (lf 3539327))) (node (node (lf 11208532131) (lf 1026906485403975708) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 1008918475173527628) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058410315284712) (lf 9127067656) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 1008900883591462956) (lf 130855843856464) (lf 1008900883591462956) (lf 1008900883591462956))))) (node (node (node (node (lf 1138823) (lf 126452897726516) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 1116994970222805032) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 123152416637012) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 114358336749576) (lf 2105533) (lf 2105533))) (node (node (lf 80999653353768227677749252) (lf 1008926169741606923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 94566456393772) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 138001058430984) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 8560199054298754662412) (lf 3309861) (lf 3309861))) (node (node (lf 46732801155093) (lf 83571339853848) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575611) (lf 123153758814260) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643239) (lf 2056224) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 90170020102166) (lf 3408225) (lf 3408225))) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947)) (node (lf 83571944439832) (lf 108862657576996) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1409392645) (lf 102261695397899) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 123151745450024) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040845519) (lf 136354072559706) (lf 16040845519) (lf 16040845519)) (node (lf 141303889002688) (lf 6124985642184786214924) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 139275) (lf 1117019160485757030) (lf 139275) (lf 139275)) (node (lf 12819308711) (lf 1026915281496997932) (lf 12819308711) (lf 12819308711)) (node (lf 123710025195679) (lf 936825696562053132) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 1071941383641841684) (lf 3375413) (lf 3375413))) (node (node (lf 1252017190627065862) (lf 8043699234030272217112) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 140750441922744) (lf 1035930175722389562) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 134702523777060) (lf 1908841) (lf 1908841)) (node (lf 3408241) (lf 8560172038198548529174) (lf 3408241) (lf 3408241))) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614661) (lf 9150566955237920948296) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 1103509466014089296) (lf 2023635) (lf 2023635)) (node (lf 1026906483658555403) (lf 104465013653546) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 1117015860944044072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 941365585509941392) (lf 16644030584) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 7674539165976971395084) (lf 3293449) (lf 3293449))) (node (node (lf 1433759) (lf 85772107743256) (lf 1433759) (lf 1433759)) (node (lf 136352328261784) (lf 109958276907060) (lf 136352328261784) (lf 136352328261784)) (node (lf 140752589668572) (lf 1130512368053829652) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473729) (lf 107762072190996) (lf 3473729) (lf 3473729))) (node (node (lf 101715094462613) (lf 125354526933016) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 1116994970625966138) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 2007224) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375485) (lf 8560054946807259938842) (lf 3375485) (lf 3375485))) (node (node (lf 999903581552459926) (lf 126454307012636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543)) (node (lf 7113867275) (lf 114362497499206) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 684626317392527492) (lf 7114227723) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 8043618180232095678508) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120868889) (lf 123153758896224) (lf 8120868889) (lf 8120868889)) (node (lf 3227927) (lf 828755799320117260) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 7084324427007554584600) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 136347495596084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604255219359170596) (lf 1130514567211335702) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490125) (lf 8191291198819703324692) (lf 3490125) (lf 3490125))) (node (node (lf 85232590957989897477251082) (lf 774704900767809564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026932878448541828) (lf 136352327729216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307430383788) (lf 16443490398) (lf 130307430383788) (lf 130307430383788)) (node (lf 83565568262155) (lf 936853181466918944) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 12013854883) (lf 864785690750451752) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104460) (lf 1117004865827848268) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1153058410180968632) (lf 1044909887320227848) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 94565113888779) (lf 7674737355146901635140) (lf 94565113888779) (lf 94565113888779)))))))
set_option maxRecDepth 524288 in
private def p25328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161a6d0c42b091e023430a860b0c26183432d809908720fbc1f9803106860d3420e809b1b4242c46ad829904cd42c604680f1074a42c26d0c60d051a099c6a9465b80be18346958d591b6a03bc04b89550532099c1d28d4d03f20a4c6a080c7047600ec337865b00ed32e66d18da11972123c8944d5b9aba32cc6ad848f0cea3562896cd03091e33fa84bc60b212d36763058d9d1b4641ac2478d9e9aaf355c2478d5ca233017c0a78138969718345a5511181c2037c88c49b3833626ca6dcc14f222136ce6d984271b7144ae33580c6a25319d46cf4d879b0e14846b950cda19a36da339c673045d449e18982d6a193017c11d803b00e542de07080df0b0d429630a8611011e022c0488d1b1966356433a84e11ab6134c4434dc58522359a353c0e101be109c6d78dc5045b14c42c5400d81de347a002c05f216e1c74353822d001a001485250b780be197c34190c8a15f004c06390af0c811ace38e86b29a7b183469e8d53012e42da892c1f9050d1bd636c86f4a247014c13b8d0783f208820dec1bd2156341a890cd5305c6359a88fc09712a9447615f833ca237196c33351198b0e3632356c08f04ad091612286ad0ead441e2e99106a22f422408381baa22b0c6419849558c1a2552361c6c30eaa1b7419a5113822e05923b1c7710d9b1d8c366510da21a441a3b0c7630ec2183a888c05f01de07040f5813721ff29e434d4cc9a112041c11490ff19920554677438f80da10bc1a5838e935b015c097495583fa0a54133491b92aa246c57e811d135925564aa811b023e27524aac955024223a2887c5f1221b183c3a887630ec1442e36286ad8e8a1ab284cc0c7213201d2884c019009206ec0c950c7819a036486351078bc217c2389c7630e251d4e3aa8752a20b176415182b4a207171c2dd82d6a2030a8c1594265812a18341328263005a037c844422983a608a287fc14f0296333a87ec29f21f710cc2c3476d8ede1db484350f981fe19ea865c0611aba432c0e7813ea1ef0d2400950f581ea4272879c29f0b0d43c608390a6a1df07dc11050e38bb2438a876c06700fe03442c350eb81c2161a871c2a321c5341e6838ceb037e33ba874c0f500fd355e3058d5920d6355a873c14b026d196e3a6865aa1cb018409b467b80c2031c33d813ea1c70acc10082e88d971dbc36550358bb20acc84285f09a0f07040e38d068e971d7433245b18b62183c81a874a8c6b195431a50e18ba6195484350d580c6435286fc43b21a543760df819b018e0284335875b0cc542760498049016919d6216909c8c9f1bd4063864f0ce9191632290db8cde031a86cc0c7070a19bc86bc74d0de136661608d98a1ab07d4117509d8126182c84e50d38c16132a868c02d04cd433e6bb906b1ae508a604a8228a19b41ac6d750cb81f603fc8538d08a19301cc0018136a08f013482350c7809601fa862c67b018d42a685480c694f31d3433f467b8cfe1d343374215838e072c68142118eb619ea106c20d042a084453c5099a132195a345c73b0d15358e15f8d62a127185c308860d019a424a850c21318851a8685086a0a187071c09b50c18ac2089a85fc75b0d4142f6033807ea1771d7434450b9851642de0fc8266a16b10dc26550b38eb61bb2858c42300ca072c063866f0c8a1bc41c150af8eba19b2856c69703d942ae306860b032302540c850a98cde191433f8138a14f075484450a5826e01cc851c67b21431d6c32b509f8d3219de3ae8676a13b101c1f7464b8c961a9a84dc7710e631d8c39846738d4e031c325867284531834305909a8447088c00d8228a13704340ca50998eb619aa84bcdb320d636e2042c067010942563b987438b1e194e3298742a1270d04196439380da0d2c1c95091803a00c4110508f809e0f32846c5e5211718cc32ac76d0caa1d7e3af860ea1131834305907b812a065280fc5e1203d080683d86ca83ff07fc10085ce815302a420e50878bc24202842c7510d831d8c36046518ea6194436e83308e3f038c26444d78c1e135c38f8760a10717a42ed863b05b617ea38fc7630e3d42063018634a0ff1b0c19986510db941f63b6907b8ede1afa83cc2b520af183c82b86c28e0b1d5438247118ede1c4283bc60d05fa0bfc1578260a0eb1d543615073896a41c605481b6a0df0c343164465852a098222dc45b01a211920fdc1fb03f2419a836c2fd20ce025c0fc829704c141ae04c843506a60fca834ce371c760e9c71a43018c1a0c1c18050678c1a0c0236bc75b0dad4196185862c9c6f0edc1d18e36a0c701b41c750618de6417e39d8680a0bb035c06e8032a0b7175428290598c1e1c9c82bc7550ec941560368435071d414e03685f70bce0e5a828c43f01c9413e2588418a09b179c2fe504b805e04c2824c4b10839411e03383d1010517fe2ed85fea08b019c1e78082a087184430a84e4898b136c26c862c8983131407084c0a08310bc82043cd80ce03e41e68082a0830f1c231503f8c1e0cc43b087630db540f625a830f0c5940ee25a862ca073181c1f18491206f183c38890358ede1d7a819c60707c615d2818c5d30be213fc817c7510e4b1d8c392502d8c0e40ae13790298c1e1ae43a28766a04f12c431650258c0e0f8c24b502388a2116407250218ba6178430185390a7e407e2f88633203b1d3c80dc76f0ed94066221844917e9) (q (ReplayFast.packedGroup 6 0x57403f400d8de2363408091110c16183414f832d065e1994305860d012a44440ca80fb2156065c114800d020636e40e78d34820733bc0e28d02801b04046b1800d02024444305860d02060a34196832f0de2025411490ab032a065c01680fb04ce34f437641039b1a040c20f90f30201040e08086f102060a7c6c641038c16183404a9111032a03ec01690ab032e08a4080805f065a099c1978cc90dda023c063866b0cde1d6c3a686970cfe07ac09b8cee8203359c08081031b1a05e621c8d2a820304046c641038cb61bc2080c1791a5605e408081792222182c2658d4b02f20854378809522220034305860d032a00842c38299005e2d2c6bb8d7301220e5c6a9810303ea19ca10ac1791a5605e43788101001a161c14c82151aed040608091110c16132c11642158692109c0488b4b0c16183404a9111032a041c07d822900be031c336866f0eba1d34320867f1aa6085467990e719a90856305860d012a44440ca810701f6017c0fa80130072336a0bcc1012222017c305860d01ae038c20f8433087e10f4317822d0de208a40ca802d01f6041c133883b02f236ac67e8cdf012215ba0bcc60d01c6035c30591110de2065401682671076041c1148101087e08b421980dd02f208e428d8214907737146a94215842a35f20bcc4331afa35dc20f8b4b020210fc11684330c5e038c0bc46f18202342a376ccf51b72346a2b7c14b215108561d280f1083e038c06b805f042a15bc67f8ce1011e00e40a590988cb708a4881462f81de03c469745b1a166195a2b7c1012222182c3068d111ab243440ca422d839a074468182291a2505e60bc821580be024432782508203003408041778e9205d637286e3066904066c681750201040e6bb84291b0104066b38177020244440818d73045a10a410a41038202040c213842b1aee26cc6c041779b1a04046a9841f225104066c6810102eb040c6be84331aa904066c681031afa10cc69581031afa10cc6b381c9192605d4046805f0c1618043068b4b018e19b43ae868902ee08b48948cb91aa644840808d8082ef359c0e481031afa44bc6a983a902ed040e08184230842356c4aa9096845b182c8674215a1be3602081cd8d020608546b9843d21e50856081808d1ace35cc0e4843d225208b46a98d4b169607d433985808207363410a90f3042a34ac888860b0c5e0e940818177811a017c6e280c70cda1d74344866b0eb6195c12581752222182c30691211076060407d800301fe01d40bb8cf88207359c6a98d4d0532040a10acd8d0dda10fc2d8856f059208522d8c439087e1bb488f83a502ea017c305860d0cb60b245a885b1187a094c5a145b1874a023402f80c70cde1d34378867f0b612d466ac8cf50692432c34286f50705196e21c80e3011a017c32d86ed223e354a376cd8d087e1bb40e58d808ddb1bb45a88d3d851e352a5a8c0e3087235dc046805f018e19bc3a686f11aad1bb621c83a501c6017c6a58d771a7a0d2401d823b00ee195c3ad86ed0705040e046805f1696040a32dcdc50207040c063462f899615ba2d8c383001e0d2409f8cfe8adf07240e58da2820705e4337874d0de219b43ae868904a20d0c32d8d9e82032d445aa81810ade18bc08181010b610fbe04c83ee9ab7182c21284212199355e0bc82508cb707240ba808d001e0d240c082e30cb535568798d8c9a9f182c1f9c09907e526ce04c860b086e0fcc1a69111098e0fbc1718d7d0cea114c30b861502de06dc3068d6d196e347c1d089b2845b0a74116467380be146c339823f1b0d35160e4808d21f1350621f8d2b853a161a65cd11121a505d60ba89551b192d2e1498d4a92ab182c88886648cb73564897865a8ccb10fc265464592aa0fca0bac1751b19190e01b80a284a3108402f834904a10d0e02f8251874a0e120bac1751b0105e628d858282eb05d40bc828d01c6035424781cb011a182c6bb906b07de19d420283f30686190c2c0851b1ae6017c215864504a1190e0748cb684a3017c3788385074235b20bcd0fb02eb05d430a86110c1a2d2c25c84e1168905de0a3814482eb05dc0ba817904a2199465c829f0c86368a65ccd03222218343218da3065a0cbc6dc8d348ccb3504332829f1acd255601280e48ccb356c6a0848f04a205e40ba91110c1a44b46cf829f065a0cbc6dc8d2a84a305e40bb82510c8636646d14643811a18341718d5d012e255414c8d4d04ce353c6db81ef03f20a4c6a2823b0076190c87d8dbc8c87017c07884210ce6031c28d866d0b161d7421e864121ee36ba128cd4104a2367414f8d9284a33504247817902ea05dc046805f0c1610ac6aa8d57088210cc87e8cb91b3e03a401b809907de0fcc1fa83430142199c332874d0eba190c336801304a2031a6abc48f1a82185430586131aae026421c83ef07e60d0c1a6841d0136364c146829f216232e26c9c48f1aae356e21c85869aab01a48888d57013210e46a68d55053e0b0484980e49aaf367c1608d929a83123c0bb808d0c1a0b8c6ad8d57012e255414c826703de07e46a68dab1a8210bc2c34d4d8c1a025c14c82670062182c21c83f29a83017c6d58db51a9a350421e80f1084a0a4c11d858b0a3619ca6adc2e302ee10ac247808d00be182c6d08441086644bc6ac8d1b1ab602641f780ef006e0fd486e828d0b0d44be21991298532) (ReplayFast.packedGroup 6 0x149e21884c886af149c29685ce86ab0d5c1aa85ce99270d441bd41d980d207640724b51842242b23b4c04b0ed12d361968b4b86122d2a0bdc2e3039205ea5a5c2a920cd0c8e19180e4968707745a1469983da02843a5869896870a7c8284b379d2a147474f4b318062089a53fc4d503d926d682f864684ff09fc13e862c93671b2c3af49558696418a41dc6a707ea0da23b7c4d103da43fc872476b8dca42b23b4c16321790e461a58390850b0d141c24281850a18a4140476786960f041be4765a0b20e223aec02d0261199e07f81bf0cce29e4872475b8c1e19ee371833286a30d441a785ce80e701cc851867a8eab1954318474d809642f23a2d0c70289170637b868685ab053c33d42cd859a170416a473b803a412a31ac6030c691cd625b90a48e5f0a4c6a2472d8c064382394c603203d1c9e2ed90528e4314fc834471d8c1a41b209bc1c1026d1c6e0e091188687108c1a146438116190a38bc60921c515de1dc8e3680ef017c03b407380be01ca03ac05f00e901e602f80788aeb18142ba45738c0a15da2b8c6050ae5140e3028570892b181c24a44918c0e1242280c5d50a010e262ea850282f702340bd40a38116028a0bec08d02f906060468180870f01941c3438580ca0e1204fc08b013d0e0e0328382846301941c4406380c608c2119c063046508be031822e827f018409f413b80c204ea09ec06102790f9604883e48143022c05040a581160292387c44507f90ade2ec82b6856b176415a42b98bb20ae2239c5d708e50ace2ec82b28be3174c2f846318c0618c2173c60905cd125e30384968927181c24942ed8c120bb2175c60905d50ba630482e88c67180c31946378c0618da282c5d50a0913f62ea84fc89ff175427f410180d20402384c7550e4d1b963ad912a8dc71b9437146d58dca1b52364c6e50d911af637286bc8d5f1b9435746958dca1a5237fc7210e2d1bf639087088def1c8437f46938e421a4a378c7450e691bb63a286fc8dd71d1439446e98ede1cba36cc6d90e1d1ae636c86ea8d631c74396469f8e3a1a7a34ec73b0d391a9e3ae86e88c1f1dac30746878ed2183a340c7670c1d19363b2860e8027193400946498c92004a323c647002519ee07f8061218519ce07a8049217919c62ec910088cb025c232466f8bb6413232dc0f920810fae04c83ea817b024c05e40b9812602e2289c5dd0a250fb604c83ec87e302641f8423980d608e2133c09704cd097e04b825e84c3025c13042fd8c1a0bf22fbc5db0bed129630584a4894f182c25344a98c1612a2251c60b09450e4603683908103019c040408780ce021a05bc093016d02d604980b48177024c05d414580d20512288c5dd0a2114662ee85188a2b177428a45178bba145a041c067010517e62ed85f88bfb176c2fe45fb8bb617ea181c60d06050bfe30682fe85f7183417d418f812a063a0c6c0950319064e04a8192872b01b41ca44298846356a1e6c35320a90e5e07c9046867f003465443398af218b2197c6c503671d1435c41b1836618ac0d842578afa0a0a116c04900d2095a114c06d072d065619f861f067105fe36c86f68203012c08041398eb61a1a03fc17f00fe171c2dd822905a101fe6b38d770cb6447c41d806b0c22185c19e817f042a19cc358807f028e19bc03081cd032a03340eb808307320cbc1168ccf01fa04e2116c6110c2a137c116432f88521a9a116c60d1b0213445bb8b450632312a0cac17f0c2e447c41d821500fe051c33781cd00c219cc03580950c2a182c30690ab032a06ec07d80f501060e64116867b027304e4340873b0ce21bcc19783cd078e34946948347070508b6035841f01ca0a7411683c71b6519ee10a866f039a05fc30b8615215606ec07a860b0c1a02540ca80fb0122447c41d8d8d00d60a7407284331afa03cc33d466f82fe08a467c432f81220cba03fc67300ce185c30a807f21d2033433746b1820e058c8639088826f03f40a481368d1300bc1bf467f801a327a32dc65b02fd19ce02580950c2e1854305860d221119be0dd90aa8cdb084c818417f9a16359c6bb817f1b1919ae0fb8226844b07dc112422d8842370a0f5c0cd01a2132a0bfc17f053a184430b833d223e01ac69580d701c210fc0f5822c897712ec69780ed195d12ee07980eb1981031e06386710e761c6c25d417f9a1605fc6b346418532162a317c067009a020a2b7c43b0a79098e04b86170c26183485c826282ff36346bb817f053243ac3098617012e0a64306826304ce07e41458023001a15bc21f80e501ea32722b7c6110c2e0cf40f5c00d0c2a182c308860d193a347c6c080f5091e039421984e11afa134c5c18b4d063231a20bfd0b71aee05fc219860b09960854116804900ce171c2dd81eb05ae095e0b090e8845b185c30a81b71aa60b8c305860d1a3e32dc6c0819b091e26da0bfc17f1a9507ae2e385bb059d05fe10a8b4b0c1607ac33280f500c607240468d5305c607d4197866d0eba1a24358825704d24274116819702fe05ec07f912c865f35f421080c701e6347a116c0f500ce185c30a909d036a04140ae814483d7184430b833d0c2a182c3098419036e199430b8613050e185430586110c1a13846a982e303d6123c4db8b37169a2cc453f809d03ca32ba10ac00d193907ae3068cc31a6a36f40cd83f91369040e0068caa8203))) (q (q (ReplayFast.packedGroup 6 0x17741be4e2180ce3882206c025002a10341bd4e6b881e117a456c2a905f921e67358dfd115a11ec43c51a98b460ad28c6c3b9077a403a755c06700da46a46f280691d5605948c65173873245ca8d4c3a922aa019c0348dd51bb2469e0a88796a1b71bcc86b905f21b600248724e6b899a39aa8d2c4ef0a25468e0108015096a04c28d0c56d0ad613bc28b519d89d213f2002c29300093d362868ce08a771b0415c45378a7616f429b4e6b9bfa467272dce5b1e9a06747354e5b833e066472d519f8bc218c2820c293208146762408892a10f15f4059841c9be70c648434dd78d820aca6e5c19b1bad37266e48dcb033a37ca6e4c19f033237228cdc2190a0941fe83f91049d9301a40338ec8a26317a416d9130a333089c8cbc57b0c594656034806705ba05aa8c9c6db06694646442847510bd463e6d59189a2220aca6fed1891bf93f3e3cb88850906217a6fecfcf110a463c16d884f2316019c0f38dfca31f3f3c16d88851f9e213c8c7918b00d2079c78d518f9f9e0b748c6c1530f2d462e16e87969f9f3f3c8c4c0dd01b21322764cea91d9237840348067230f05246f64ec980d23aa40338df89d533b240a781551d513b26764814b1e2946160108015025d460e19891818dc61dda6dbc30f1b6d454e11f8f6e8f4b1e948a9517f895e18b28bec23b1f3145ee2bd8518a2f301b4035917789de14e28bac06d1f9545ce06e80cb08c545c632e86f3074a0e0c0038074a2df099c130916d855245ae18382fca2d30d141ce8382845f0e14062822e8103012407a8080a2cf0d341f5503b861240ea0c0c48f030145961ad85cea2c70a3c119516180b20dfa8afc0f5010504ce0d58132a2bb0f7c253515b8d021bc428151598de21c526dec3051b79455e8ab915911ca047c4e85159823604844a85157922e26a408e8af8a2ab01a40338164a2a71de43c981210f091e968a887a5023e1eca8a8c11d023620328a7c7510e4a13f28a6c60d060a18b2832c63d20c9452e0258084a29313ac27e44e1896613828a1c4b9228616ac2d08503228f426c31851459b1a0a7c2c15143897238dc38751418e7e165289fc6290c4e06dc0da8051017144be277912e9b3b13ac6ce85028e1f12e424845c18b821c3a89ec4ed0a0544ee187857d01660a1a89cc36d06ea00ca344c0190d1144de02a80bca203176488051358e121d02460c8c10a961f8a899c5e7226318ec2fc512f8ac21442895c099012a12bc25351218892366288fc45309c9446e08b84729d7312d420c4e459d923ae40cd8e44a233024c04b8287050215ec87151118dd61b12884c30d218d440e08b81b89c7b3b040cd8e3c9b3f367c3075101a0ae19c287fc7510d8219c2762c75321f93ade27584fe9c83025c75b8e41033606747624e419d6e024c04b8e410332399287ec5590be143e629f851290230f8c28147b58aa613fa3cac3e309211dee3bd87b50f0e04843ca47b5823a046c408477b8ef61e9c08f87b4a1ef0f8c2b9470b8d921c2a875c5530fc543a63a186809e8b1a0437584fc9d6f024c04b80951caa3d140cf8eb6a1cf1bc42b845b1884e16c2871c0170052089a870cd350ae1437e34086530b2143763048760a1a7153c27f42e78c120b9a868c4630831433e1519078a19b12e424950cb806e01d488d8642a18f024c04a84b3036d397e0cf81991cbd43163298680a1870a540fe8238a173015405c50b18bb21d82846c60321190b9e127875f0d960b9a101c203040a173a856c5cf040a419a855c1f7047142a626490a5819a1182851c0ff20a13e1626784d51f0942762f286328edb1db43a7509988d2124a817c54f0a0a40bc2f8509789d60e22849d05501ca0254833506d8b1e41a63298756999333241c15055812e0a5c0725053822241ea828c0612151413628682268d5b016c01941f383e609ac356504b89ea411e2f585cea08b038c06882390036020a820c1c1218a04f280fc5711d3f0c4c12582fa9c6f1bfc3ba87150de2140c6e2c59f0c610bd619682f51699370e83a86dc9b7b0c7c6dcc2a905f536de25a80b3037536d66d98a170aa62c926d9c5590a9e28526d7c54b0b1d36ae27484fe918b18ec3164133820e0632096c133003204b245ec6f10ae921f646286030122023c45e85750de221f46d1c5d70d01368607b84609b3f1a540d34d9d89fa1c2439943818bb21a021bcc379003a0e026ccc6810ca616526c9c0f70171361e2fb85bd0a25360637e86869afb0c641754d778ebe35ce37485749adb1a0437885729acf1724289851100b60d3c1bd46cf8d9e41d48824d5b895e356a6b1c6e90df1356e0c484a49aaf13cc0194d55897212526a9c2970659352e27984f100653516183862c9a7b04840d34d358de21a02692c75f05461b2c1764d1f85460bb268dc0910116342a689c091011e33fa685c44507fd340e046808b03ca069267fc4eb0ae533f6234849699f31bb43484cf580320882679c4ad095133be02a80b699c3015c11345b186920eac1c285b100ed337e01f806101d6027c09b8cdb8422198a04fc19f013d33562ee8226999f12cc0dd4cc98b6201d2660c3a907663f6a65cc049016d32de0e9810d031932be2be841a99570344067858689c7138c30e84dc9953013c8224c9f81da01041fd80a28917070407e90e509161b643424c9d80a204ba296c03b00ed) (ReplayFast.packedGroup 6 0xb42851c5e70a653bae0908eeaa10f41d415c50418972301280ec121023e23b26fac4791be940362408ba08e4311a438745778e4215da46cc121023e2362336c5550cd9401600e8226a003008c06d8266918b176c46242019a3e08043384fe183f2145a7e7c53d0a6a158c8314f8388922f327b0c47517690dce1b9841c9e9b15d477fc6f11de31dcc3194ed186ee087c28b4eab8c0635da735c5d30bae2bfa710c54f221935b63028d6c979711d423b8bca9c3b078c494485d801a2172708c5d51bdd235e0f281a2852b079c46b41fd83fa0a541334dfb88ea11dc5db4df588ea24ca699c4cf09aa34ca6f7c6051bdd34963048d249bdf13ac6b64d9f8bae04846cf4da59b4a133c26a8f8508e23b426d2cda5200a13447c14ded88ee2c326f1c6030c0a2caa6d2c4711dfe1344767476f8a82463a245c157091507160e2876e96a301145a842d581de0b5226cc54309b10bc607582f09ae703c48b84d4da2a63de269ac431215106060e58180813f00fc04f47298ba61ca243fc4af10fd160e0eb8582881f00fc2074d15896a421a688c5411b5504de03081369a1302340488d11011e34246a68d148327182c3068193005e064407083f303aa01fa689c04922bd1f263e480b9003600741308cc181c60fb245bc5ab092d21fe0c484a690d3062425285cd20cd1fbe046808f1a3d1f2606780d104c200c41f646fb8d6a1bec3e447df834e048443f47c98fde02443e486270c36022c68d87de903b0bdc19e47df87fe207445547018c06181c45146fb8df61c0437687090d7a1f7a3ffc5d90c121a023efc7ef0bb21a042d287df0116023c13887fe8fbf1fbc43487b50fbd21a62bd88b68fdf024404785750c0a176469a47cf8d021bb41ff47c98bb2022c04787c90af615e443687cf0fdd1fee81482708f931f242ec808b011e21a42be87fb116e1f3e138860520511f2666087c90afa21b468984eb0e661c243da87ce9983023c045821904e61ade35b90750d7a176415985a90c1d1f263ff8d1309d61ccc38487b50f91208615482ce8f6b084c3da481d888213923e5c6051aed1d1e37b87468d6b20843e5881d0fd20244045808f04e235cc35a481d8af620744108d130aa61cc465cc73f0b1d1aae39286aa96a311c40934a2f805a006411349a9818a08c24cec04d21dd25fe1a283868c8310e432041f583ea458a43cc05702611fc61b390968edb15443b647eb8bd613bc29947218fd61c822bbc7eb0aee38ea3f5c3a923191f9e3b68bc70ab228ba3b6c55b0aae298a397c0f519711a662e783510c8713dc019446583fa119216ac1c7029e2d4416a4583886e127c26345818b02160c4c982131339160e105820f135116064bf898b0432260226ec58101c6160a26dc087010a034400e906289b3178c274914f0be10c4643a847711090036188800d075201a40338dea85e300fc178445d8442145a147c63909c90036006814d051d00160e68004876b0ed46d2431180da3ddc006831102aa0a3e033811700d20a3a188c3110019103e0cf80eb01410c46033806d00d237bc0a68117051d0bc60cf869885df13bc28841338612063a02ec6c90571003602e8399004a005400684b109660dec0108015026201b403381331bca0ecc778413387520e746f1400d873201a4033800d02ca3f3a006c05d0732003406e80cb23461172006c00d096e138c1cc919110e90176006813305de0bc425b80670746137402e888485e301b403384b71c6a133c26e888485df01b41d4872e82670bbc1d4800d05de0c448b984b7073201b466082f1077a04cc7f1440d8be2421415a431185de0ea48ba42ef80ce38548b9800d05de01b40338e1b073212dc1788067073a3864099c44100ce46ac0998311042a18b2188c53f0bea224c44c82f38b2a41a488342f18c3e137a147c1650f2d01762688dfa801b01741d4887900ba136c1cc806d001a0ecc1dc82f11ffd01ce14790d4801b01741de800d00e504ce06e80cb1cd501ce0368fe2801b01740368cc101960e6406e845f07ea21e4755805d081a136426d802323563d342078411001a18b406c806d00d601a4010801505e64534186813302563ed47968f771d163e7c7b0814701de00dc11d807285e701b403580691f6a3cb47bb8e8b1f3e054c0778037219219643a58643014209a4135819703363f0418882f31ec1103626d839900da0ecc1dc9001201a103426f44db80da0ea43b684db1fc11db6036872f87723f7a1d3d1070bc24074318405d80da019c02e8e1b00ce0e8c70f43378eda441a178c4e5004a0054258837a80bb01a4033805d1bda37e40b591a680bb0e6406e80cb08be017403680671c36019c1ce8e1880bb0174177c06d00ce388c1d38e1a80bb0e648d5840f0822101443c8eab1c42136c26c80d900da01ac034806700ba453412f84c5066e04cc70b8e1b1c1637dc6f58e1d1b9e37d421380eb0e5d097e033821480bb3aac1cc91ab081e104420288791c42008400a91ad098a097c184812b028e01b4035806900ce017470d8e0b1bee37ac70e8dcf0382024421380eb2082385c17882ef1bea384414790a284bf3aac1cc91ab081e21e47108405235a131406d80231e9a10440338021002a04c4187825f235e1fc43f587e70bae182486751af9b9e380c1358e10a35b036c06c860d065a01fa8d5c025002a)) (q (ReplayFast.packedGroup 6 0x179c25a818910d20fa41f384a508ca44a42e48fce816b102405a834d06be17641ef8481226e0fb42168ba707ae17040d48ac51802111465f41a988ee06a25d3cab718fe27c45f9860323bd120620480b506be0dc42408f610bb230cc5d3860316d3112486f463b8e7e1642240c5d9183e31fc4f8860323b1102605a834d118a15e48fc8409069a0fcc21c906b0bba15e481d837109022da431d8bca96d30d341f9843920d617742bc903b06e218fc8518b689793457c5624b69880a17641ef8b69179a3e0c6468d7b0a9236625b4c6030ebe1c44390847517792a2e2ec89e18c06272e3b09192890330cc5d38481248d102605a834d118a176463f8603081123161f884af23ca21a2204cc1f06120d7c1ef85790812102c8fc8c6508d219343af87050e2246cc23940b5a42217641ef8c47016a0f5c23b8c5d035317641ef86030d0e1bdc0d489e124062f220d4c5d90c061d8439f86870dee1a4c1ef88c5024206a44e548ad862622b24e5ca8b13962da20d4c1e503522aa404e8be497932b0c5ff89cb888a02741ff48c593961f3e222859087af2a6c6198bd713aa180c222809d0f9d02d605a8c5c87a743d41eb40b5816a311c2568579179218341e98305118a316a1e9cc47242202d42568c0d0bb2180c3b0873f0d0e1a4c2bc83d313c22df40f281a901361074724c4410b210f4e09089e0816b48448b983ef07e2034421c802f003a02d40988e4924720fbc216906b07a5392660f8ab713e22fcc090809d1c9145ce2bc8c4707be2f242ec924b22e60bbc92091eca49730cc61882ef24814926189903ea4234844922c4af10d247942bc91f8a423311c922921107de10e491c52478c06176432a9246a47341ac2ec83df24721764301875f2036491c8b990a32481491e61890a31859484662383090bba18342bc84b5242218b291ac2fd05f6060c0c28465246948461ef92470c76484461852478bb20f7c31f82ef247249062ec86030ebe406c3888c2d0e4230f2616cc19248230b2922cc47248a2f241f783f101c600c41308dbc979317645e4847718652f262bc910d0a8e2f2423b918d18594916623906b248e12d492252478612311c2f6906b0bba183431f862d0af249161f7842d07a548e661991ed98e611a491c46998c1a00cc15786988b83272c4fd86030b81321e2ec8ac3192247b46434cbf8b82027465f4bc98a7e155c2a3851109de2f221c4c6070bb248e432685ab0e12313c55482190711490e1a683f0a48312e487752398c0e1a1c37f870f18b90f4e91c83d318b948fe8838dd7a0621d442d68dd6a05f08642a7902f233648f62d19188a477078c0d1523989022ed291bc4b9187148d616b882105ba0512502c21904262812919c21904262822918c4b9189148be0b79076a45b419c17e829704c148ae18982fea4530aa419482faa44f44f484d909ca44b176c30682a90bd2173a7f0cfe104c1488e41082d705b20512910c6510be1487e1548302a43b44f484d90ee93ff086410989fe815312d4054521b8bae1d8290cd0592291457e30185d71566457c55b52178c06175c5f9915f17d9485630185d718d6457c63b49eb8c06175c4f8915f13d53f862798fe0a42731c423b8c64a41b1b2490652118bae11dc8b9503b8c1a40ea907c20f206148362d182b2a41705bc17f52098432474248fc11d123d481e2d985b50a6529061058a40a40b092c6de51e78c9a41d48f35203855236f418f85e905b611941674a0b8426282a900c60523dd47fe37186bd0d920cd48ff82749aaf146428983771aad47fe0cf82b8a3fb444415c51fb8aaa29128fcc309095a062425285c90b9a1c7428b840b036d47de2e5871ca3eb11ec5d751f39d3e18ca48ac1e503c224521e9c5d90c061d843a891070a7e0f4a8f8c053017947be1b385d70d0e19346f786f70e12100413587f090d312bc1848868a2cb0d648b251ed8432180c02ec05d0c1d47ae34086f1227947a623b8c42a3cf086415c51e58f920c248f1c189036d478618282a9063e0bf28efc09d0d0e1bdc20051dd80a602da8edc1e50eb5475e8eb82b6a3b3048434385a7056a1bf48ebc5af08e5169e36386c90dfa183c2d38472a3ab0d4c21a83eca3a7181481f467b8cf61dda8e8c60509d6473e82c84fea2b71814275915aa39b0d64089905d07e535163068d44a323033c0689190a39707940f08972a3930fcc216841c9c3b38744e051c7861623128e2c7330e1245228e1c5d30baa2c928e0c02d005e099c07183f2a37f037c0709190a37b07541964d1f82de347a8ddc02f003a04ba762c575147e3b1439951b98892156c2c64e218c0638828dbc45501c946b601291aca36b176c31c862ca36733f408b816f037146c60c181b6a35b03741f951ab86b60fca867c6090bb2433a842d105210a441a14cc4390532464245bc8b70b32166c2b99159092d22de3af8d6d0e2222da8d4d03719f9469e1ad834d0a21468e10281f90a254646133803107e5435657a90d515f9463e23d8bb4a0fb41f43194ef18de20c4c778518d86e244ba8bac1d3021a063a886c603221945ce6488c710c06457a86ad0d5160145c63b0864d0ea241d48d485f0a2c70d7c23950a38abe13bc85142ef8abe0bba6c0cd8108e5457e81b8720a2a71cc48a0514f88921632877c5e50c6143568a18af6a19313ac3da50a98656) (ReplayFast.packedGroup 6 0x472489f80d109912cae6f18b2b16011c7e582845d8e4206248f085d90e3e2e4422e872117fe485a69ac6030c0a32425ffc3090312472425b82a905fa0c4c5ff84451a6a132421f8fec97ff2ffc60186050ec21dc431b4fe1888a437a5c8c71f0bb231f430287610ee21c840c48309242e3204456c4b7115a18da5b9c43707d922ce83382fd052e3f8238fc3090e4212bc22e85dd0c1a485c25b863f0c5a22cc38f831308ee17643968c3323a62dca38fc3090312472417f80970e3e41da459c3090312176490e88b3172231fc302903f062641dc067913ea43b062425783090c061cb418982fd05423b1408b81b4a42f06242579245094d420630287609c430bfc12585708e431c84586872117b72c1423b8af296571d7c80d919e95e305bc81b8af0962b2c6c5758b1515371a1c3af86ff20361ba454d472188ba2cac61f8c0f18b611a42ec8bdb1c421a1c37f8be707c61c8462f4bdb97ea3204918903895872f6c84c4a6b95860aa417e83132102168c159820b14d52cae5958c37242b11dc6024beb8c3614625e9d08d17d52cae22e8bd308ee2caa909c2090a2948462778514a3ff0fe42c84b2b8552181c2ec86870dfe311c234830917be0f8c812816f20ce092c6b6859f0b5a0c242ec864d0ea617c4762853f022e2cac8f3508da11a13b480f4bdb89a20cd25e9cbdb17a630341f18c110bb20c243874bdb97a617648ff8bdaa417079c19a51ff8c0e1d7c80d85e1097218c25e9c6070bb22f4c343875f0dfe406c3748c23183e0c2454d51f9a06e4262595c62703692bc68668cfd15e20f8c59551f795ca2bd486acafd07c643528fac46920493f867f0826123db006c018837a96cf181c3028c6496c72d8c1b08b66a3cf468c38e8512a08f1774277904693d718144f550cd88d243328efc5a905653e0627984f11f0107ee18491a30af21444289836f03f63e028a7caf7229e2b5a60cc6070c0a30628ecc5110a3213cc1104c2d896a15e400e80af06ee32fa2c1cc2d186502d62c180b4a347172c279922ca0f304bc83c445d861211740c490d1239212d42bc84c901ae03741f3843b087e4634679836f06e20ddc2df85c90b9a11b4019906708ca468c29e856aa393034c179518d88620f9c20950d18af247e443f500d8126026406480d721a1117622e83711bf5007e04a801f208137ee8c68dfb201a303a34ccc131f0200842378698982700b42378c12a3670abc17d51ad8046081c12e80e48d331774609869920ba01ac03680db0b0e14f28c6cc0723ea31228b9c095005248b28afc0cb22e511762bc845d13e218fc25a8579197e024c057915f1b7945ce06e91ad08c6104a8afcfe101b609747c0445d80620074278845ca21b206c40c8f80a20713b42b84b158c0e181458a509f886e1322849cb0f09722c0a83cc3090369410617e82ff012e0aba7fec095012e0bfa7c0c309055e00cc0c2922c9eff3dfc7fe84d51f013dfe26884cf1efd0abe15782b100653d8627982069d8b176483c4e218c0e18146384cbfa392106a643c0f708c52e3e6328b8f0c0e40fa613c125213e07b2610c75f0e22409260ec3e30e1d304e2ee860d055e13cc2e74c0187c6450a5ebc4ed203e42725e5c5a1062615c42498bc98496482a5d3c55f0bf92e8e8c1863297130c7c154922296df082c1594a9b87c640cc240850304960c4c2d582ff02de40924fdc51123ee14624ead06d220d235e80d90ee918b14e429a843d20c50bce06f81dd20ed02d692280b50c0a17641ef906b13aa0bcc46286810de244f461785e711ad231618485d907be1c3c83583df0bd2235c60b904124390bce60880b513aa0c242ec83df0e1e306c4fd84ef05e62e8c2b08a8b118a00c400e834d04421452545c57923190bce224855705e527ee60b8547221927c62ee85792075275618485d907be308c4f889d5184641ac2f489fb183a235e277855f11ad27ee1ef922713f30c4c2e049f19826181404c83df07de2f4c07186810ebe1bc480d87110a0612042d58313245e40924eacc2318420c242ee860d0af212d4316863f0bc236f41258ec4931f14fc2c7470f8c0a1d7c38886810de212e46aa870f02de16ac2d085730c6a092c91548d7a14605e429c45c18bd20aa418492348903140c2cf8632816b2aa405a83890902170446b9203131e048423b8c86931f11dc4fc48d7816a0e2424085c1189e08644ea88d70c0616a44fd8b970242079436182b691af2df410c85d90d0206cc137824b11ae176415492490605235e2ec864d08ee1c24343869302de128462d88d7244a139c3da898e91af048446b49d58bb20f7c4ea812100ba27ae301860718e527564f589fa8b83176455b8c7f13e231dc301812123cd12062ec8a9b1866275461382190902480c7108c3089031764301860f23fe2dba204c5d90c9a1a0483a81b3056e09cc04d91028713311c6068409118a0d646ad80b507be0e24240921506ce485a240cc8906ce3002204c4b5061210240c4886907ce12942e682fd245a0a5c01190710656424a204c3df016a311c6068389179217648f685d90c064854326875f04320d9438487111a221c846379213177a10249018b888813158c2ec86030ebe1c443908a8b03ce25bc1ebc2dd0cdd0e2605a83df17920f7c1eb838918e50f5e2ec8603242a1d7c10c871120b61c842a98a588353)))) (q (q (ReplayFast.packedGroup 6 0x3941f38419013629d46f185d50ff51f3e3e78adf83120c246798d5b07ce47242644add841e23c256dd1891d6d05de0bb85948d571aac1244ad7915a0cc256ad1350b292b0e220841495371a0427590e693f7047c492493b9b860ad249ac309178248b2261c4370985235e21c916507e5113622691b69153456428143fd87c60ff2387c60d245a419c016870e8fe30d54114470f806211bc10145838baa474222ec6050bae41643f841fb836a32740db40b591521c3c0c480b508ba203490b8583160212dc0fd853f0abe15948a78afb11ae1cf2441c883174122be6c981b6915302d4585870f0312181422e88a921a212dc6fe81fb0a7e1c7a454c70f0b0722a42c148ad8ca61b7a40cc11722c51c8623e8adc8e1f02d43908b110e1e02d4456872113d602d457a8ae90bae3f82390c70f016a20644578c2d126a1c82405c58f0e7e202c39e49358af20dc42b2851109e613c488648af903202d41848af7163e175c58a48198e1e02d440c88ad86e230b42bc8721061215944fd8511012a3e048498dfc914b079c4e548198e4202d48fb85d713d62bc45b3470f8e1e1c82405c73120362f5a387c70f0abe14fc4f580b510161c7c57b480b89ba27ac4058ad7089236246cc480b93d61c7e2eb90e88e1f27ac05a870f096a30b42bc900d15860dbc4058b1f16362bdc53b88191622175c0fd82af0ebe1d84307816f0e221ba439f86bd19fa0f7c38f480b8e1e30b42bc84b506124034561836f016a202c57e8ad716022bd4406844909720abc5d2859090171c3c4f580b50bae202c5b48ada901711d42eb80b510162b8c0fd84b902de47e2387c70f016a2bac38780b515ca1c3c23a80b515a91c3e05a83090e1d220e241894a8e1f27ac3878b1f16362bdc58885d715351c3e44190d508ea1c3c56f488395ea11d456d470f87c6175c387847515c502d622e920301691f3e0c484af061222b234cc055037102d645280b50b070624184845d242e12dc6fe81fb05522e448f340b5914a1a642c180b50bb2117444187ce913b44e428847cf93d61d7c37486870dfe1d843b8873f06120aa4457816f113a24d43e78bf0926b1f3c5e9489d913a1c3c25c90cd07c643bc5ea4883985a15e42c188a5016a1174441837123b1220e2ec8883127624d2561cc2d096a15e48af8f810a2124ee2f4847508f217f416e893a926b30bc5d585491165220e18485790552479c0b79173185a27ac2ec8ac30ebe1ba45c7893511063e0249ac5d90c9a1c1430786c90bd2144c288820906be475c08f8475126a2e5e16e85fc971f423460b4ac386120aa48b984b90d0e37f437f8f810926119c912489d97d247d46084583914a02d422e85830d3311742f384ef0612177430682a9244a1a6445781851586227430d85f90b8211bc15f83550a712b0e27792250bce359c30d85f6911f0afc17d469986120aa48b984ef0af230b4288836f0d31160e4f585d90612223c45787610d0e05bc36d873f0ee21bfc2c18b8f172e2b0c6394b8fa19a1f3c5f6488f86120aa48b98579185a2e3c1b88511111e3e025c7c309055215e48f3816f13d61d84343873f0ee21bfc2c18bbd219a2f346468549171d2ef66378bbd0a92163a52cc53f17752296452853f14b12eee2ec90e894b31764459c60521d122964528a5911530c240c491a3095e11741549225116648b423682dd115122ce184818908ba159415485e91166186c2fd4a5988ba15942af853f016a17644f587610ee2160c52c816f17752f0600d802d20f12eee18491a308ba0c24154922d244a00b4018846e94b327ac3b086870e7e1bfc5c790cd14b246e45de4b8f9f061652456c5cd08da48b4454c01b20f102d622e9203061202d42ec845d115222b45fb8c7f0c0a1d8439f8b8f055222bc8f38b91242d2e3e29f85650b2a110c5e248ad816a176422e83090c0622b43b0875f0ee21ba45b39217096e18c431b859f062638825b3c309115f0aa42f4922d0062304a456c60311520c2405a85d908ba2fcc3b0860f0c9a1dc435e8705115e2d9c456921696cf2adc60f830923461764632846916ce092c81682710412026c28985150c4e0d7c88d81b896cf176417f8313171d22be29f85651b32110c5e048a9861215e405a88a50552479a452c45d203e27c23fbc53f21d107ee25a8579061227ec1b88377201a07ea05ac18916ce05bc2ec80b50d0e1bfc6238c070fee30da44ec2ef06da11ba3fbc469204a2f7a05ac18916ce176422e80b50ec2183c343873f0d7a1bfc3fb8189185a12d40b78095115e2aec6348f81177633f23fbc2a90af2062461688a916ce17643af86e90d0e1bfc32687050c1e1af43b0873f02de025444e8cfd07be263c38f84690bd21fdc7c0851106be11cc08f85fd05ba241a38fc4b50612423438f84ef114a3e02454c4b5031230b45b3816f012a17646328ab7115211a47c087610c1e1a1c39f86bd0dfe125c5ddc3df0e3f15e42c8858f088214fc20c85130136082413a40b583122d9c2ec80b5218a1c7a44ec189012a30b444e8f810af227c480f851106e22eec2f485fd05ba11f44b4501f8abe17d45ffc4dd1fa51c7e25a85790e3d2e9639f873d0e62406c31886370b3e407a38fc5910b1e11042098371174a156c51f445d88ba1c7c595caff1bda2c7238fc71f0e4211747359217096e11dc5954b918612) (q (ReplayFast.packedGroup 6 0x41cc01180e507ce12f443f493586ca2e7a22bc469181d113e2a08b66840b115c22780e48353456481240b5840a06a405a872da3d23022387ce9f066106a615481a88c8718146104493a47a13fa204c4f50c8506a60d4840909262adc10c820518fe178491f855514b9124e20481a9040a1c3c27584928e1f18142ea8c231576193483a87091629124e2f0866d149106a62048b1b081229dc0d484930bc224d4509449388122c7a0d4c40903522c72204c2050e5a1024184870f097229ac2f086070baa086431a864d0d0e0c4c83a86ff05fa0acc0b785af092524d627589348e5b06a46f68af288130814387872d242a0814184818920ce092c2048a6b88ee2a4a204c219095e062430185d50612102432685ad0e12434a396c70f16060814184818920ce092c17e8313095e180c2ea86810e5a1bc425b8b0b22ba33fa49ac555241d1c3e10284770ba62a7c6198b0123f64822102c205035202d462842058552081222ec183171108160d4845d15722c7410c8c7d171e175469a8309040a319c578860f0ebe12d435e87110e1d08160d4820489af2c446de445d83522aac15481a90baa34d45c7875f0e22183c36487610ee224d4184845d19222ca463884b9219a05bc535445d835234d45c789350612135c22e8adf158a2fba56fc1a9171e24d426b85d51a6a1d7c3888adf02de433461f4adf83522e3c49a84d71a6a2b7a22ec5d5183a117410c8b1695bf1754184906704960bf418984b5187e12e431a85a308122c3226bc5d51a6a1d7c388860f0d7a0c245968c750432135c60184b50e1f2b7c0b7870f19f92b7e833824b15bd24d60d48935040b081455549358b9a24d2102c1a91a6a175430786bd03120c24833824b040a2b7c594420583120c24833824b05fa0c4c0d485d51a6a2e3c3268705095e2e941028ae3036a12dc08b8be706ce18d42d08472840b06a469a830922e6062417e9067049648b45d2820508ca0c4c38e84af20e20cac8d683e710fe12dc1eb4ba58baa2cb45c8c21920552e3e0d48c0e96d3153c5b3c5d521d12c8e8e282f2962b086484b847105712c46125826e95e331f46338ab909ae2fd24fcc47f12b91c2e38584728353480c0d480b515e231dc3028b8d163217644fc903e95e306a45788c4689af181426b4afd8aa6160a578d203035217041898b770c0a175481f46458132191221dc219087506a690181a8941705bc0da443b941629f21ebc2f3213618da0d4c1a9016a10ec1eb8c3918a62f8457885d918022c8a578c309183a313a56fc21904dd2ab616e85f889af0f8c8f743d7887606a44f58af115fa2ab425c85d506122b7c3b0877121de2f9422284d71b32079c29f8c5507ae258a556caad17d231741f1920118212bf60d4843b13d6175486f844517b92bc618489eb17022dd456f8b7c958b12e42eb8761158a1dc46e24adf8baa1d843af87710e221ba425c84eb0c6e2f2c3184ac589721d843af87710e221ba431b90cd0ae20c4c5e44ac3823e0172457c5530b1d1c3e1ef85d50c1e1af413a809b0d021bac84b835f1586437a21dc43b016a06a462980b5246e27ac58385d9158910ee387816f035210ec2ea89eb15be22bc562c65515892b7e2ea89eb15e212e43b0875f0ee21c4456f4af18baa12d44f587610ee22b142ea89eb0d0206cc3759093187a086413a909722b6437c04d835f07be2b0a21dc43b155a2c3c2ea8c5d24122ba62f482dd0a7e17f2562c9f90c6d10ee56285d50e1e05bc0d489eb087627ac3af87110ec21b6c5748af1092616844fc863495e31d8436d920b12b52ba690587ce887710ec2ea87610ebe1dc43888b7515bf124c2d08630958b17540d48b8113d61d8436d833503ce259a387c1a90612176c38748af89722a82204c21908111c3e15485e90e1d1f3e25c895a887712e45ba43899dfe0bce2758570835306a42578189061224d42e6922d20ce006c57191c90992034405c81b684e71834856922c835309cc2578189016a0c2456f85cd08d648b400d837d0f9e06a48e484c9158a46320d4c30903122b7c2e684af05fa0c4c833824b04e602d425383df03520bcc21d838908ea2ec221dc4af0312129c1ef8e10871330ac9138c2485e70e24585427384e612bc0c480b5061224d42df85cd08d648b483382f3003611940da837f15c6472445784c905ba10ec169815d07a92b8e257818923ca129a49ac4af03120c246ad84a92392427a179c4af031224d2139c273016a2a9457187cf15be2b1413983090312173417e9067052e092c9168023095e41c48b985bf0bb202d41799055089a0b741f385fd10fe10642b184b701362ba464486030ff52ba630287610ee231348778c5285e706241848adf0b9a419c232824b22e616fc23585c90bb212bc05a80e105e644a42538fcf07be0e246b686050b5a13b4204820b14c12b162df861b15830b742fd42738612062456f85cd05fa419c14b87cf0b7e12bc8388313049648b4011917315c62ba482a844d05ba0f9c2fe85fb10fe14fc2b1861b096e463420c835f013609cc2ec8aeb158a2b042f2863495d7181490c42738432466c13986bd0e552ba60c4830915be1734833824b22e62b8c2ec84af05e6129c1ef8def07112b8e57180b5160d2b8e1848189095e1f3c15485e905ba45cc916906705fa17ec011824b052e0cac30d9071089a) (ReplayFast.packedGroup 6 0x34b28afd0b30dcd36ee26884d51b754576205837ea2b30efc1e28da8964b17742ed8b25024227d28a9c4e91e8927762ee89dd160d453e4eb811f135d277609089dca26b17742ed913514a2153c52551358bba176c2ac855318a12d462ed88f7147611fc528466d8bb611c4022834506d62d446078a3b09d2178c3365127960a048460347cf8f9e259a88dc5eb05ad0bb6151824f05d9445e304903ea21b083c75b50ff963600ca878c2190925439e12d8300817b014405e50db8426124a86ac6070c99434e2bd85129f4b2b542824f1b9c463ee411d8fa48397071c0df81cb1e350a9615282b4a1a3108c7f24f5f806200a4011801b061246ca7a4c1f719c1309e07e81c1184d063e25584b3031d37be313862b050d01260248dee9d97014c6c94ebb98260d3403f4c83887e43ca487c5d70bb2243a533cebb14ce320a761c5790a313aee0cf8c828ee7023c0468f5e8cab18143b986f10a0612042cc86548ee71dcc34085970c653ad621783949cd3153c5754e479cd2391a71fce571c7d39a6765819b1d75395e75a819b1d85320e73481991cad299e0ce8f4894c329846418a630a82299a862ca63142e086450450ad8416083c5924ed19da21652530c5590a9e151c5304c838aa6152c64150a782b605446f5509f861a06da84dc15111bd425e246818e9e1f070c787508d8692109c1c2507d819a038422f4ded90ea37b46ef419585920b0c0ca5079811e023472a5077809a089c11090718af6144253fc0f314fd41a6277855f0a25074e08681d2886b012c0974353886a0d4c1144dd7a3064272249cdd70b3e124a6ebcdd70be1416611a8220a05f172425284a906b62dca816c3270329407e16c81949fc3454c2814da180b63082203c4071b413f3e31c85f69537175454d4ec980d2410408680328c8f0d1c023864680271bd400947f185760b143f84cdb884645a2442c42706920e0a207c40f19b604da43ac155029e3a9a188cfcf062201a403381691d921e5a188c311110a224c43a847923153f3e0108015025e221443a84771f0746544494f8180d2019c0b54eff86120bf2174c2a305d13b4683485f09bff052c0a48dfe9d5301b403580690bd636242e582d69cd715644ea4ae381662b8a52ec4b114b935ce31e84e099ff15f4768409f81d6027a43fc4af10fd33262bd8cfe96ab180c5aa4b5d8c062d7260bc5d923852b063068c168e3717a431c8ac0882f018486d4415882e189c20a43a588e20daa001c14f1ae60e9482f871b001e000c66446c38d864412710c121220937f612c82fe927724ec1994df986322e8a6fac0930132106a00fc309012a025c06980d5169a007a6f7c0f5017137b60aa81491bd5378e2e585bd05a114be29785ce999f0c346674de188d211ca6e2c1dd065936262f585389a4b354c0ea81b699ff13cc10e851299eb042c0dc4cf3837606dc08389ac993b00cc0c2904098ff449c9104c7d863241f43384c77849e09ba63acea91bf2461c6f04c738546313a5aec6090c0a2d725aac6070c122d52637c095012e419a634c61f0375308604c8c20989f0c6417445278a4e129a43fc18710fd311e3169117036d30f626484a683a7074c0a24c3380b61442612c02d19e9308e12f81b70376025460b810721e2016403f8c21869a00ca60fc3f109e20d3428b4c1d852e099a594cb2914f5305e018802d0c1641ec85380e11827353c03f4c0d86b20faa5fbd231187d0d762e685cb06b92fce2ec8e6a97e30a6c11c433386320cca5f6c4af08da061c5f68b7309512fb62578ae1094a0fb40c3905c97d3050c0ef4be58bd62ef42e74bd3807201d25e6c2a305cd2f2e105867097932dc418c8b4096532b2c1278b28977b0aac5de4bc1828205925dec2ad00652e5600687cc96b70a7411c46318c6218dc2f28b5b06322e525d2c0b31d7125762ec8d248f9f1f3c4ae48839bea220a5cec4b9148d2e3e7d7917d1c292da602c812e963f12cc8da4b1b8212042c2e74ae3896a32ba570c4af09452ae687f910695530c6484e49038886366243fc46d094914ee29d873e90bb178c62c4323889211145ce432186420c8a40ccc11177211f44b345c188d60fb2227c87f016a12cc2278aa90b82316c5d28453223e138c30d8ac5099610dc209835f205e2c2a227c85d10322aac43f80b5096618e42f485fb05ba113c52e8902889f113c54a48198b82206243fc2a9157120663028819171e2b8242ec60516d1206615480b508a6217469a85d509660c2461f8457181e1934382911f09c6186c25b8ac5099647e421b816f082620640da485d86120624833922d163e097443f45c186120aa48b980b50c7217a42e085f70bf60cac194853f05ba2ef442e8ae3181921762ea885d24122c6a42ec4b310ba08142724bbd816a12cc52e4bab88a6138a5d2d18f18192e3e2ea92090aa22eda58fc0b5061247242714b1b95b211f44884ae395c6258a481c90308fa2a3a571c47d17692b865718ae086bb0d7415746458872191258ac0b50c7a0c24588c31f06792bf62f5853495e3180c3028c32926b0d9c49a4ae38aa22d9a56fc20f15f92b16184818323912aee8c08632956f179c55b4ab98612062417e8329065621fa55bc63914d7158c2fb444f8c0e29ac2f3844f181529ae30380b50c722d9c29f85f694bb18e488f487f861245cc05a8189245a))) (q (q (ReplayFast.packedGroup 6 0x6c43048ccb195a33340cd87aa84d7024c04a8017004e04bc0d8877b1d8a205212ac0290a7e2cc406b802b0c3e1c9a129c26b1da905c601480d70056225c8318ab7045103fe2ea915a80bf15f481e4037854624ea014c51d02e200dc88c87d501aa090402f80990126022400b80970052025411082551f323e847a98f9f1ce63e5c11c82c3057e109c1a483ab01d2146c78f8f9b070a071c148864e806f1f5412085e904a6005c04b8029012a14fc30f85f905ba00dc07f822104aa3d4c7cb82bf05c63e6a07fc5e90a7e187c2fc82dd047e024c0138017012a0c3c095831701fe1e1c3d381e11d8e399c0ce8f4681ff1ee400b8027025603fc3cc4317802e009c0958093012a20243d7878f023638fc76382c310e90c5671e8eb2849b398c7a1819d1d8100de0138017006e2c64187882d100a1e3409587ab01ff078408d8ec6806f090402f80990126022400b80970052025411082551ea63e7c7398f971f420b0c15f8427069203a401b8f1f243e3e6c42081c701fe1fb4148824d215d095600b80290442093a129c53f2261093e11f82411f2505c60b8824f061a094c598884684a71f8c46586050a3a09048808826849f216c0b887e31196147411f805f01aa02640498089012e00a404a8255243e211c1298801049e3eb47e18fc11cfa3efc11c83ab084e0d240748317062a146c86c4253861e094a12ac17101aa034c04b80951699094e0498097050e15ec45c41718a3a1f8c120823f002e025c014809502e2211c90f8b1904423e4c15f8f9882e31f8c465851d047e0354014853f02e208e44da88b882e707944e541718f8a05cc12981710126025c04a8f551cea066c7b642538132024c04a8e7b1eb6066c7b941738126025473c8f5903363dc20b8c51d012639dc1a4842704aa094c02f8089012a03a401b8f5702e205cc857451d949e222c29f88c10bd23f3c29f8a0501ae03542c280290472024c0138017012e14744358def096a08840988a130f461ff2435c57916a1147601480d50472035c06484610a3a229c43584451c3d147628e8e0e96a340341b88df496630aa4637451d8a3a38e258cc097012a0aa41804a4f911614fc4dac9b50fd51e8e0498097012a293c58c851d1c26381c3d18de49633024c04b80951c1238046ee87a384d637243d14abb9b96376253bce5b1c8d293e6e8851d1b99284e0498097235d28162f480c9002e2e5c85e488b8faa154c44541ed833607b24eec097012a0c1c17f48b9a1d622e24dac0d701aa161a4afc5791aad21de2bc851090e7155486d481d883a10641af83df1b391d9e183876704b646ca3b3c033031641023a3c307103a0a1a153c31915760cca08cc2a702320ad236cc5dd1ad21d9c6b7467795fe0d9c57744d981e235e20f7c0fd0275018e0f8823b00c500fe90d91928027257c89a8117002605b40b2803f08e207bc33b86190c4613942ee85b50bb60b0c5838b0d08f62b648ac84d9161236241e58d688cef00fc0f7867708ee2c1233bc5db03de2c322e8ca131632083c53b440380b62cc41be4387842626420f7c03f024211c489a81ef130e0e1c4ee41ef807e11c489a85dd0bb607bc23b8a5118a20e1e109850483df189408b86230376026c01f8471226a177430c81ef080619b42728441070e00fc23891350ba2084c5758a4e8cdb428452444038c4a188c0dd85dd1b6e100c249ca051885100e31185dd0c32176c24984e483df189431181bb0136177430c85db03de13942018493a23e10442b68da88807188c30c84e508821774282838797c216543a3840283df17742ed8c4309263122021c5ad056500fe89a803f15e6177460485db0926303a009c95f028e44d43118619002611c402181ef1b3636a40b0908f1a0a13946df81370382135453c869b224e29fa0f7d13512be004c2388043028e188c30c8125079e0f446c78da709ca058426a8cfb026e07045828a7902421a6c53f41258bba176c2b640438c4618642ed8d371a460f3c84784e51bf5004e009803f8bba28ec604821315e5004e021895f028e44d400981ef1a8e34fc0b08cf101fa04dc33e86850cee1b641c38d13196200fc0cf8124870f0e641e8848909aa350a0f7c95f028e44d443b839903de366c0b08d0501fa04dc33e86850d4e19dc37a86d9091213546df908f078e36a46d883450cda0e1a0f7c8770bba013411381f903de088c1cb8c2710e521de2ee804d044e07e411186250c422d42439c95f028e0e641e7887302c2363c6ca8d9109aa108c24491690e1b42cc386487390e621dc60384d51b4e36b46808045068a03f44da8136802717742ed8d211a6e345c0b08223072e01346768d2d044e018407e81ef03f234640478c271a4e37ec1e78d23008a336c1a28012984f189431083c916a3344c1434043a26a188c30c84cd09ca010c5a88d37072e345a5a8c0f912be051c6dd862f1a26020c69f8cb1006a0584075819f184e33c2021c6230c321394266895f226a17742ed804316a236ec689856d028e366c662816101d6067c6138d049b77257c0a3913507320f442448d9b0e1a058410881371a092d462ee85db1a6e0f442b6495f8c4a18642ed895f029a055c6908ced05be0b0419e495f8bb6257c4b245058a0a1cac36491df20b5257e488895f16a2084c89a849292bf17744af46e78dce0daa699cd331b76) (ReplayFast.packedGroup 6 0x4143a24d27801e3faa691d139044d346668c8d21809a19aa68cc7eb078644ba68bc3071b71211e423807e96af21e43bd8516963b014c11342b7963a0adc5ab41c98c0618245af41c78392071c0e081cd1e95072668b81bf03923c5a68bcf0f1e1134462ec812100b904ce09983029a0b01ac019823908da411a680c43916b6459c236852e99f715843f5482781322ef40fe83f1104e062c236811494fb12e45dc4a1987ee140a025c067009643fa21dc43b1432083c1098a7c991f04a40d8425384a6390a645cc8f0a82322a678d10b049119ee33d909c99db075c21b9089005e353a57bc55313f11c864888ced0e422bda676c48315b12bae2ea8aea91b711e423a88da99bb174c8b849578bc615342f8491d8ac24692489c4ef10711ebe0a88dd4865b0a7c19644c7898e1ebc4ec811b16012276664889c9117222c4a6812112251ff607c87fc91d723ac8a7811d02362bfa475c95711d6048448e47639be61d8c6394ccd8632180c3af86350d96168c6274ccb9da637fc78e41ff8b9607fa56dc2a304262b6a662c5d70bb2283a658c5cb055a227263dc5f705bd2c4663d90ef19010cce0cc833283db06fc0f648e7855a239a215c42b0461003e079800e8f4f07043d3402d805a2c4242ec60d10b9234e16e88d2880f10b4203402b85b240b200bc02b002d32760459078984716ec2e184dd0a7210f4305906b21e601fa318d19f0c6122de30388b697db0c2464e45a78bae169a588c01917d9217630b8c22803f0c2c5884017802e007a2f0c5e110b91286258911e883312848e6438f879a0e3c20c4cad8ba6176458b41ed81d607b2634c239051a4142621c1d520a907160a881c4987b30f41d483a3073a38c261ecc3d07660eb471a4c3d9ffe0ee47174c27896215e4229837108252fde05a8be18afa40ea5d2c69b14f204da5cbd0c305f52dc627791771a8214ca103c235040d2d4629f8fce969b1c6c0a24aed8c7a0c341a04ad7a0da17c2505c11714152b562be8d44958717748cb4aad8abe44c2539c4ad0af20fa41b7841a949f02748148274947f2b548a44a298db6445215bc2a3056d28868fe8daa942712cc2724a0da3fa344214dc21323fa1ed20ffc2d105a60a6c0ff41a987c606a42814a058ba6443a4fcc21309ff1764340860f0dd61b2427f49bb84321c9436084ff808613fa4dac213140126c62ec8ac29357425431b40038846000a4cbc15714fd264e08d811f1375254e1b88ec2923301648dd837c8e1b0d5483145f98bf21c3408e812112311c364a9811b15f5122631e914c870710ac26883830e1a12224c4c0e12149260e0db80510369253e32685a509f924ee02880b6923f2fdc6404177888605da280c2130a020ae2480cf6b1bee08ec7b748f9809a0212479c4450b190d6e1ad83f091e3176481f48e7a3c236f418f810d21860b5a122c559048a43f2469c5e90bf9050e0a182a92151232e1b384fc9183169481846c383c2046c36148b9861e06d2280d1110a0122a656b858e914f1104271489788ca446a099c13305f5222e44589cf02362bd2445c11d023e2692242c88b08fe1214603488b989211e46074875860a0cea435c62b0675214e4b2885313f2253a429c477129512561f18e370929211e6418d8c908301ac20b426d84da0cbc15948398af6145a350c35f07be2b8a34fc1dd09911a362be80b48cd3181c2eb91f8884b15f45d243e58c0643a20bfcf0d0336393a0bec30d067903b621280ed07f2123c0be868d0d1605fc33483e5000e028232fc61d18d1102e20590b8882f07dc356421b88be20e4231857d20c903c611d81f1007603c410d869f0cbd018e031803b0d4107fe0ff8238801f108c0e081510746105c005800e882f05441d18416872b0f2429290450729105e0e08416850b108c1cd82849073117c2588462905b099c8b58260827f04fc8308884904f0ab408682c9103514be294852e903745ac2328302902b03bc0ad8074882f105c1c146f38de6417c3c6c1510f19080e10182668dc31a4c370833490131a1437a8230900b07dc82646a18d4201da400c6f320be04f2356c3510d591ff61e8808681e303c403b47ed91ba238c23b88ea8fc7299c72247d5947e28847bf8a450632286a3e2c15302b2056c75147b996e2270c0908ad28f5f131c4ac47ab8f561ebc4cb811f13251ebe08d811d14e51eae48088d5024223f23d3c14f02791e8e4a1811f15d91e660098cd08f1f1774335478d838204f20b8c08f02e11e1e02d837e81d303a4865472780aa1774393477b80b204c2393c34d22b91a1e47888f50242234a327c01319b9003e8288417001e0e0a11ec23d1f563ef411d8e2a847b193c11f823d1c09193e7ca82411c1917e647389d3023e26aa28ecd4d1bed131e80e891f13610c5e18b84c703ce078c4c144c7944e07844c4431791f223cc0f288d28053131c01480e4849f3c6c18b824f1c050d2650689ff14510c5e78d8241047a382a172c5e915590b8e1fa840e809f013c041426b8632445a013c0270ab21f5212ac1211d89068e0f086870d26068a114c3e311521242013c027112d00a606b80d30132025461e40278052035c0158027045105c61489050804f14fc89885e70a7e2e5c12a817110a6005c013812f012602540d8877b05c609ac41c82a310361e9c0f28e4105ca3ac2171c093012a)) (q (ReplayFast.packedGroup 6 0x9c00388d3211e2d6c530913901f601345f8823901c6040414681ed07860e6402581c701463f7c7f3813f1e61028e1e183f88097041c14e400783da0f3c03e802707860e640fb804d00ce019469083712272088400382770e5e04a402580a302e20a72051c129032e03ec0268065046e146c0a380a3038e161c20f80a501fa1a6c53f827d1e2503f686b8230814b071c7bb8a7f0d361a5c53c90e51e7a3c94788813902f5012e0fb8067079e01f40138d2122720dc4003872f025207b402580a3857e059a025c1f700ce0f3c03e80271a4244e4026836d06e2001c397812903da04ec0ce8197211e0f0c032822104ee03ec11b850f014a146c0a38399038e439433e868521761bd4025908d01fa3bd2025cf691ff605ec7e3400783ee019c1e7807d004e348489c80fb009a0f0c03282370a1e0db41b880a50a52146c0f68147211e0e643c780070096058c15f80c1033a071c07e80a28097001c0fb83cf00fa009c690804d078601941b685290bd607b4847878f1b2e012c0b340a39dea3bec213827c800f090c02681f700ce423c1e7807d004e07b42f583c300ca34841b69139177a088413482370a1e0dc4052852911a6051c1cc878f0412030464780070096059c15f916f050d001e5f9851b0b8a18343009043037a12ec4238115022e001c222860f0d920adc2ac8a48800f10a43058bdd09ea04f433e868503361d2c37a8007014632ec2158cc289eb44b467540c18182185442e819284fb20248724243879e34842f583c316e2423c02681f700ce0f3c03e802703da17ac1e180651a420db489c8bbd04420c2c469861f0c5614a43c786170096059c27280c1057e071c18382371a0a2d545f980fb09f2146c0a38399041208ac037827d21ca1a0c358860f0d5e090c2ae87d5087311dc524427d80ce01340fb878f1a420f3c1e1807d004e01942948617018207b42f5836d227208840258167057e071c13e80fb046e143c1b880a5033a0e161c28f0a833b07b40ce43859e663a9c7898e4d1e5e0664076419b8d0a29e437a869b070a34a465d8d0d033629fa032c1f70fd6089a030c06100ca3cb21fccf7b1e6e0fae0078fe483db0f3c03e802703ee01340338227028244e20ced08f1e6103f68478f3101fa423c09d81c707860e647ef8fed02f204fc7f34149827601f4013908f0ce606c40f682c51e6206740a48e5f11bd06767a78e6f033a053446f42c5809a42f406885eb0f1e07dc03382c9058e3aec20b810f1a5907b633981b1211e3af47678e430336426c75682c31dd104ee847813b03da338c026878f03ee019c1138509018107b60fb8b5b1e0504ee03e8027211e01343c781f700ce07b4113850906da44e4089813b217a34bc0678be5215504ee0fb806700fa009c026822722720444089850903da04ec847878f1a5e059c16285ce83db267409d807d004e0f0c026878f03ee019c0f68313053a42f406780d121563aec1f585290182089a1f5c7eb1a410a763c781f7044e059c284850f06e232c489c82c50226173c305924300fd07b6134813b211e3f5c15f81670ce63cc466f8e8c82e30a7402682bf02ce43b209dc07d004e07dc0268067021a348a03ec04d03ee089c09d807d01ae34aa03ec36d027607dc5ad8529021601f4026878f00ce44e479a82c9021e01fc5f2413b80fa01340fb806707f208e406a80cf217a089c89c81411e69042e0bc810a82030d34080410b869a07dc02683f90472038c113810186e20fb2052c1010872353a03ec0a50786423c1cc804d0f1e07dc033807d1e02403c6e0814d03de089c342836d0a1e0dc437a8885202602646108cb11a021fac660823880fb0f0c1cc81f7009a019c03e823901aa033c07190bd028e089c1b6837122720fb407d8fe302761a1437a88851fd101f61cc851b021601f434286f509e901f603e80a51da603f40a6813a821701f41e18f8a8203026421c83eb19623412060c36d012a44e40898be480fb02941e183990382042c03e90c30a36030409b868514f21bd434d8101132e065c0cf8e9704ee43d2080c51b09e9030677b8423018101f64ce83990786042c0f690ab07f217ac28d80f3038204d4052804d00ce34841b6850f06e201f485e814702ce0afc77280fd026e1a1437a8171020210e430583ea82e313d47e28ff9201610840b844f5884608c203ec26901ea01f4143861f061617dc16f8e9119be3bb21fcc5eb078601343f58d190a6608942be84f506fd07b684783c3051a349a085d08f1fd504060fb8c21055a1e3c11381670a120dc416285cf08da490a052d08f1ef20404052815103da042c0b18ff48217370408582ad03ee013485e80cf1a5a42aa0f6c0a5020e03ec7bc810103820f0c1cc81f7009a439453c869b07f23d9c26a8a7f03da065c74b80f512760dc411343f981f6070487286850dea03cc08381f708460fe428d823087f3430c3b98c68814b019c0fb8da102023de41e1908f0732013469f8d2301aa42ac28d80a5201e404c21380c0814b02943b481011ef20f0c0078ff0814b0354855851b0126025402690bd028e04047bc83c3211e0e6406280c1201e0294134899c81831bcc11840a581823a5c8058f6707f2066c33380a49a4f349c7f14d3f809a07dc0338d3e820301340fb80671e6a04040828d3f8192348a69bc10b1a5b411c113474582ba) (ReplayFast.packedGroup 6 0x124c2e84065862a09340cf81991ca5012e35e8c76808b01142a787e6808b1db43f385531461003e1be837b0af24692003c04d03ee001c04180cf01a242ac007839512aa0292007c04d000e020c00780d11a55003e02680070106033c855851b11f2051c07c80e701a2033468980650186201408080450096003c79580c51c99003e21183a3001e030411890d70e06045426684c91ce203147c2411588963dd41fd8e6680973e3c28d8f410f1a1a1437a9009073a0452022c04d000e020c07c8fdf000e344c745804d000e020c06790ab11f20194080880500963c6402284d5028e3cb47ed815d07f60bc477040458096013400381f70106033c8558065044e157c02281c31e5a0b247ea4045809a001c04180cf2156019c06481f700ca147c2f580f901a203343c78f19058e0112025cf77009a001c68988f90106033c8558065100a012c77c81631fe5012e025840e818b0a1402086ef09f21d2c1128269193d01061fd804107360d14142915f06d1030e0618fe4808b03f402240c3809a001c04180cf215623e40fb80650a3603e409980c50186051c09e86850dea08c48b483a3209a4022099cf3705863f4a080c04d000e020c06790ab0a3e07dc2f580f901a20334064878f00ce0b1c11380fd0abe011626584e31bf5001e02681f7000e011414690c1215503060e788010855028e04580911cb901f624d84371819012e80183fb1d31011600383d1009601f40b181f7009a01140518b5b1fed01160038395008a01340fb80a316b60402037c13320f5001e025807d02c6011409a800703ee03045f8806e822b40444bf900880c30c1c17d404b83ee01845ad804d0472033c85e822709f2051c5f88045000e0e6402583d1072a3f9409d81151fb904ee0f7813d039a3bba08ac3450cfa1a1435386f50272336c781404b827607dc0308b5b009a08e406790bd044e051c07180d517e2011409a800707321e3c033804b00de0aec83b85c90b86352c3f8811502de3b9c7bd8fdd1fca11c41a28b3b09160e0c5798c110ec62db209dc1f700c2013411c80cf217a2fc480f410b890a214a080c3eb1ef501860fb804d21820302022c00703ee01f40228061014a07dc02680670472050411380d51a9641da030c06103ee2d6c79b406f9bc641da030c0c1008b07dc080823901c6011406f806107a213342648f33099e3cc2030c04503ee040411c80e301be03545f890c300fa0f44003804d0f1e0824115806702ba0b2c16381950282089c6a5856501fa132c0998f7f099a36943ea8061179230d2022c1f7020208e407180df01aa0f4429f804d0f1e0824115806f00ce089c2b28507008a0b2c16380fd0996138c52482470d52406c030891f162101862f08244808b040402681f70216089c27c8239051a2d6c5f890c3072a0f4400383991e263cc40308f2d1e523a9c7918f2b21a203cc0e18045011e0d1423886e50dcd04e6238804506d504a602283450749042e03e815d02c63c9a080c04d014503f630585cf01db11b407640fb896622e2076c46b0065030600381f7014b013411384ef20ed028e0fb90c080fb013485e80cf2156001c0fb807d0a4614a483b407d81460e5403e40a3809a42f406790ab03ee33ec113407d809a42f406790ab000e07dc2959076800f01343c781f700ce0f3c1e1807d004e001c85e80cf215617ac0518171082e04a40528007009a42f406790ab0bd60f3c03e80270f1e019c0fb80a3078605c420b80fb06a219cc0a482c501fa19ac28487eb018234140bc81eb1e2a3c3479c8e4f1e7605fc0df80ec81fb0f3c03e8027009a001c85e80cf21560b140a480a50bd61e3c03381f701460f0c0b8841701a20334339810101fa0194297846d099504061e7810a81fb0afc07d878f00ca14bc08981c707090296003804d217a033c85581f702020f3c0268007217a033c85583c300fa019c0fb8027014617ac0b8813902921e3c20b80fb0ce614cc2e78179022611b405281eb027e03f409d413f826a07040e581cf1ea104ee847804d217a07ac27183cf0cde19cc0d8851b07860e6409d84850fd904ee09d8a76814b0e641e7807d000e19cc02690bd019e019c0fb8027014642ac2f5878f078605c420b80a5027214cc0bc85cf0226052409a80fb0a360afc0e380fd02f504ee09d813e82f73f5409d8edc82e342f406785c321da14ca09cc04d217a033c85585eb004e1e3c0fb8067082e04a658d810189de089a052c067009a07dc1e7807d004e001c05190bd019e42ac2f580d10f1e0c4c75d8417014a2c6c2778f48814b019c02681f70f1e0f3c1e1807d004e001c85e80cf01a242ac2f580a306263aec1a880a50252105c07d86730732040409c811322dd04fe13e8151027d04e628d878f0a5e411c1128269027205c40bd8cdf1dcd05ee0e6813b027f04fc7664171839a390c09dc14d04f904e67458f7719be3b82094c465105a1064101876707e504061e7804d000e42f406790ab029202943c785eb00ce07dc03e8027014603441898ebb06a2105c0e686730786108c07e8179104e3e3474c82e31df103f621084231de63a547c4819f174a265a052c007009a42f418980cf215617ac1e7807d004e019c0fb80a30ce604d41688d210a1e2674143861f061631ea051c2ad1a45012e0fb8bf12186013468b8220800f07dc03383cf00fa))))) (q (q (q (ReplayFast.packedGroup 6 0xa1a140c54f05010ade06e84e4856b0c7c43a42af8956139426f84bf01b90ab6338829d9b864452146c2d915d90a062ac8a4a83a7074c16b427d8c06422a12fc6030c0a3222126c5eb0a6a36241c68586848f0c9c072424588d21c2c88242438962139211ecbad09722eba11cc30f046302cc25a81b682fb18f40be422b8c7a0d02112d17505ad08162ea8f4484071c8c37482f281fb41ec84f4069861e01a2006c00d01f907be006889c83db003462141eb801a10220e7c00d0d5907360068766839700345f241c7801a352a014c00d005107060068bec837f00341ae41bd801a30820c7c00d06410636006820482ff00345de417b801a11320b8c00d055d05760069040827b00344af413b801a44e2095c00d20a903b60068b4281cb003407240dd801a408a019c00d0065036e0f2833481b3078419a40cb86ce24ba05bc3e301fd01b60f0811b20fd01ae83e84e08097012c75b40698afa02cc144404b80961caa033c603177101965d48935178d009619a88ad0b1d008e12d84b50166008c1a78359195d008e006830917da00cc17b8cf4804300344348d5b04b603b200ac23515f9003600a9083001900563e98311001a18f4266806b00d2019c00a802300ca04ac16c806d004a088401087810f0a1de4105817d1e3e380c4808313063e0b5438b878880430034095806505b201b40128023002a0884010812f00d6019c05b890080db12cc3bc87c308fe1eca012c00d02560b6431e825f00da01ac03480670276009483285b90b6616d42ee918505ae0c4c480824f0ace02dc3ce90210f3d02de03480671bd90096012857d01ba0fb42bd800d0c7a04ac09d830b05b2036c06c806d00d6019c010824f0a7e159c2f580b702fa0c4c18f85870a7a17240fd907b15c212dc4498337113102de2bd806b00ce093c2b385eb0afa003406c80cb0042005405b82811712400209dc00d0616097c00a802319aa4662095c00d0c7a097c0358067002a008c095813d06160574316857b027505767c08065096605c43bc413d80d6019c00a802304422e3a095c06b00d216e42d982d280cb057409e800d05b205fc032812b0f361e744398784825704f40ae800d05b205fc03280150042065c095806900ce45440bd8ea51bb6053c760417b802a003416c8021032e04ac12f80cb00d6019c0c7817b016e15f48328c950476334a0bdc00d0042065c06c806b00d2019c0de818d05520c7c88d817a837b005400682d90042065c0958e4300d6019c0de418f832e0364065806b00ce008400a818f096202dc0de8e4280cb005401081970256003412f80d9019601ac03385dd0af641943d2818f096202dc0328e42837b38fc11d8aba82ff00540ae800d05b2008409e825f01b2008c1048cd5044e15ec832818f23c205fc0de884508fe20ca0dec19d104611fc406419d8c1244020bfc7890f0a1e4c3048d1082bb003403580691f02057410482cd063e05fc3ce87890f3e156455c878482ff3e040cb8171802a01a40338021025631d20aec19700ce01ac11e853f1f0200340348021002a0b3418f812b18ea1e743c487850f3e1e94842413d832e008400a813122aa1e9409e40659576395c11d8064827b01ac0338021002a008c110812b1dae377c11d8ed4801b05c40ce817f02ba04f40348067004600340df8ded037900360bf800d00d601a403390a7120106fe670856505bd06760358067001a05fc0ae80690a3a46146f6419b9f7608ec712417f82ba1e5a006c19d001a066c3ed817f0fc2158c3e6419d833a036c036806b0a6e03742c3419d8fb6066e0cd87d9033a06fc06d851b01ba16242a08f90837f05740348067214e1df20dec06900ce1f146f4814d1bb106765ca819b0fb214fc3ee85d500da019c30290810e7e163422083d506be454a0cdc17f001a066c3e685650fc1066e0bf87e1172a01b403383d906e20f6c06580dd08c206562f48fce82ff04f42f6815d05bd05ee2b3824e82bb1f4c7c1815d01b605ec06e85890bbe213c03680690ab243f43ab865302fe488418d83f90b2505fe7c1855902f605fc461415d82f604f416e884f00d601a40ae88bf032a1afc360901b0db60cc418982d70552211455488ce832b05740ca817b027a0b7445f884f00d601a415082d70626375c4674195827a0b740ae882300d2019c0ca415d82f60574446417f8bc62b5a0aec813109e1f4c4ab87510d8205fc29f806900ce05740cad113056905fe0bf813d05ba1f840bd87db0bc605c4036806707b611042a38ed082ff3e0c035806902fe0c4c16b82a11026066c10482b30d921d644ab8194833701ac033824e832b05ec446417f909e05ec0bf881f0ca2255a0bfc84f06621b6c360884f00d6019c2ac8e231f72057411d82b282f705c42f5817b0ac245e20bdc88902fe04f40bd82dd109e0654411821306621b6c0ccc7250d82010c3da419582fe21cc409417f827a0b743f0817b0a9e1ca43f2417b8fa6204c189813d02e23aa42b0853f05ba05ec4638873116905ee2c7873f0e4a43244444171801a217a0aec06b00d20a842d18c7e82930c3c059857d051504fe187857b163d04f609e8f810f2d04f60348067004200540a3812f18e904ee1138b8e826713a42a084fc822b016434c41018b4e0ad42d485af1b0103162b28beb0aca17dc2de8514818713cc0fb8512814b) (q (ReplayFast.packedGroup 6 0x159446941fb958207ea2f7c4b50af2311a19cc4b5067117b64fb85ed164d05fe1b7837702fd17b60908c2a8ba3175c2ec8af8817b02f40b645af8aa626422d5c1211485169e54e8121133d161e51f86a11fc1094e1298ed88853161c477821311f90b3616684288a131754284448b8432122a2c9c6031b310e3e1e6838f0835163660183671869162630e886a8b0f086456e432186422f3a0f5c2a903d50fe627c83f88b07096c7af44158cb610522aec58316150dce25a80af06e511560c29066815311540544559a3762da465f403180624012174d10514160ba2299c27f19e501ae0eb806a89ef17545c8434f8baa1d82188c07b13aa0c441a743a58a660a2a188c3a500f62b9c4e388730622048451944cd88e20c421d2c07b099a21cc03d83a506ce275452244cd93aa13341d2c5d3074a167c2ce8f44881b180c3264383928625441b0893881970e0c065431199ba16742d4840c840f13dc10342e38c0a0b8a04bc3cf0621008e04b80228aaf065c4454429a292467464643f380f6155c4ea842914722914536836707e510a621488730aaf27541a7c34f18a510a62148b0e899b0d9c58042b585b20ad2214c34f1b6627521f5c3eb099a28121bec30f08510d3e1bd85570ac217ac03d89d506fa0d3a0e9c2a903a60bf2215c42b09c9155e2f0807b15ad155603d855483ff17242e181fe8aab27541a7437b86f6153603d89d485572c6c5ab42078556081a2a3cc1f00fd03f6259835301f9150e16c822a86eb15841be41c186ea0db40e045378c560a2a299c2831276033c1334225844a45aa297d0c3111d0b5631e82d48a5719cc143420384063ada294c5531579147e2a98a368a3b290c2a98c288a2b287c2a98b588a1f174c874450986ce454a283caab013a2f9a19bc33714a1126e0c6904e80cb126c03244fd8baa1d9227ac3e3116d10e654e8bd9013a275a21bc4370871133e8de8dc5094913260f384c8899b167c24544c983c2266a225c09d0ff50d8e1b1846e82ab05542258de6819724c406589388977182c8bf449d8c061d5224dc49b18520d841b28bf889370d8c1b28bd8889b406422642cd859a322a249c6390bf50b5630582d4891717548e744858c0e18245a9447f8ada011419f43bd813a09d20aacccb02aa053c75743b188fe0ef41d883b71c6111fe23f83b3075a38ea23fce330772401a237cf871c66053c79f444d973e11145e1444b9bfe37c221cc92f088a24da21bc449088625021aac35520ba1c3211ec23d175a29f45e2442b8862137a214c60b095e2b0a0f5d04b03d6072a199cc7306664412167c2cf233d0e962f887510ea61c941d242898b5611ca049c09701260a22167c2cf0b19109e689828a88470f8c2004421893e075c85a441f8af24684761441783c62a1a207c081229606ea204c8d91326248a0decd15037a10921fcc9ff0692083c5384295922a0a521c5c38b239638745c643f38baa39a2010d12b00410fae2ce88c0800703bc001413d857a04f21eec63d1425005627b8014805f12cc147402d805e00b215ec4f10579028e04680a287a7181487043a58baa253a1cdc6051535018e11d8062872b0244323438d9ffa3b220e6c9dd03990e2e4e088e503ce27ba14ac295134d007600e80b100b232fa1c1c36506c624f21bdcbb908f630421abc4e502150d4e2598ccf020e427a1a8c24b060105ae31e84e4820b05b4082816a869f304423b8c4a869711a43ca432d86a60f4a169c0f723b90b3e25b88a6857b0dbc43b4281a1860a0a126c30b0679014e0298057037508d6277917706962312110d0ab05ad07be259863d20dd06c61548bd6818715ec832407b8ab201ec2a38a4c80f706c41c18281018615ec848850f0c52189c1678a8b041213bc1a780270a7e01ec1ee84511d9607bc0bf8d07044208d400a824d21e60b6488d82fb02be2d745088a23037617bc16941ef87060a04061857b21220d3c1678c250c260824545850f00f6015c0f782d9057a411c23785ef003614fc1ee8ecb0c52189c30d84df037612749168a1114462d74169c38b148a31f450d42bd857a05920f7c38300ae0a04061850f059e01ec0b640c3818606c651d847f06a1030e01382cf050244bc1b6838300b605fc29f84ef069e030c66481ef0bd60c4402d8bc11a6e184430a837b2085030e1c182cf05a60d3c0138281225e0db402d817f1516082427785eb0bba14fc6128d070442030c00a832d22ee308c1df835708de138c24e8cab21e642e488d830302be2d7450881b114760e2e688898685a7009c140912f06da016c0bf84ef0a7e0e2c66482d303dd0e2e013912f06da016c0bf84ef0a7e09341104385a34a189c30d84e487070a0429f85eb069e0b3c1bed1a50c4e186c90884e506f7137c1df8b70859f155c516424d8bd608d400a824d053e0b3a1aec03106b90da62bd81ee86bb00bc00e90910af60c521a8c55911ed0d3e2ac8337887228ea03dc53f09de14542f5802700f6001c8bb8535071a0e2c879817f05910cb627785eb0186005421e9176864311dc5ef4315804e14fc09d81c70a210c461e1800722ed0b4e0a085eb05a6001c0b4867f1a6d0bc60ea832c85c70f8c8f542d5895618b2166c2cd14ca153464242cd8a86155453442cb85520c7c8f08dbd22ea225a164c2cf02c20b5a163c32906560392162c283163a) (ReplayFast.packedGroup 6 0x1bd44d48232850b146c40a80630cae084414285230f1a3cda142c78d1e41058628d85210a4a38940318fba826f146c1118f991c2a03bc0318faf0a463f4a020c3ad0ada0e642b3851b04460f3c1e883c9026e3e647e48fcd1f96011c0208285068a3a24377883b009104de1d6856d079e088c0b18161026e3c7c7538f2b08e21b9209bc3ad0ada0f240b183d1079e159c28d841b026e1a1437a84270746305c87444279ad635ec1428d7088373b7c7708ee30de60a121d6c3a3072e361428743a380f60e5e1cb83a30a5228221d1c22309360e5c69d8db5182e183c815819d06721b8c35e86c90496145481f833504ea0ae41548313033e0bec184839d8b5e27d21cbc2230936305c69d90e886e313fc2ae433994562b4c57b8b9285f3152c52142c985ee307215ec39d001d098e35c867884af00f440a423d97b62caa118c3ad001d086e1d1800e83f717543af41ed99d2339c31641df89d602cc40e84410b0d00562a0801483b3177419c404b841e154c02541b98372092c68f41cb89e633242b291ec82f314d429c843d225102be0578377083504f62f385f6820f2614507811b11e902ae18c86b08107170c67f857b015614441b880831a260852041c617042a020c067810384c60a1a055c6150af602ac081850d04ee072c20e41038c2e171c2e185bb0b8a15ec0fd8371084e0852055c61704ae185c2bd82870af6170c67f81070156072c09e86150a1a104c08182150b8e16ec16490bc820705e40038102827b185428684131b1a182c14f8644820f15ec2e18cff0152041c09e81cb872e085209ec50d01c2033406f86151bea064c121813d0396076410a80cd17d242f20e5c193027a077c10a8d131516451209ec60b0981041e30b857b050d02a62ee830f016608c40548be100be17bc56080df04ce44ea054d13b015218446db830f0462041c04a80b30bba052438b836f14e62b8c8b282f9237e414a054c6111b6e0c3c1188107012a17742df85bd19fe02a409e88390be60dc41b781cb0ad502a689d8db7061e08c4083809501661c5c1b78a7315c602a48df907a815336dc1878231020e025438b82bd0be602cc539913b0152060c11e863e815305241878db70462041c4d681490cce143468a8397096a15ec0548215238d02a6059814908c636dc1878231020e1c5c539821f043a199c2868ae31a2a10b42ee857b043602a41878231227607b480f421b95c60c3c11884191b6e041c68a842d0ad644ec3ac821b03d646423acc60d237e4222333c66708c7026406480d72212118a333c2bd061e199c6db81070461118e2128ae306e2118a3aac31302de45b23a8c25b089d1bf61f186548c770c3c2ec860906e71d7c30786cb06e50a7614e91048203175c08043738d920ba20bdc57d02f60dcc0de42898dfa0a22011c0230c75184e105826e8a67176430283d30b5a3b12033c31f00cd07ee2ee85170c26173a029ca2f00a614cc0fd82268a6714cc1114741929211144bb45d18baa1742395c48d09811ca65fe90ef18051c962d38a7a8a9b088c6a3849ba18a126c856923314f514c631e810a87b714c41ed44998932130224dca63215a2af219fc1dd025509162f38ba6847b096412d8c2d031a06f211bc60f241a2812007c00f15b1019e16c83050469003e516800f176617640338646846b0aa429781d2801f019c0078bb115b22bdc516417f84260ab200ac9bb1971003e007853f0abe2edc00a87410ea6441c5dc40238bb2437200ac98f001f2b642f584ef0bba00544308bb9001e2a3c2bd90d319921444104821f06be08d411b8007067e2e6c15e817f0cce2e840068bad048a2cd430681cb1636044c8b68301057e0cac46b82770046126c4e2823d09823baa122c245022e04846db89c4867f0fd419f8bb7155a2d8426d82ad1669136e2f585dd0c1a136a19fc5eb0bba01ec55c833f166a136e1548c92801f2ee4516826915b21764033820b1cd62edc5568b61055a2cd4154800f1736293c4e28309029740fc74f902a801f17ac27782bd10ee0ddc4629059001d0056516814b002a2d845da8ad9177215342c78bb70e7e2ab439290c91761052e00a8b610a7e01ec5db82db226500565da8ad9177215345db87290a7e154c5d884ef002a2cd4156832f0412434c5474015976a2ee42a68bb70e52154c5d890a31b1a179c29f84ef0a6a176c00a922505523f4c16e82bf058624cc26d881b1e6e3894089814b04820d5477380571f4d1ca656c858f0e7e1c948648bb10abe3fba197c20b18ee0cbc5e543338dc61b2436a83328e2f087c10e80328e1b17a416f470b9456287c18c8a6e8e07154c1c54435886a06ea1fcc0a503ce0d261fc834915a2082c5444435836e041c21a4097812e44ba373c55f21a51b9654b8a4115f1015602d8055051507ae3068b3103d51ac62ec86090caa43743af87710d9618dc2478c728d5b40ac874820921f11a662ee869880bb176402e414d8f8a1ab40a681571bd11ab63e287af1bb11aa63fe828e8d4319cc145469b810e03e427246998af2409a249c5e9092515be21f856e8d2f17645e6420784b6081a33fc4dd020519f6187857d016612d4623466ba3da13ca333ccc90066087c09e44f38af613cc10e85168cb726ac537432d9516114c613857906e20cb482440bda1ea02f2328c4ed07a5191e2a590e88c03))) (q (q (ReplayFast.packedGroup 6 0x2440478e8322523a82071c021014602240c2818301a202440458e6d028a13047288e9d0f9e053c3a68dd281c302248dd83f08113008418784af23c6022405485d101c2038c046808f107e257458540e38122023c75540e18122023c45d8e11119902262578021061e0234045808f00fa02240708e551a4a396407181ac81c301f40868089811a023c4588b45180e180c6be85d713650126428889b063220da016c82b0fde201a010c89b004202cc4438091029a21948a1886c8043012405984af0042022425780ad01660234048808f005a01f40d581af1ed23d747b282971aa6133c07085c0835f111443141ab816606ac22281ad90e20c6441841ab811a3d8a044c4071312149a03ec08d011e20ac4ae8806805b12bc044802d205e143c2359224804312bc02480ad016622c40d581ad004240bc03e9224835b22c442b808d0122023c5a28d7d0da21bc42ba88aa8357215c044808d0122343c25484a708da11ac25b850f199a2d12024c887016601240a6c52f11210436024818901c70234048808b011e342c37c86cb0a5e20fc42c8d7d119901260468091011e2124438886d0aea450c39c88650daa06246be883080330064024830f0ab901fe8df91c120f50126048808b011e18343058d09009232cc1d98cbc80933424560860b0c1a02cc02482c904ce01fc07183ee80933424048808f1ab21cd46768d5c803318e4048808b011e006468482651966356433a8ced09c1006637d855504022adc43e84b30c720244045808f163e0c24017845109be00640d581ad03ae01240a683d1078e132c24f8e8303fa1512024c10d16990066259863909be0c2455b8587035e01246c98019029a076c5a6414d82ca05342b489108b0f0234045808f1caa028c3208e608aab18e4250820184021ad43f48b1f0612200c2c3880e8403157438d83090ad2080408f855508fa20ba100c3090401161e30485d70aef022c04787fa8ad3022c04787830f161fbc36881b304e10806046808f0fe620d4100820b0fa10ece8e083b28327064c684455d8df62c7a08ec11d1221155636787ee8a8b02440458b371cf514ee45e86d08a5f0244045808f1a16358c2ba4529a1062252123c325048d149648891051241148680d86e90c660bcc6484511a24a0a2a287c03302e2439a14acb0512220a540f189a08a17183c76286c905460ae450f820b1501141e2c180b4841f00448ab87ab041e041a1a0d11d068107de0fb8b1c8a03152c2a9897889fb063c17e4435825a19cc21a44e98426151451043b18a1615a2020c3b100822c1a1d8c21309d10e4e2bb839307611336301864686f728bc4d643758a76163a167c2cf00f613f44ea8b0f18a630442668aea859f155403d8375059e2c3a1bac37b0aaa01ec1ba84fd80f6275462e43758c0a281411b85df0bc208241ba44e984162a92167d1070eae1d3c329901b059d13262a78c5682ab093c0aa88f6882f105c46a88ff03ca241a20bc4c9082e2652021c60f09fa1b24021448b823e0402231c4e9091510ee2f38a6a8853180c213caf711ed106e31c85650bee1c342ff43f7a21a23da144c2130572140414486c6879f0f3c48843eb841606721e7c21311ed041e083811d023e26021e0c91100220672057c4b5015d0ece3058758812f025c48e41ff8b7a07fa126c63d04990d761ae803084af0ecc12b43ad821221e20dcc5e303710e9e27786e683ff16d40ff42bb857614ba1d1c11b24750e862af9210846f174c11b40838c22020a1cbc1211a220404104835f1d850db62ec864d020241d41af921305710d262ec864d0416421a1a1c4ed10210a6e2cb8ba2840b0db489740ff81fe36641fb8204833f0a6c10c82750bb2415c15c819f13950a6e10c86b68527082c6788b6e851f0a6c2d28af6850b141c4f1425d994e36c41d08da8846710244d0413d8abe04f2112cd9908820a3a10bc4b115a906c618381b084230484080420d92e2306c23e8bbe83d330cc28941df855208920dcc5e518bd05ee278851682c3035406b858a82b7097491441518876299455f820b164d00462148010827309640bd4137896a15f40ef40c38bba030a034c4b5061e02cc0dc806882531d0c3ff40f38c062bda073c8f90d4102961098af70b521dba028c3c10725000e028800307460fac1cb405180060e5c1d1804121e226d2020ca11041e29d2001c22300063dac60b83970746000c1a483350dba1d4c2f8859d1395000e111800305be3e64008815702b6054476d8e150e8a3c9a008c909122e082c47d4003875a15b41cc85670a360e8c1cb8223008204dc0288e030006205432b8659216642fc35380a51e3e0b0c0af82c11f263b547cd82930466004409c8f9d07960f047d183431f3d02961cc88150cae08443d34003807a00e47ce8ed507960f040af8fa31f3e000c78f4051869201441068a07042e2852028c399026e146c028816505860b0407380ef102a018c32c865d1dae3ec4353869d038602947db83cb078a3ecc0948fb4814b051c22080a481cf051c6ef8e0b1c2e07c40e1829304661a8c35286a70d3a039c70f80a589aa29fc052819709c612dc1d385ec81cf0e641e583c51c3204a470d405182c2039c07980eb01de07a470f8dcf014a014422980b882c30e6409b815f0a3605841428deb1c4a386c291878d1c161a0c34281f10c96) (ReplayFast.packedGroup 6 0x1665848059189a2a9c62c8603035601640e28c4c80b32a9c02c8aa7039625840e68c4508f2302a0e6ca4d12c22c2410585e9039a003c0ebc5651f9d0736038855b04921abc3a4858e83972a9c0e5871b00b1072e55381cb00b3016462b41cb988a293430082dd001e2c242ec855b089235846cc41c58aa629320d7d08303430b3c62b4059961206841058a4c801b00341258af1035e1d842cc8058835f2bc48588b0a80b31cc42b8400d80b20aa458c8301031606bc10f81c7001906be183857b050501661548c19035e0c1c3b085d9198a2bec585805916010036167800d0bd22fcc0decaf10ec100360d787310e260aa458c81c50bb206f41548b190bba072c0068c190ec107162ee860d0b9e119c57f8ae515f62c2c0e584ed001a2bd481290f702de0d420d7caf3059e17640d7821f074e06f68408c30835f0aa40d384ef0bd62c642ee800d183242c20d6c309236906ae10c84fe829b1ed4888814c835313b40d441a7843a081a0d2d1e10c7a1d1a041c4b10106030a0d0c07b046e16742d4903483271774155400180021daa063c001018d05a6000864882a710fc34f414f98ea05a44b2414d95ee084c8ef41498af6020c2a341278b7a17f2086c5d90ab6448207ec20b077903e607c908f08be18bc20f40e781ce078c0f08b8281cf249c0f2896881c71aa431580e681c3319c0b98b8a817f28d41b38a3c81630c2458f40a38b56285a048ca3d182a306457b408f992a054c663408d896618f484f806b01f9022e0598cce80d3045c034407d8bae183a02cc54b1015002e3fd8da30f96194c8ff400995de26bc04e8a7a80030b3c29488510002002c3f4807d0002002c00480e30ff10026005807d0002023404580090f06078408d86e10341002e03e80a30116023c13886bb03661a4c36f8d03066a078402c809100160062048c0a30416006202cc7d70e361dfa005c5d90116023c0054019960a1c6c488400b84da16a42bb40098e36028a000c00900320234048808b0002228c3e3888119fa1c6434a80588003002c000807d0012301c44f808d0122022c67e87190d2a34f45824001811a02440478891000222dc0048091011e38444504001801201f405186390e0202c439b88910dee1ce436a86950de200640c98529011a023c05f88551afa000441e8865060e1a6205fc0090e0202c439b86ff0dd2023404884970b361d7a058c091011e15d4448407d80321eda005c01900161f1c3e08019001201f43dd400b91360024380808d0122002c681868f0d2a1c446aa88170bb2183a005c0090a520234048808b100e21546aa87190d2a002a03ec09122850026004889a80b334f4414402d8baa183a005cd3d1095002600480190122023c005802d0f8214ec02c402d811a0244047802d1a061a4434786f10d9615d46be883e805b14a403e400b801200b40054059803214a4046808f0f5235f43d6402d8122023c2ba87390daa0064046802d1afa01643d4402d8a5200b202cc091011e15d439c86d50d2a028c046808b1afa2d1438d880312420784070400b8a52002400c808d0116023c3e0883f10b235f436986930fbe2c2a004c0a30032064c18380b1017e016400488ab09561bec8da4009860e180c05180190326024404785750e721cdc37887310d2a1bdc39f810d00021ef431c84ab15861efc45787a08003002c0048001011a0244045808f0802368c1ff83811c22069c0d2844303c20dac1318126821b0c1c05180190326023404587b110ce12ac8da871b0f22078435a80e18236068202cc60301c214bc02c87b081c31f044368d0319f2346a02cc091011e340c34886950de2016205fc52910a102c630185290122023c05888590aea1bc41c08806816302c42e4846b1122024404785750dd2180c32a8e110ebe0c4c2eb81cd19fe21ea058c3070162167c2cb80a3095a00640c9857d236a180c048808f1ada02fa058c0b1096e028c256801903260c1c2be91b500320244047810d228e15d2058c0a3095a00640c983070afa46d425180e1016204363e088ab01c707943708d0281c312b400c8193060e028c2be91b50c06023c2cb859f07a602fe00c87c11156340c34a860e81630fa42568091011e15d47a687310dd20c4c39f81cd0afa02c43018e49083a0ddc2e8875e81472324048808f0c0a35dc2ec88248043039412c9228803322542948019004102262f482dd0469012608f8c068043012401080b480ff1b34514404980421fd441b8049011a023c17586d10366022c13840598ae616643074021812201fc04580211d420084045809100fe016405182f100923a4a03fc059004201fc0448c9d0116023c17880491d0102260458021011e3a1a03fc05901120a6403f8021011a022c73040598112008407080e3017e130c02c40bf830608e202cc0e1047200840cb80bf0012022c047805905ee3a1473f82c11cca071472540598b060614010808901c2176c5fb810d1a2a06f402c865e821b038c2168db70292015c8d584192449038e34680910116023c75c8e8304b243ec75040e18042024404580e101c60b7474740e38112038a070c08901c2038e1ad83f106b24892070c02101160384044830f0122028c07181bb1cda043424c8e9c821b0234048808b011e3a842198e9b09a6227c45b88aa81c7008408640e180420384071810d8116)) (q (ReplayFast.packedGroup 6 0x176c6c18035866e154c11a4013801200c400286230bba189430c85db0c420f441e3920714c2004a018c005007a002401883d10c32188c26f82cf0bb634cc62440318062360a009c01303d900c600280310bba00242d9803d0c32188c26f8007059e16d42ed853f006a0f1c29c809f18ad00d629f80051abe188431280310bba088c0268cd503f214ac0b1800700120b3c2da85b30bb6298428e8db50a7210f41e18039006a36dc0fe812119ad00e601e86210bba00c400282230c4a013466a85110c46104c01c872e807b00146af86210c4a00c42ee8223009a3354288822d01ea438c00385b30b7203b201cc031000a01346af8cd503f2188431285dd044614ac0b18623036a144407a8a2f21c616e42db84a3216e039414f806e806b001401880070b6616d48ea85388063004c00286230c4a00c421a86210c4a00d414582cf0bba176c0e54035806219cc00240319abe00140b18cd6801300146af800902c6004c66b4009859e357c00286230bba18942ed862111f20204207828b11d6072c00281630259001600480050bba176c03d851b00ae00c464d8d511a92136403990bf0cae00d41cc876d0ada360a01ac5dd0a5a01dc03c8d39006a00e40a38a2f025e335a018c0570c4218942ee80090182088c162801b050e00c4517807b0a3600142ed8d79193635446a484d9024a360c2b68399007a35a436c87270f0e35d4059805b04a204c437a8cd70cc22f4a01ec03d0732146c02d80750cae42fc0fa405b8bba051c0ac837b19ad015e00285dd00c6088c0fc912304d2335402d80571af2326c65a8d6919ae0fec1d7815901d1018e00480050bba176c0608d79193634e46a48063011e360c134876d01e2153c52840639a7200246a48c9b000a13642ed807b0a3617742b6839900c5030664d8d3904763522047c009049e03042ed85dd1a72126c2a7808e81830b3c0e6407b8bba176c03d40098bba176c004807b8ace29846c140098012055c6c14009993600146bc83bb001e14fc1ed8d8a800b326c03d8009000a34e46b4824109f6023e2ee8a4a807715042644009811e0efc64d8009007603bc68e403b800a01ec2ee85db1ade34e4120803b026a16c204fc5410469002600484051ae9002600487271ae900262ee8689000a18942ed86210516027c3bd83111a7232d466b84390012078c392409f9aea188c2ee8625069a45840dd408f849201ee0028d391936023c6b7809f00f60f2c6c1407b80f6023c04f83d91ad20d14060823b02bd030601d83990a36054c32b90b3217e03040afcd4902af148c6c541538732205468e40c183e208ba04fc08f1936003c1d48d6e811f360c2ee85db078a15b203dcd830bba176c2b3400584c6054c0608313000a023c6af85db0bba298428d85b30b7201ec16b851d013e11c46514153800a045c04786230bba18942ed81f71b6a01ec28e8121037607f2060c005011e357c2ee85db0182054c530851b013d054e1608ca0824b08fc64d40c1800a045c0b280c0800b023c2ee85db14c203040a3808f004e14fc0928d5f0c4617742da85b30c32176c0ab853519ae057c64d8cf71a3a3524077823f000a35940a984df1afe08d4268854f1891054e3118619053e077415b815282af17747a48cd6826b146c53040c1811e030409a8201192a055c64b42018bba0dea09ac5dd06f603040ac8cd68183176c100408f824a023c1e28d82811f049464d83d9024a0e646af85dd0b6a16cc31286190bb6438c51785670a36095c12c82df135a023c1a0833d0a7a0c941938153055e1992047c1350c9e004c04780c119c9096609a81650bba28bc11190e30c4616d42d985b90c4a18643108f4919c221e429e851103f244ec21980f708c2137c076c0ed05ad095e6af825704b233da12bccd70bb617746af85670a3633dc04fcd690586177411182691a3a352412b86570cb242fc3a581f5013e35448918cb484b317740af837a824b003c09282590bba10bc018906284c7016c2ee86250c42088c0188cd506fe1044288425d94860d9c51b425984ba09641da8ca484b30e7c1d58ca2849317742ed8044846f17742ed823d066e084c11ac72d18a1081e16788ea840301ec4b241fd8bba176c1ce41e384322c920edc2cf12c907362ee85db0a99072e24d8cd0835b12cc0d641c5866a0d3c36d40b18c1a02c405a41ad8c1a06b20d7caa906661dda07fc4eb01fd06ae2a98ada824f0c845f3405589e233242bd87170066015428c4059834206ac02c860518a9016602c812704122c240d78b7b033a2d1c18388f1062602220d5c059024e082458481af16f606745a3830718b2180c47883130bd220841548b96824f01640d58c4d039a277c0e581c5024e434a0e2c1cd13be072c58485d9038a2f8c0d58c4d0a7e15940078d61120507360e28be318162c240d58c4d024207342b2800f06c204020e6cb0900b206ac626857b0a320d7c10841cb98162c2402c81ab189a15ec0e5851906be122c16e8960839701641878b090bb207145f181ab189a15ec2ee853f0aca17d400784bb1876181c48141c5961206ac6268c0b0396071462241cb839618e40d041cb8356313402c80a913be302c0d78b7b0bba072c62284b115aa2d1c36189610942003c23d871b18ad072e0d58c4d038b11e423b847512c2315c300800e8357316458480f31499) (ReplayFast.packedGroup 6 0x16940a68a2281632b340298b7915ee288a029c0ed16fa181456685d900a62d945118b6d018e2ddc22280b10a7e152c02c84ef06da047c4698924818f2e04076863900a62d945b68a23159a17645be8605109a368c3788653018e0164277855f06da0b944fd40b18c0a3662029cacd144602c44de8b7d0c0a014a058c57916fa03b405480b115060cbc59740c7a1021dc488182e3227a152c2c9909d21de0a441f088f3088e0744063405396da048402940698ce24414104806881db0b3c5bf4053851e2de408090cf06be2cbc1c08d1106923b1490d86f104122a0c150877112260c1c02c8b7d17ae2e02002c00500a503a600281ea81cf001433e40e1800a0d52062c00503dd03060028bf6817f001456a40bb800a122204fc0051081024600281ce80bf001402f408f800a09ca045c0051a8901ee002906480f3001413f4077800a131203ac0050b9d00f61c7842f190d00762568012802b0014259863d061615f4045805f016608e416a801d1582089c1454013807a420c5ba8b03002a00f45748013188201ce3018b6680db154c02691408073152400740158072004c00a8091023e0a3c52340638906003a01cc4f90025005662084290027018c0098c39154230dc036800f09063104036800f002a02a422d83230c06176401e807305ba00e447b4073807a01cc2af84dd1fed01ce03a8ff480db00f4300895b08f23012009c06300263104301801514ae082c1568b4f06120aa402d4013988201b4039800f002613bc01e86010c0630141b6811f12b5004e2ec8603007a1d7c80d860f0dc618040098c63241625b2009c4cd002643ba039c07300eb156c52340739882180c2ec924900da31043018269002a3f6418c80b500e501b6620860304d200f429f8565001e22a4036831900e72d140868a1c80db02d400a40639882180c2ec87f7032a00f202dc20b0bb2052a01ec2cf187d00e62ad8d988063175c1f2402d861246c200ac2cf006227b400a85d91882180c0168bef0ebe1ba460d821104aa16b46388a1921bd00de221800e805b310430182cf006227b400a85d9183600e463687f7072d005600a82cf005a1c6c58b4031802a1c6c0164015802a253400a8031122200b401b896b059e259402d89050836003c31c88e10242084486783610079016e00a88e100b624fc04e82cf12ca00dc4b58269025a155c72180bb226e47c406780d107421614773405b802a238401682cf12ca00dc4b58557025a15e425889110bb218e402d8d870a7e27ac112405b8412336402e4037802a310430184f9006e244201ec92100ae24fa01bc03d11ed00961b2800e802b0b3c018806d002a00945678063002a00c40128acf023600dc542805b001e00b40368ab7170e08645064025802a0784036802d032a14fc0124015806e01b44cc805b001e00b455b89e9134a00544f3806f8aca065201bc05b001e00b40368ab71882051c018841b006e279c4df89e90baa179403789b7063209f2037c06d006e00c4016814700b6003c6208ab713d2106c4f385410c72180c02b89c90a12273a01bc031005a016c0078ab7188200dc5678b1303c2179433d82a706262b2418385e909260aec0ef4037806200b40a3805b001e01cc20d811b0bb23104301806303c200dc0378b4e80c7016c6208603001e00c45c2856500c501ce002802d023618e462086030bd23f3c29f8c050202433c4fc80bf042e2872037c1e10eb61d540d1406d988200c45c589ed03c232b44f0405b828e016c1cc84870419016e4ed8a4700b6046c0168639006211f45b681e10d860cd42ad8b3d0db605dc3608bd10572015c1058a9480b711f457a402d80b62c0c01689db188217643018172805b00b40188b83160a2d140368c61188205fc52a406d960a00c40168b45170627946208319035e01b463182cf12d217ac63382dd174d00b64ed802d00b700c45ba402d859e016c1548031005a319c55785e900e63184037916b00c245d4632824b05a20bcc16e873901ce05d2037c06f18820c4c30188f080e70b3c02d802d155e319c03785d91882180c9248076805b01bc2ec82cf00b631043018031005a01cc03a831301c201de00282a900c2096c8b591750af62c64183860d0bd2077c16882bb20d2411c1778113039d01d630191da80e7079419a86db21022aca016cc410c0600b45588af7140500b60f285d91882180c154807303f600b43ad86e90d2a0c4c8b5806102de45d412583a305e631c44b785e905ba0b42039c5d918d6420436d80da80df00c45678b0503ca310430189cb160a13048498d3080b73104301803100b62c1456781730bae2bd202dc0310c06176407087610e7e016c4c785d90ec21b6c0188063066a234c073406380622e145b683971a220844104835f018a2d8a02dc03115ee067c5124057800a085a026c213033100c684182cf006100f657b896a80632c5c0188b53054612144f68255183500c601e831f18e22c5c4f682a900c2092c0188532807b310452d8ab5195a103483a8b17099a2f2c62b82cb16a500e64f68b17183604841478a5a8063048460d4013973a2952004c137089d001600280090c46189421a80130c32176c1ab4009801200c400286230bba16d42d986190bb6357c0b1801309ca00e41e485670a7a08dc0038798807300146af86230c32058c00984e50bba)))) (q (q (ReplayFast.packedGroup 6 0x1dc2de907106be11cc38387050dda0ff40654081a28a304a03bc22902d6081c22c809302ce01cc2bd8067043a087c18a8105000a020c16980b100f60c2c00a807709ba02040c8816d01be32dc0ea82208103064c040812c820b01cc2bd807b01060c2c00a85c70222042403b84dd02d902c631e82b10161024e11480730af601ec04182df000a05ac03382d3043e081c22c830b002a18f428683c507a2085403b809301620eb40df809502c205b2058c30b18de1d1c0d3409382d601cc2bd820707a2019c29f807b045200140fd8879025a0b640824067840e05ac22c80730af601ec11480830616001431e8093029202c428c84f3107214fc2de8067074a07ea033c18f00ce0cea058ccef016105ae039857b04520c2c0b5822b0506092c039857b00f6020c0028015034204c427686070af61374101857104321bc46d14203861604c416f83e31dfa0e9400d875c82930c2c5619145029101ee101807a84570c7c126407b84e601ea0b5c073045a0824041801502d6138c13984b7057204c40d086c50d7e1bc480d834304fd08a6114820708a2138a114c1a1026213b40398083096e0b2412782290401081e0d0856b0072059a0fdc0730106005426e813105be3bf41f1820d0252067a0c8c073000a020c26e8015032205b616f8ebf1e0a123c77e416780e6020c2bd8005002a13746e3807b04e63c1c12481310e760b6c80b83e30e3e0862039c2a114c201cc0d0801509d208b2039c07303d9054e56f813881f305bc16b40cb881a073a05ed1f5031101e60658382802b01e4841820701f218f42509083002a01e409a811705b20ad40b3816d196e1cbc533401580f2420c103863d056a01e407c90830c7a081c250801502a60b6403c811702ce02f465b87e282a701e484180a3002a0a340a983eb02e90056841822d002a420c03c81210bae10340af40158242175c83a80f9210601e4051863d03f6082400a82a10af624740d0854b07ca057a0fdc2070ce20ad40ba40f980f20c9c84180a305ca045c16c90830c7a05b47e8856d045618ac21580f909c9028e05181fa864f420c1038079822e01e207bc1f103d6082c09c4079861a18f419e8ccf07ba03dc31e84b3085601e2021c5d500850c96150821304590c8e29f819514c10c8612381ca8623092c90f4305847a05ec30188a721bd003e1d4800e85f30edc007407180e2003a17bc47d001d0bc6224800e85d70ee400742e788ea003a172c55b001d0b8e24684ca85bf12341f742db891a0fc20c8c48d0321004e252801285af129c00942d58952004a167c3e700250b2e1f48012859312f400942c5897e004a0c5c18b002506260c48012858711ac00942c188da004a15dc4af002509ce25580128407182c00941a7860a13f2083c1a7020d05263058148815f15e4057414b8612080a065c4f9019501d627785eb00e9012e139813103ea18245f981f10296012c00582a1041a15e481590e90ca2082429f91a503410ade6fc83190b2e168c17342afa3e615c207ec0fd028d0ab62a8800e85570e4c007420385621152092c2a1040604945914187830e004a00ac2cf00290a9e167851e85430b3c628414f859e053a051c2cf01450a7e167852085330b3c2854285859e0a1214bc2cf05f10a361678724850f0b3c19c4281859e1c2a13fc2cf0e5109ce1678b2884e30b3c32d426d859e1632133c2cf0b5d099616785a684c70b3c28e425d859e145212cc2cf08990196167806483930b3c0e44257859e1ee2128c2cf1791093e167845684930b3c69a4247859e48c2120c2cf10dd08fe167885a84770b3c4684237859e303a11ac2cf169108be1678c48845b0b3c5864227859e2cca10cc2cf17b1085e1678a90841b0b3c5774201859e2f9a0ffc2cf16d507f61678bf483f70b3c4c841f9859e27ca0fbc2cf15a507d61678aca83e30b3c57f41ef859e297a0f6c2cf14dd07ae1678a9c83c70b3c54641df859e2b1a0e8c2cf1731073e1678c02839b0b3c5af41cb859e317a0d7c2cf1901068e1678c34833f0b3c59c4199859e2a020bfc2cf168105f6167884282f70b3c5964177859e270a0bac2cf1371058e1678a1e82bf0b3c4fe4159859e2aaa0abc2cf14a105561678a0882a70b3c4d7414b859e285a0a3c2cf1455051616789e282730b3c5214135859e275a098c2cf18b501a6326875f20ea1b2c034412f823e433a072c2cf089e27c462840c79bfa039205dc57906de05ea046c87f002501d630682a900e9020616c814103fd01ae25a81850312156200ac387135d0016259863d051a00142bd80c301520df405d8015011a020410a40158c7a00141be84b3018615ec00a891d228a052200ac0050966030c14680c70ce60852002c17d002a0014884806b07b901e6884824680d710c422c8246802b00140be91091ae611642288246800b2bb416d84b3051a0c34207800515da003c00a863d02fa0d04160847f00f201142b683f3049e05544b28c51146e24641b14005a1060054146830d096618f400283f306f206dc0358353081e2594022856d00ca0514237412584120fcc628867704260972086c5d90ebd041e2bd83070552087412d82811ec100b625a80b3005a1834078830705f6141c09c40f18afa12c403d40ef820e1a1a076cc3d07aa003a063c30f19e502c6313853680a72b340298b790162) (q (ReplayFast.packedGroup 6 0x180c2ec857b234a244c48e853f1b320d7c17881f90422301a01cc131060e068427685e500ca00ec150858f0af61794183853f007233248bd813b0506062c12582fd1de2440a01dc1a109da1794032803b0b1d018638481570402154c4654007800e0a84098824905520182032c73f0e7a1cc480d82ae80c308b41cd824b00c20c4c0324007845a00242ec813104921d843af873f0ee21ba4048815f036206844c780068123092404b8d11042208241af8a5922f5001e277860d0af600242f5819300ea041c1838b310552469483880910226043c8b6906702f20afc003814e812f041c1248131001217642bd83070c1a04d45b681a321021d7c36d87710dd206c40d084ef0bd604e40c990e9207e036429f82e50626076c0f48097040a0e340b24093849614ca041c4b705ad01ee1758e28806705d4090817e805301ec15d860717e61d7c3888033010601ec5f980330c4e005c15d817f16da068c18c802881070d2c098407b8576181c5f9860f0dc6189c00b84b5033e07fc88a81ce805318d42d08028806712cc19082ba805340e409840218042062400b8009016a020404986270c36020a010c3090012005c05a90c70102024c30d82a9245a056c06e8a12802f0c24154801720ce092c17e831323c2008411b85d70c0e01dc81f86070d0206cc04d401782de00a400b800900f600b200bc185030605bc11b85d70042181c0048017005a0c24306809903b22c5431f8669235212dc1ef80af0066056c0c684e2813707dc3098146813305bc014c0090c1a02d40628131004208dc23485d700ee0c2432181ff0052083204ac2a9011f1b8c35e808e805b00b400f4093819a060c89f40838106137a016c02d010200242bf408f8e1e09ba016c60d018a00b2041c42b05c5020630d800901c901ee84880ba80ef00240ac407385fa0bec0b78189049613d2022c009162900a615485d70c0e40fc18982fb049613dc150802903421944098402989de1ab2010c1890041005e3068017018a02d2010c60d0576008404c80c901a6035406b8017008a0314014402180120c2401085c90b9616f40474021803e01cc18482bb0012008402282d50b9a06dc17e90670e3a0cfc07a8c8300121194189860d018a000c25b85130a7e09c40cd8fa68043007c039860d018a0c2415d800900ee004c56281b7130601ec833802102e2033c16580b880f70c243e49073059604ac0ae4077803e01cc15d80090612173416190670e3a48b41f6875120e60a840db840b0a2d01ce18482bb00120b2400980450b9a0b3c83387c9036d00b60048002803f02d4004c22d003e0c4c01681890c0e0024002806591e2014a00fc2a900c2092c00f82a1073604c2016d16d0472019400f81dd19060c4c01680770b7e17242e6830104960b8c039856f057e3f4a03bc00900f6007c150813109d600b403b814b045a092c2b886e90c0e043203dc4b30612260a03bc01f00ca12dc18982a1061204c427582a901d20c040d0824b0ae20f5c399826d0e1204ca032c239001212cc18481b71172045c032809b003e00b415082a9060204c412584eb0ae21ccc39b87050dee3784211821880cb00241958005002e007c032832901ba138a039c131054206840dc829f07121c8c13682cc805b00242598309036e0024002801709660c2405680a7005a0b2403982c5018d01ce00484b3000a005c056802d0592029c163402d811a004c161850e801300240c491e100120aec31f808b00120aec0c48309005a09ec0db402d83122d2a004c0090472072c00f82a1026200b405b81fc805b04c46008200801300240f7801f0542154c0168137026100b60e5816f001207f419084950261002600f82a10012072c30185d5206d0026004816f039601cc0984009855206140b780950396007c150830900ee030431f8131063e00b4156800880ef0aa425c821921321c5437f86f10eea04c41798e9f0c6d01ce1f18d55045d007e00f813101520c24116857b04020f8c2ec860521aa1d7c83a86e90a0640cc2d6824b0566082414140218612419c17f81dd05e9007e00f8017061218340c482bb00e62b0c31f82c5059206dc0538020803f007c0c491e0803f001439580050152007c03b807b020e02c203dc0a9000a01dc2bd912f034204c412791e102de06a409340778b7a01dc83885eb0ad501de12c807b0261007e05480770cd602a4002807708b6020c0d0801f0af60c2430691e1063e0aa482381851ace020410f850d01c2407c20780ec81030c24054857b1226136c056828a80ef020c0d08005015204c42bd891d225e08142b0821d043e0d7c16d812707c6024c80a808100ed02c6184831f16620702049c315030a4782041c51b1b7a478447390c308b902061238445035d01ee1af812700ef093c1f183fd0df21c441908490803f187400f4073857606241848045011a004c04c85c906b215ec2878717022a145a022c18905760b5a021c2a11b6a000c02285d504c600d4039804300ee092415383670ebe0404388811701f604c40b780bc808700d4131800304ba18241508db5008a01cc259830f00ee0a9c1b3807d00861b2436a821305020ba203bc45304722eac210842480e70a841338db50492344427d821080cf01cc033822d0bb205ac0418207088215ec03d822903420054098809302ce0a5c1ae84690102) (ReplayFast.packedGroup 6 0x344e84039801a261201bc00d11b900ce7e6802b00020b744a5801316da079c00ec01316da176400e8334805b0aa477f816f219a0622015c02b005a11e457940318026014a016c0011f9a0b74488402b80023f3458282dd122200b401582f7141d00ae000802d1f9a0b74488807100560bdc014402b8056387a016c001005e00040148639087617a40eb83230c06165490d873e8057000425986390d3500a600689a2804717a4000402185ee018c603401f8446054469d401785ca43a2002c2e50009003600b8a3b181200040098b6d15e6007c60386390e3630444a5860302361b0c06c834916761b6c54980570019007e00985d916da036c00ec1bd0db5005e00b8c0715e6000460886030e3628ec4a582130236017200bc013002e2db40f2801316da2c04522804d2325005e009860316da07940e24015804a0a22009d0830001002e0248b0480130c1c1848416800f09ac4904005806e3662000c22d000e0004002803300150006000802b02b204c43028009000a176400086810366004c051820b09ad004e02e820b02ad00261348007000a17640198298800f001430482a3046e09540a24005800e004c004819d064a02a41008001000e001400a8445045d00560118009800e002411a4013800e000400283368017433c11a40078002001c00f802100ee00540ab82e504160dd2003c007026207242ec8001022e00543b0875f00261cfc365801701e60a8400e84cd21d216440d082e51516002a00ec32f02b1005e000830d027205540b1812f05da1a5c0ed816f06260b642c481b48027077c0f683eb0399001e0e4800680172d14222819e800f2fcc14c40038bb2183c364867100cd0006098801300060004302817703ee095c2eb860f0d92051c1a48e2103c6001c11340038002002c0098003002e04c42eb817b03ea42043b883190c6e12dc18240178bae04c4302860f0daa1b248408771002e007471081cc803b175c302860f0d92048415c86810de21a5400e8319063605f412a821102320a9429985ad008e140c1a3839502d21a2c35981f30b4634f40c0849c803b175c13e85a304a9005e098815f02ea271c18c8c730156195431b816f003a0f7c04140038002051400985d70262420439f80030b22163c17c853f0016005c1004003800e000a00bc007000204c4302832d12a60824688823c8027002c09886050002068c5b681350432004c00381eb0272054c1508bf321d205cc29f82e5065a301a005c131001618140d18013000e07ac000813517e603dc527401396da05fc128829b04d5002e0098235002e175c0988605207e04c4116800707ea1814000800b02de0a146cf814480170c4c000800700160994049921e80170c4c30285d70622002a00bc01302620004302822702ee001c0f1807d0d7a03f40fb40138002004c2eb840d20ea09ac0bb8e2103ed004e098860502be01f43648013039a3884116401383a2175c00381df013a112c12585d7055240fc189830302f605bc6cf4001807600040e881a3039e175c0988249207e0c4c00981cd06120aa403940138026077c170807f03d9004e00381cd02f6433c08b819d04120c3c01481c90bae1d7c388823b037606d4056816f026247d40c380130542071c869853f0251004e0d581ec800304c45f98045002e01dc01d8029000208340cf8217061e0c643018372800300041508bf30c06010c07f4001802e01dc014800103e205fc0f582510c7500065f98045002e01dc01d8029000208340cf8241042e00f40558c73063205bc009853f1151004e2bd80390026469c16a40018c0600a43af901b0d961ba401880010632120413e86fd0c6e0f7c2d184b701f2313a000c0270c06368c329807d0d921b8c03b819703ea05f40cc802d04120acc15c85ad023e0cd419885030b22070c18d83e1088a111c0004045802e01dc301803b047e2db40f181ff044e175c6d187610de2194c3b881f7033a082409882870af600b46cc88f3088200dc5bb84e3123a12dc318402d8af60c3c29f90d3234a139c02a86311022011200bc053002e1764025802d003e0c2403081308097005c30188f1063208d200bc269002e00ec2bf81310c52012c00f8bf300c30aa4301860f0ec21a0487490df011e1dc4378853f088208245eb83850341012e134804a802f005c0fa81f1222a1b8c301807c80772fcc01d806100ca08b2030c13100760184034815900ff04c4197804a80d3051c0f682b702a900ee030817f039201a401d800315161c7c1728162807701842eb81c921d20684030803a80d302a4150806103ea058c0e48af680cf070c34081b300ba40ac13a8123052203ac050831d0dae198a032c60900d101860408016808b12dc046403d80fe07fa01dc54b02c500e62bd85c905820da46b34035807a116a015d083006a00ac8418045060e2cc401c80350bd600ec18f8531067900ee18f91e105520b640a182d10282425a01ac03505b22ffa01ad08300ce042a015c0071b7a09dc13c802b034a042a015c0070bd636f4104800904b60c7c8f082a904920c1c2a1802b05b20b440a090970076087c150803506e100ee1c682c301d100e6003860d007209cc061813101e236f412582a109d60bcc092873300c2098a01cc2a90071004e16a8b73002500e611681cb0262002401c803b0542001c902839a8077))) (q (q (ReplayFast.packedGroup 6 0x6402f400b801a002c003400d8086003401d80110bb2001c17b8943002e25ea006c013001a00ec17b804311c9004e006803b05ee0b9c021803b00220484018801512e5003600c800d000214fc00880070486110401f8213000214fc0128fa4801b000429f8011000e084c01a8c0705e201b2005c011001603cc027400b8022084c000853f0069002601880430022004c02380090016003400d8c2b08f231e200dc60300322964040400d80120044009851b04be0c8c5dd400b8012004c008851b000e25ec3018501177500260068011000e00242ec800b0036008401380a9086e116c01582e7004625da013c03711b6238a010c57b0016000405c88df0a36009a00dc0090af6002c000851b004202e400d80278cfe026200dc00b0035008e00c8603000214fc2bd800b1bae001445983191242022c47484b5128d00360088043001a002c40c80010a7e007a006c043032e04b400680110242004c00a809b1d8d0026021801d0026008c55f8a9f00122432011c011000e082c01180110d8a0acc2d483808047194c6d7401f8c062eea00ec0010a7e180c5dd8010803301040004013802202940034011800e0044000801d00aa007c58080190025007e021801d0002018c02a89110e420bdc038802915f612cc26680a11931007600080110ba22c9c57c804312220bdc03084cd164100665808b2700aa0b9a009c2f700310046000853f0baa22cc585400f80c20002005c05500010026000805505ed001e52980010a7e33141f240018086011400589670012002c0008031121e02d400340098c06002c0188011121e09a42bd801321021b6c023826b21d20cd41988921004e0024189860d055245b400781d300ea02ac0468113013d004e00589628023002c488801100ce10a40344011802200742be80130166002c4888db7022e433c11c806b1241004602280130016243c48883c112420c24011801112f6007c21340118c06183c4e580110129008e484842912190076005891111ee007403380690c060f3c2a984fe803b002c47b80470026243c4888053003a25ec3a0806c803b180c478875f04d62bdc189871112422544016809312e5004e00580371222004c090890f11ee0a3c4bd80690c06005404d89ca8027002c47b800b007a2442005c02301260074009811f00e6002c0f3804b0c06176401c401d809a004e0118093160a004c00e8b04809b0114028807308f20144025860300ba015c1a4804c80af0144025860300b601ca028c04500a20074025860300ae2a8c02dc9b102020824336835f22f5015e524820b1361014e023809280a300740228c06803b079c00e404b9822011423c8c4a809301f402b400f8112003a023c0a7001d010e025800e808301fc007403f809e010c014403d91ca03cc4764039939601ca00fc603003d00ae0158958803b11e400e8af280370bdc01e4011801e012c0084001801e012c0968001015e1eac76340178c06001200ac00f001a04b40538cd9002e006c47b8911002a486c68882110e7e0f3c03c808f1b5e25e200ac91100fa12c405f80911242149400a86c1145225ea00dc12d03c23b1a00bc12d0002088c76a804114010006007812d014e09a400b80310066011c66c8001003600e401f800c803709a405e80711bbe344c042808711f2094c00d80cf04c100e611185811da9000666c8039007e26040628093011e000429f898d08c6262a01fc1e1007d011e00b812d19b23b1c04b8349016100ce488801711ee04b466c8348802b011c00a4017806603bc0638053123618140288911065e248415480170d021d8402d86eb0db6187c19a80b722ae01241fb401792361814063808f002d0146029891b0c0a03bc13480c700a201bc0479157041e01c417286ab221901be03e80b680a717e407780c7099a131a028c8a50015013e00689d8806b00942824033813a01bc08e8072801f2ffc03b808300c2014c03e800f006a116c7e682f904363f4402780331f95013e01a845b1f9a08c47e44035801e344c01a8051009e3f2a028c3cd0829013e15e8fc8806b423c0278fcd01a2086c4aa80c909aa028c2018b050cda3ea2007c035001e3f3402882aa801f3ad426e8ff3001e38b201ac07700a6187430d807b006a033203dcfcb001e3852028c0cb0436014403d40cb84620bac71340a3809e028c068839101963f32066cfcd05d63852065c21b1f95032610d8f7c818f175c2ec8028818b0bdc01c40c3801a274a060c5d90009004e23c807280230304008400980260022037c0130465000603780008183004c1fc40bd83ae000205dc1ad0001006600c80008113022400040b981c6000205bc13d000102c60098294815f004c20b40ad844a0002055c3a70001029e009870c8147091400040a18d52000204ec0130811026e009838a813304fc000409780260c5a049cfcf0001024652e8000811f2adc000408d85de0002041c66f000102062fb800080ff17d4000407d8c72000203bc5e7000101ce0098b6c80d3004c4944067802624b2032c0131255018e2af800080c3158c000405d8026289a02ac5650001014e2fd8000809b004c543404b85ba0002024c0130e060c5a022c195000100ce65480d112a900be603802f000100ae0008033180e00ac2f48044808f2d44000404580022d44021c5d90b2500f600689cc8077) (ReplayFast.packedGroup 3 0x12cc056400580060044003807100160004031853f00120bdc06184b30142001454c829304160a8c7018b3f076202ea002c0030002018c0048c2f0c06030c00880070bb202a40028bd48017000c00080630012010c0058c0705ee25d2005c0431105000e0088007000616940a6825e8007003400b8007002a002c0cb8011006217640028013044600740a88abf1ed6000c81f4013822e36dc02187a2801b005c00080070a7e002c00885d9000a0d2400c830f003e2fec00680130afa02cc06f8102803317641f28abe802f004457b8006802b002c00885d90002001c29f83e5185601b422082f1005d004e00c80e6801b)) (q (ReplayFast.packedGroup 1 0x14032897d001a001c4a28049015224842fc829c800f0024001800100c600144be860300220304003400d801225f43018011000214fc2ec890b0066) (ReplayFast.packedGroup 0 0x4007800900b10006021800b0006000403180110012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25328 : (runProg 6 (evenMask 217) (s25328,get4 s25328 0) p25328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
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
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,Z7800,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5064 u43 43) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5749 u117 117) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3124,Z6793,Z3124,Z3124⟩⟩,⟨⟨Z189,(R (R Z4587 u106 106) u127 127),Z189,Z189⟩,⟨(R Z1123 u88 88),Z5233,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u44 Z2259 44),(R Z5852 u127 127),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3427,Z6973,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z404 1),(R Z4774 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1498,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1498,Z1498⟩,⟨Z2584,Z6214,Z2584,Z2584⟩,⟨Z3679,Z7165,Z3679,Z3679⟩⟩,⟨⟨Z625,(R (R Z4905 u84 84) u90 90),Z625,Z625⟩,⟨(R Z1764 u106 106),(R (R (R Z5624 u43 43) u107 107) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6524 u24 24) u88 88),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3982,(R Z7458 u80 80),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4299 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5117 u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5772 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R (R Z6836 u24 24) u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z269,Z4627,Z269,Z269⟩,⟨Z1235,(R (R Z5277 u43 43) u107 107),Z1235,Z1235⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨Z3498,(R Z7026 u55 55),Z3498,Z3498⟩⟩,⟨⟨Z459,(R (R Z4817 u43 43) u107 107),Z459,Z459⟩,⟨Z1581,(R Z5403 u90 90),Z1581,Z1581⟩,⟨Z2645,(R (R Z6310 u28 28) u80 80),Z2645,Z2645⟩,⟨Z3763,(R (R Z7216 u24 24) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R Z673 u30 30),(R Z4939 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1822,(R (R (R Z5663 u43 43) u106 106) u107 107),Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z6584,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4051 u84 84),(R (R Z7516 u24 24) u88 88),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4408 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R (R Z5151 u84 84) u106 106),Z986,Z986⟩,⟨Z2030,(R (R (R Z5795 u43 43) u107 107) u127 127),Z2030,Z2030⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z305 7),Z4704,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1373 91),(R Z5303 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6084,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3564,(R Z7068 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u91 Z522 91),Z4852,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5549 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u56 Z2667 56),Z6380,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3828,(R Z7286 u55 55),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z710 7),Z4985,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1847,(R Z5689 u117 117),Z1847,Z1847⟩,⟨(R u121 Z2957 121),Z6684,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4107 u117 117),(R (R Z7636 u24 24) u88 88),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4480 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5178 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2080 u120 120),Z5817,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3359,(R Z6931 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z331 71),Z4743,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5361 u90 90),Z1447,Z1447⟩,⟨(R Z2504 u80 80),Z6148,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3618,(R (R Z7121 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z580,(R (R Z4871 u43 43) u107 107),Z580,Z580⟩,⟨Z1723,(R (R Z5589 u43 43) u107 107),Z1723,Z1723⟩,⟨Z2695,(R (R (R Z6495 u24 24) u28 28) u88 88),Z2695,Z2695⟩,⟨Z3874,(R (R Z7346 u24 24) u88 88),Z3874,Z3874⟩⟩,⟨⟨Z770,(R (R (R Z5025 u43 43) u107 107) u117 117),Z770,Z770⟩,⟨Z1874,(R (R Z5719 u43 43) u107 107),Z1874,Z1874⟩,⟨(R u57 Z3019 57),(R Z6738 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4182 u84 84),(R (R Z7715 u24 24) u88 88),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4264 u90 90),(R Z7811 u55 55),(R u1 Z12 1)⟩,⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨Z1955,(R (R (R Z5755 u43 43) u106 106) u107 107),Z1955,Z1955⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6806,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z194,(R (R Z4598 u43 43) u107 107),Z194,Z194⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨(R u44 (R Z2264 u43 43) 44),(R (R Z5859 u117 117) u127 127),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3443,(R (R (R Z6982 u24 24) u28 28) u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),Z4778,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5385 u43 43) u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2596,Z6248,Z2596,Z2596⟩,⟨Z3713,(R Z7173 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z635,(R Z4914 u84 84),Z635,Z635⟩,⟨(R Z1790 u43 43),(R Z5628 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z6529 u24 24) u55 55) u88 88),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3994,(R Z7468 u80 80),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4311 u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5777 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),(R Z6841 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z288,(R Z4658 u117 117),Z288,Z288⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2346,Z6024,Z2346,Z2346⟩,⟨Z3508,(R Z7043 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z467,Z4832,Z467,Z467⟩,⟨(R u91 Z1590 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2652,(R Z6324 u80 80),Z2652,Z2652⟩,⟨Z3780,(R (R Z7239 u24 24) u88 88),Z3780,Z3780⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4946 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u44 Z1827 44),(R Z5670 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2944 57),Z6622,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4067,(R Z7524 u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R Z5158 u43 43) u84 84) u107 107),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u56 Z2047 56),(R (R Z5800 u43 43) u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3325,(R Z6900 u55 55),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),(R Z4715 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1384 91),(R Z5332 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6104,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,(R (R Z7072 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z547,(R Z4858 u127 127),Z547,Z547⟩,⟨(R u1 Z1672 1),(R (R Z5557 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2672 56),(R (R Z6406 u24 24) u88 88),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3832,(R (R Z7297 u28 28) u80 80),Z3832,Z3832⟩⟩,⟨⟨(R u7 Z719 7),Z5004,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,(R Z5698 u117 117),Z1854,Z1854⟩,⟨(R u121 Z2961 121),Z6715,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4123 u84 84),(R (R (R Z7689 u24 24) u28 28) u88 88),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4531,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5186 u84 84) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z5822 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,(R (R Z6936 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),(R Z4747 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R Z5365 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z6164,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7132 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z596 u108 108),Z4876,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1735,(R Z5604 u117 117),Z1735,Z1735⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6502 u24 24) u88 88),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3878,Z7383,Z3878,Z3878⟩⟩,⟨⟨Z778,Z5031,Z778,Z778⟩,⟨Z1902,(R (R (R Z5724 u43 43) u107 107) u127 127),Z1902,Z1902⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6749 u80 80),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨(R Z4191 u90 90),(R (R Z7721 u24 24) u88 88),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4276 u90 90) u106 106),(R Z7826 u55 55),(R u1 Z17 1)⟩,⟨Z878,(R (R (R (R Z5079 u43 43) u84 84) u90 90) u107 107),Z878,Z878⟩,⟨Z1963,(R (R (R (R Z5760 u43 43) u106 106) u107 107) u127 127),Z1963,Z1963⟩,⟨(R u126 Z3195 126),(R (R Z6818 u24 24) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2316 u46 46),(R (R Z5871 u117 117) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3455,(R Z6999 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4790 u43 43) u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1547 u90 90),(R Z5390 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2607,Z6272,Z2607,Z2607⟩,⟨Z3733,Z7181,Z3733,Z3733⟩⟩,⟨⟨Z649,(R Z4919 u84 84),Z649,Z649⟩,⟨Z1814,(R Z5637 u127 127),Z1814,Z1814⟩,⟨(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R Z6542 u28 28),(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64)⟩,⟨Z4007,(R (R Z7488 u55 55) u80 80),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4379,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),(R Z5136 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2012 71),(R (R Z5784 u106 106) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3232 u55 55) u64 64),Z6858,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z292,(R Z4671 u127 127),Z292,Z292⟩,⟨(R u121 Z1280 121),Z5286,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),Z6046,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z7053 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4839 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5513,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6337 u80 80),Z2658,Z2658⟩,⟨Z3803,(R (R Z7243 u24 24) u88 88),Z3803,Z3803⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4951 u90 90) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u44 Z1832 44),(R (R Z5674 u43 43) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z2948 57),Z6646,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4079,(R (R Z7579 u24 24) u88 88),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4435 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R (R (R Z5163 u43 43) u84 84) u107 107),Z1034,Z1034⟩,⟨Z2061,(R (R Z5805 u43 43) u107 107),Z2061,Z2061⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),(R Z4732 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1390 91),(R Z5346 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2461 44),Z6114,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3594,(R Z7079 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u44 Z553 44),(R Z4862 u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1695 65),(R Z5562 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2678 56),(R (R Z6450 u24 24) u88 88),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3859,(R Z7304 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z725 7),(R Z5015 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1863,(R Z5709 u106 106),Z1863,Z1863⟩,⟨Z2965,Z6724,Z2965,Z2965⟩,⟨(R (R Z4151 u84 84) u106 106),(R (R (R Z7695 u24 24) u28 28) u88 88),(R (R Z4151 u84 84) u106 106),(R (R Z4151 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨Z161,(R Z4551 u127 127),Z161,Z161⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5195 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u44 Z2151 44),(R Z5833 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3386,(R Z6943 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4752 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1476,(R (R Z5372 u90 90) u127 127),Z1476,Z1476⟩,⟨(R u121 Z2541 121),Z6178,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7145,Z3645,Z3645⟩⟩,⟨⟨Z602,Z4881,Z602,Z602⟩,⟨Z1750,(R Z5615 u106 106),Z1750,Z1750⟩,⟨(R (R Z2740 u54 54) u55 55),(R (R Z6507 u24 24) u88 88),(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,⟨Z3882,(R Z7416 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R u1 Z814 1),(R Z5038 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u117 117),(R Z5731 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6762,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4214 u106 106),(R Z7752 u28 28),(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4286 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R (R (R Z5087 u84 84) u90 90) u127 127),Z882,Z882⟩,⟨Z1974,(R (R Z5764 u106 106) u117 117),Z1974,Z1974⟩,⟨(R u126 Z3200 126),(R (R Z6831 u24 24) u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4618 u43 43) u107 107) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5272 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2325,(R (R Z5985 u24 24) u88 88),Z2325,Z2325⟩,⟨Z3470,(R Z7021 u55 55),Z3470,Z3470⟩⟩,⟨⟨Z446,(R Z4794 u90 90),Z446,Z446⟩,⟨Z1557,(R Z5397 u90 90),Z1557,Z1557⟩,⟨Z2612,(R Z6302 u80 80),Z2612,Z2612⟩,⟨Z3741,(R Z7195 u80 80),Z3741,Z3741⟩⟩,⟨⟨Z653,Z4929,Z653,Z653⟩,⟨Z1818,(R Z5652 u127 127),Z1818,Z1818⟩,⟨(R u57 Z2935 57),(R Z6560 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4016 u43 43) u107 107),(R (R (R Z7512 u24 24) u28 28) u88 88),(R (R Z4016 u43 43) u107 107),(R (R Z4016 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4388 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5147 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z5790 u43 43) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),(R Z6868 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z296,Z4688,Z296,Z296⟩,⟨(R (R Z1314 u28 28) u30 30),Z5296,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,Z6068,Z2404,Z2404⟩,⟨Z3531,(R Z7058 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z515 u43 43),Z4843,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5540,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2663,(R (R Z6358 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3809,(R Z7251 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z703,Z4977,Z703,Z703⟩,⟨(R u44 Z1836 44),(R (R (R Z5679 u43 43) u107 107) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2953 121),(R Z6672 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4088 u43 43) u107 107),(R (R Z7586 u24 24) u88 88),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4455 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R (R Z5168 u84 84) u117 117),Z1051,Z1051⟩,⟨Z2074,(R (R (R Z5810 u43 43) u107 107) u127 127),Z2074,Z2074⟩,⟨Z3352,Z6923,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),Z4738,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1426 91),(R (R (R Z5354 u43 43) u90 90) u107 107),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2482,(R (R Z6127 u24 24) u88 88),Z2482,Z2482⟩,⟨Z3613,(R (R Z7107 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4867 u106 106) u127 127),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2684 56),Z6472,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3864,Z7325,Z3864,Z3864⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5020 u106 106) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u108 108),(R Z5715 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6733 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4166 u84 84),(R (R Z7703 u24 24) u88 88),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨Z166,(R Z4562 u106 106),Z166,Z166⟩,⟨Z1109,(R Z5202 u90 90),Z1109,Z1109⟩,⟨(R u44 Z2255 44),(R Z5842 u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3420,Z6964,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z367 71),(R Z4761 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1490,(R (R Z5376 u90 90) u106 106),Z1490,Z1490⟩,⟨Z2560,(R (R Z6192 u24 24) u88 88),Z2560,Z2560⟩,⟨Z3671,(R Z7157 u55 55),Z3671,Z3671⟩⟩,⟨⟨Z618,Z4889,Z618,Z618⟩,⟨(R Z1759 u106 106),(R (R Z5619 u43 43) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2815 126),(R (R Z6514 u24 24) u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3974,(R (R (R Z7442 u24 24) u80 80) u88 88),Z3974,Z3974⟩⟩,⟨⟨(R u65 Z843 65),(R Z5052 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨Z3119,(R (R Z6783 u28 28) u80 80),Z3119,Z3119⟩,⟨Z4227,Z7780,Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4259 u90 90),(R Z7802 u55 55),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5065 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5752 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6795 u24 24) u88 88),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4590 u43 43) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u88 88),(R (R Z5238 u43 43) u107 107),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u44 Z2260 44),Z5855,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3428,Z6976,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4775 u43 43) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1499,(R (R (R Z5382 u43 43) u90 90) u107 107),Z1499,Z1499⟩,⟨(R Z2585 u54 54),Z6224,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3691,(R Z7166 u55 55),Z3691,Z3691⟩⟩,⟨⟨Z628,(R Z4908 u84 84),Z628,Z628⟩,⟨(R Z1787 u43 43),Z5625,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6526 u24 24) u88 88),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3983,(R Z7463 u80 80),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4306 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5118 u43 43) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5773 u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),(R (R Z6837 u24 24) u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z270,(R Z4647 u127 127),Z270,Z270⟩,⟨(R u57 Z1242 57),(R (R Z5278 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,Z5998,Z2342,Z2342⟩,⟨Z3500,(R Z7038 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z460,(R Z4828 u106 106),Z460,Z460⟩,⟨Z1582,(R (R Z5404 u90 90) u117 117),Z1582,Z1582⟩,⟨Z2646,(R Z6318 u80 80),Z2646,Z2646⟩,⟨Z3775,(R (R Z7227 u24 24) u88 88),Z3775,Z3775⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4942 u90 90) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u44 Z1823 44),(R Z5664 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2941 57),Z6592,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4056,(R (R Z7517 u24 24) u88 88),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4413,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z5155 u84 84) u106 106),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u56 Z2042 56),(R (R Z5796 u43 43) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3321,(R (R Z6890 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),(R Z4706 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1375 91),(R Z5308 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2449 u107 107),Z6092,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3566,(R Z7069 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u91 Z525 91),Z4853,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1659,(R (R Z5551 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2668,Z6382,Z2668,Z2668⟩,⟨Z3829,(R Z7293 u80 80),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z713 7),Z4989,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨(R u121 Z2958 121),(R Z6688 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4114,(R (R Z7637 u24 24) u88 88),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4519 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5181 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2081 u120 120),Z5818,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,(R Z6932 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),Z4744,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R (R Z5362 u90 90) u127 127),Z1461,Z1461⟩,⟨(R (R Z2505 u80 80) u108 108),Z6152,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3619,(R (R Z7123 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z586,(R (R (R Z4872 u43 43) u107 107) u117 117),Z586,Z586⟩,⟨Z1724,Z5590,Z1724,Z1724⟩,⟨Z2700,(R (R (R Z6496 u24 24) u28 28) u88 88),Z2700,Z2700⟩,⟨Z3875,(R (R Z7348 u24 24) u88 88),Z3875,Z3875⟩⟩,⟨⟨Z771,(R (R Z5027 u43 43) u107 107),Z771,Z771⟩,⟨Z1879,(R (R Z5720 u43 43) u107 107),Z1879,Z1879⟩,⟨(R u57 Z3020 57),Z6740,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4184 u84 84),(R (R Z7716 u24 24) u88 88),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4266 u90 90),Z7821,(R u1 Z14 1)⟩,⟨Z875,(R (R Z5072 u84 84) u127 127),Z875,Z875⟩,⟨Z1957,(R (R (R Z5756 u43 43) u106 106) u107 107),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6807 u24 24) u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4600 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u88 88),(R Z5243 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u44 (R Z2266 u43 43) 44),(R Z5862 u127 127),(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3446,(R (R Z6985 u24 24) u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),Z4779,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5386 u43 43) u90 90) u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2599,(R (R Z6252 u24 24) u88 88),Z2599,Z2599⟩,⟨Z3715,(R (R Z7177 u24 24) u88 88),Z3715,Z3715⟩⟩,⟨⟨Z644,(R Z4915 u84 84),Z644,Z644⟩,⟨Z1794,Z5630,Z1794,Z1794⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6530 u24 24) u55 55) u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3995,(R Z7472 u80 80),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4371,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z5778 u106 106) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R Z6846 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z289,(R Z4659 u117 117),Z289,Z289⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5283 u43 43) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2377 126),(R Z6028 u55 55),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,Z7046,Z3509,Z3509⟩⟩,⟨⟨(R Z487 u90 90),Z4833,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1591 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2655,(R Z6328 u80 80),Z2655,Z2655⟩,⟨Z3783,(R (R Z7240 u24 24) u88 88),Z3783,Z3783⟩⟩,⟨⟨Z684,(R Z4947 u90 90),Z684,Z684⟩,⟨Z1828,(R (R Z5671 u106 106) u127 127),Z1828,Z1828⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4068,(R Z7529 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4431 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z5159 u43 43) u84 84) u107 107),Z1023,Z1023⟩,⟨Z2052,(R (R (R Z5801 u43 43) u107 107) u127 127),Z2052,Z2052⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R Z4716 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1387 91),(R Z5338 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6107,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3589,(R Z7075 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z548,(R (R (R Z4859 u43 43) u106 106) u107 107),Z548,Z548⟩,⟨(R u65 Z1689 65),(R (R (R Z5558 u43 43) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2673 56),(R (R Z6408 u24 24) u88 88),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3833,(R Z7298 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z720 7),(R Z5008 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1856,(R Z5703 u117 117),Z1856,Z1856⟩,⟨(R u121 Z2962 121),(R Z6716 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R (R Z7690 u24 24) u28 28) u88 88),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4536,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5188 u84 84) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z5824 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z6939 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),Z4749,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1471 u30 30),(R Z5366 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),Z6172,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z7134 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4877,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6503 u24 24) u88 88),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3879,(R (R (R Z7400 u24 24) u80 80) u88 88),Z3879,Z3879⟩⟩,⟨⟨Z779,(R Z5032 u117 117),Z779,Z779⟩,⟨Z1919,Z5727,Z1919,Z1919⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6753 u24 24) u88 88),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨Z4198,(R (R Z7725 u24 24) u88 88),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4278 u43 43) u90 90) u107 107),Z7835,(R u1 Z18 1)⟩,⟨Z879,(R (R Z5081 u84 84) u90 90),Z879,Z879⟩,⟨Z1971,(R Z5761 u106 106),Z1971,Z1971⟩,⟨(R u126 Z3197 126),Z6822,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4614 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5268 u43 43) u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2318 u46 46),(R (R Z5910 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3456,Z7003,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z431 65),(R Z4791 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5392 u90 90),Z1553,Z1553⟩,⟨Z2608,Z6284,Z2608,Z2608⟩,⟨Z3735,(R (R (R Z7191 u24 24) u80 80) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z650,(R Z4921 u90 90),Z650,Z650⟩,⟨(R Z1815 u107 107),Z5641,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64),(R Z6548 u28 28),(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u55 55) 56) u64 64)⟩,⟨(R Z4010 u106 106),(R (R Z7490 u24 24) u88 88),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4382 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R (R Z5138 u84 84) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2013 71),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6861,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z293,(R Z4672 u127 127),Z293,Z293⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5288 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7054,Z3524,Z3524⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4840 u43 43) u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z6338 u80 80),Z2660,Z2660⟩,⟨Z3805,(R (R Z7245 u24 24) u88 88),Z3805,Z3805⟩⟩,⟨⟨(R Z700 u80 80),Z4967,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u44 Z1833 44),(R (R Z5675 u43 43) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2949 121),(R Z6652 u55 55),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4082 u106 106),(R (R Z7580 u24 24) u88 88),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4436 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R (R (R (R Z5164 u43 43) u84 84) u107 107) u127 127),Z1038,Z1038⟩,⟨Z2067,(R (R (R Z5806 u43 43) u107 107) u127 127),Z2067,Z2067⟩,⟨Z3335,Z6918,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),(R Z4733 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1391 91),(R Z5350 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2463,Z6118,Z2463,Z2463⟩,⟨Z3595,(R Z7080 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u44 Z555 44),(R Z4863 u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2679 56),(R (R Z6452 u24 24) u88 88),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3860,(R (R Z7309 u24 24) u88 88),Z3860,Z3860⟩⟩,⟨⟨(R u71 Z742 71),(R Z5016 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1865 u108 108),(R Z5710 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6725,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4154 u43 43) u84 84) u107 107),(R (R (R (R Z7696 u24 24) u28 28) u55 55) u88 88),(R (R (R Z4154 u43 43) u84 84) u107 107),(R (R (R Z4154 u43 43) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4553 u43 43) u106 106) u107 107),Z162,Z162⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5198 u90 90) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2161 u46 46),(R (R Z5834 u117 117) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3388,(R (R Z6948 u24 24) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z343 7),(R Z4755 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1481,(R (R (R (R Z5373 u43 43) u90 90) u106 106) u107 107),Z1481,Z1481⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7152,Z3647,Z3647⟩⟩,⟨⟨Z605,Z4883,Z605,Z605⟩,⟨Z1751,(R (R Z5616 u106 106) u127 127),Z1751,Z1751⟩,⟨(R (R Z2741 u54 54) u55 55),(R (R Z6508 u24 24) u88 88),(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,⟨Z3884,(R Z7417 u80 80),Z3884,Z3884⟩⟩,⟨⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),(R Z5734 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3102,(R Z6764 u80 80),Z3102,Z3102⟩,⟨(R Z4215 u106 106),(R (R Z7753 u28 28) u55 55),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4288 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R Z5105 u84 84) u106 106),Z887,Z887⟩,⟨Z1975,(R Z5766 u106 106),Z1975,Z1975⟩,⟨(R u126 Z3201 126),(R (R Z6832 u24 24) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z247,(R (R (R Z4619 u43 43) u107 107) u127 127),Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5273 u106 106) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R (R Z5986 u24 24) u88 88),Z2332,Z2332⟩,⟨Z3471,Z7022,Z3471,Z3471⟩⟩,⟨⟨Z452,(R (R Z4795 u90 90) u117 117),Z452,Z452⟩,⟨Z1562,(R (R Z5399 u90 90) u117 117),Z1562,Z1562⟩,⟨Z2613,(R Z6304 u80 80),Z2613,Z2613⟩,⟨Z3754,(R Z7199 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨Z1819,(R (R Z5654 u43 43) u107 107),Z1819,Z1819⟩,⟨(R u57 Z2936 57),(R Z6562 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4026,(R (R Z7513 u24 24) u88 88),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R (R (R Z5148 u43 43) u84 84) u106 106) u107 107),Z973,Z973⟩,⟨(R u71 Z2021 71),(R (R Z5791 u43 43) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z6876,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z297,(R Z4691 u127 127),Z297,Z297⟩,⟨(R u91 Z1369 91),(R Z5297 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2423 u43 43),Z6076,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3533,Z7061,Z3533,Z3533⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4848 u127 127),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1655 u80 80),(R (R (R Z5542 u43 43) u106 106) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2664,(R (R Z6359 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3823,(R Z7254 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z704 u80 80),(R Z4981 u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1837,Z5680,Z1837,Z1837⟩,⟨(R u121 Z2954 121),Z6678,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4091,(R (R (R Z7587 u24 24) u55 55) u88 88),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R Z5170 u84 84),Z1054,Z1054⟩,⟨(R Z2077 u120 120),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),Z4739,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1427 91),(R Z5355 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2488,(R (R Z6128 u24 24) u88 88),Z2488,Z2488⟩,⟨Z3615,(R (R (R Z7118 u24 24) u28 28) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4868 u43 43) u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2685 56),Z6476,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3866,Z7326,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5021 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1869 u108 108),(R (R Z5716 u106 106) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6734,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4170 u84 84),(R (R Z7705 u24 24) u88 88),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z182,(R Z4567 u106 106),Z182,Z182⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨(R u44 Z2256 44),Z5845,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3422,Z6965,Z3422,Z3422⟩⟩,⟨⟨Z387,(R Z4762 u84 84),Z387,Z387⟩,⟨Z1495,(R (R Z5377 u90 90) u106 106),Z1495,Z1495⟩,⟨Z2576,Z6202,Z2576,Z2576⟩,⟨Z3674,Z7158,Z3674,Z3674⟩⟩,⟨⟨Z620,(R Z4893 u127 127),Z620,Z620⟩,⟨(R Z1760 u106 106),(R (R Z5620 u43 43) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2816 126),(R (R Z6515 u24 24) u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3976,(R (R (R (R Z7443 u24 24) u55 55) u80 80) u88 88),Z3976,Z3976⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5053 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5742 u127 127),Z1937,Z1937⟩,⟨(R Z3120 u108 108),(R Z6788 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z4231,Z7782,Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4260 u90 90),Z7809,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R (R (R Z5753 u43 43) u106 106) u107 107),Z1951,Z1951⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4594 u43 43) u107 107),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1125 u88 88),Z5239,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u44 Z2261 44),(R Z5856 u127 127),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3430,Z6979,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),Z4776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5383 u43 43) u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2586 u54 54),Z6226,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3710,(R Z7171 u55 55),Z3710,Z3710⟩⟩,⟨⟨Z631,(R (R Z4911 u84 84) u106 106),Z631,Z631⟩,⟨Z1788,Z5626,Z1788,Z1788⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6527 u24 24) u88 88),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z3986 u90 90),(R Z7465 u80 80),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4307 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z5119 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5774 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3206 126),(R (R (R Z6838 u24 24) u55 55) u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z271,Z4654,Z271,Z271⟩,⟨(R u57 Z1244 57),(R (R Z5279 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2344,Z6002,Z2344,Z2344⟩,⟨Z3503,Z7039,Z3503,Z3503⟩⟩,⟨⟨Z462,(R (R Z4829 u43 43) u107 107),Z462,Z462⟩,⟨(R u91 Z1584 91),(R Z5406 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2649,(R Z6320 u80 80),Z2649,Z2649⟩,⟨Z3776,Z7231,Z3776,Z3776⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4944 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1825,(R Z5665 u106 106),Z1825,Z1825⟩,⟨(R u57 Z2942 57),Z6602,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4058 u90 90),(R (R Z7520 u24 24) u88 88),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4414,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R (R Z5156 u84 84) u106 106) u127 127),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u56 Z2044 56),(R (R Z5797 u43 43) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3322,(R Z6891 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),(R Z4707 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1376 91),(R (R Z5309 u117 117) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6094,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3568,(R Z7070 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z541 u107 107),Z4854,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5552 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z6392,Z2670,Z2670⟩,⟨Z3830,(R Z7295 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4993 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1850,(R Z5692 u127 127),Z1850,Z1850⟩,⟨(R u121 Z2959 121),(R Z6708 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4116,Z7671,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4523,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5182 u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2082 u120 120),(R Z5819 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,(R Z6934 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z333 71),Z4745,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1464,(R (R Z5363 u90 90) u106 106),Z1464,Z1464⟩,⟨(R (R Z2506 u80 80) u108 108),Z6158,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3620,(R (R Z7126 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4874 u43 43) u107 107),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1726,(R (R Z5599 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2706,(R (R Z6498 u24 24) u88 88),Z2706,Z2706⟩,⟨Z3876,Z7365,Z3876,Z3876⟩⟩,⟨⟨Z774,Z5029,Z774,Z774⟩,⟨Z1893,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z6741,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4186 u84 84) u127 127),(R (R (R Z7717 u24 24) u55 55) u88 88),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4274 u90 90) u106 106),Z7824,(R u1 Z15 1)⟩,⟨Z876,(R (R Z5075 u84 84) u90 90),Z876,Z876⟩,⟨Z1961,(R (R (R (R Z5757 u43 43) u106 106) u107 107) u117 117),Z1961,Z1961⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4602 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨Z2295,(R (R Z5865 u117 117) u127 127),Z2295,Z2295⟩,⟨Z3449,(R (R Z6987 u24 24) u88 88),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z424 65),(R Z4783 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5388 u43 43) u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2602,Z6268,Z2602,Z2602⟩,⟨Z3725,(R Z7178 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z646,(R Z4916 u84 84),Z646,Z646⟩,⟨Z1797,Z5632,Z1797,Z1797⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R (R Z6532 u24 24) u55 55) u88 88),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩,⟨Z3996,(R (R Z7473 u55 55) u80 80),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5129 u43 43) u84 84) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2007 71),(R (R Z5779 u106 106) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3210 126),(R (R Z6847 u28 28) u55 55),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5284 u43 43) u107 107) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2382 126),Z6031,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,Z7048,Z3512,Z3512⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4837 u127 127),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1603 u127 127),(R (R Z5417 u90 90) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2656,(R Z6330 u80 80),Z2656,Z2656⟩,⟨Z3799,(R (R Z7241 u24 24) u88 88),Z3799,Z3799⟩⟩,⟨⟨Z686,(R (R Z4948 u90 90) u117 117),Z686,Z686⟩,⟨(R u44 Z1829 44),(R (R Z5672 u43 43) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4071,(R (R Z7567 u24 24) u88 88),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4433 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R (R Z5160 u43 43) u84 84) u107 107),Z1030,Z1030⟩,⟨Z2057,(R (R Z5802 u43 43) u107 107),Z2057,Z2057⟩,⟨Z3327,(R (R Z6906 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4719 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1388 91),(R (R (R Z5343 u43 43) u90 90) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2454,(R Z6111 u80 80),Z2454,Z2454⟩,⟨Z3591,(R Z7076 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u44 Z550 44),(R Z4860 u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,Z6428,Z2675,Z2675⟩,⟨Z3854,(R Z7300 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5012 u43 43) u106 106) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1857,(R (R Z5704 u117 117) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2963 121),Z6718,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4142 u84 84),(R (R (R Z7692 u24 24) u28 28) u88 88),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z6940 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R Z4750 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u30 30),(R Z5367 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),(R Z6174 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7135 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4878,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1741,(R (R (R Z5608 u43 43) u106 106) u107 107),Z1741,Z1741⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6504 u24 24) u88 88),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3880,(R Z7411 u80 80),Z3880,Z3880⟩⟩,⟨⟨Z780,Z5034,Z780,Z780⟩,⟨(R Z1920 u117 117),(R Z5728 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3071,(R Z6754 u28 28),Z3071,Z3071⟩,⟨Z4200,(R (R (R Z7726 u24 24) u55 55) u88 88),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4280 u43 43) u90 90) u107 107),Z7840,(R u65 Z19 65)⟩,⟨Z880,(R (R Z5082 u84 84) u90 90),Z880,Z880⟩,⟨Z1972,(R Z5762 u106 106),Z1972,Z1972⟩,⟨(R u126 Z3198 126),(R (R (R Z6829 u24 24) u28 28) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4615 u43 43) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5269 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2319 u46 46),Z5958,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3458,Z7016,Z3458,Z3458⟩⟩,⟨⟨Z436,(R Z4792 u90 90),Z436,Z436⟩,⟨Z1555,(R (R Z5393 u90 90) u117 117),Z1555,Z1555⟩,⟨Z2610,(R Z6292 u55 55),Z2610,Z2610⟩,⟨Z3738,(R (R Z7192 u28 28) u80 80),Z3738,Z3738⟩⟩,⟨⟨Z651,Z4924,Z651,Z651⟩,⟨(R Z1816 u107 107),Z5645,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6550 u28 28),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,⟨(R Z4012 u106 106),(R Z7491 u28 28),(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩,⟨⟨⟨Z35,(R Z4383 u106 106),Z35,Z35⟩,⟨(R u91 Z958 91),(R Z5140 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2016 71),(R (R Z5788 u106 106) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3234 u64 64),Z6864,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z294,(R Z4678 u117 117),Z294,Z294⟩,⟨(R (R Z1311 u28 28) u30 30),Z5290,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2394 126),(R (R Z6058 u24 24) u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z7055,Z3527,Z3527⟩⟩,⟨⟨Z493,Z4841,Z493,Z493⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5523 u43 43) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z6340 u80 80),Z2661,Z2661⟩,⟨Z3806,(R (R Z7246 u24 24) u88 88),Z3806,Z3806⟩⟩,⟨⟨(R Z701 u80 80),Z4968,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1834,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1834,Z1834⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4084 u106 106),(R (R Z7581 u24 24) u88 88),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R Z5165 u84 84),Z1041,Z1041⟩,⟨Z2069,(R (R (R Z5807 u43 43) u107 107) u117 117),Z2069,Z2069⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z325 71),Z4734,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1392 91),(R Z5352 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2472 44),Z6120,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3596,(R (R Z7084 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z557,(R (R Z4864 u106 106) u117 117),Z557,Z557⟩,⟨(R u65 Z1700 65),(R Z5565 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,Z6460,Z2681,Z2681⟩,⟨Z3861,Z7320,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5017 u106 106) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u108 108),(R Z5712 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6731,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4156 u43 43) u84 84) u107 107),(R (R Z7698 u24 24) u88 88),(R (R (R Z4156 u43 43) u84 84) u107 107),(R (R (R Z4156 u43 43) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4554 u43 43) u106 106) u107 107),Z163,Z163⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z5199 u43 43) u90 90) u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u44 Z2253 44),(R Z5837 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3390,Z6959,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4758 u84 84) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R (R Z5374 u90 90) u106 106),Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7153,Z3651,Z3651⟩⟩,⟨⟨Z609,Z4884,Z609,Z609⟩,⟨Z1754,(R (R Z5617 u43 43) u107 107),Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u55 55),(R (R Z6510 u24 24) u88 88),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,⟨Z3885,(R (R (R Z7436 u24 24) u80 80) u88 88),Z3885,Z3885⟩⟩,⟨⟨(R u1 Z823 1),Z5045,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨Z3115,(R (R Z6768 u24 24) u88 88),Z3115,Z3115⟩,⟨(R (R Z4219 u43 43) u107 107),(R Z7761 u28 28),(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4291 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5107 u84 84),Z897,Z897⟩,⟨Z1976,(R Z5769 u106 106),Z1976,Z1976⟩,⟨(R u126 Z3202 126),(R (R Z6833 u24 24) u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z267,Z4622,Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5275 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,(R (R Z5988 u24 24) u88 88),Z2334,Z2334⟩,⟨Z3472,Z7024,Z3472,Z3472⟩⟩,⟨⟨Z453,(R Z4797 u90 90),Z453,Z453⟩,⟨(R Z1579 u27 27),(R Z5401 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2623,(R (R (R Z6306 u24 24) u80 80) u88 88),Z2623,Z2623⟩,⟨Z3756,(R Z7200 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨(R u44 Z1820 44),Z5655,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2938 57),Z6576,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4042,(R (R Z7514 u24 24) u88 88),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4391,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R Z5149 u84 84) u106 106),Z974,Z974⟩,⟨(R u71 Z2022 71),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),Z6887,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z298,(R Z4695 u117 117),Z298,Z298⟩,⟨(R u91 Z1370 91),Z5301,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2429,Z6080,Z2429,Z2429⟩,⟨Z3534,Z7063,Z3534,Z3534⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4849 u106 106),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5543 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2665,(R (R Z6360 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3826,Z7258,Z3826,Z3826⟩⟩,⟨⟨Z705,(R (R Z4982 u43 43) u107 107),Z705,Z705⟩,⟨(R u44 Z1838 44),(R Z5683 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2955 121),Z6680,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4095,(R Z7595 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z88,(R Z4474 u106 106),Z88,Z88⟩,⟨Z1060,(R (R Z5174 u84 84) u117 117),Z1060,Z1060⟩,⟨Z2078,(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),Z2078,Z2078⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R Z4741 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1430 91),(R Z5356 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6142,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3616,(R (R Z7119 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z574,(R (R Z4869 u43 43) u107 107),Z574,Z574⟩,⟨Z1706,(R (R Z5583 u117 117) u127 127),Z1706,Z1706⟩,⟨Z2690,Z6484,Z2690,Z2690⟩,⟨Z3868,Z7338,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5023 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1870 u108 108),(R (R Z5717 u43 43) u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6735,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4174 u84 84) u117 117),(R (R (R Z7711 u24 24) u55 55) u88 88),(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z185,(R Z4571 u106 106),Z185,Z185⟩,⟨Z1119,(R (R Z5207 u90 90) u127 127),Z1119,Z1119⟩,⟨(R u44 Z2257 44),(R Z5848 u117 117),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3424,(R (R Z6971 u24 24) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),(R Z4768 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1496,Z1496⟩,⟨(R Z2581 u54 54),Z6208,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3675,(R Z7162 u55 55),Z3675,Z3675⟩⟩,⟨⟨Z621,(R Z4897 u127 127),Z621,Z621⟩,⟨(R Z1762 u106 106),(R (R (R Z5621 u43 43) u107 107) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2818 126),(R (R Z6516 u24 24) u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3978 u84 84),(R (R Z7446 u28 28) u80 80),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5056 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5745,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3121 u108 108),(R Z6790 u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨Z4236,Z7788,Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4263 u90 90),Z7810,(R u1 Z7 1)⟩,⟨Z859,(R Z5067 u84 84),Z859,Z859⟩,⟨Z1954,(R (R (R Z5754 u43 43) u106 106) u107 107),Z1954,Z1954⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6799,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4595 u43 43) u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1126 u88 88),Z5240,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u44 Z2262 44),(R Z5858 u117 117),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3441,(R Z6981 u55 55),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),Z4777,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5384 u43 43) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2590,(R Z6236 u80 80),Z2590,Z2590⟩,⟨Z3712,(R Z7172 u55 55),Z3712,Z3712⟩⟩,⟨⟨Z632,(R (R (R Z4912 u43 43) u84 84) u107 107),Z632,Z632⟩,⟨(R Z1789 u43 43),Z5627,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6528 u24 24) u88 88),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3988 u90 90),(R Z7466 u80 80),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4308 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5120 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5775 u106 106) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3207 126),(R Z6840 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,Z4656,Z287,Z287⟩,⟨(R u57 Z1245 57),(R (R Z5280 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨Z3505,(R (R Z7042 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z464,Z4830,Z464,Z464⟩,⟨(R u91 Z1585 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,(R Z6322 u80 80),Z2651,Z2651⟩,⟨Z3778,(R (R (R Z7238 u24 24) u28 28) u88 88),Z3778,Z3778⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4945 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u44 Z1826 44),(R (R Z5668 u106 106) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2943 57),Z6610,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4060 u90 90),(R (R (R Z7521 u24 24) u55 55) u88 88),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4416,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z993 u24 24),(R (R (R Z5157 u43 43) u84 84) u107 107),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u56 Z2046 56),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),(R Z4714 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1381 91),(R Z5312 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2451 u127 127),Z6102,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3569,(R (R (R Z7071 u24 24) u80 80) u88 88),Z3569,Z3569⟩⟩,⟨⟨Z546,(R Z4855 u117 117),Z546,Z546⟩,⟨(R u1 Z1666 1),(R (R Z5554 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2671 56),Z6394,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3831,(R (R (R Z7296 u24 24) u80 80) u88 88),Z3831,Z3831⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5003 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1851,Z5696,Z1851,Z1851⟩,⟨(R u121 Z2960 121),(R Z6712 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4119 u127 127),Z7673,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4527,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5185 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨Z3375,(R (R (R Z6935 u24 24) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z334,Z4746,Z334,Z334⟩,⟨(R Z1469 u30 30),(R (R (R Z5364 u43 43) u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6162,Z2507,Z2507⟩,⟨Z3632,(R (R (R Z7127 u24 24) u55 55) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z4875 u43 43) u107 107) u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1729,Z5600,Z1729,Z1729⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6500 u24 24) u88 88),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3877,Z7381,Z3877,Z3877⟩⟩,⟨⟨Z777,Z5030,Z777,Z777⟩,⟨Z1899,(R (R Z5723 u43 43) u107 107),Z1899,Z1899⟩,⟨(R u121 Z3046 121),Z6746,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4190 u90 90),(R (R Z7718 u24 24) u88 88),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4275 u90 90) u106 106),Z7825,(R u1 Z16 1)⟩,⟨Z877,(R (R (R Z5078 u84 84) u90 90) u106 106),Z877,Z877⟩,⟨Z1962,(R (R (R Z5759 u43 43) u106 106) u107 107),Z1962,Z1962⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6817 u55 55),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4606 u43 43) u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5249 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,(R Z5868 u127 127),Z2310,Z2310⟩,⟨Z3451,(R Z6995 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4789 u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5389 u43 43) u90 90) u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2605,Z6269,Z2605,Z2605⟩,⟨Z3732,Z7179,Z3732,Z3732⟩⟩,⟨⟨Z647,(R (R Z4917 u84 84) u117 117),Z647,Z647⟩,⟨(R Z1813 u107 107),(R Z5634 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R Z6538 u28 28),(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64)⟩,⟨Z4000,(R (R Z7482 u55 55) u80 80),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5132 u84 84),Z940,Z940⟩,⟨(R u71 Z2010 71),(R (R Z5782 u106 106) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3230,Z6856,Z3230,Z3230⟩⟩,⟨⟨Z291,(R Z4670 u127 127),Z291,Z291⟩,⟨(R u121 Z1279 121),Z5285,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),(R Z6044 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z7051,Z3515,Z3515⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4838,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1606,(R (R Z5512 u43 43) u107 107),Z1606,Z1606⟩,⟨Z2657,(R Z6332 u80 80),Z2657,Z2657⟩,⟨Z3801,(R (R Z7242 u24 24) u88 88),Z3801,Z3801⟩⟩,⟨⟨Z695,(R Z4950 u90 90),Z695,Z695⟩,⟨Z1831,(R (R Z5673 u43 43) u107 107),Z1831,Z1831⟩,⟨(R u57 Z2947 57),Z6644,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4072,(R (R (R Z7578 u24 24) u28 28) u88 88),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4434 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R (R (R (R Z5161 u43 43) u84 84) u107 107) u117 117),Z1032,Z1032⟩,⟨Z2058,(R (R (R Z5803 u43 43) u107 107) u117 117),Z2058,Z2058⟩,⟨Z3328,(R Z6907 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z321 71),(R Z4730 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1389 91),(R Z5344 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2459 44),(R Z6112 u80 80),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3593,(R Z7077 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z551,(R Z4861 u106 106),Z551,Z551⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2677 56),Z6440,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3858,(R Z7302 u80 80),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z723 7),(R Z5013 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1860,(R (R (R Z5708 u43 43) u106 106) u107 107),Z1860,Z1860⟩,⟨(R u121 Z2964 121),(R (R Z6720 u24 24) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4147 u84 84),(R (R (R Z7694 u24 24) u28 28) u88 88),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5192 u84 84) u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5828 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3385,(R Z6941 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R Z4751 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1475,(R Z5371 u90 90),Z1475,Z1475⟩,⟨(R u121 Z2535 121),(R Z6176 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7144 u55 55),Z3644,Z3644⟩⟩,⟨⟨Z599,(R Z4879 u117 117),Z599,Z599⟩,⟨Z1744,(R (R Z5613 u106 106) u117 117),Z1744,Z1744⟩,⟨Z2738,(R (R Z6506 u24 24) u88 88),Z2738,Z2738⟩,⟨Z3881,(R (R (R Z7412 u24 24) u80 80) u88 88),Z3881,Z3881⟩⟩,⟨⟨Z811,Z5036,Z811,Z811⟩,⟨(R Z1921 u117 117),Z5730,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u44 Z3079 44),Z6757,(R u44 Z3079 44),(R u44 Z3079 44)⟩,⟨Z4211,(R (R (R Z7732 u24 24) u55 55) u88 88),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4283 u90 90),(R Z7842 u55 55),(R u65 Z20 65)⟩,⟨Z881,(R (R Z5086 u84 84) u90 90),Z881,Z881⟩,⟨Z1973,(R Z5763 u106 106),Z1973,Z1973⟩,⟨(R u126 Z3199 126),(R (R Z6830 u24 24) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4616 u43 43) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5271 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2320 u46 46),(R Z5970 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3469,Z7020,Z3469,Z3469⟩⟩,⟨⟨Z440,(R Z4793 u90 90),Z440,Z440⟩,⟨Z1556,(R Z5395 u90 90),Z1556,Z1556⟩,⟨Z2611,(R Z6294 u80 80),Z2611,Z2611⟩,⟨Z3739,(R Z7193 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z652,(R Z4927 u106 106),Z652,Z652⟩,⟨(R Z1817 u107 107),(R (R Z5649 u117 117) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2933 57),(R Z6552 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4014 u43 43) u107 107),(R (R Z7501 u24 24) u88 88),(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4387 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z961 91),(R Z5146 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2018 71),(R (R Z5789 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3235 u55 55) u64 64),Z6867,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z295,(R Z4679 u117 117),Z295,Z295⟩,⟨(R Z1312 u28 28),(R Z5294 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,(R (R Z6060 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3530,Z7056,Z3530,Z3530⟩⟩,⟨⟨(R Z514 u27 27),Z4842,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1633,Z5534,Z1633,Z1633⟩,⟨Z2662,(R Z6342 u80 80),Z2662,Z2662⟩,⟨Z3808,(R (R (R Z7247 u24 24) u55 55) u88 88),Z3808,Z3808⟩⟩,⟨⟨(R Z702 u80 80),Z4971,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 Z1835 44),(R (R Z5678 u43 43) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2952 121),Z6664,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4087 u43 43) u107 107),(R (R Z7583 u24 24) u88 88),(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5166 u84 84),Z1044,Z1044⟩,⟨Z2071,(R (R Z5809 u43 43) u107 107),Z2071,Z2071⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z326 71),(R Z4735 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1393 91),(R (R Z5353 u90 90) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6126 u24 24) u88 88),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3606,(R (R Z7096 u24 24) u88 88),Z3606,Z3606⟩⟩,⟨⟨(R u44 Z559 44),(R Z4866 u106 106),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2683 56),Z6468,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3862,(R (R Z7321 u24 24) u88 88),Z3862,Z3862⟩⟩,⟨⟨(R u71 Z746 71),(R Z5019 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1867,(R (R Z5713 u106 106) u117 117),Z1867,Z1867⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6732,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4163 u84 84),(R (R Z7700 u24 24) u88 88),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4555 u43 43) u106 106) u107 107),Z164,Z164⟩,⟨Z1108,(R Z5201 u90 90),Z1108,Z1108⟩,⟨(R u44 Z2254 44),(R Z5839 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3413,(R (R Z6960 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4759 u43 43) u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,(R (R Z5375 u90 90) u106 106),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R (R Z6190 u24 24) u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7156,Z3670,Z3670⟩⟩,⟨⟨Z615,(R Z4888 u127 127),Z615,Z615⟩,⟨Z1757,(R (R Z5618 u43 43) u107 107),Z1757,Z1757⟩,⟨(R Z2744 u54 54),(R (R Z6512 u24 24) u88 88),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3886,(R (R (R Z7437 u24 24) u80 80) u88 88),Z3886,Z3886⟩⟩,⟨⟨(R u65 Z840 65),(R Z5046 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z5737 u127 127),Z1925,Z1925⟩,⟨(R Z3118 u108 108),(R (R (R Z6782 u24 24) u80 80) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z4226,(R (R Z7762 u28 28) u55 55),Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,(R Z5113 u84 84),Z909,Z909⟩,⟨Z1977,(R (R Z5770 u106 106) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3203 126),(R (R Z6834 u24 24) u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z268,Z4623,Z268,Z268⟩,⟨(R u71 Z1175 71),(R (R Z5276 u106 106) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,(R Z5992 u28 28),Z2336,Z2336⟩,⟨Z3495,Z7025,Z3495,Z3495⟩⟩,⟨⟨Z456,(R (R Z4798 u90 90) u127 127),Z456,Z456⟩,⟨(R u91 Z1580 91),(R (R Z5402 u90 90) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2643,(R (R (R Z6308 u24 24) u80 80) u88 88),Z2643,Z2643⟩,⟨Z3759,(R (R Z7204 u24 24) u88 88),Z3759,Z3759⟩⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4046 u127 127),(R (R Z7515 u24 24) u88 88),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4407 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5150 u84 84) u106 106),Z980,Z980⟩,⟨(R u71 Z2023 71),(R (R Z5794 u43 43) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6888,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4702,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u91 Z1372 91),(R Z5302 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2431,Z6083,Z2431,Z2431⟩,⟨Z3563,(R Z7067 u55 55),Z3563,Z3563⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4851,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5546 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2666,(R Z6362 u28 28),Z2666,Z2666⟩,⟨Z3827,Z7270,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1845,Z5685,Z1845,Z1845⟩,⟨(R u121 Z2956 121),Z6682,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4099,(R (R Z7634 u24 24) u88 88),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4478 u43 43) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5176 u84 84),Z1070,Z1070⟩,⟨(R Z2079 u120 120),(R (R (R Z5816 u43 43) u107 107) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4742 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6144,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3617,(R (R Z7120 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨Z575,(R (R Z4870 u43 43) u107 107),Z575,Z575⟩,⟨Z1712,(R Z5586 u127 127),Z1712,Z1712⟩,⟨Z2694,(R (R (R Z6494 u24 24) u28 28) u88 88),Z2694,Z2694⟩,⟨Z3873,Z7341,Z3873,Z3873⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5024 u43 43) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,(R (R Z5718 u43 43) u107 107),Z1871,Z1871⟩,⟨Z3018,(R (R Z6737 u24 24) u88 88),Z3018,Z3018⟩,⟨(R (R Z4175 u84 84) u117 117),(R (R Z7713 u24 24) u88 88),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4575 u106 106) u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1121,Z5227,Z1121,Z1121⟩,⟨(R u44 Z2258 44),(R (R Z5849 u117 117) u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3425,(R Z6972 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z4771,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1497,(R (R Z5380 u90 90) u106 106),Z1497,Z1497⟩,⟨(R Z2582 u54 54),Z6212,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3677,Z7164,Z3677,Z3677⟩⟩,⟨⟨Z623,(R Z4904 u84 84),Z623,Z623⟩,⟨(R Z1763 u106 106),(R (R Z5623 u43 43) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6522 u24 24) u88 88),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z3979 u84 84),(R Z7456 u80 80),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5060 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5748 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3123 u108 108),(R Z6791 u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨(R Z4239 u117 117),Z7798,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25328 ok25328)
