import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28096 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769020981276) (lf 90117) (lf 90117)) (node (lf 1409195) (lf 9150548929844295155764) (lf 1409195) (lf 1409195)) (node (lf 103367511432038939215151174) (lf 1080981565830152278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 7305658325498614562824) (lf 3178761) (lf 3178761))) (node (node (lf 112161729912964) (lf 864791195288076342) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638307581975) (lf 1035933474257109050) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 8191120057635816423436) (lf 3227973) (lf 3227973))) (node (node (lf 188425) (lf 7527082324569524437036) (lf 188425) (lf 188425)) (node (lf 4362575905) (lf 954868682575216704) (lf 4362575905) (lf 4362575905)) (node (lf 136355549880550) (lf 137998776008726) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457393) (lf 936839987327270950) (lf 3457393) (lf 3457393))) (node (node (lf 2617548835) (lf 1008900882987483180) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 15033253984) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 138003608223792) (lf 2056371) (lf 2056371)) (lf 819211))) (node (node (node (lf 1597603) (lf 10470015004) (lf 1597603) (lf 1597603)) (node (lf 95119165653132) (lf 98964503035956) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332287348821) (lf 126452293746778) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 8191210127429340741640) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 1008911880922333248) (lf 5436088337) (lf 5436088337)) (node (lf 532535) (lf 963886874261880890) (lf 532535) (lf 532535)) (node (lf 7181475939) (lf 1130525561388253192) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 8560054943508725055508) (lf 3244369) (lf 3244369))) (node (node (lf 85231410240267290920763402) (lf 864785690750566444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 105560230625344) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 1130517866014703642) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 8781532989073698357310) (lf 3391869) (lf 3391869))) (node (node (lf 55528894275619) (lf 819754095341912116) (lf 55528894275619) (lf 55528894275619)) (node (lf 1958091) (lf 16107159664) (lf 1958091) (lf 1958091)) (node (lf 8523800679) (lf 1130534361642156102) (lf 8523800679) (lf 8523800679)) (lf 123153758814219))) (node (node (node (lf 10000375941) (lf 1035913684658733084) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672337) (lf 105565330604086) (lf 62125695672337) (lf 62125695672337)) (node (lf 1117015867454570708) (lf 126450951569508) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 1008918477992099916) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1117015860944044090) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 56631493189671) (lf 1130507969470382092) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 936831191234248726) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 864785692495446060) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924366530) (lf 123158993305676) (lf 116561924366530) (lf 116561924366530)) (node (lf 1657386792662138960) (lf 1130494776941264932) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 94569274638343) (lf 8781695128555888640080) (lf 94569274638343) (lf 94569274638343))) (node (node (lf 810742502202318980) (lf 112162266251316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 136905574121688) (lf 6272523563778688778248) (lf 136905574121688) (lf 136905574121688)) (lf 92369446748188))) (node (node (node (lf 11275411588) (lf 1080958479844114476) (lf 11275411588) (lf 11275411588)) (node (lf 1482805) (lf 12214845494) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 1117024657037197418) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7453160222693544607756) (lf 3424565) (lf 3424565))) (node (node (lf 954862087049461892) (lf 123156577419360) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956063) (lf 116561118134336) (lf 69823350956063) (lf 69823350956063)) (node (lf 9076870068535266394278) (lf 1130507970007253012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 7453250302382673575962) (lf 3457383) (lf 3457383))) (node (node (lf 6375596059) (lf 11543756844) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 14362034262) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 1130531060959739942) (lf 1007715) (lf 1007715)) (lf 12080021515)) (node (node (lf 128104447385737) (lf 9150503893848021368884) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307530437) (lf 117654455795798) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529086) (lf 6272568599774962565128) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 8486313007608072929308)))) (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (node (lf 26941055131685) (lf 1035926877187555380) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 123152416637018) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 8781397851398063046664) (lf 3326217) (lf 3326217))) (node (node (lf 253969) (lf 1376314) (lf 253969) (lf 253969)) (node (lf 135802505322663) (lf 13690830906) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457315872) (lf 1130488177992351752) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 1044912086343614476) (lf 3260743) (lf 3260743))) (node (node (lf 270357) (lf 8264952087519248678956) (lf 270357) (lf 270357)) (node (lf 12953567392) (lf 9150548936441364922432) (lf 12953567392) (lf 12953567392)) (node (lf 61030076801099) (lf 1130517865746268182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 8191327237512327004198) (lf 3391859) (lf 3391859))) (node (node (lf 6644129827) (lf 9150620983040286703660) (lf 6644129827) (lf 6644129827)) (node (lf 8707854109071898132676) (lf 868452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056518695862450) (lf 1130512370872401982) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1032203))) (node (node (node (lf 1409359877) (lf 8855392004271011168284) (lf 1409359877) (lf 1409359877)) (node (lf 129753983254668) (lf 98964503085108) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510288983) (lf 131949851967578) (lf 6510288983) (lf 6510288983)) (node (lf 3326231) (lf 8191237149027105013768) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 105564391587904) (lf 1812127763) (lf 1812127763)) (node (lf 8120705077) (lf 1117009263874179130) (lf 8120705077) (lf 8120705077)) (node (lf 126459072495778) (lf 1103463281961631756) (lf 126459072495778) (lf 126459072495778)) (node (lf 3424597) (lf 8191327227616722354196) (lf 3424597) (lf 3424597))) (node (node (lf 1278107) (lf 963864884029112364) (lf 1278107) (lf 1278107)) (node (lf 15235342531) (lf 1035933474525855808) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 1130534358689366042) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506557) (lf 8191327250706466537534) (lf 3506557) (lf 3506557))) (node (node (lf 95119098552483) (lf 954862082686664756) (lf 95119098552483) (lf 95119098552483)) (node (lf 1071978771065159878) (lf 112158642487372) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575)) (lf 126450951569415))) (node (node (node (lf 13221666949) (lf 1080949680932519964) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491191824) (lf 8855301946572114755638) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909905995) (lf 131948912394340) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 5704687637) (lf 116559507701844) (lf 5704687637) (lf 5704687637)) (node (lf 4094124077) (lf 136347495727162) (lf 4094124077) (lf 4094124077)) (node (lf 65427854647335) (lf 1130525561656688652) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473761) (lf 8191210135125922136086) (lf 3473761) (lf 3473761))) (node (node (lf 121506840682645) (lf 864785693569187884) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 132507192107217) (lf 1130512369127571492) (lf 132507192107217) (lf 132507192107217)) (node (lf 11275157515) (lf 8781695136252470034526) (lf 11275157515) (lf 11275157515))) (node (node (lf 10847144912193109417990) (lf 123157382692916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107619411) (lf 1117009263874310228) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 7674476113383164837896) (lf 1007707) (lf 1007707)) (lf 774704904525938716))) (node (node (node (lf 614411) (lf 12080971828) (lf 614411) (lf 614411)) (node (lf 3557072917) (lf 963870384271835190) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701915) (lf 137998105485324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277113) (lf 6272586616372495335436) (lf 3277113) (lf 3277113))) (node (node (lf 84023517546408279781031942) (lf 11275157604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608856825886) (lf 126456722931776) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870067985174806694) (lf 1130517865612050452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 7969849211738563002400) (lf 3391851) (lf 3391851))) (node (node (lf 1318945) (lf 8486457131592242069548) (lf 1318945) (lf 1318945)) (node (lf 12175328519691929477130) (lf 14362165334) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 679987) (lf 1130507971483648042) (lf 679987) (lf 679987)) (lf 12214255623)) (node (node (lf 127554691580040) (lf 8265096207105371308084) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311307415701) (lf 1117010363385856086) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 7969669054559328321544) (lf 3187075) (lf 3187075)) (lf 810733703289798684)))) (node (node (node (node (lf 548883) (lf 9150449837458353291292) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 1008905279289163828) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 126450683117658) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 7969759126551875895304) (lf 3293453) (lf 3293453))) (node (node (lf 9961448981879765155846) (lf 11275157562) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1107989974220161190) (lf 15435874362) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890961569) (lf 1130496974085505032) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244363) (lf 5903633724897170210836) (lf 3244363) (lf 3244363))) (node (node (lf 729121) (lf 8855247897879028072492) (lf 729121) (lf 729121)) (node (lf 4765294659) (lf 105560230543424) (lf 4765294659) (lf 4765294659)) (node (lf 13355992209000575549514) (lf 1130493676758532122) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3408249) (lf 8781695107665167712298) (lf 3408249) (lf 3408249))) (node (node (lf 15235063971) (lf 94566456573996) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 15435907174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 1130531062570352702) (lf 958517) (lf 958517)) (lf 1008922871206674443))) (node (node (node (lf 2483134469) (lf 1008892085149630492) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 12214288438) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 1117015860944076896) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 8560262102494514708488) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 1376346) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 126450683035706) (lf 34638710399003) (lf 34638710399003)) (node (lf 13134604253569890156580) (lf 1130488178260787212) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490135) (lf 6272631657866327261206) (lf 3490135) (lf 3490135))) (node (node (lf 18143888236565) (lf 1035922479140782124) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1080969471202246720) (lf 1613893) (lf 1613893)) (node (lf 13503584176538450182190) (lf 137999447097376) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3408255) (lf 8191327254005001420868) (lf 3408255) (lf 3408255))) (node (node (lf 95119098552453) (lf 98962757861428) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513271052884082704) (lf 1117004866230616140) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16577781975) (lf 1130531064315183192) (lf 16577781975) (lf 16577781975)) (lf 774711505353801756))) (node (node (node (lf 319495) (lf 864785697729937452) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002698) (lf 131949851967588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522861) (lf 7969660049559096819724) (lf 3522861) (lf 3522861))) (node (node (lf 117110136283283) (lf 1008923975550238806) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 1117019159478976570) (lf 4362575901) (lf 4362575901)) (node (lf 128108608643239) (lf 1130491477332590612) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391845) (lf 7969885235038023893014) (lf 3391845) (lf 3391845))) (node (node (lf 990878240020267148) (lf 112161729380396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468229559387742214) (lf 14227816532) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 132507124990160) (lf 1130534359360454692) (lf 132507124990160) (lf 132507124990160)) (lf 918828887084204043)) (node (node (lf 127005875314855) (lf 131953475846196) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 5903624711100845686792) (lf 2056413) (lf 2056413)) (lf 9150359765465805717532))) (node (node (node (lf 81000833945388945089052676) (lf 98967321526324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 1116992771602710582) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701855) (lf 137999850315814) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244351) (lf 8560027917512914272268) (lf 3244351) (lf 3244351))) (node (node (lf 117659959222418) (lf 1080990365681320038) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564854) (lf 12885934144) (lf 1564854) (lf 1564854)) (node (lf 66528037642343) (lf 1130525562193559572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539307) (lf 8560199065293870940192) (lf 3539307) (lf 3539307))) (node (node (lf 6509830161) (lf 963864885371519020) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 15033172058) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1130525563669954602) (lf 2007267) (lf 2007267)) (lf 12885426187)) (node (node (lf 58827831894059) (lf 8855392017465150701620) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002017000365523092) (lf 8855446079352376918102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 7010483398720960593928) (lf 3252619) (lf 3252619)) (lf 819740902544556060)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 11068316686594672508940) (lf 1008905281033994292) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 9076770979996205891734) (lf 8456536154) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 972852292208689160) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 918839888374759488) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 112156226453562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714698912) (lf 1130512367248523272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457357) (lf 7969741118750436147220) (lf 3457357) (lf 3457357))) (node (node (lf 50031738724379) (lf 7084369473998944649260) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 1008911876761583680) (lf 5570617411) (lf 5570617411)) (node (lf 16175177933) (lf 1130507970409906202) (lf 16175177933) (lf 16175177933)) (node (lf 3506553) (lf 999917870841004080) (lf 3506553) (lf 3506553))) (node (node (lf 12013887651) (lf 7084369478396991160372) (lf 12013887651) (lf 12013887651)) (node (lf 1827025) (lf 16107044970) (lf 1827025) (lf 1827025)) (node (lf 2023543) (lf 1130514570432561222) (lf 2023543) (lf 2023543)) (lf 136347495645195))) (node (node (node (lf 9463472261) (lf 85770363502620) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 100062672142390) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930391) (lf 1080987063388291168) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 1376362) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 8456454202) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 1130493675819008012) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 8191102048734865047574) (lf 3473755) (lf 3473755))) (node (node (lf 18143888187405) (lf 94566456180780) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 1080969472141819968) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856913489) (lf 1130517866417356832) (lf 62129856913489) (lf 62129856913489)) (node (lf 774704900767711243) (lf 8191327257303536304202) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 810742502202319010) (lf 98964502691892) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 16174948557) (lf 8855401042256591503444) (lf 16174948557) (lf 16174948557)) (node (lf 13872496543863466164312) (lf 1130534363923857512) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 11275567132))) (node (node (node (lf 11275411588) (lf 94569275015212) (lf 11275411588) (lf 11275411588)) (node (lf 12148170915) (lf 12214632502) (lf 12148170915) (lf 12148170915)) (node (lf 15101305045) (lf 126452293779558) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 6051207673089068548108) (lf 3309873) (lf 3309873))) (node (node (lf 117110136283269) (lf 126455112319066) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 8456585274) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 1103475377126588436) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 8781623039076013375510) (lf 3539301) (lf 3539301))) (node (node (lf 4228128799) (lf 11543543852) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 14227947604) (lf 127008023044291) (lf 127008023044291)) (node (lf 958563) (lf 1130512369261789222) (lf 958563) (lf 958563)) (lf 1080958476085461003)) (node (node (lf 126456052375714) (lf 8265060178308352278580) (lf 126456052375714) (lf 126456052375714)) (node (lf 46734814781461) (lf 116556689129556) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975227967) (lf 5682272789415183171592) (lf 69826975227967) (lf 69826975227967)) (lf 7822230220953321111580))) (node (node (node (lf 112710479093893) (lf 98967321657396) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228309031) (lf 963875879145439290) (lf 4228309031) (lf 4228309031)) (node (lf 12913288357932669026334) (lf 138001997799494) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3408193) (lf 7231889365801174908940) (lf 3408193) (lf 3408193))) (node (node (lf 1543675913) (lf 11275321450) (lf 1543675913) (lf 1543675913)) (node (lf 4362592305) (lf 954868680830386240) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803303) (lf 1130491477466808342) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309935) (lf 1044925280483147812) (lf 3309935) (lf 3309935))) (node (node (lf 15033704604) (lf 94565114265644) (lf 15033704604) (lf 15033704604)) (node (lf 44535388872717) (lf 16107044954) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 138001460478000) (lf 2023635) (lf 2023635)) (lf 1080969471201902599)) (node (node (lf 90068884532267570048622602) (lf 8265105214304626065460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641470487) (lf 1117010363385938006) (lf 52232641470487) (lf 52232641470487)) (node (lf 3416479) (lf 738665108900970504) (lf 3416479) (lf 3416479)) (lf 85767947239452))))) (node (node (node (node (node (lf 155653) (lf 1080949679992553500) (lf 155653) (lf 155653)) (node (lf 11544125602) (lf 963869284760207412) (lf 11544125602) (lf 11544125602)) (node (lf 103367511432038939215151126) (lf 1080981566769725526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 112161730035853) (lf 12215189558) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642841255) (lf 105560230330426) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018385) (lf 1103463281693196296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 8560054939110678544396) (lf 3162439) (lf 3162439))) (node (node (lf 5972877321) (lf 7822230229749414133804) (lf 5972877321) (lf 5972877321)) (node (lf 4362477601) (lf 963875880085143616) (lf 4362477601) (lf 4362477601)) (node (lf 131957033582760) (lf 1130507970141470742) (lf 131957033582760) (lf 131957033582760)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 1116987273641754668) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323589) (lf 136354475212896) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 138004279394352) (lf 1859795) (lf 1859795)) (lf 15435874315))) (node (node (node (lf 106663500726404) (lf 954848889621086236) (lf 106663500726404) (lf 106663500726404)) (node (lf 129753983303844) (lf 8855473082258443518004) (lf 129753983303844) (lf 129753983303844)) (node (lf 66526426882133) (lf 131948912394330) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 8781505937789120135176) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 105564391374912) (lf 5436219409) (lf 5436219409)) (node (lf 8120705079) (lf 116554944118842) (lf 8120705079) (lf 8120705079)) (node (lf 7181492323) (lf 1130531058946473992) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 972858889278455828) (lf 3342673) (lf 3342673))) (node (node (lf 85232590831888008332066826) (lf 11543199788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1080969471202197568) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 1130522264061280282) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 8781541996272953114686) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 9150404814656219037748) (lf 55528894341157) (lf 55528894341157)) (node (lf 1827015) (lf 16644030584) (lf 1827015) (lf 1827015)) (node (lf 8523800663) (lf 1130517869235929162) (lf 8523800663) (lf 8523800663)) (lf 7114358795))) (node (node (node (lf 11074117765) (lf 1116978477548781596) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 7527136373262611120182) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354006221012) (lf 1080990361923141732) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326247) (lf 6272559594774731063308) (lf 3326247) (lf 3326247))) (node (node (lf 3557007381) (lf 963886879764824148) (lf 3557007381) (lf 3557007381)) (node (lf 94905178115550791936065562) (lf 126450683117626) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65428391780423) (lf 1130512367516958732) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375457) (lf 972859988790083606) (lf 3375457) (lf 3375457))) (node (node (lf 88521223397517) (lf 8265006130714777223212) (lf 88521223397517) (lf 88521223397517)) (node (lf 112163408068740) (lf 13691027532) (lf 112163408068740) (lf 112163408068740)) (node (lf 1657386792662138928) (lf 1130496975964553252) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 94569274638347) (lf 8560289168072744091736) (lf 94569274638347) (lf 94569274638347))) (node (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 630578717843881992) (lf 2056315) (lf 2056315)) (lf 7084324429206577840156))) (node (node (node (lf 106507) (lf 94569275310124) (lf 106507) (lf 106507)) (node (lf 3557187621) (lf 918834385582129206) (lf 3557187621) (lf 3557187621)) (node (lf 14832738461) (lf 131949851967594) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 7674521151578461880332) (lf 3473717) (lf 3473717))) (node (node (lf 954862087519248516) (lf 123156577468512) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823216705591) (lf 12885639232) (lf 69823216705591) (lf 69823216705591)) (node (lf 8781695141208057757862) (lf 1103490770289606676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309929) (lf 8781695098869074690074) (lf 3309929) (lf 3309929))) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 58829979607107) (lf 123159664394326) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 1130534359494672422) (lf 1007699) (lf 1007699)) (lf 918833285130780683)) (node (node (lf 92919873962120) (lf 918833288486420532) (lf 92919873962120) (lf 92919873962120)) (node (lf 119311307530389) (lf 1035945568885227606) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902398014) (lf 7010438362724686807048) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 810733701947621404)))) (node (node (node (node (lf 286731) (lf 864776896402423836) (lf 286731) (lf 286731)) (node (lf 33538393350187) (lf 98963160776756) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311441649815) (lf 1080987063388209242) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 765686706665242632) (lf 3178765) (lf 3178765))) (node (node (lf 253963) (lf 116559507521594) (lf 253963) (lf 253963)) (node (lf 135802505322647) (lf 14362001466) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457250336) (lf 1130491476527284232) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 8781505939988143390732) (lf 3293511) (lf 3293511))) (node (node (lf 172041) (lf 810742497637990444) (lf 172041) (lf 172041)) (node (lf 12953567392) (lf 1008911876090445888) (lf 12953567392) (lf 12953567392)) (node (lf 61030076801067) (lf 1130525562327777302) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473779) (lf 1044928579018031146) (lf 3473779) (lf 3473779))) (node (node (lf 11208532131) (lf 1035922480751755308) (lf 11208532131) (lf 11208532131)) (node (lf 8117504253868195217548) (lf 16107044964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 1130514569895690302) (lf 991349) (lf 991349)) (lf 112156897542155))) (node (node (node (lf 2483101701) (lf 954848891365916700) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 8120901719) (lf 136347898544218) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163))) (node (node (lf 3422773267) (lf 13691584588) (lf 3422773267) (lf 3422773267)) (node (lf 991285) (lf 117653784674362) (lf 991285) (lf 991285)) (node (lf 57731139018789) (lf 666609718919331852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 8781623037976501747732) (lf 3473749) (lf 3473749))) (node (node (lf 10470252690) (lf 94564040261676) (lf 10470252690) (lf 10470252690)) (node (lf 14161633475) (lf 8855473088855513284672) (lf 14161633475) (lf 14161633475)) (node (lf 13503521126143666995246) (lf 1130493677161185312) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3539325) (lf 8781623061066245931070) (lf 3539325) (lf 3539325))) (node (node (lf 99517145063587) (lf 963869282075623476) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712209) (lf 1035940071327170636) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791)) (lf 131948912394247))) (node (node (node (lf 13221798021) (lf 1116978477951549468) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333678096) (lf 9150449851752004452406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909905947) (lf 136347495776356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375405) (lf 7305577262904345001996) (lf 3375405) (lf 3375405))) (node (node (lf 46732801187861) (lf 1080980470076670036) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 8456536122) (lf 4094124061) (lf 4094124061)) (node (lf 108203214782563847118798918) (lf 1130534357749841932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490145) (lf 8781505945485701529622) (lf 3490145) (lf 3490145))) (node (node (lf 121506840682637) (lf 8855301941074556616748) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687883331) (lf 136353133035596) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192074449) (lf 1130514568150859812) (lf 132507192074449) (lf 132507192074449)) (lf 864785690750451719)) (node (node (lf 88859811120685952352403462) (lf 12080414772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839151123) (lf 116556689080404) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 7969624018563054534664) (lf 1007675) (lf 1007675)) (lf 8486276978811053899804))) (node (node (node (lf 1155085) (lf 918833291304992820) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 100064014581814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690034719) (lf 137999045009434) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 6272613637970259607564) (lf 3359035) (lf 3359035))) (node (node (lf 118209782145171) (lf 136350717116516) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608588390430) (lf 12885770304) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1908841) (lf 1103500665894404116) (lf 1908841) (lf 1908841)) (node (lf 3441003) (lf 8191210140623480274976) (lf 3441003) (lf 3441003))) (node (node (lf 4362346525) (lf 9150539918246993887276) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 131955757547606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111830139851395718072385586) (lf 1130512369530224682) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12214255627)) (node (node (lf 127554691563656) (lf 954862083760619572) (lf 127554691563656) (lf 127554691563656)) (node (lf 9003002018649834406084) (lf 117656200626262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 8559964864919107715080) (lf 3195139) (lf 3195139)) (lf 819740897981153308)))) (node (node (node (node (lf 548899) (lf 864776898818342940) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 8486511179185817124916) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798002144061571270) (lf 7114358874) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 8781415865796572561416) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 131952670539834) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161174) (lf 16107044922) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890896033) (lf 137997836484616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293515) (lf 6051207677487115059220) (lf 3293515) (lf 3293515))) (node (node (lf 729097) (lf 9150395803058917769260) (lf 729097) (lf 729097)) (node (lf 5033730115) (lf 105561572720704) (lf 5033730115) (lf 5033730115)) (node (lf 13355992209000575549482) (lf 1130494776270176282) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3424633) (lf 972881979022753840) (lf 3424633) (lf 3424633))) (node (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 131956831289446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053)) (lf 1008923970718318603))) (node (node (node (lf 4630618117) (lf 1008892085552283676) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 918834384642457654) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 123153758847072) (lf 8120967257) (lf 8120967257)) (node (lf 3522845) (lf 8781623031379431981064) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 15033761888) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 7114276922) (lf 33539064422427) (lf 33539064422427)) (node (lf 13134604255219358924836) (lf 720652914045222924) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3359067) (lf 738672805482364950) (lf 3359067) (lf 3359067))) (node (node (lf 18143888236557) (lf 94565114003500) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1116998268758081600) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175194343) (lf 1130507970812559392) (lf 16175194343) (lf 16175194343)) (node (lf 3441023) (lf 8560262135479863541828) (lf 3441023) (lf 3441023))) (node (node (lf 99517145063557) (lf 98963160514612) (lf 99517145063557) (lf 99517145063557)) (node (lf 12396716473473078755344) (lf 8265105231896812109908) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577781943) (lf 1130534362850115672) (lf 16577781943) (lf 16577781943)) (lf 810740302372831260))) (node (node (node (lf 581639) (lf 11544100908) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002650) (lf 136347898544228) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178801) (lf 8191020978444014092300) (lf 3178801) (lf 3178801))) (node (node (lf 99516339626117) (lf 117659019280470) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 126452293746746) (lf 4094074925) (lf 4094074925)) (node (lf 131407277777095) (lf 1130493676355878932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424613) (lf 7674755344256643710998) (lf 3424613) (lf 3424613))) (node (node (lf 990879889489035404) (lf 116559775957036) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504384708614) (lf 123159530176596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507124957392) (lf 1130496976098770982) (lf 132507124957392) (lf 132507124957392)) (lf 94564040146951)) (node (node (lf 127005875298467) (lf 136351522422836) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 1035944470984310868) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 6051198663690790535176) (lf 2007277) (lf 2007277)) (lf 774704906270769180))) (node (node (node (lf 81000834017446539126980612) (lf 1008905283852566580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098977826827436180) (lf 12885426234) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364451415) (lf 138000118751274) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 6272640659568023879692) (lf 3277119) (lf 3277119))) (node (node (lf 14362787991) (lf 126455112515686) (lf 14362787991) (lf 14362787991)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 1103509461987557396) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162479) (lf 8560262115688654241824) (lf 3162479) (lf 3162479))) (node (node (lf 6510092321) (lf 9150548925446248644652) (lf 6510092321) (lf 6510092321)) (node (lf 44535388921925) (lf 819290) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1130531061228175402) (lf 2007219) (lf 2007219)) (lf 105559156588555)) (node (node (lf 58827831861283) (lf 9150539922645040398388) (lf 58827831861283) (lf 58827831861283)) (node (lf 9003002018649834291348) (lf 9150593984532266614870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293443) (lf 7969714090555602108424) (lf 3293443) (lf 3293443)) (lf 864776894657544220)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 1035926877187637300) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798002144061472918) (lf 126450951569498) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 999873890375565320) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 954868685393788992) (lf 3288473609) (lf 3288473609)) (node (lf 4362526773) (lf 112156897542202) (lf 4362526773) (lf 4362526773)) (node (lf 1013430876934635680) (lf 1130514566271811592) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490125) (lf 8560036929110215540756) (lf 3490125) (lf 3490125))) (node (node (lf 50029859659795) (lf 100067101294636) (lf 50029859659795) (lf 50029859659795)) (node (lf 6644359235) (lf 9150593972437638709312) (lf 6644359235) (lf 6644359235)) (node (lf 16175177901) (lf 1130511268944838682) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 1044953867785797680) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 100067638165556) (lf 15235113123) (lf 15235113123)) (node (lf 1958097) (lf 16643981418) (lf 1958097) (lf 1958097)) (node (lf 8523817079) (lf 1130517868967493702) (lf 8523817079) (lf 8523817079)) (lf 8456454151))) (node (node (node (lf 10000343173) (lf 1035913683316555804) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1080963973643714614) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 1117015860944126048) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 16107503728) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 123152013983802) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 1130494775330652172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 765694403246637078) (lf 3490139) (lf 3490139))) (node (node (lf 33537319477269) (lf 105564659515436) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940561512599404548) (lf 1116998269160849472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856913457) (lf 1130525562998865952) (lf 62129856913457) (lf 62129856913457)) (node (lf 819740897712504843) (lf 8191327260602071187536) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 774711505958748292) (lf 105565196386356) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16175079633) (lf 9150548947436481200212) (lf 16175079633) (lf 16175079633)) (node (lf 136905708437736) (lf 5460866824533992112136) (lf 136905708437736) (lf 136905708437736)) (lf 954855490448949276))) (node (node (node (lf 1122436) (lf 1008900885806055468) (lf 1122436) (lf 1122436)) (node (lf 12148170899) (lf 126456051843126) (lf 12148170899) (lf 12148170899)) (node (lf 15101305037) (lf 9150666050922397696102) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 6272568601973985820684) (lf 3326257) (lf 3326257))) (node (node (lf 810733704834072708) (lf 11275157594) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356244535) (lf 1117024657037197370) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143297191) (lf 1130496974890811412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 8781650060673777647638) (lf 3359079) (lf 3359079))) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 15503909063) (lf 131955623329876) (lf 15503909063) (lf 15503909063)) (node (lf 1007735) (lf 1130514568285077542) (lf 1007735) (lf 1007735)) (lf 94566456066055)) (node (node (lf 92919941079177) (lf 918833286741590068) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308436063486623812) (lf 9150666041026793046100) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826975096895) (lf 5903633718300100444168) (lf 69826975096895) (lf 69826975096895)) (lf 7896017197248293535772))) (node (node (node (lf 112711552966797) (lf 1080962877890625588) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309015) (lf 105559156588602) (lf 4228309015) (lf 4228309015)) (node (lf 12913288357382577635358) (lf 138002266234954) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567))) (node (node (lf 188437) (lf 131952670654576) (lf 188437) (lf 188437)) (node (lf 4362592289) (lf 8486457142587358347328) (lf 4362592289) (lf 4362592289)) (node (lf 132506789404841) (lf 1130493676490096662) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375473) (lf 8781505953182282924068) (lf 3375473) (lf 3375473))) (node (node (lf 123158188531868) (lf 1116987273641672748) (lf 123158188531868) (lf 123158188531868)) (node (lf 1495239061920104460) (lf 16643981402) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 138001997414448) (lf 2023603) (lf 2023603)) (lf 13690830859)) (node (node (lf 90068884532267569981440010) (lf 963869283015376948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 65427317907527) (lf 117656200708182) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 6272640657369000624136) (lf 3482023) (lf 3482023)) (lf 1008892084880883740))))) (node (node (node (node (node (lf 286725) (lf 1116978477548388380) (lf 286725) (lf 286725)) (node (lf 1400994) (lf 1008905279020679220) (lf 1400994) (lf 1400994)) (node (lf 122610110882003) (lf 1117010363788755030) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260681) (lf 7674593206973476683784) (lf 3260681) (lf 3260681))) (node (node (lf 918828892453707908) (lf 100066833285174) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642841239) (lf 1080969471201902650) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 1130484879457419272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 8781415867995595816972) (lf 3211591) (lf 3211591))) (node (node (lf 729111) (lf 7896017206044386557996) (lf 729111) (lf 729111)) (node (lf 11806208975238779502624) (lf 8486466149786613104704) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136355080093864) (lf 1130512368188047382) (lf 136355080093864) (lf 136355080093864)) (node (lf 3506545) (lf 8191210143922015158310) (lf 3506545) (lf 3506545))) (node (node (lf 2886000675) (lf 1035922479409578028) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 15033417824) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 138004682096688) (lf 1859763) (lf 1859763)) (lf 868363))) (node (node (node (lf 1089541) (lf 8486457122796149047324) (lf 1089541) (lf 1089541)) (node (lf 129753983303820) (lf 9150620987438333214772) (lf 129753983303820) (lf 129753983303820)) (node (lf 5973401685) (lf 136347495776346) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 7453367386077380771848) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 105564391424064) (lf 1204243) (lf 1204243)) (node (lf 991287) (lf 1035944469373550650) (lf 991287) (lf 991287)) (node (lf 15504007363) (lf 1130534357481406472) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 1044916484390125588) (lf 3375445) (lf 3375445))) (node (node (lf 85232590957989897477251082) (lf 918828887084318764) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 1116998268758032448) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 1130525562596212762) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441021) (lf 8781560010671462629438) (lf 3441021) (lf 3441021))) (node (node (lf 55528894275589) (lf 864790088797077556) (lf 55528894275589) (lf 55528894275589)) (node (lf 1958087) (lf 954875277900152908) (lf 1958087) (lf 1958087)) (node (lf 8523800631) (lf 1130525565817438282) (lf 8523800631) (lf 8523800631)) (lf 131948912345099))) (node (node (node (lf 13221601413) (lf 85770363551772) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333678124) (lf 864791190053584950) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136354476007638) (lf 1117019159478976612) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162411) (lf 666609713886167052) (lf 3162411) (lf 3162411))) (node (node (lf 5704491029) (lf 116559507570772) (lf 5704491029) (lf 5704491029)) (node (lf 4362575931) (lf 7114358842) (lf 4362575931) (lf 4362575931)) (node (lf 65428391780391) (lf 1130514566540247052) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408225) (lf 999881586956959766) (lf 3408225) (lf 3408225))) (node (node (lf 86322065875085) (lf 864785693166534700) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 126457528238156) (lf 116561454579844) (lf 116561454579844)) (node (lf 1657386792259289136) (lf 137999715532836) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 126455112318987) (lf 8781650096957661364312) (lf 126455112318987) (lf 126455112318987))) (node (node (lf 10846928735012479320070) (lf 117659824472116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107603027) (lf 116555346903124) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 7231754255613330292744) (lf 1040507) (lf 1040507)) (lf 94568469331996))) (node (node (node (lf 221195) (lf 98967321264180) (lf 221195) (lf 221195)) (node (lf 4094074917) (lf 918834387998048310) (lf 4094074917) (lf 4094074917)) (node (lf 1826911) (lf 136347898544234) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7969669056758351577100) (lf 3522869) (lf 3522869))) (node (node (lf 1237015) (lf 1080987067146436704) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 123158187999296) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076843046387410583718) (lf 1130512368053829652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342697) (lf 7453250305681208459296) (lf 3342697) (lf 3342697))) (node (node (lf 6375596055) (lf 918828890439909420) (lf 6375596055) (lf 6375596055)) (node (lf 12175256454401242972170) (lf 14362116182) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 811091) (lf 138000118186026) (lf 811091) (lf 811091)) (lf 954862082686615559)) (node (node (lf 127554691580068) (lf 7896161325630509187124) (lf 127554691580068) (lf 127554691580068)) (node (lf 117112149942421) (lf 117654858448982) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544365527102) (lf 7305586267904576503816) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 8855247889082935050268)))) (node (node (node (node (lf 548875) (lf 864776897073512476) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 1116991671688183860) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804250415255) (lf 1117015860944044122) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 7453250292487068925960) (lf 3195149) (lf 3195149))) (node (node (lf 253959) (lf 11275026490) (lf 253959) (lf 253959)) (node (lf 135801968320663) (lf 737338) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401054597152) (lf 1130493675550572552) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 8781541968785162420236) (lf 3342663) (lf 3342663))) (node (node (lf 729109) (lf 8486313016404165951532) (lf 729109) (lf 729109)) (node (lf 1581216) (lf 105559827890240) (lf 1581216) (lf 1581216)) (node (lf 61030076604459) (lf 1130534358420930582) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 8781505956480817807402) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 1080958476085968940) (lf 11476967587) (lf 11476967587)) (node (lf 8707800064226900869260) (lf 16643981412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 1130517868430622782) (lf 958565) (lf 958565)) (lf 112157300195339))) (node (node (node (lf 4630585349) (lf 9150548916650155622428) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 1116991672091082804) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 1035951066443448416) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 8191291192222633558024) (lf 3277083) (lf 3277083))) (node (node (lf 5570256915) (lf 14228455508) (lf 5570256915) (lf 5570256915)) (node (lf 991297) (lf 117656200593466) (lf 991297) (lf 991297)) (node (lf 13134604255219359170628) (lf 1130484879725854732) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490133) (lf 7010483406417541988374) (lf 3490133) (lf 3490133))) (node (node (lf 1269906) (lf 1008900880973905964) (lf 1269906) (lf 1269906)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 13503584177088541573166) (lf 1130494776672829472) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3359103) (lf 8781695118660283990078) (lf 3359103) (lf 3359103))) (node (node (lf 99517413499043) (lf 98962086772788) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 1117004865827799116) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 1130531063778312272) (lf 16712130775) (lf 16712130775)) (lf 131948912394251))) (node (node (node (lf 73735) (lf 810742502201393196) (lf 73735) (lf 73735)) (node (lf 11216124835161333661712) (lf 864791192469504054) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232909840411) (lf 8456585316) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 7453151215494289850380) (lf 3440941) (lf 3440941))) (node (node (lf 99516339626131) (lf 116559507865684) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 126450951569466) (lf 4362575925) (lf 4362575925)) (node (lf 108203214782563847118798886) (lf 1130485979774369812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 7453367393773962166294) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084564) (lf 9150449846254446313516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468220762288046086) (lf 13691240524) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132507057856721) (lf 1130517866685792292) (lf 132507057856721) (lf 132507057856721)) (lf 11543085063)) (node (node (lf 100616656707747) (lf 126455917625396) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430150867) (lf 1035944469642133588) (lf 14430150867) (lf 14430150867)) (node (lf 208915397509180) (lf 8190984947447971807240) (lf 208915397509180) (lf 208915397509180)) (lf 774704904928591900))) (node (node (node (lf 42334217805837) (lf 954862088324022324) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 1035927978309894198) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 137999447662624) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 6272631652368769122316) (lf 3391803) (lf 3391803))) (node (node (lf 12215050386) (lf 11275321444) (lf 12215050386) (lf 12215050386)) (node (lf 12886466742) (lf 131954281152576) (lf 12886466742) (lf 12886466742)) (node (lf 62129454243941) (lf 972858891627593748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457387) (lf 8560172043696106668064) (lf 3457387) (lf 3457387))) (node (node (lf 6509830173) (lf 963864884297777196) (lf 6509830173) (lf 6509830173)) (node (lf 13758980291) (lf 136353804124246) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 1130514568553513002) (lf 2023669) (lf 2023669)) (lf 123151745236999)) (node (node (lf 1400875) (lf 8486457135990288580660) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 1008923970986836054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 8781325793804024987656) (lf 3219847) (lf 3219847)) (lf 7084369465202851627036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558702215196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8855446060660679245876) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 131948912345178) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 891787497708060680) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 11275321402) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 16643981370) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622460577) (lf 1130507969201946632) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 7969669061156398088212) (lf 3342667) (lf 3342667))) (node (node (lf 1269787) (lf 810742499382820908) (lf 1269787) (lf 1269787)) (node (lf 5570601027) (lf 1008911876358930496) (lf 5570601027) (lf 5570601027)) (node (lf 13355992209000575352874) (lf 1130496975293464602) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3449251) (lf 1071961172301299760) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 1080958477025542188) (lf 12013854883) (lf 12013854883)) (node (lf 1712331) (lf 136354877866086) (lf 1712331) (lf 1712331)) (node (lf 2007253) (lf 1130525565414785092) (lf 2007253) (lf 2007253)) (lf 123151745499147))) (node (node (node (lf 2483200005) (lf 9150593952646429409308) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 100061598400566) (lf 4228243499) (lf 4228243499)) (node (lf 123709622509781) (lf 9150621011627589025888) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178789) (lf 8781650052977196253192) (lf 3178789) (lf 3178789))) (node (node (lf 14161191059) (lf 1376356) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 131948912263226) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 720652914447876108) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 7674593214670058078230) (lf 3391835) (lf 3391835))) (node (node (lf 33537319477275) (lf 1080958476085575724) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 105561572851776) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108085478) (lf 1130512368859136032) (lf 16108085478) (lf 16108085478)) (node (lf 3473791) (lf 8781695121958818873412) (lf 3473791) (lf 3473791))) (node (node (lf 99517413499013) (lf 1080962874132086836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1513271053890756624) (lf 963886875201421396) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577650871) (lf 1130534363252768862) (lf 16577650871) (lf 16577650871)) (lf 92369446191132))) (node (node (node (lf 1122313) (lf 918828893258481708) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 12214550582) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844702937114) (lf 1080990361923174502) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211569) (lf 8559955859918876213260) (lf 3211569) (lf 3211569))) (node (node (lf 117108525670533) (lf 1035945573314510934) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 131948912394298) (lf 4094074909) (lf 4094074909)) (node (lf 131407277777063) (lf 1103473178103300116) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457381) (lf 8191291199919214952470) (lf 3457381) (lf 3457381))) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 14430036163) (lf 14227898452) (lf 14430036163) (lf 14430036163)) (node (lf 132506990739664) (lf 137999849750566) (lf 132506990739664) (lf 132506990739664)) (lf 1008900880973791243)) (node (node (lf 100066833784994) (lf 12080627764) (lf 100066833784994) (lf 100066833784994)) (node (lf 14430134419) (lf 1080980466318524500) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 7969660047360073564168) (lf 1941725) (lf 1941725)) (lf 98966515908636))) (node (node (node (lf 81000834017453136398098442) (lf 98967321608244) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152566636692) (lf 918839882200645690) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825364451359) (lf 16845283376) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 7231871351402665394188) (lf 3309887) (lf 3309887))) (node (node (lf 117659959222418) (lf 131952670539882) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592317) (lf 918839883811356736) (lf 4362592317) (lf 4362592317)) (node (lf 1621357445551800420) (lf 1130534358286712852) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244399) (lf 7453250307880231714852) (lf 3244399) (lf 3244399))) (node (node (lf 123708011454621) (lf 963864886713696300) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 15435874394) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 1071950177655177258) (lf 2056439) (lf 2056439)) (lf 105559827677195)) (node (node (lf 90067113590792198824411146) (lf 954862085505450036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 1035945568885309526) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8560009900915381501960) (lf 3318163) (lf 3318163)) (lf 10469457948)))) (node (node (node (node (lf 1335443) (lf 10469851164) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1080962874132430900) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 1080990361923141722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 1071931485487235080) (lf 3293455) (lf 3293455))) (node (node (lf 5435957257) (lf 963875884648546368) (lf 5435957257) (lf 5435957257)) (node (lf 450613) (lf 1035940071326974010) (lf 450613) (lf 450613)) (node (lf 1859683) (lf 1130517864806744072) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 7453250299084138692628) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 819749697295401004) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 1008911878103760960) (lf 13356277955) (lf 13356277955)) (node (lf 15906480301) (lf 1130512368456482842) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 1071975465952673840) (lf 3219847) (lf 3219847))) (node (node (lf 8338730055520019054755) (lf 7896026217641687826484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663175) (lf 1032298) (lf 1663175) (lf 1663175)) (node (lf 8121147495) (lf 1130525565549002822) (lf 8121147495) (lf 8121147495)) (lf 123152013983755))) (node (node (node (lf 11074084997) (lf 8855473069064303984668) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1116992771199549494) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454570708) (lf 1080987064327864416) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227943) (lf 5903624713299868942348) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 16644374648) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1035951066443415610) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 61029808365639) (lf 1130496974353940492) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162463) (lf 7674611229068567592982) (lf 3162463) (lf 3162463))) (node (node (lf 10478020867438799962132) (lf 7527136367765052981292) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 117111747289283) (lf 117661435084876) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856716849) (lf 1130531060557086752) (lf 62129856716849) (lf 62129856716849)) (node (lf 85768618082315) (lf 8560262142076933308496) (lf 85768618082315) (lf 85768618082315))) (node (node (lf 810740302977712260) (lf 864790091213045812) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 132506252353741) (lf 963886876946251860) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905708437720) (lf 6051162634893771505672) (lf 136905708437720) (lf 136905708437720)) (lf 92369446453276))) (node (node (node (lf 11275411588) (lf 1035922483570327596) (lf 11275411588) (lf 11275411588)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 1080990362862747750) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 675616913140924428) (lf 3375413) (lf 3375413))) (node (node (lf 954848892909928580) (lf 131952670539866) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 131949851967546) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805189808295) (lf 134700106907668) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 8781695096670051434518) (lf 3408231) (lf 3408231))) (node (node (lf 2080595991) (lf 131952938975276) (lf 2080595991) (lf 2080595991)) (node (lf 126458200121538) (lf 136353669906516) (lf 126458200121538) (lf 126458200121538)) (node (lf 974947) (lf 1130517866820010022) (lf 974947) (lf 974947)) (lf 98959939239943)) (node (node (lf 128104447402149) (lf 8486421107193269551156) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308436063486623764) (lf 1080980467258097748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438225983) (lf 6051207670890045292552) (lf 69826438225983) (lf 69826438225983)) (lf 8264952078723155656732))) (node (node (node (lf 94568470126724) (lf 1116991674909655092) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691307031) (lf 1008911876090232890) (lf 3691307031) (lf 3691307031)) (node (lf 15101321431) (lf 138003608412254) (lf 15101321431) (lf 15101321431)) (node (lf 3178821) (lf 7453250294686092181516) (lf 3178821) (lf 3178821))) (node (node (lf 5972877333) (lf 7084360466799689891884) (lf 5972877333) (lf 5972877333)) (node (lf 35738356162593) (lf 954868681233039424) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835915945) (lf 1130494776001740822) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408241) (lf 8781695104366632828964) (lf 3408241) (lf 3408241))) (node (node (lf 15033958561) (lf 94566456442924) (lf 15033958561) (lf 15033958561)) (node (lf 1495237412451287052) (lf 1032282) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 138002265882672) (lf 2056419) (lf 2056419)) (lf 14227767307)) (node (node (lf 11544125602) (lf 8486466143189543338036) (lf 11544125602) (lf 11544125602)) (node (lf 52232641372183) (lf 9150621006130030886998) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 747672308155727880) (lf 3514795) (lf 3514795)) (lf 85768618328092))))) (node (node (node (node (node (lf 548869) (lf 85770363158556) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 98962758123572) (lf 1417261) (lf 1417261)) (node (lf 119311441748119) (lf 1035951066443415642) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 8191102041038283653128) (lf 3293449) (lf 3293449))) (node (node (lf 139275) (lf 1116992774421282870) (lf 139275) (lf 139275)) (node (lf 105015642742935) (lf 1116998268757737530) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315920) (lf 1130485978969063432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 936825693676109836) (lf 3227975) (lf 3227975))) (node (node (lf 2214764553) (lf 810742496966901804) (lf 2214764553) (lf 2214764553)) (node (lf 1581246) (lf 963875880487796800) (lf 1581246) (lf 1581246)) (node (lf 136355549880488) (lf 1130514567211335702) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359091) (lf 7969930279830390702118) (lf 3359091) (lf 3359091))) (node (node (lf 3422904355) (lf 8855473077860397006892) (lf 3422904355) (lf 3422904355)) (node (lf 130305886822541) (lf 15435874404) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691)) (lf 16107044875))) (node (node (node (lf 872488965) (lf 954848890023739420) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 1035926878798266420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 8456585306) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7674728314962298044424) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 1116998271979421760) (lf 1812111379) (lf 1812111379)) (node (lf 532533) (lf 116555346772026) (lf 532533) (lf 532533)) (node (lf 15504007331) (lf 666609718516678668) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 8781505944386189901844) (lf 3391829) (lf 3391829))) (node (node (lf 85232590957989897410068490) (lf 954857684640153644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 105561572802624) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 1130531060154433562) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473789) (lf 8781587032269226901566) (lf 3473789) (lf 3473789))) (node (node (lf 10773132750418740527108) (lf 12080070708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1958111) (lf 954875279644983372) (lf 1958111) (lf 1958111)) (node (lf 7986798679) (lf 1130531063375659082) (lf 7986798679) (lf 7986798679)) (lf 8456536075))) (node (node (node (lf 11074183301) (lf 9150666010240467468316) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795126800) (lf 864791191127326774) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007636) (lf 126452293746788) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 3556941829) (lf 116559507652692) (lf 3556941829) (lf 3556941829)) (node (lf 4094124085) (lf 131948912345146) (lf 4094124085) (lf 4094124085)) (node (lf 61029808136231) (lf 1130517865075179532) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 7969849206241004863510) (lf 3440993) (lf 3440993))) (node (node (lf 88521223348365) (lf 8486367059599694495788) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561924366468) (lf 13691076684) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507192107241) (lf 1130507971080994852) (lf 132507192107241) (lf 132507192107241)) (node (lf 11275157511) (lf 8781695132953935151192) (lf 11275157511) (lf 11275157511))) (node (node (lf 10847144907794593103878) (lf 12080332852) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5704933395) (lf 1080980466318475348) (lf 5704933395) (lf 5704933395)) (node (lf 1007723) (lf 7453115184498247565320) (lf 1007723) (lf 1007723)) (lf 7822194192156302082076))) (node (node (node (lf 352267) (lf 864790095776448564) (lf 352267) (lf 352267)) (node (lf 4094074901) (lf 963870382527004726) (lf 4094074901) (lf 4094074901)) (node (lf 53332690034775) (lf 1117024657439916144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178809) (lf 8191029985643268849676) (lf 3178809) (lf 3178809))) (node (node (lf 5838921751) (lf 126455112319076) (lf 5838921751) (lf 5838921751)) (node (lf 96111964126363120197550110) (lf 12885721152) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870068535266164902) (lf 1130514567077117972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 972865486348222496) (lf 3359083) (lf 3359083))) (node (node (lf 6375858207) (lf 954857685714108460) (lf 6375858207) (lf 6375858207)) (node (lf 12175328511995280900106) (lf 126458199326806) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 811059) (lf 855777395541000234) (lf 811059) (lf 811059)) (lf 864791188308672523)) (node (node (lf 1044928033423917192) (lf 954862083089530932) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510599237781) (lf 1080981565830021206) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 7453160220494521352200) (lf 3162371) (lf 3162371)) (lf 9150395794262824747036)))) (node (node (node (node (lf 286739) (lf 864776897476165660) (lf 286739) (lf 286739)) (node (lf 33538124898341) (lf 98964502954036) (lf 33538124898341) (lf 33538124898341)) (node (lf 118211661586583) (lf 123153758814298) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7674611221371986198536) (lf 3244301) (lf 3244301))) (node (node (lf 385055) (lf 126455112319034) (lf 385055) (lf 385055)) (node (lf 855784546461073558) (lf 819258) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025179297) (lf 1130494775062216712) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 8781695091172493295628) (lf 3195211) (lf 3195211))) (node (node (lf 270345) (lf 810742498040643628) (lf 270345) (lf 270345)) (node (lf 1597507) (lf 1035933474257322048) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 1130491477735243802) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 8191327239711350259754) (lf 3375481) (lf 3375481))) (node (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 1032292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 1130525565012131902) (lf 958549) (lf 958549)) (lf 1080976068271767563))) (node (node (node (lf 1409392645) (lf 963856090620674076) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 864791188308705334) (lf 4228259887) (lf 4228259887)) (node (lf 6510288981) (lf 1080987063388242016) (lf 6510288981) (lf 6510288981)) (node (lf 3440925) (lf 8191327221019652587528) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 14362673238) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732671028) (lf 123151745499194) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 13134604255219359170596) (lf 1130485979237498892) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424599) (lf 7969714098252183502870) (lf 3424599) (lf 3424599))) (node (node (lf 1286173) (lf 94564711350316) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1035933475868033088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503584177088541540398) (lf 1130496975696117792) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 1008905279020417076) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513262256791060496) (lf 112158642569292) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16712130743) (lf 1130534362313244752) (lf 16712130743) (lf 16712130743)) (lf 136347495776267))) (node (node (node (lf 188423) (lf 94569274753068) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1117024657037197412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325))) (node (node (lf 117108525670547) (lf 117659019198550) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 1080990361923141690) (lf 4362575917) (lf 4362575917)) (node (lf 131407277777123) (lf 1130488178797658132) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375461) (lf 7674728322658879438870) (lf 3375461) (lf 3375461))) (node (node (lf 990879889489084556) (lf 864785694911365164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468229558381068294) (lf 117661971955796) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507124990184) (lf 1130525563267301412) (lf 132507124990184) (lf 132507124990184)) (lf 11543085067)) (node (node (lf 127004935774371) (lf 12080463924) (lf 127004935774371) (lf 127004935774371)) (node (lf 14295916739) (lf 8855473099850629562452) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 5534689829625983565832) (lf 2056429) (lf 2056429)) (lf 8855211860285916020764))) (node (node (node (lf 80999653353768227677749252) (lf 963869287578779700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134152566751396) (lf 100064014712886) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690001951) (lf 137999716098084) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473723) (lf 7453223273088327909388) (lf 3473723) (lf 3473723))) (node (node (lf 14362534034) (lf 126455112351846) (lf 14362534034) (lf 14362534034)) (node (lf 1573055) (lf 136352327729216) (lf 1573055) (lf 1573055)) (node (lf 66527500755045) (lf 1130522263658627092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506539) (lf 8560181050895361425440) (lf 3506539) (lf 3506539))) (node (node (lf 53330676293661) (lf 8265105209906579554348) (lf 53330676293661) (lf 53330676293661)) (node (lf 13691871426) (lf 14362329174) (lf 13691871426) (lf 13691871426)) (node (lf 2056437) (lf 1130517867088445482) (lf 2056437) (lf 2056437)) (lf 7114014727)) (node (node (lf 58827831877675) (lf 954862084163272756) (lf 58827831877675) (lf 58827831877675)) (node (lf 9002984002601856041108) (lf 8486511197877514797142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 7969687068957837836296) (lf 3227907) (lf 3227907)) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 10469720092) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672508964) (lf 9150593965840568942644) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9076798002144061571222) (lf 136347495727194) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 936823494652854280) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 12886278208) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220062870) (lf 1032250) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1013431976714764496) (lf 1130511267736879112) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391821) (lf 8559964871516177481748) (lf 3391821) (lf 3391821))) (node (node (lf 32437673631771) (lf 819749694074175532) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 8486511185782886891584) (lf 5033746499) (lf 5033746499)) (node (lf 13355992207350703931434) (lf 137999044444186) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3473785) (lf 972891874627551280) (lf 3473785) (lf 3473785))) (node (node (lf 15235080355) (lf 1116987274044571692) (lf 15235080355) (lf 15235080355)) (node (lf 1712327) (lf 15436071014) (lf 1712327) (lf 1712327)) (node (lf 2007221) (lf 1130534361507938372) (lf 2007221) (lf 2007221)) (lf 7114276871))) (node (node (node (lf 4630814725) (lf 1008892086894460956) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 100062269489206) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043093) (lf 1035951068054077536) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227941) (lf 8781695088973470040072) (lf 3227941) (lf 3227941))) (node (node (lf 10403111059) (lf 15436415078) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 136347495645242) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616135) (lf 1130491476795719692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 7969741119849947774998) (lf 3440987) (lf 3440987))) (node (node (lf 15944730714125) (lf 1116987273641410604) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 9150666030031676768320) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974385) (lf 1130514567882424352) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 8191327255104513048646) (lf 3506559) (lf 3506559))) (node (node (lf 6641602578041397330052) (lf 1116991671687921716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15101206733) (lf 8486466160781729382484) (lf 15101206733) (lf 15101206733)) (node (lf 2039929) (lf 1071984262515638376) (lf 2039929) (lf 2039929)) (lf 864783497901375516))) (node (node (node (lf 1188959098322862084) (lf 954857690277511212) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282405043) (lf 123157516910646) (lf 12282405043) (lf 12282405043)) (node (lf 12765696388194831515674) (lf 1117019159479009382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244337) (lf 8781316788803793485836) (lf 3244337) (lf 3244337))) (node (node (lf 117110136348821) (lf 1080981569588297814) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 136347495776314) (lf 4094009373) (lf 4094009373)) (node (lf 128108608413863) (lf 1130494775867523092) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506533) (lf 8560262110191096102934) (lf 3506533) (lf 3506533))) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 126458065109076) (lf 15503777987) (lf 15503777987)) (node (lf 974965) (lf 1130507971215212582) (lf 974965) (lf 974965)) (lf 94564711235595)) (node (node (lf 126455112851618) (lf 7896125296833490157620) (lf 126455112851618) (lf 126455112851618)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 137455329968348) (lf 8559955857719852957704) (lf 137455329968348) (lf 137455329968348)) (lf 7527082315773431414812))) (node (node (node (lf 95118293049477) (lf 1035926881616838708) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 954868679756480570) (lf 1499191) (lf 1499191)) (node (lf 12913153249393756520478) (lf 138001460928574) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3350935) (lf 7674593209172499939340) (lf 3350935) (lf 3350935))) (node (node (lf 2214780949) (lf 136350717116522) (lf 2214780949) (lf 2214780949)) (node (lf 35738356260913) (lf 9150503900445091135552) (lf 35738356260913) (lf 35738356260913)) (node (lf 1621361844068098150) (lf 1130488178931875862) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3285391) (lf 8560054952304818077732) (lf 3285391) (lf 3285391))) (node (node (lf 12886220956) (lf 1035922479141044268) (lf 12886220956) (lf 12886220956)) (node (lf 42336231399437) (lf 868442) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651)) (lf 105560230330375)) (node (node (lf 90068884478223274941366282) (lf 963869282344288308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641470535) (lf 1080981565830103126) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935)) (lf 918820090991296540)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1116991671688265780) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1117019159478976602) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7969849198544423469064) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 105564391292992) (lf 3288604689) (lf 3288604689)) (node (lf 8120623157) (lf 112158642372666) (lf 8120623157) (lf 8120623157)) (node (lf 6913040483) (lf 1130522262853320712) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 7969759133148945661972) (lf 3211601) (lf 3211601))) (node (node (lf 50031738707987) (lf 819749698637578284) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 1035933474257403968) (lf 13624713411) (lf 13624713411)) (node (lf 131957301805228) (lf 1130514567479771162) (lf 131957301805228) (lf 131957301805228)) (node (lf 3375485) (lf 1071984262045827120) (lf 3375485) (lf 3375485))) (node (node (lf 1351717) (lf 819754094939258932) (lf 1351717) (lf 1351717)) (node (lf 1827019) (lf 136355548954736) (lf 1827019) (lf 1827019)) (node (lf 8121147479) (lf 1130531063107223622) (lf 8121147479) (lf 8121147479)) (lf 1117015860944044043))) (node (node (node (lf 13221568645) (lf 9150620974244193681436) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 100064014319670) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866687700) (lf 1117015861346893920) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 1376382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1080987063388209210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61029808365607) (lf 137998104920076) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 7969759134248457289750) (lf 3277151) (lf 3277151))) (node (node (lf 10478020867438799912972) (lf 7822284272944942678060) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289221) (lf 13690945612) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454063665) (lf 1130534359092019232) (lf 62129454063665) (lf 62129454063665)) (node (lf 1116978477548142603) (lf 8781623070961850581072) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 810742502000967812) (lf 9150449850652492824628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 131956429430988) (lf 1008922871475208276) (lf 131956429430988) (lf 131956429430988)) (node (lf 1121531563521933528) (lf 6124949611188743929864) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 92369446535196))) (node (node (node (lf 1376393) (lf 94569275146284) (lf 1376393) (lf 1376393)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 1117019159881777254) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 7231799293808627335180) (lf 3391797) (lf 3391797))) (node (node (lf 954862087519248530) (lf 11275321434) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823350956087) (lf 136347898544186) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870068535266394310) (lf 137998641790996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 7674593216869081333786) (lf 3424615) (lf 3424615))) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 14228111444) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1130525563401519142) (lf 974931) (lf 974931)) (lf 98959939239947)) (node (node (lf 128104447402121) (lf 8855355988668131672116) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308436063486509076) (lf 1117009264277127252) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529118) (lf 6124994647185017716744) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 810733701544968220))) (node (node (node (lf 112160656171140) (lf 98967321821236) (lf 112160656171140) (lf 112160656171140)) (node (lf 34638307680295) (lf 105559827677242) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034212566) (lf 138004682154094) (lf 15034212566) (lf 15034212566)) (node (lf 3195205) (lf 7674611223571009454092) (lf 3195205) (lf 3195205))) (node (node (lf 270359) (lf 98967589650476) (lf 270359) (lf 270359)) (node (lf 4362575921) (lf 9150539929242110165056) (lf 4362575921) (lf 4362575921)) (node (lf 136905372803241) (lf 1130496975025029142) (lf 136905372803241) (lf 136905372803241)) (node (lf 3441009) (lf 7674611237864660615206) (lf 3441009) (lf 3441009))) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 15033204832) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 138002668585008) (lf 2056403) (lf 2056403)) (lf 15033171979)) (node (node (lf 11544125602) (lf 8855401024664405458996) (lf 11544125602) (lf 11544125602)) (node (lf 65427317907479) (lf 1035945570495938646) (lf 65427317907479) (lf 65427317907479)) (node (lf 3383707) (lf 7231871349203642138632) (lf 3383707) (lf 3383707)) (lf 1035913683047759900))))))
set_option maxRecDepth 524288 in
private def p28096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a467f8d050c8a0e740fb850d1a0d3f9e03280671a292436051809b193921760c580430b0215bc7dd8271037d02fe7f1808b0b9e16042b7822310ba0bbc17882f3050e09bc1868fdd1f763f9c7f6890d04d216042bf80bf19be3334667823102ba3fea486c84d122a243c0e8852912193fee032804f1f82028c04d80fb0afe15f46428ce900720e541cb808100460e141974ff99fca33fa7fbcd1702ba34027facd1502ba33fa7f3c5cf04460c347dd8ff31fce3fb27f9cd011fe303ec66f4fbb828e3eea7f3c20919fe3f9c03e80411fc93fb62e7822319f63fb403e81471fd53fbe34783669fdb01047f5c0fb19a53fa61fe80e88c5b1bdc316485d90ba0734178485d8032173c7f1822301160bc414381d310ba22e47e78cff00fa0bbc1868fe7828e3f9607d8cda9f9f07bc44a8529111d217642f88630a522172045c5cf01163f3c3ad82231fc7064c102475b9f9e35446b1818100a2022c103875b0112023c6c282f105de3f8613b82f31fa93f7e34482428eb736147e78d511ac6060404582070b9e088c1028019003a04b469480651fb6026c3ad4fdb845a01440488fc10c320bcc2f882ed0c7a3f6613b81c49fa33f24179827705d93f3e1778fcf1fa234fc7ee8d2905e209dc0458d851fb2329404d804d043a35dc1158067040e0bcc7ed85e90c723f047e4815d1ac60a1c6864fdd828604a27edc09b0ca6090c1798177028e042c67a4fd99f9e010c02d4fd783b601727eac2430d1207127e9c71b0c713f460b48fb49f9f022c7e6c5cf1f5f08946d9c22912db0634102408b840235dc7da8d850116083466582091aa2010c03e814719ea010c085875b80b632921bfc371073a0e041bf8da11b2e36bc188875b073e36d2494c71b0d051d6e02981610122185430c85e90be21a7434383af08ce0d323a9c29505e1070605780ec81170bbc0458201125235da045cd0d05e608046bb81c1125625e40f887530116019c2bf85751b0a3f0c6d783991b6a0e5c6d0841d07fa25b20e0c1c105dd188e3978706838308046bb81c105e608046bb8939132207c43ad8067011636143118fc083830bbc0e0892985e60bc413b82871ac601440c28233038a18e42f486531b0a090c311cd85012a026c6658621994a07f601c805a83830bbc4948db51a1a070404589590b0215d416c82f104ee0a540e881cd03fa35dc7d78d29015236cc3108fcf073e36a2310c6230bda17ac31085e90c1602a4033804f1f9a009400a81831aa2011c02181db19ea332c6528093026e01ba6d9c04f01d20fd407f810508fe36cc69f4fcd85e6013c2e186210c4617a42f686670bd63f4c0df8fcd1fa235440d080149fa716047bc81db020232927e8c5c3037e3f340d28d509f9f0c5c1d18da09f9b0abc486810509de3eca7d7c12d016203ec67a49299a1a013c04585810ade11cc494844d1a5204b41008017003a02940588d7719ea0bc413b80e904e218840df85e91aa218d40c18269006a069a63fc5f50c8125be16285cc925311a4239846512b231fc2e885c30afe15d46d4839d040210746bb896f125225c425085110dce17fc38f8faf1a5204a41ca82ef02ea12627d7c2b30b9907060e082ee8e871cc4374c7230dd107067d787431a1a217c42782011aee07c40e080ff1a7d3ebe42788590f6204a47d747439f8a34a43a18fb49f9719047e3c0910bea18723a1c2011aee216442781190f62217c0f882ef03831d043a1885910c6022c17981751b0a216c7e184691b5e0e646da408b811636120dcc1b900320702045c2ef05e60bc413b808f01160224121830d0ca619542f485ed0c7218341008fc71aee36d41cc839f1b5e36a40468d63050e34340ae8d29025205040a18cf519960dd40178072811b023c0468fc9830a07126d9c48f1b653f1e0b281611a1a34a47e2c0b702593f0e0518fc184863efe3298fbd8bd218540484fbb808201f27dccda1073a36a27dbc18b03a91c060c581d68bf717ec3804fb5861a0bba7d9c59b0bc23d567aa85b89f6315f42ba81d109c13ebe08c8d289f5b16042ba82949f57173c2a7839b0aa9065e2ca84370b7906560ca81970b1117f62fe87189f5316542eb4fa782da12227d2c11902793e8e2cd8f8a9f4316e42c585f90e21197e391865e9f37165c7cd4f9f8bfe3e7638f85cc9f37095c1384f998b5e3e1a7cbc4890e431b142fcc5f90e4217327cacf8d09113e4e0c780229f1f164c1e684371f1d3e462d285e29f1f035c1f64f8d8d4e1c8c3624f8b8b8a178a7c4c3c507b93e1e2c985bc8c5f18bc354c7150d513e162c984f90b5616ea7c1c72f0d65198638a86609f03007400f84a89eff039c2014f7d8e5a1cbc37d46c7890e1c4c38a86c683ff06340ff4f7b88b605e27bcc59704dd3dde05780da9eeb091c344c6390e36194a313c6890dee189a7b9c58d09663dc62e686d30e2a1c920c7c18f032216227b7c45b071d122e234848a9edb0e647b246bd8e361af27b5c0af01b93da622d83929ecf14742eb45c18b26170220dc1e100b9105620d85790829124e24985d69ecb326c2268ca09ec7118c2eb4f618b920d8422885cd0d663d7e397871e9ebb1c44368c7230da13d6e28e8f5988b6175a7abc5c906c2115a7aac70f1ea71cbc3964f51879e0f440114f4f832607627a6c5c908ce0f242284f4b847e085a2dcc58b0b71) (q (ReplayFast.packedGroup 6 0x14ec2928da71842078408e8c9b01363f6a4b7c50d172117fe2e781ed044608c42e185370a9e13fc0f087cb0a1a2b3462c8c1b1882315c295844d0b1a1bcc7d185e90e5a194c2ff82450e3e25ba3e5cd5b19361d0404d8f7483e73ff403380090aea15f42748fc5017e022c2e78977126226144b881f30a1a15441ca8d5b1a3e047408c8fdb0f96026c8158f6c92e326144c5852512e140860338cbb1962332481387409ffb0024808808b017e08c4817901f1aa635ac648809b20423ff465e50358c2a1c6c3055021a05e4082819c0450101407e100901f1f9940be81782050032016a817c009202215d42be84e91f8a022c05f82310b9e3f9c6a98d15205640bc41e854f03c2088c6a18181038e18e42f48653206232f404a8215048d40c601c807ca05f08c42e7853b1ae607841118d430302071c31e85f10c3240b4817883b0a4a2102817c117023202441208976a05b2b4c2928acc907b30745678119107940ae02d90298ba200e401d81509ffb009c2fa8057038e180400985e90d060d3a2fbc68d012217dc30f45f58c7219042f485f50c021a2c7fe50218012407c80885750afa13a47e2808b017e08c46a98c91013640847e28d151fce0bc413b8399039235c4813c63d02c240962f890238c320242810c5cf0aa2407280fc201043a078a80ec90d04623f9c68a8d6b1ade324429e8c1d159e047480dc0910c2a18642f485f10c021a1c7fecffd00ad40663868686a0133f1417782f105e609dc12586530bd2185431c80910392402280bc21d0401405632086c10d15315662a8acf03de091a808c05100a635627f6c06704623fb429e8c55183a2b3c0f782470ca617a430a863901221d04804c11d1a253fb66ae8d9b0e8219042fa868b069e0c5c1cf8da29f5b05fc1024741830a071a05fc009011602fc7d68fed03fa1d027f5c317069d1d066aa8feb1aca06147e28d17010e08ec0288c93013a35fc1cc8d810e8217b431d81c7098e35ec1ce8d7d0a1a3fde2268b768e831a3c3a04fed9a023fb40fe80be9feb0c5c1fe83529f5b00246aa808b017e3fac6b281851f5a08ec02885810afa15d41788277052a07147e2863d1a2e17c430c809102c236041d1839f09d235ec6be84c70a1a2b3408e8c1a9fd7080410e82050032016c0f14fad80ca019c68b8d65025a265600e8204930f01440e28fc902fe08146b2485f9fba34c205fc2f10012022c05f8d7f1aaa3f341008d65030a08ec0288277038a18ec2f6868f0b0215d442f829490c335f41ce8d7a90bf3f1468b8fcd0402359465f8063073236043a0c395072e35f46bd850d062e11341b540bf9aaa3f341008d65030a08ec0288277038a18f42f88619197e018c04b80911f5a3f1468b81611b02018c31d85ed0d1e0e7c1d18d7d1af614341ba831706cd002604580bf1f9a1d0442f800905de0bc414381d1061a218468090091fed218618682f3011208dc0338861041a090c32986550bd217b4322860d130e0e647ff812902820e54097806f000a00bc0fb850d19cd261e2e7855112e214f429d8d091b5a05740ee8d211a9a04a4097901092e3261c4ca898c90c30c344308cae8013022c42f8741017e3f3410082ef05e20bcc1438ff5001232bc4b882091972076c0808c8092e332bc027823700ce15fc2ba8feb198e0e646648395072e3314661841d0a1a0ff44b8400985e600224cac52913293fd6680810119263fcc7f2c03b00b50026033820d012a0022598c39d1b39217e3a080bf1f9a08040458d65197a217c04a806305de0bc4179828719fe002408082151922076c6a1485f817e3f3410082f1050e217c67f8ff5025205047f24741817e3f34100874105e20a1c67f8101166232427dac0a5015204b468a4b3181f6016401d8cda90bf0c3469782ed050e03fc67f47419f6a2cc404580bf1f9a080417782f1050e1d04657885f041232e40808c81202700f402e485f809e0bcc11b806710c23fac663885f0a1a0e546625001807a106a7f5c0a320010926124809090c305746588129028203ec656474185e608dc03385cf041a02547f5885f10b2218c3a0852508ea218468583990aa11d063a08fc09fd7083411b8067012a3fac17985cf10be218c2928861001215441cc8ffe9fd70bcc2c0856f025a04a40a08017003a04bc13881b71fd6404604a8031201f01bc121900d8c1a402e38e865496630bc41438b311a01402609481411fe12cc607d810119be324c030c03b00c12cae59c8b310a522caa803c09f06063f02802c3031a753266312885d8e1a186205fc0bf00863f8c04582ef05e20bcc18682871fba21741038c98a00708c44868c9d2003024429e82498c3a092432cc5f50cb132662e78c990112023c7fa8ff70486194c2f486f31ffe0e641d1839f0aa240040ae8d091a0e14f42868ad5023a308a800cd211a3e347429e850d11ea14ac0ee84b71a4d3ffe7fd8d2502ca33da7fdc15d02c2342a64ccc991a023fec0ed8fec9ffb001c1a74ffb80ba3fb60808c9299333f9c0c5857d0aea0024051809b193232446b781db08360e5c26f81d69933028c64c839d072e0e8c6d1890d1a4236ac28681db089a236a64cc09b0b9e3fb40ed81dd03a2322464c890d0a9e328c1ca8f6d0a7612dc60e4fed81360174644890d072a3db464d850d11b5002611882431f82194c004804f00a6) (ReplayFast.packedGroup 6 0x321c029870d0056180c02b4da7816204b209ccda7027232b40988cb0827304e40998cce9b4f33446878137196d334e66980f719f5092629a853704910e166d38385197917c66b6839d1ad517a60288231012218642f8863d0c2a17a432981850e823f247ed84b504ee3f3c17688f905e6149c125500b84020814103817f1fb540260c284c703953ff60288fc90392131c6b54ff781223fbe2988fc89fa31c3431e4fbf813602546404da7842a08346a14d9f8e1a180a65cc50d1ab532660278091193203a2600c0a30121282e397866a8c8b03ec67345ed830a01440fb86450c8e17a42f686530c763f4412149778c8e402c1234623825e048a1c2c209197102fe05f8009048316042ba8752817f00244bb80be83e7356c2638d98817f07cc7e2808b017e08c400485cf1fce09043118979070a356c1ce9011141630042918529187231c26b0c71d0c1931c66148add03de0474609cfbf048d300600480bf011630046094a0b8146282a61cc3950aa1304e2e783950aa22e62600c53d14170e546ae4385811600247e281f30c4625e41208fe7017e08c402884b914160e741d183851b4e369410481611a96078464d809b012218644c2c5f10c7a26147e44a0b8116131c0c28051017e08c46cc8a0b180207dc32286470bd217b4329863b1f9209dc17682f3048a14f41ca8d9a9803022c26385230a520e5405f85cf0aa2366c6148add014604747ed4a0b8116131c25c8d9f017e08c42e782091a9207841ca85511b36243429e8a0b0a5207bc56e4a0b830a01446118ad51fde04742f480910ca6186412585f105e618f417682771f9125e66898d1f098e0e7468e462384823f140f980bf0012022c2e885cf0a1a188c68984c71a3a0e8c6928979072e15446118c6308e611a46008c390816125a4bcc53d072e3482311c08b048207cc05f800905b2188c7e28fe70a1a3fdc6af83a31ab2130c25e84b720223584638850d0462173c4bc844f2012082c1598a0b12662b642f48223035e149c32989b3059a09124bcc5cf1826067c104822312f1282e30a864503ee07e40c1811d1a8202440f0809b191d188e04582410a1a3f147f381f3017e0b6426284bf0972131c50586230412082c609844f1ffa40262e18f751ebe0aec56c4ffd98f20e8c63e4f5f8ad617347af87069fdf18543228091023a07ea7bacdad0bc53db62c58fa31b5b17347af872c9827173c61385271846153c27f8c251826162c2578fa314533d4c3674623897212fc262818500a2143411885cf0b8607dc32286470bd217b4329863b1f9209dc17682f3048a149c4c88c2715b2088c0d7844f0576067c5148c4d0b2212bc2b586230d9d282e0f9808b097212fc120818500a214347e28fe7017e08c42e7844d184e2acc29382b31846153c27f8c251826162c6d6897903ee088c0d78647141617b414f863b038936b62e1820918b33dc425747258e4a1732120cfc51fce07cc04580bf046200246a98d1500a2131c6b5839d074631646b68d7102c2113404886150c2e18642f485ed0be2194c315868f0c7a09046d681c504ee0bb4179824b0a4e148c6134dad840e131c6b5839d1ada003c009818102460d946a1812f00da32f44c5c04300f9090602882310122185c2f6868f0c2a17a43298fdb048e004c291836a83e73f1404580bf046200240f9839d048225dc6a98d151ada01a462c8051074635c40b0898b01223f0430c82f30be20bb431e82770391316604d8095192207f465e498b874635c40b0806900a23f14103898b0122026c04a8c91197a315681590309317014430c85f10c7a07244c2c27705e125de100901f0bff07f47e6424183e60e8c7e2808b017e08c40048241070a14343cb8d130bfe357a3cbc06700a206143a081f70c761c7432345ff8116002405f81f304820e1428681ed00ce08c42e7857d0aea05842268797183625e427084fd044606bc61281e1141617fc1548fc08bff0e5c486438580ce0e8c1ce8fc51a3e356c6d28161030a3f6c04d8095193607f4662424180ce0e8c1ce8fc50462081c104820d0bfe14f411f8241070a347c6ad8da502c225be028885d9f961d02298c85d0c790e1628683850a6201444b787968a6314341c28067204214c42f8863d0e821eae1cb8d5c8f5305d418645318c321bd4048853102c211c40ad84751a2230246878b11008605d403e438580ce33246a78d5f1b56010c02880810e820dc41c2863b1b2a17b41898fee8bff0e8c7e282310bfe143429586f50be218f43d48d5f00a21d023d4c5cf0f56153c27d87a912ee306a3d5c7ab184625de3a0896f889a344a2ffc06707460e747e282311a3e356c6d280510e82058431e85f10c32024405183971b4507ce004857d0aea13a47fe81f3172207bc54841f39ffa019c00490110aea15f42748fc5011602fc11885cf03e6344c0c287410c7218ec2f485ed0ca6191c0fb850d1a3e0e542a88d21014614f462a41f38b9e3ff40f681f30446019c00490110aea15f4274808b017e08c42ff855112de14f429d902d1aba36b40c2874103c218ec48685ed1fb6191c08e81f712e31494610496f9f8a08c441e8c1d159e40ac48690088bff173c7fe81ed03e6088c0338009202215d42be84e91f8a022c05f823105b20e542ff896f1ab606143a0863b0bda191c0fb81f512e220f481587ca92e3))) (q (q (ReplayFast.packedGroup 6 0x19c0fa466d8e4619b23a3c5810aea0a42309c6a30cee184a308c6c10c211ad635a89ef018a1f8a35ac0c30192209a2fec1690611178e36085f28b7b005c01c815302550b062fe86ac836f15bc2c08da7025a3f74138801d002e3f340db429b8e6203f639186b480c315bc2c0824501fa2294030812d01620b04442829b04e221e2160c5bd01ca16042ba829305de03f607e80618b7a091408080fb00c103f616085bd121e05a412288db11f2170c0968129002e02c40ba88e300b211a42f18489020603f464245e388d21b1436587230d9a1ad439b84530abe178a160c5bd01ca091444888f90b0215d416c82e305811c4e38a87128b7b243c122889111b623e42b785810aea16f443c827104de011c47b87470d660b8c44289a1052602bc02c80ef1912044c69184091a4a11a44718175086a3daa3a3c2450b7a21e42c0856f04e209bc02380c11122236c47c87490e8e1a9c6d380af00b2345c07680ef191209dc14381130136344c691822d0bda102432084751f8d247630e809091ef091444888f9114a0b7417786b39a323f1468145bd8b7a33dc096801701623334085805b190d16f6130890f048a236c47c856f0aea170c7e282a70556264445288f70d4a16f4397891d0d66232406483c5199e114c05780df08d205d447149918b22091446d856f0aea0aac47b85bd083e247446480c91f11247612288db11f210ec21b88e308fe40fa487c245121e343c7e28da7025a33e4668801700ba03e4645490f81fe0914084810f0d4e3f14030cccf00c23222353ccf71b4e333232ac6b10d9a1cda306c7230d4d0b061498884848b0b0412289911f8a291c681860d1a66055c0278d79025a00741028d690456019c803460d948e18347e2812d1fba007405882050ade16042ba85cf044a25241498271123a0a6c487460d9af20bcc185812d02523f7400e80b1025e33046708063012a00bc037860d0e3a1954121822b164308146b44a479f8a291c59085810aea0a4a523c5810aea0a4c335c2f3148e19ac56c4b21860e2cd2537c53d15a9264612282c1132229bc68949919a323f8c7d681d1164224cc4c882dd060e2522590cd171a3215bc2ba85cf0446077418385bb1a4e0be4590904b16513eb668b8d19060e0be459aca47150529be12281c3060e345c1228d191ff2091468c85810aea0a4452345ed80a23f240e28fad1a29091617782c114de345c1228d13045a014405f82f305e209dc1d0839b1a3e348403480a30bda090c68a8657040a1c340bf863d038909167f1824494df16042ba8fc505e2369c096801d052a08141228ff2948f291c16d82e31669291e53782dd148d408627083a509c919ae16f8a3885830b043359021040e40e47e28ad90b0215d41838293150628e416f8d791ad20c0c10690451a654086160866b1a32345c1838ff985f22a0a7d5c5cf077a154238fc5370a6919ae10382010e3e345468b8209041a3444658804305de19ac186471f840e080481b42c1840e16042ba8ff904020b047e282f1205e0a5417781d1017e409c6b2853504223eac0ee8d448cd73eec667810b00b63222160c2c10cd61cbc38f82c9204141262d1846d0bc5408663590209ff33fe468c812d1ff234647e28d03016203ec67050459fba330281cc203003a04b27fcd039040e41147e2812d040202c47fc504782fe080a160c2c90b860b0416c903905860954129904513433f142b785810aea0a4c4d08da704e1411610382011a2940e616c9039208a411c16e9048a09b00b402b5049a09215bc2c08575060e291c1488b2103a2077459485bb1a4e412e2778b32a09334441048d16a08f0b6468b830705f22cd2822c2e305b62cd4821c2d9060d40e616c903905c60b6c1838b34a0733f1416c903905ba3f142c0857505260c1c52350398b0215d41498a6e85830b242e19039058140ee7dd830ca07307b481c903b206e32240fe8cb1041a345a820c2091a2140fe2348d24a077081c68c8c951f8a340c81f8cc1206240ec0a18ce101ee34ca81fc20d1af140e681c903d9a323f14681812d016203e4670503b81620514095503983da40dc17782071a2e0834658830d1f76042c66750379b4e3f148178ff2a04f409c65f502f9f8a16042ba80bf05e20bbc14a81d1061a14d47ee8fab03ba0e12813cfdd06193e7e7cf866aa043170c2e6472d8e5e1cb47d14f659a2a143468f46939eca322223ac11d08ea34922a5c85305e2080412280bf0b0215d413b829505de0bcc1d28fc51fce17bc808854b012a028c80f83a107360e9c4868d5d198e34846d58da31b363f2401c8081062e113432083710d821a4c1b2501f873635ba2f7c22b045a354a2a5d0111f8a3f9c2be85750486195c38686370c7a17bc80f8fc91a26152c27281e11a82060c02d8fe5004a335c13481a68a97152c124501fa022354c6b581c9038a12ec0c08d7303c2350a2f7c2430cae1c3431e860320223f9c2f78fc9038a32447f4c00500ad17be8088d13074e3f040b08d5e8a9705841d38d5e848b02fc17782f305e209dc0e882870a6a14dc7d5854b074a0e9c0ee81df121a091412686570e1a17bc3128fb50456407a7dac04f1ae235ac7da81651fd1407e02783a7074a0e8403382491ffe05940968d9d1942353c6d280a5030600ac7e7c317002909164868cff04560914682865719f6) (ReplayFast.packedGroup 6 0xe742be84e902c2019402685cf0122185438d860b0d3a4214661838100f615442258469107620f41d98d5d098e366a41dc5250a4e40b408c883a9b27022c6c948458636417c1ce811b02c201940268d771aa635a411d8849204a12f631e823b05e209dc7fe444b8ba2173c1c9855100f6211408c8ad915a6148c56e437f809a41346cb431ba0be046c424837f1fc6416c1ca844b089a3f8c6bb85dd152e3f8c6b7806502c2013468180910c321c343438d770bba31cc2e185cf056e0ac418d84bd098615ac38587030dda15446b2853d0a2e318a424c09b013a0e546bf437f82360b64810857520be0e742be84e902c2019402685cf0122185438d860b06fe177482a8201040a00841b783951092046456c8ad30a46154456e5085804e01ca424c371040e013404886150e36182c2ba857d09d2173c03a8cc300f61544422c849108a148c4204cc39976330c26383fea0ab177408d806502c20b64810804d0122186438686870aea417c1ce857d09d2112c2e1905b18e6354c2638ad3056e0ac418dc04d023e0d4418d905486ff01946bb8201040a081c010818d06de35441b8837f005601cc66542e985f20ba282fc11b089a36a482f8d6d046e0584032804d210e42140485087823611346d4905f1ada08dc30c870d0c7a421c6c582f104ee42040048d5aa10f186c37b86731b5208dc0b082b90bba0ba417c8d7ca0bf113482f9085813635f2841c4c5097e3d7a840c04d1f9141fe13c8d5aa0bf046c2268da902c201940268fe3040a356c00e817f0476024430c870d0c7a071413b80ed05e2417c1408d8a82370e841cd811a9fef026c1ff4feb84961a247e44a9f809a3faa08fc04d069d046e54f8da51b56027402683a51b3a0c5c83f8d8f05e20bbc13b82f3023635c408f808f1ff60a1c6af8d811f9f3f2431c85f51b2b1c6c25a86531f9e14d208fca9f1b4a0c5c04e811f00ca0134840834f096a14d429b8ff70122185430b871b0e3a1a743238d94a1030274032804d0d0e1c3430c80911fef08ac6c0411b85e209dc6d5809d00ca01347f182051abe05fc0c68d4f0056015c300871b0bce005408d8ff6a0ff2a7c1d28d9d062e027408f8065009a057c83e8d71046a024430a86170c321c6c38e870d0d3a191c343834f096a14d429b8d9587620dc41b0837306ea07e46ca8cc92067081c819507d809a3f8c1028d5f031a08e48358d4ea0f7026c0498cbea0eb082c7af5069a0d20242837c0910c2a1c6c7edc69d07612a7e1cd8a9f1fb611340b08065074a0e846cc8d8b20ea368c178905f013a09dc05483fd193208ac6be4fdb889a05847ed4a9f87360e84837823520f611340b0811f00ca013482f8da30152027404886150c2e1c6c38e86010d3a18ac32381211b46027483b8a9f03e941ee1cd907a998b33141129035841a40d283dc11f20de08d41d08065089a368c04e8161009a024430c870d0d0e185c38e86470c56185438d869d0c020e946cc907703ea2a7c09080a500220d3483cc3f501dd41de0268fe8953f04bc2e885cf040e2a7c03e8083008a0e2254fcda30ba2173c1c78cc500da2a7c23483aea0df058483750718202342a7e7c5370495047e1d0811f0202417a08fc11f023a41c47e78d8f05e20a1c6af839b05e209dc0268dab013a3fde03290771fee35c283bc065201636027e7c065057235c47f183a1040a357c6d2817f031a08e46a7802b1f9e41ce1cd8daa9f9f013404e80910c2e1c741d285eb1f9e3672838c39b023a1134838907300ca047422683a120eb01346c58da3013a0bc413b82871ab63fde1198ff6a0e70e6c7edc3a100ca35b46c58da31fc6080404e82051ab6081c0bf8fdb1af941c615c811d073641be2268065074241b60268d6d1b463f8c04e82051ab6063411c8d4b20d7024401590698c32367c02b4beb8afe15d41a4841d1ad233fc6b88d7707fa17745f55067872a36aa832c3951b5d418e6c78d8d089a40da830cd711ade11341ca8d6c8c3f187c04850518572170c286844d089e2b640fc81fb18fa176416b9050a0bf342c2268d06a0b3340c82c505d9b12363c1ce844d1b15416e2f8844d1ae141666b482371b2504c6697813119b5415e1b883aea0ab0fec7af5053809a009402b50518312061c7af504f87fa341a7b2c0611eca34a2825ccc519961134822c50d06d5340e11a8d02a03708d415c80110026049c1b181fa87ff013480d43f98bba02a42268509024e11ec15b83ff07f23d7a81fc3fd193140de1ca8d8aa06b0bf415c8920a04f348c1178d68999f024460986150e36194c6678d690412351a42ecfe710ba3452810d021047608f46ab50219ac608e46c94b31966236927fcc3fb1fe70fdc7af4fcb9ad235b42ee844d184109fe13f8f5e9f8f14345594fad9f96071a384c7230e1215aa308c06f0c221902523ca471f130b6c16f8ab8948b291458982e314f5351615c82e69a4f0fd4240847e8f2717442ba857f00ce01a46978d6d0be20e741ca83fd083a12646b784850f25348e11a822b1af1340e11e8d76999f0bf41254bab84f6362a535c485076914c629881c8948f29ac16e8a3493df19ac54146498d8219224d0cd4512da3592487c90f1a51264620480ee921f0ae46bb46818e1a1a02346c6770d1923de81a809091c7359415c8d78910b15f42ba902090f330441b08baa8e93)) (q (ReplayFast.packedGroup 6 0x11ea098c2b91519048e02686170c321c74386862b0d0e04741a640f58b0215d4091829101e9048e0af8065003a02940578205024e048c15c8130823b057c08d806500220c5c09382b904fd046e08d8635023908de1d585cf0aa215f42ba82371af5130e1cc8d8c83130a1c178411d8312046c2be85750b9e0e641d183a71b2604746c483671af6154400480bf046f14f427488f111ea14a447d411d8312046c1d38d9307460e642be85750b9e04746c68551001202fc6ae84e9098e23bc478852511e504760c4811b074e364c1cf839908ca019402685c30b9e131411b8551109200246c58c771af2143429e8ad518c6047415980910c321c343438a9f09863dd2424c11b074e0e642e785510312364c2628237073e0e8c0328115009a15f42ba84e91092143441e8091023a23e456c852715a921260268d7d03e63fb241ec6190e1a1a1c30a871b0d3a013418b8a9f069a131c1fa8d5508fe14f442444c582360e9c0c4883d02360e9c1cc85cf0aa206246c983a3022a15f42ba84e90c72223c08e88f9098e13146aa48f9a05a2b3a447c83b11f118e602680551aca354c263901c8313046c0c486358136027418d436787320e8c6cd42519b4636bc286825086370e646bf41878c56191c347818684a30d242be8575063635720c4c11b073e06220fcc2fd15050626128823502be046c032804d0122185c38e862b0c8e1a3c0c481f9030e18d20fcc18902360e8c1d38da08313094411a806502be013404886170e3a18ac323868f0c72061c63d85210c321c3434386150e361a7430082b9023611941cc8da320ee07ec0fa8d7d098a082c29e834f07620c647b04187857208d40af80650b86113c80d850d06ce07ec0fc8ad906e2003c0c18189030e081c2ec8121025e0b5c0368f5f18d231bc02180848c73046c31c83a71b51212624083b48c73094411a806502be013404886190e1a1a1c30b871d0c8e18ac30a871b0d3a180415c811b2036212431c837106c20dd482981f9040e0e9c0408cca90930e641d38dae8c7301341a68d27075d094608d839f0c7208f40af811b00ca013404886150c321c6c386869d0d0e09447f18d6d111e3f8c0268317073235bc6b2853d076a349c1a642518c72046c4248c7104a218d61d18d9884a3046c0af80650c6a113c128463587463562128c23d009a02441008205040e05fc0c683a30c321c3431e86150e36194c31a823d009a170c63c8d7b1a9200ac0d381c70486071412882cd210531c611e815f11f30194026809111f22b7630a871b0c020134102818d1a8200ac02b48f9809a131c102817f1f59212611e806502be013404886190e1a1a1c6b68d531092223e1d18d6a9093131c54f463982360e9c6bb8fe305b240840af8065009a024430a871b0c0217a60268057004e00ac66590171aa112fe11782391aa911d60268d591ad608140bf81c684ff0e6c83641cb8502326208dc57d0aea046c0e58db504fe0e746ce84bf0bd214b46c78475023a002405f8d5f09d2131c44744759b6a11d411b8065009a06142638fac8a5b17a4032815f057214b22f4c09d20cd14b66da8237073a36746c083ff20ce13162e783ab0a7a154456e852915a912fe08d81cb1b6a01946b884bf05d2363c0af907c897f212413fc1cb04fe026c6c0431b89d2131c566427f8236072c6da8da504fe363c1748d710a1a0c6c23ac0091abd0c6e08d81cb1b6a0ba46b88065022a360405f88f90bd211d444842e9809a3f8c1008d5f040a0bc41778207047605fc13b82f3038a18e438d86530486360213fc11b039636d4032804d02be08f404886170e3a18ac323827f1fc635c428682b920a207ec007812084ff046c0e58db500ca057c026823d0122185c38e86471abe09fc6b8850d057206140fd427f8396357c08d8db500ca057c026823d089e360413f853d05d236aa17bc5091ebd0ba6026820502fe0e5c7d684c71b3909fe11e80910c321c3431e86150e36194c63e85c30496304c17b8207040605fc7d681c5098a12fc13f41cb8236417c18d81cb05d214b404e800920c514b618d811b20be072c1748d93046e0584032804d0122185430c861d0e361c34360869d0d0e1be40048d7920ba418c225c44b0a7a14b461cc04d0702148c61c4381809a0e0261cc3b50762119c1b8834d061e0dba422c52317390ba60b0806505720ba404e884520c90ba617488458bba2a5a1c0c11f06a20c3c233905706dd0ba611a804d0122186c37b86730c321c3434386150e361a741ce8da11b0a419422582e88397417c424831b02360e046c9823720be0e740b08065009a024430a86190e361c3434e863d108a30e40e5806502c2364c11b804d01221864386863d18e2330e263874098e3173c1d585511b2608dc032804d1aaa14f46388c62987318f4343844b03970e540e548459b2636246ac8d7b017e17a20e5c237009a35746c68185098e0bc413b81ca8703046c82f831b02c2019415c83810bba2b642ba839d0afa13a4569852315ba173c61c43818702027483243819ac6061411a804d0122185430b871b0e3a180432381f51b0a0dfc106831f19960e041b7444b809a11cc234834d075e0c3c1b8836e8637046c18d844b107b3f8c0048d688897211408d831b1b26417c424844b107708c411d8d5488970814010836f06e20e5410082070aea) (ReplayFast.packedGroup 6 0xe7418c41f180ca0134048861b0dee1afc30b871d0c56185438d86011fc60eac2e780ab0aa203d408d811508ea0e8c47a827f121e07c223acda11ad614f415c8ab4824706341d585cf0156154407a811b08ea0e8c478811b01ea02ac1d585cf0aa2063423a839d2042019402681231b26362c29e8c23182614341038629840235a2091c11b01ea02ac1d585cf0aa211d41d18123040a08040bf82070c4a358c2858d5e8c4b019402680910c321c3431e811b1f823e240e241238756173c055855101ea046c08a88f50a16243c091450b8a7a177461444758afa15d46d084e90a1506361d585cf0156154407a811b1af235ec6c2818d1fc6355411e815f0236019402683a3040a36040bf85dd1f5a309c2918c28815703d405582f108ea0a1c47944758c4a0bc413b8065009a0e9c1d28d591b3a08b40b0900b01223fbc6b540ab81ea046c032804d0b86189423a8fe3204e0e9c1d083a511e231e46cc8d9d1b1235ac04882b90c2e2acc55c871d0a1e176c3158647024e003c05680ab20ea07d223ac0f50c4a046c032804d074e0e944788d591b1208e404886150c321c6c38686530c7a11d425a85350a6e304c1258207148e080413b8fc91ad511d66ac804d0e8211d2312c3a51af517a64b88c1a8a1714f43414479869215d42be84e91af235546c28d810bba131c610412382362a3208ec065009a348c04886190e1a1a1c30b871d0c5607b408d88e3024e029400880a9069a41e468040f58756046c2e780f51fc604740048551031a048c0af88f11b2635a41cf853d0633362c2868c228247046c07a8fe3023a00241d585cf0aa2063482c8065009a170c04886150c2e186438d871d0e1a18043158687024607c415c82bb0566364c63b853d1852308c2858529023e0d442d183191ebd07c608d8065009a049c0018056831b238c6c28ab3157206262928ab482470eac2e785511ad235946bb853d1852308c2ee85291ae22a7c1cf8d6c823b03d41d3811d11e206247fd411d87420e9c07a8fe30692046c02685750afe047417782f105e609dc143841d0246063411581f317ca07c4555418d80ca013404886190e1a1a1c312847903e641c40c6904e83e736041fe8d0082470d246b88d6d19fe0c5c7da83fd0c521a341a6411d87420e9c08d8065009a048c69180910c2a185c08e871b0e3a12d4300869d0c5614d48298537076a0ec41b881f31b4a363c1ba82b919920494097807e83e718643868687023601344778d8b062e31bc1a6412387420e9c07a8fe3023601940268d691ae23594117812281eb0d241d5811b0afa15d42e780f50aa213a430181f302be364c341853d0bd235e2341cc29184614a460e45e9809a35544c384c70be907ce07a86030756173c2a8811b00ca013404885e90c321c3431e81f305e21d6c05f82772012355431cc53d11b907ce07a86030bd207b4032804d01220d242ba857d09d20eac2e785510d0618e46af8d571ac60e7c15c883d03e623e2341c1ed0c06046c31c8d5718e2358a31cc065009a024430b871d0c56185438d8601023604542628057098e000c6c9890f024d180e810883b0eb517a608a83ab01ea180c032804d0122185438d8601111e17a2301c3490aea15f427485cf0aa218e46bb40f5809a0e9c07a808f02c223c46af8d8105de0bc4179827702623f3c6b84131840a08040bf82071fa903d61d38065009a03d417882770262357c6c0822d01223fbc6344131826207b430185ef04663552301c13101ea0bc413b82ef05e60e84032804d01221864386863d130e06348408d5a831b019402680910c321c3434386170e3a1a3c30a871b0d3a046c18b8a9f06d60d3425a83f50a6a092429b81ef076a12041fc413181ea0bbc17983a100ca01340988205040200740c6820718d226841168d5b1a8200ac02b86010c061c6c38686830cae2a7c12684b50e3d26860268d7d13420c5c01580570c021c6c341834d07ea0ff40778d0098d30bbc17981310402081c02680910c321c3431e8fc1130f0bc413b89871aa904c60268d651aa608b404884c51b2a185207ac3a70236019407a8d8f20fa04c207ac3a100ca013463480f5040a063464c8d571af2351c116906a9933046c032804d097e048e0488615023a048c38d84b50d3a14d429b83b518df11b45be4c69874201940268d230122185408e871b096a1a7429a8537076a0ec447783711b1635e41ba8373182633048198d8681eb0e8408d8065009a35946b48d53045e024426286150c2e048c25a871b0e3a0fd41fe85350c02194c3158cff0a6e015c12380f5004e00a41038cbd1f76336a1b3c36718c631a46378c7b18e223d263dcd8d072e3622638c2b90bba2ae2637cc631b5e0e5c6d04c699ade0e5c6b54c6387360e946cd4acf874e41ca47acd9d1ae236d41ce82b91f8e3692296c11b00ca36d46b8852d0c463692098c1311ae123ce1d281011a09188e18b904488f30d34008831701d2341a1fccab9155e11b4555427f9fc601942e185dd04fe2ae4613847907ea0ae41588481090a17c463983f91a5e33fc0778179014a188a478c15f02c2363a477c11b02460ae42368ab8823b186438686870c2e1c743158a9f023e04746c542e985d235c2298c531012121261198fc88c6b1c7434744c5809a024430a871b0c02015c0028fac88f717745be427f8bba)))) (q (q (ReplayFast.packedGroup 6 0x9266be8d650a1a36120f8c11b204207c41a485750afa13a400885cf1a52345c68f8d13098e092409283990aa2348447c853d05ca3172124c4c700d2004468b809b009a09e429840f99a0203e466f4189891e106204cc0990136217c83d411d99fa03e466b411b874a046c7e2812d01620d9c08d812d003a08140f980b11f8a00441d381250736047423c84b5031107ce69190271ac906261748d6f1afe019c7fb411d823604b40588fc50736048c08e81ca824711d4684411d862e12fc00883a7024a0e6c08e804d023604b400e82051f8a02c425e80670122186438686870b0215d414c857f074a1074094806105d20624091834d096a291c02a837503e6092418581ef1fba05d41fc8cc8823700441d38125073604741d2804d1a2e347c6908d1d045e01a4091811b06e20dcc1ba84b51a3632c40228081040e0be41244603825a02c47e286030396188e09680b11f8a0044030850d0979180e09680b11f8a17a22fbc0111ec907c67e2812d003a02c410281f086cf0d9c68241f18022018425e85e90a1a072a03ac12d003a08140588fc50022018403a839f03e2058c6868d070a5b143467f41f19a06004403082e90a5a07c426385e99a1a0e0607c8cf485d3027408d81cb85d2341a03acfc50b0215d414c83490afa13a4096801d040a340c05880a5003e04a4097809d07560044030804d0afe04941d4841d06de0dc41c081cb17d6019c04886150e36182c34e83b1075e120424283f903de01d42f485231a7e3f7466545e9984211b45f143819a1603e467841cb9a0602740088061009a0e0429680670122185430c871b0e1a1a7434383af1872119c68681cb1ac514b66bb84c71aa50e061a485750afa13a4681809d009a14b403383808a5b35dc6a98cff0bba0a0453643818122185430c871b0e1a1a743438380897b09fc67f44798b0215d414981d888eb03e4674437f9a3a3f140968d0501620d9e07c8ce485d303e4673418980220e9c09283a10312347c6d28d5b1f8a04b468380a5050240fa13fc0f919b508de4948600831300440308361024504960b181671a163f14692412380d2013408d8091096a185429a871b0a6e3f6a08dc04d00d217dc54f40118236004404d809d024a35fc1cd8122824b046c008809b013a049418d8d791b0a11ec6c041258736004408ec09d013635fa07ac04d1fd502ae17e8a7a81531d1c1838055948e2912008c11b01ea0044054808b001202fc30180ab009a01542be8575111a237c46d852903de143429288d90f960e7427440ab815603d4008811d01520024301808b00ca01341cc812501220584174412580220bc413b82ef05e602ac07a811d072e02a4004860301161864386812515ba04c60268130824b12f46a940a9802203d405582f1024a08ac0c4839b04ee01946ae82871a12318c56780a902ba40fa0c4c0f5024a08ac00882f104ee02ac032804d1f921904360861d012205845674125802203d4055839b023b0bc413b82ef05e601346b78fe3040208146ae820702fe08b47ea40118156046c08e8fe306ce0dfc13f80ab046e019402680f5023a3f8c81380910c2e1c74347811b002236346c98623206d00461bf827f015608dc032804d01ea04747f190270122185c38e868f0c8e18ac08d82b9024e0494008800f014e04bc0fa8207041a08240c4811b05722ae40328399072a14b482585dd00fa33d40238d5083132ae455985cf0aa206246d7437f84fe02ac11b8065009a03d408e8fe3204e024430a871b0ca6046c6bb8d69204e0c1c17c8b1116261494125427f815608dc032804d01ea04747f190270122185c38e86470c5609fc1bf839b1b190dfe055811b00ca0ae40938125001e029c09781f5040e0834104839b19d2331c6a6804700f909fe7f1901e83e332e46b1411d84fe02ac63d827f015604743d58d58823b02ac11b81f12042047413f80ab02360d9a08ec11d01e909fe055823700ca01340f8902101221864386863d0c2e1c74323862b0c2a1c6c30080f5069209fc1bf82b91aae330c6c9437f8aea15f4274811b00ca2acc55c8127024a2ac400780a7025e14a40fa8cf506fe081c106804900fa332a13fc57503e215f41a484e9204202ac11b80f502360194026827f1aae35a46c984c718363eb4610817f0a4a0c661018207182509fe05581f1046e01940269021012209fc56e8d5284ff046c05581f104fe15d42be834909d208dc032804d2042024430b871d0d1e03d41cc839506320476102811d04010c666bb852d098e3f2a13fc5750afa0d2427485cf1aba15446d784c70bd2307211bc15f098623c20f8c1f1073602ac08d85810aea363415c8291060e291c53d41f1873603d40558d5d1ade363411c82050402057c08ec17f040e189207ac0ab023635fc07a811d0247048c0048d55017e36142be85750692131c27488d881eb02ac6bf80f502470e5c6bd40f59af2057c08e80ab0236048c7f180f4824735fc1cc8478823b02ac1cd8d7e81eb04746b240ab8756046c2e780ab0aa2048c004875b017e18e407a80ab024600243ad80bf046e180c032804d1aaa07c40488161074636020f8c04d0c321c3431e81f11aca0814178817f1fb107c61ce8d7d023614345bb418d840e411a091c18d0756173c055855101ea046c0918fe320b209fc0af81f084ff364c6c48d690a7a) (q (ReplayFast.packedGroup 6 0xae40328647030e07d41068cca81f3173c11285c31aee31cc6978cbd05fa04cc40587c30fe6204c407844f05920adc07c40ab802232946488c8b0a1a0ae40fc408d82420c2c296816f03e202ac25f8319011a357a2f4c4bf049235546b288e31b0a1dbc56c8ab31506177416f81871b021c7431d83a3201235ea090c4bf02be01940908201040e17c41cd83a51afa368c80885e88be304841008207097e057c03283a7074a404423a80a9089a2b3c2f4c0a305f23f022ecc5d11a623604226839b093235fc2428b0b155e0b74607437f9a5a40d465d416f86fe05ba296c30b1aa60dfc13f41218b0215d40908d7d1ada0ae4148830720fe0be4517450b8022016c64d44c59ada35f42e78cc482430e6c09044bd85fa29ca23cc03d00b50e0630d809086ff014425f815f00ca0e0423a80a9089a34ec17e809f0122186c37b867306fd11d61fc8d8087030eac83080a883e317442e78225029e07c415c83810896113469d90351991112e53d892b05fa083465b43819a6232fc6c08133089a1fe20f8cd65197a34bc6b8813305fa113440540ab802232446498c8b0d260ae4055412183e204846a982b903fa35546a98d5d0ba2173c112838f19760dd4106892482df0fe46af412183e205bc1d3812086ff09e46a2412180a212fc0af837f07020ae40c283f91b5601946c080a30122185c38e862b0c8e07d410390311f7604bc67880a7814e04821c0c3f91ae10dfe2e885cf044a0e3c1bf82b908960e046bf8dab041a1134495444b99920fe622680a887030dd44928a99041a11346c0437f8b0215d465e8d711ade11341ba8a9917520b8c1488a6282df07c40fe816e863301440af806504fe0ae40c283190c2e1c7432381f5040e315218cc2f71afe34e404f809085ef024405180a11a6109fe2e884991aca34bc6b88d6f05fa11342428b0a82df0c2c2e885cf071e053c1d385cf044a174424c82f7057209fc22687f915322abc53d892b00da05bc65b42f78ba212646b28cbd1a5e35c46b7837505fa121457941f1897e057c0328011191e32746488c9300a2028c15c81850122185c38e862b0c8e07d4103820d04123204646804303e23eec642807d014e04bc09041f185720e9c0f842b18a1a27ba046c44d18e2023213fccc91a7636ac09983750fed07c62e8849900221a4c6508c9d1916072e2428aae836f28e451a8361146504c615b82b10bb23d7a092c7f10fd60b743f6412391ee01ca08ec27904f633f208dc2b70562113c07cc5d905ed02666c78d330ba212646c68485181102366da85d1093202346d7408f84f2358a046c2b918e22abc2428d3e811340ac0bb4075910a14d2008c0890022047403a408980ea00441778fe301120c347ee8fcd011a152c81781b707090236008807500120bc41d38287013234040b28d80811301d400882f1050e3f8c04c8fff074e17da008c07501f20264044808f00ea00446898d17011a345417782f105e609dc098408d8022344c046839d1a3a0d7c04c8089011e01d402683a1011625e42fa8740811b046c04640f99f8a0902046c0990112023c03a8011009a344c68b808d0402081410382ef05e205fc7f0408d8022347c04c8089011e01d42fb8d1505de0bc4179827701ea023429b86410a6a1b041d284b50d162a7c68e409980ea03e404c8123023b0e84004409981320472091c11b01f20e7403a8011009a15f42ba8d131a3a345c11683a1011602fc27484c710ba1d1480540f981f2040403a82f1050e004408586a681f301d42c0857501f204747e28752823b026c0088d1681f301d42c0857501f20bc408e8fc5052904760088d13045a345a07cc0f902373f14120807481f3004468b8d130022347c0348075009a02448058619130a345203ac011207a004408d80751fc607cc1d0811d073a0d7c008804d0aea173c2bf80f91f72218468e85f101363f140968067003e0dbc1ca839f06e202446cd85511662107430a853d0a16177438d8c030d3a119c1d940f9809a072c092812d0132007c058836f072a0e7c1b880f90bd2048c048806700c633fc6b88cbd1fba1e4a091c6150e361a74091853d07610496008804d0249072e008804d1f8a049668b8fe70136024430a86190c3a1c6c38686c10d3a1a1c37c80111a52345c04d85cf072a0e7c69085511a4a112c28540758236004403a811d873e049203ac11b073a00441bf811b07420e742c085750afe04747e2829900ea0e541cf8d091aba36bc6d5841d050217741fe8a68823b12fc1d0835f002201346948d171a2625e404d84c50bea002c0e3411b823604747f185f7025a02c47e281cb023604747f185f7025a02c47e2801100c23f8c13f411d83e2046c008902106323f1408e8163024a0e8c682411d823607c48108319025a02c47e281cb023640840f883191f8a16042ba8299070240e409680b101323f142f480f9023a01a402680910c321c3431e86150e36194c3058207002201841238fc10a46291c7d681c906c200140c0828100e633ec10e8cae870304b40588fc50c4617a218cc0111a5217dc68b8d1f1a3a344c03483190746049218cc09b0022018402680910c2a186438d870d0c0218f41c08cf7050214c40e2852302fe0c621c0c09b132a0d9e02680ed04ee3fa40e241f1823607c47f186030bed09fe174827f0a1a0e02174c52d1a19) (ReplayFast.packedGroup 6 0x2667e28011190e322c6d380f7190902460488054811b023402a408f807617442de408d86c2023413d808e81230d84047c1311485023667e8cf905f609e45214089809e014467e400f802215bc2c085750b86173c0078fe3011201846358d191a3e322468a8f650a1e345c046808f03be076c1d385bb060e3444111826f1a4a0be4104894f012223f42ed84491242094c1638f5e811f00440538c88811b345c1d28d1d00a634647f18d15046a00446448fe71a1e056404f82fd011a076c8208fc0811b34646878d1705fa0c2c0088c892026345c7f18d150b9e3444111820910a102260078fe3002215bc2c085750b9e023464a8d8b1ad235e404481df03b616ec1838d47044609bc1048091089a363c1d38d930a1a023a048c90712f60aa44a04089811a022400880a7192902360078fe30ade16042ba85cf01220ae4055809903be076c2dd8307044609bc08d808d073215541d381210ade15d42dd82f9150e0aac4d241219b0609246c2831b0a722b5208dcd7d0242352a046c5810ade09bc15c811b011a353c090c2f90412248208dcd81011b113404640ab81120264053c30702ee40a402c409981220ae40078fe30022324c04c8307014e0be453d40a780220e9c34940998022324c64d85cf194a04941cc8551030d02460078fe303e6057c7f380110b9e32446b2809103b60c1c11182f903fa32f41c280950e963f02048c00f1fc602241838011192202448148176812300447f1805d1921023653d8ab7055226b2044c00f1fc63f9c00885cf011232546c58d791ad202346c9850d011e017401d803d007240a4111838502721f32047cd931fc635a46bc8011192a173c0ef81db0a9e36446a382230a7608244c6408d873634cc0aa8d79013e3f8c0f983a51b12014c048861b0dee1afc6b48c770ba2170c6c683a70932363c226848501322abc23b850f05660aec7fc40898616003c7f180110112326c0468d368113003c18580ab0112023c05340f9831606ea053c15f06163f8c0f98fe70b9e35946bb8d2f013e0bf4053803900ba077c0ed854f1ae614ec3bc8cce814f34bc63985d10b86053c0998cbc811f0ae4047805a81130e6c044408f8ba2173c01d8039205200fc09c83910ff220041b087f68113003c18580ab1fc607cc7f385cf074e07c413f85d90072022429a855503be0172044c5d109323f8c1d2808f02be01740e881db00aa029c044844d014608248028fc081573f8c0088c911926322c15c84bc814f34e46d58d6f089a0ae417d8a7a811f174424c80531ad636746cd8d35057212143b640899a86353c69582b9089a072a007c089001e00440538c888113003c68b8d0f013e34640ac8d1300a2347c03484bf01221864386863d04f217b2007c00f011e0c1c0088089192902a601f805a811f003c6ab8d79045a01446c580651a66055404f808f1b26024430a871b0ca602a4181824b0a7a130a054cd3302aa01946bc809f1aae014411680910c2a1c6c3298d930616362c0088c951b1e113405490011a8e06041818fad0496148c58840a99b2635e42be85750b9e153c2708d910a761a0a047cd791a66027c0aa830b1aae08b40288303011e0e9c6c7408f80ca11347e08a7b1622081c0f78628801f0044007808f1936029e1838088811f04842e7800f02de0e642a885810aea0c1c04780a701520a4417c80f90a7a02ac6ae40f9950a2ce41718a4881572cd42928279149902a60f683070b9e0e642a885d10b0215d42e18d5518ea0a440548279015619ac17a83610b9a1c9c381864f02620e3c035821901f20b7408d40f9947e03e448f4131836e0b7453240a78242003c0b78399060e023c2c085750bd20a4409880a71aa504c615c82b0814f31cc098408f897e057c0328d851ac636bc02880a30122185c30c871d0e1a18ac323863d014e023c17c8fc1031a0712053c011194a057c0328d77121e06140fa8207041a332c8188fbb025e029c67a41878022324464e82b90a1a29ba0b7c1210b0215d4183816f1afa36a46d285dd052241fc17c8a4c82df0c1c09085810aea07e423a83f91abe31f4148813185f209e40554125802232443498c711941046e2928a3a81f3015408c82dd024a01ec53240ab80aa113c2e181311669003e008800f193602ac69b801119360c2c046c4c50072142a007c30b0242003c07c816f011a061c17c83a3023504c62848a2f0262293208dcd3f18da34b42be85750b8613a469a84c7161e2a04597811b1651061e008818703fa323a0c3c18703fa057c032805105fa00441cc8201040e400a0c3c0110c4105be185812102de07f40c341f987f236d20c3c011194a322c3498ca105fa1774589416f861617440a7816f07f234ea0b7c5c305fa05bc1fc8c7d199204ce099880b0fe6204c08d880e82df36d4665844d0266202a07cc011192602ae0fe808d8b9e36cc100400f8616048425f815f00ca15f42ba85cf0bd2023405580f907320e8c2a8901109d205bc15c81f91802185c38e862b0c8e07ec0078185024e061c6b141fb807207d40fd82090a1a354469f82fd08362a1429f8db882df35dc6978d6f05fa14f459540f982420c2c2f485d10b9e08940a780f906fe02341cc8121061617a42e8814f01f20ae42e78225089602340c28051057212fc0af8065074605bc38e861705ee07e61288d9a82df))) (q (q (ReplayFast.packedGroup 6 0x408c00581c684df133418c826e8ccb011403f46519ac21a12327c09d0126026c7434647869e08de11b805685cf247402a82e68c8b00e403f4641816e03b231fc51d072114ae29c84b70a5502f605e812a8c7b02c40a0812a8c73025c019837900e517ae10481830bd518de25485888c67117c7d4463188c2175a194c329064e1622315c45b071118a612b8f788c4b182415b83b48297052c2eb462388be175a310c0dd01c602cc7bc461d86220d3230dc5e7068918660768617802e016a30acf9f05790a2e14582850b111846140863e8c17094c15e460388be072a2fbc54d0bad17d601083428be7063c0dd45f18b26175a2f6c18f037d17ae115897703ed17a600e80b902c606fa2f3c3230642162210fc043043e0e1c04045e59b5a14222f1c3ef090d01860208060852f03bc2da8290851f0a3c2bd82968bc307242efd015069d176e6cf80568bb3018c80745cd80a23eb2298c0510a61170e2e28f7481eb08b407a45bf80a617d22dec5c51ed916ee2318f7a8adf08cc3cb401180221a4a2b5cfc5205514b62e28fb28a2f17147c84057809a015a28ac5c70a29144e2e385168a23171c289450b8b8e144222ac5c908a911462e484508963163425841c580a20712039c06300e507de03381f6824f0194093434f80a60d3a037c06300dd0d36029834c86a7014c1a9435180a60d420e3c051038d072602881c881d3013c074436580d20d921b4c06906d101c6031807084d7164413543df8b1e0f7a1eec58f07b90dae034836a8a1317142ef42bd8b960af222bc5c908ad114e2e484528587172c16142bf8b960afa1edc58f07b513162e285e0898717142f244bf859e3d2a259c58d096512b62c684ac895f163425744bd8e2a1b7a23ac7150d5d113e38a86d288971c8c34b44498e1a18da122c71b0489106e38d86f287f319ec33243f38cf619421f8c67b0c650fbe36686ca87db1b3435d43eb8d9a1ac21c2c6cd0d590dfe366869a86c71b34318431b8e061bb218cc7030dc10c2e381869885fb1c0c36a42518e5e094217bc72f0dcd0ba639786da85cb19dc37242b78cee1a8a158c6c10df10a6636086e285031bdc33442498e3a092213fc71d0cfd09d639585cc84e71ca42e642718e4e1732137c70b0ad50946383856a802b17cc00a42498bd60052122c5e70029086615c815f046a0b9a0fdc051109107e601c805883eb171482441f388c23e3a0cbc5ad032d07c62cb8272839716541f641b78b2a0fca0c6c59507dd061e2ca83ea82df16541f841638b2e09c20abc59704e905562c985ba82a7164c2df413980223292099c011194104c60088c9e8247004464e41218022326a08ec011192d046e0088c92822b004464840ab8022323a053c011191902660088c8a81230044642408f80223202046c011191102260088ca280c3051c03f807d1eb605e202ec51d044501563608674806b08e4028815f1a8a3f2431e870d0ce100be33b8694801f00442c085750b9e003c08a8fc5060e0a4c030802f1936362c6be8d0717560be451780351fc635b40f78091044a088c01c8fd6806b003c7e2802f1a0e00d469b81290282191201ac02f1afa356c18385810aea003c7e282931a0e2eac6c582f9145e1d9c0b1804f045e0454030809f006a35b481c8207200d00d67e481ef1fbd00be00781150b0215d47e2829300c201a401a8fdd025204b40978141003a01543598d79198233840278095005e01747f18d690a1a08346c9806f074a183c0ec8d890e1a0e9c25a86871fea363a02ec00f006a3f7402a8cc102520504670802f022a1acc0278d79025a007409780691aae09f4590822d012a3f24106861080ab00d4007812902823f7408a85810aea3f141498061060e173c055805506c202247f181f3044a0234047805d03b60e1413d80919232245c16e891e80bb003c01a80ab025a005c02e408f801e3f1418380351fba04a40a081150b0215d4149806100aa0d840448fe303e602342e885cf049209ec048839b071d02362e78fe3044a01a46808ccd195e33fc17c802f012a0834053894f12420b940914089801e04542c085751f8a0a4c0308307006a02ac7ee85d10b9e04740478090806b01a400781150b0215d47e28293060e026404480350d6634cc6bc804f02ae02346ab8fe303b607cc6b48d470412401a046c303022a1acc0ab804f00d2018413e822d145e401c10381ef207235a201ac089001e02640348307006a3f8c0ed81f3011a04b40f981150b0215d47e2829300c20c1c0588ff10262058c027827b024102360348fc519f2340408d82fd014d00d600785810aea3f141498307011202640468034826303ec6684121813e0bf47e08a2f03de03dc66d408f81520e42046cfc5022a0184046808f0ba215bc2c08129025a0074058815304e201ec0df4089801e0264007808f00b900d61858fc50b0215d414c8069022a091402a83631f8a022425f811b025a029405881211a5a34ac6688281030200d40e28125802a178c3204121825a02c40b184bf1f8a0224090809f05fa3f04103903901ee334c1048cda824303dc66f411b9f8a33e46808cfb02b2027c17e8fc1040e082481c8cfe815701a40948141025e3f747e280111926321c7df8c81190a08bc0278163005e02ac47b806e81570044103820d20723242053cfe300a61ddc68283a505d1) (ReplayFast.packedGroup 6 0x16fa01cc76106f6115c22a864d06e2020402080390106019403480670dd63b847068e9d0286041c77244578ec20dec326837108aa020400d836e828b1e143b0837b0a2a164403180670b8e0e7c3778145033e09d43398456828b019c0348ef500c639f42c8864d0cee0dc40a2808500821bc20a2c06900ce019477080631cfa0514378c2691d391bbe3b0837b0b22145433b82008dd70dc4040801904051a1e26384e90f0519de2e3851b0f4a19dc289451585a6115e3a784558a361e1a1bdc37b0ec10fb61d6848686f70dec3c2437f85aa0b4c39c437d8346086a1bdc64d0baa019403480630ea20b5416685150dd61bbc389837f07da19ac1be837b06620eac22a873d066a1dc434387a10f221bc40c383c108ae1e52378c41f0de21cec3cf46878baa1e2424c849702ea107c343873f0e7713cc42f44558ea20b3428a86ef07da019403484650e7611543b9451580d2019c28a473b88ca19343a882d500ca01a403186ef06360dfc1f687350cd60df41bd845507561cec29287888e771dfc23285d50f1214244c685a50f321bc47cc849b02ea1cea39ec73d0eea1e740ba88488ea301a403387510a2b144c28a47518b8e164433b46f18efe1a1e21d8781066a1df2185c30b04e1193632685910f16147428c87570f4a1e8c16985c70cee01a403385158a2a1e9a326c06300ce19343bd86870a321eb43ac851303460b4c33986f08d0f1dec03180670ea2068c169878d04361a1c289477b8a3614743c7464d8c9a1d3c28e877a8c9b1644031806703460b4c10d83f3156a019c03181a305a6086c32582f70a26193422784af09d613b427987830fda1eba55cc0c90edd2ad62b08274956710ec7c34ab190ba0702557c4fd0fd92ab600e801703792aae04d85be8c8f161c14a45bf8c8e16fa54cc82f05962ab2537c3350e1529b62d3859f0b46317a534c10d1b9d21165328845172d299629385251721298e15682ab1375293619a88aa949313b42798b948e2b2e3438a8b868473060411c81c4948f129c0114a458b363d54284436586260dcc1b24a438326080a19dc03709560cea51fc18b03b106560ca81d69477011403e4a399baa040474a4a35884a10a4519c42b178523f626388fc8e93117c0b743db878a0f6a390c72109191ca63a486490e5128be23086928d7b117c1e6816e88ef1af423b49ef830207124d2c52709950dde71583771b9126862c185770831139e2cb8f6289c7139c2bb84e2931b166c28449878a3a01ec1c94985834612ca323c013000a191a4bcc49f095925de0b48f9692e30f0c1ed494f820a376a4a0c0ff1b9d24e66ed80fb1ba12486087810b02023a4248fced5020238b22f1cf8b0bc61cda48bc5af02a916fe2df81c6921f102c0774907830223f611d81c68d230ebc2edc5db0d411a061b9836506721a0434848f989ae1c9a0eac19503a923de17c824a824f113409348f587a623ce196858891e30a9c43e48ef8b2e3d9a471c2710636142a35cc31b0d71237646e80c30192208a46ec7df018a27aa46cc59d0b71223e1e688858b6a1622430c4a10959212622e84988dc711a437185650abe142c3a18508811714d404546e388d21b8c424485f8b3616e21ecc56507b212c242ec5b5082521262348450907b148c251850a9077147403d82248dff113c37f480b835e08823fcc0c50edd066e2c7825505c6066a3fbc49f0b1a3d7a3f9c2f1060d1fc63f88e6306e6397a3f8c37506ee3b3a3f6c5ab02a91fae764827d1e0910e621c869e8f973d4c26247c3866a12b23d5c38507b5198e17e86628f2f116421a86928f2712842574779885e1dde1e283dc8edf0f0c21283dc8edb09c42fd85408cdf0c6c337476784e20bf4256475b863614423a5c6770a211d1e6d684c48337172c164819a85830b041ee46838d061c923a2c6a307b51d062c585b90e221cbe36885f90ac212ba396c19303ad18562e285290bf21cc438f419b83de18520ccc19903361622395cf4d084e119c362c0fd0d8a1222394c06704562472393c18b03ba075a122c05103020912391c0691f791c7e2d084c48e3b007c37b8f5101b91c6e2798b928e2b13c42778b8a8e1b1cb4387470b894212c2383c37506e63922081ce51020638e214dc29b08a517ae28685ea8e0737b42868de68df3012c01146f7894a16cc2c441f78456060c10481f68de712dc1a746eda01a091a02cc1d700320162373c53d04951b9605b80f08dc70fb439b86b906361494285855d0a111b864dc82d3127117f616c85fc8dbf09ec75b46db893e12ba36ac3c308420f72369c49f0a4e12bc26682e90d9d1aee1e186ba8d9b0f0c210846d1f2a0f72365c6d1095d1b0624486bf87de1cda35dc42103ea0f7435487328d6715ec0b146b188b2175a071c459030d037e071801701bd1abe29284c48d5b02c409546a78af23e1a1a3c44f0dd50d061a0801b068d1a8e1c282728d3f16b47c3430b86160dea34ec46909111a6e30686d1095a15941ed46998b6a107234bc5b505251a561e6818c8d270f340e5468f84ae07c2343c2f70c951a162cb85d68a2b149428a46838d520f721f8c3f104e909fe13f869e8cff06bc314467b81aa05ba33bc2f71f3919d606b81f08ce70fcc10d466b80d2018c335451380d2019c289467181ae055a335c3ad06f5144e25085128cd30144345901918fe)) (q (ReplayFast.packedGroup 6 0x1c4a662c4ed0a46082a661c42b17d91ae635c8f569983167c5fd497792ee0c22600c39f180132fe2d88589148f12945234cbd97d6008a65dc33d02dd32e60258343004206ea201c6550805114e2b4845293330ab44cc49a398c6268a65bc1ab0366008a537c27507f2032413543938a320e4a4dac33515b229ba107c3d30ded082e2c6820b0bf23e744da86fd05ee150c1048c968417082c37e86d10dd21e4c1078c968e5308ac3944cb18b723d743c948638346218a657c3351691329619a8b408f971f2c37d4ca3886e054a14dc5a3079211cc14d8f8a8d831b047c54ca194521e4a5f9c46317e51d0e64b87430985327e2c78b54993b26f4167890a8d8b10a43628f4c993707740aa46e3854e27aa105c4a10a86082c10986e3192d2f9e234846d17cd324e2c68c929933149464b471b8e36325e2508510992b03bc14a4b0d854e2c32648c2cd05a62512593c2a7164d086e0d1821b19221e4a649c5c71ee22182648c3f30db1323e14e8a588eb709c4250875a991b1ae42854c8b95ce0a9c4e54c898bce0d0a59ac58d16691e762c689b487b70cd41ed879d0965321e060841f07b9321620b83a3083132062148b4e98fb10945b140f781ee122263dc3d30b111aa63548c7707b931e67c1845298ef03040b14c7588da1e3a382c3ef0e0931ce1d68b5a98e301140a84c6f847e150a60ec0c90ef12eee2e38c1c976710bc5c14a35939210bc4e14a3394c6274c1538aee8d0f28cc3438433146a2eea519ca3318de2e0a519ca33176531be2118b6298db03bc14749bf875a27024d1c9a3054226fa507cc6d141e119c5014c6d88da11a44fb4c6b888a061a634c42b16c5318e1538c6298030e746004c6385560a745254c558b92171c612488f911e0e4261cc32f0045309e29285a30989308e292850b0aba131260ec5c50b92309a60dc1a305a63dca607c46d1f4d1ade18f836e88eb11d435b4c09973213cc5c44c0181da10725f9c5190be11ebe23487ae90b7068c42d4bef8cc2159e2b3826a97d716cc253858897cb11cc2348bf28ddf0aac37747c985aa0b4c3e44bd59eba16e242cc1a310b126661528998979f0cc4060816e889314a422487430e3d2f0628d85508d8f1b1c42f47ab8f561b5a5d5c3c507862fa25d4c1a312c52e4e19a8b4696ef0cd434d4b3585a62cd259cc06d027d2cd60d189b496630b5c47f4af588b62bd2597c2990d152b6656c86d68f3f107c3cf4b2b88da1422594c43317812c862d982948e8b163c3a24b118b1e2c441394b1385b2170a3cac79504d52c461c28ab8961f0ef424c4b0b8b5e2b7257ac3bd092d23ce19588f295e709c418d844895bb13fc0aa4449894614a428541a78892069a021c04300fd198e331826a95b30e141ef4ad5865a12a2567c44710b91d661ca8758956b0a9c57a4ab188462da2351c6a307bd29ae1e1868292e30cd44b84a6588da3e5a511c59b0b4231124dac5c709423162471c5c70942238a4d9cab1082926962d884e8930f0b2c3ea48f789e62742478c5a308e6170a447c395072521261538b248ff705b440647e388662dfa3d7c46d17c11eb62798b9a8f4f1e9c4d382c5137519ee22f833f0cf51e9e16682c714e51e9600d81bc8f4704b40a847a187a6008a070c01f00360382377c2ad137919de37786768f3f16c4209479d870a1b5a3ccc52709e214b23cac56907b91e461f8813e8f1f168429385088f1b11a47cb478b8f162f5226fc5ab09bd1e2e2938bcc8f1314942948b928f0f05542e085ad087d1e162928529179d1e0e292852914451e061ea85888eff11cc5f7477d815e0a523bdc3d501d61a623bac77518750aa61548b8c8eeb11a46124773814641ba3b8c3b90eb30e842a847578a462f4a3aac2dd15911d4642f85b90b3e280a39fc3850e32217a39eca6517311cee20f8f868e731494296471b86361cd426247138a4e1c7a378c2c705aa1fea377c2c705aa2002375c5c50bf21c4442f46e78fca0b2c4da46e3868e12ba369c42d17191a4638885b88d0f10b42108b6c8d0326c416587de8cef26cc16587e28ce7027434845e9815e17a22ecc0950bb1193627686d28a2b16844d244858b9e018222bc22f11ed1156189868086ff028c37340f5813603d21bdc2cb1f490c2e29286e2824f05840934145855a23c20a1c595111d041e277871a8143028453540b188c6261a01cc4ed0db5002e03280691a3e0e7468e80671a2a3f8c68983a11a5215f42ba868680030dec3c380390002002a043c0210405002e031806700d239f428d8761001607fc737400b8a36115a000c76106f619341b884550a3e1d841bd814508aa00e432683710baa021c006800b0002018c03380b1020e0e541d0839d1d0a39ec0a18e6d0a2a370402b860112523f4c1a786f311fa12d474187271ce5050e03180671cfe01947348e8104d2390c0a08e6b093212143aa81a30f39041e101802106dd02c63b0837b08aa0dfc3b087850b8e19342c8806900c6041c05883ab061502c63b0803906f6051403180671d0239fc05881431b8200f401d8e6d04d2390a058c03900c6019c73f876106f6051422a80651cd23a041d081431b82145473682691c8602c406d4515837207842a94143810e00040a1805688af1e040d1874e8287021c03180670c120adc1da8a6b090205e4735410786f611541004081898e) (ReplayFast.packedGroup 6 0x10725d9cd1d176537e67bc8f9b1be7011c06e4de1963e0a9c50d4c358e6229c6262859b186920e641c8bcb159618bc60c47558eaa2c924a7c94f1be60404757494f8226253a51eca3d14e11fae3f58211041239723f5ce59041a3aca20bc5b5082d08be1178d6c8bb702742ed83b186e60ec213dc27b0fd534b641280c90fc1250606480c50fd10b7e16f8d2c8feb0b4416287f492730b3c16887c4924324844a089389b870eb42464c8d8786108c1ee43f1878a03141ee437b87e20dea228c361191a1142471c58d11c534ae28e8f628c970b743a34217842e07bc695864a9b8307440f445d9804e17626decdc11bc236f41048dc29bc308341088df88d671acc0aa44ab9c7e12ac72447038e0637826fbcdfb0a1a38226e0cdc11bee08547054bd58a3617c2430cbd510c137b616b85f893c327844f94de783a214026f2c4e90a01376e2c98595088537567ae803893c30cd44f048e189d2141242dc85b11c137460fc82249b9f24a433e4db583b2078a6d9c49f0ecd36be5ae89d30196207a369cb7f0da62d526d6c0ed003a07623dcc86901961ee26bbc0c913a50b0e12981ef0585328665086ae907b148c6bb883c8c6316543184dab89d207541418588842f0b2410b4da98d361a422fac0190be9021602080849347268c011404f809a013c0298de49b1b026c29f8d8c9b4f11a44c644038b46100c7c54da58baa08926d1c79708b210d46d0c049030d1de63bc8f8d0915308e230816e8c570ef43154bfd97fa10945e84a8d83de2a241b08a8c8ab3024c02b431b8b8e368418d850b184615646d64da18e6a09c42ab84c49b3b07440f24d9b89fe17026ccc0ff021e04446f44d978b2a1ac20ccc19904053656106822b0485364e094808c9b1f005c6c74941821205a449089409b23019c0328e689b1f007c1a14d8d8456092a40bc821103211a440b4d8b816e03ba58ec03b1eed20de0dc80f90973095c023816285cb12e4483864305ca13d2334c669069e003400985cc902720dc58e816d102520de0b9816b106d36260fe81e29b0f146c1114d85815e03c2124c3cb0491360e02581be9b0312941ac84e48e7f0f0c211873f07b935fe2c687410aba156c62c4d7d81ae3e6a67ec19f0c5116a667e85a89a9f165c6a74d7ba08628a2308c2791aae18441574d79a0861aba6bbc3730a810a3e0e8828e9ae70b640e182909ae30c6439a4a298e2628a401c4d6f955e245c7a781e49abb128417e831b1aba12ba6a4c04b1a911d6e2c6875a955708b4555441387320e5c2094d6d809a41a26b5c2b70cb50cee1b9833a9ad30c5c1a646238a32188a6b2c09b00ad177e0c085de9ac7094c16382be84f709ec13c8eb89ac316142bb829484a3172c12982509abf172c7d042c1858216e26aecc97033e07b41114d5b8a36153a326c07f045108e60cc8204824b060409282388ba7168432644858ba612121bfc23106fd342e03d8d0a9ab302bc077471d80421c721c6c58d1f2d0e2e1c685d50715355e13c82389aab08bc48e865908ad177e26385df11f9354e2c685f88e5f16343974d39818a1a0a691c1af1ef1344e12d8162860b0b3c11f83049a0f0b2c2fc462f878a03141ee862f06f52ca62188b288e1b1c3442f486d855621b228bc4690a2d33d60758c8498c703ac14a49a39302348a181cd131e260c0c774460b83de182a4ccc9a318c62662606c59b19e92fa62d984e497cb2f945f48c0c94e329c459d4c7b87a60cba536c5b518f5229e5368d06828b229c0a28d3891030a944404d518b02175a6a7c2570ded085e0f7821688930d842244d4b8236352c04747818b621e026a6c2a51481352e100854b041a045251cca39021603ec6f44d49863e008a6a3c2ab10fd351616982c71259350e16482c712293506163860a9a7f05bc69dc58702c533d65368cf49a730aac4334d259a4a265a69bc5910c2929c656f82db14e134d612b8296910b095c4424297852e0a3a699c3971a630e942a94d2f915a1aec4594a4b8b6626042c44a3d947a292a696c2dd146134ae17b851098d310cc6344aff95fe0b745544d29852a349e05d85889a4b31940f78ade9a4716d43c04d21819a008a68fc25904b6008a4c0c25d1a3d103620684070b1125f6234897a92eb26044be846712e9347e12f80229a3b10c42198b5294972a1c1718a4a97d311b45f44bb397662d7268dcad70a522b42584cd05161134662da83d504be162268bc4611ea2008c06781ca986b130c38f8c1f08d230d268acae1085a2b92689c2f905f63b9a688c2a710fd32062178c8094f711b423488ce914f05144534887914e0a844434a3d85be0b7451e4a7994f611cc53c4d0f8b5e3432059c0b3016a1622686c25f0521342e231863e9a130b743894d078b3a2ffa584cb0915fd34162188ae099f333e45ac4d0396ba10945b64d01873e3dba584c425161133fe218895299fb254c211895495632ac45ac4cfb8b62138267cc42516d116a64b5842512e511d62d483c906c211cc668847508a133de22e85d699eb16845fe4cf19312068c5124151870e0542674c57b1f0d339e18e835c99cb07a423c81e499c313cc45d4cd188e6334266fc3c3119d336e2d984e099af32dc7bc4cd3855a2bf2668c3c91efd333e19a8b4a999b147c2eb4ccb9326068c5154c7998f23e72664c5a308061422663c2df1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x3944080890f1c71027624186250a25015e34686090a25001672080051c7e03cc72b82b1067500161168053013a00bc1bf8e5707420e9c7268e5300d20c5c02b8669123a3ef481184bb18fe180480c8e55069a0d4413b800505c1015e01781651c7200fc02b8dbb1ad21a2c3468c7f0c120d9a079c353045e36ea033ce57074239341d38e53062e01a40bf8053013a00bc6538cab0386062c0c98e3f1c8608ac10480bb00ce247481187290a7e192480c81f7069a0d3c287835107f60fdc1fe826f1c720ad430b40bb814a13da05bce450a7e0d941d2839d1cae393405b818b032638fc2f58e42816f0e7472683a31ca60e9472b8365005e07640528065067502960b281670c810196026806904621b946b68707004a0c740114055845a00bc6cf8fd100aa040c13b80ec80b30d941da853d074a395a02bd079005f0cec01781c6800b001402b40559aca001600281c4805f015472080f3132a390c02880b71c7601940c080a51c960e8c1ce83a51ca6393472b8161089a143430f802f00b1029602a8e4101e62654721818500a202dc71d8065030202946538cab0176395c1d383a11ca639340b08381204617343169019098213240938d6905660aec7f940bb830a02dc71d8181002e23f4263864308361a340b080bb1ca60c5c1cf8e4c81e700fc1d98dba8177047c32d4059803e005c1b5836906260dc41a18e4880ab03cc1438e47016e38ec02a809d1c9e0e541cd83991c9a395c729844d08f5015602c8e4b00a602dc71d80f3050e391c0af827700ca060448e805501760be472240bb803a08641d840b98736395a02cc0b71c7603cc1438e4702be02e405d8cad19520a342c4827700ca060400e84d903ae0e941ce8e571c9a0e5c1d18e4f1ca6027402c844d0bba1e6c614891d1616015461582ad05d503ce05d80b9003a32b465481d901e6392c26c84dd0b1103ce00e81d9016e38ec0c0803f1b7603cc1d9c09b1c890ec61028e4281e700fc6dd84b500ca03cc1ff81611ca610242de40e981d2189c6b44181803a08140c0406780ce0824609409d813a0cea1b2c09b067700fc6dd42e5846214ec12541819c8608ac72240a983be07746dd8e3f074a08bc72540598a7a391201fc03f03020b940548e490302390402c8e5509760c441a790190d420e6c1d08e4f1c9a3914051853f07610b961d28e4a84ff1a240fd41818152395c13f80591caa390423c818084ff01647048e54830338fc25582e480b30164725833b1cae00fc720805f03c238fc722839b06a6393a01fc05b007a00fc71f8e4906ca077c7228e550302392c188827f1c9e0e6c72b853b09e90d9600c81d706ca395426b84d51c960cec72b4365807e00f425588b483030e5c72783a51cae14e41ce8e4d09d6154c054838b0e0e2d2202cc1811c82077c26b805883030e741cb83a3074a395c722823b200238fc0c081c300a239340348e531c9e028c29e80a91c921c1c30c81c50c76190c7e88635056e408c1b2846b0765186613b8e4104fa186471c46e58a7a1dca32dc05b1b75190671c8617850e391a2efc0b91a4d0d461fa83fd06a113de0b2816109ed16f60898e508a5f179c37c4353830208b405183a70742394c726806900a60d4c345901918fe408c0e2816502c209dc27bce390c8238ea1a9c31709ee0d3c25d8e54845f014c72280a30056015c30089291fa608bc720822d03020ac40e28e5704ee0e9c1d08e531c9a1c8c6b4816502c20fd471c86e51c7508be72280a30056015c30482b70c0e1964300892906a612d42958e57074e0e847298e4d00d235a41fa83fd1c7236b46c582871c76391c0af822e8a57391405182311cba14f439682470412390a1a9c0a3153e39341d08e570a7a003600683b486a303c471c433b80b602a4724833b007a38fc2958353098e1a2c63f890686770fd419d83fd1ca60e6472283511c9d13de18b8d69069e13dc72b84c70a5739040ef805e89ef0fd41d38e5307fa0cee71c861701dd09fe18884f71c8a028c29f83a11c9a0ec413f833a8a27027402b44f79cae004c722446f814614fc1da43518152392418880131caa017c2ef8e2b1b75003608f8a9f06a20034726846f1cc513d625b84ab0de62cbc27a441b80ce25ba1bfc0131caa0ac4170d0011b75072634481c88563028c11d8080838f040471c400d86223924003800d014608c40548d6d1b75004e20d837f083612dc118853d0146014c6538cab048e0b3c009834f0d16406414c82b10d4213d427b852b0a5e0ed46a98f9d0e620bdc289902305c211c47d140138a7a08c4051841b048e0b3c25b8053001a004c1a8868b20320a6415886a1204613dc29783b505c211c42de4013801a14f411880a30836091c16784b700a6329c00986a10dea408c1da852f08de168c17085c280270c447248013000e14f411880a30836091c10384b71b3e3f4402b81c71b76390401f865b1c1a38fa32dc1db01f1106e25b82310a7a028c32b86530cb6406420d82b70de60d4429783b5062e11b47268e63873e394a72ece45046214f40518e2b1caa397c32c8e5d0495397e34586070de6001c02b4e5d896e0a6472cc2ad09ed38ae11880a30102390429e81dd1c7e00ac02b86070cb2091c1038e0d8412290c72145df83be078472085df1c7d382e00f80ec9c1314ec7224353898e0c441a941898312) (q (ReplayFast.packedGroup 6 0x228a304c3bd0aa9181e1568b1e8c03134414a45eb9fc60882241c483163205ac41945e9901205cc40c45e3854e21d2154cae70552272a2edc57b0ae6176a2f0c6e7058e0b5440145dd85aa0b2c4d545db8b02161c11c45cd8de21f7437882cb135d16fe2ca86228b7b2f94615437b8b420dea1a9c4ed06a5071e23081c68adb168c5954569812a36520e1c45b0385159e22f8cba8ab33f346a5452b8a3218aa013c0270ab1144e2d88d80899316dc26445118a3608a2287c14703ed018e0318d908a130f346d144f784be34a2105c5c7041513d62d18cd089bb171c66244db802e17a226bc597110913262cd88a6857f0afc68144c784ba2faa260c5190ee112ee5b08b7d08da2dc225cc0471f2506fe02381be80df0254376806e86fb08ec1be44b78af2191a255c0d5019e291a241c16d02e6203a23dc335085a36a2237c46d0bc511ae28d863088af356c1cd815e88a7149c18a442783a6067220dc58f0d05104608c8c7887ff163c69c43fb81d20d0a0d3c1a70c1d0fde2c586ea87cf16ac7c343b388b62c3a1d8c42b1f410e061c08c5b0a5231821c0c5250a4e315a1bfcc5f18ce148c6324297852e03b21bec4c70bc10dee2518529099905660ad81590e190dae2c68c9e86d310c45de4353893e1e3c6b88514862b1f2c2a042bf885610c45a7426b990231f45a9421588be061a070c3e901c102b610a87eb1cb5005600a891b06d20a7447f401586d2258448b80ad127600544ae8b0b10a5094e12982c704d500567cc841f11fe005421b843b12ae248c163895508da168c2e2835316260d4c4bb401591fe030400a82c7124500562e289531f32107c27583530d0615944918853155e256c00a8306815b0da415388fe802b0b1c12985cb12b209dc1a9874d0e9e0b644b085a10a4e1c4c51487310e661cd40d281a10da219b438484bd0bf612b46a082bf062a13342a1822b015a005463f89ee832b065414a43698c523de412c8853155e3f946da436799d23de21b2c43b0b810d4e2c6895886a30d8435c850a827704ec244434f8b8a331a19dc1a30da2197c2b384ae862f164421780c9062e164453743178ad21a0a189c42719610bae2798ba285cb32bc5ad42e181aa0fa461c42c381d212a47c0801901b503f6398866d01fa114c15f42bd8b1e1a8a15dce2706ea389215bc7f11d99038602480e10689085603587eb1d62085475d42b58032007406e4299853222d2158c0d3019a291a14cca4d11590a3627e891684df34b406280c313d90116022861a849b0b6c1718af0846f08dc6b4422f816a1e8210cc5110cde0af210bc2571a9e32f2104c2cb06f507de020807e838f071c5d181f7086e2dba0fbc45f169a11645ce882116fa0d845c2846702da1b120e7c32906b9071e15583e713aa0a947cd8a60838b2f9461f41c38ada15d47b34193885a3e820c2c01d002e06ea0c0c3ad0a8105fe28c8f5882bf146c2aa4137867e1d22093c4b90c51047e12b8f790d2e06d40758022820f157c2ad8682807b00f40df41038a3a08a2074c01f0036036a05dc0bb018a03243f240bb9052030c4f84007800e3a2473882091d0502e642380c3145502de2338c0281532f8c2368c06814b302c5f38c28814332cc65a8790813b018c115820d1825019e6cc894e80cb094c16a81a3058607bc1be813704d50166211897080af11846354055859226ba026c1b501b207c201fc0231ea20cf4611402f97ca1422015c5850aee0a42012c5230946085a009ca39020a044c5344007800e3c2c1088ef8800f08541068ef6800b1c540838a49173d000e01780051c96004c1d18e5302ca38e40778013000a392c1d18e5302ca38e40038e4f000a392c0018e411c8a00fc6dd840b08223944729848300aa1a8402c4013807e36ec0268e4506ca000c720822d000a392c1ce8e4d0e46194c0038e4f074a395c29e824b05e6004c1778e46802739140018e41045a0d9401f8dbb009a0014725839d1c9a1c8c32980071c9e0e9472b853d08ad00360168512800f00141cb8e4a800b0014727803f1b7639141b280031c8208b42df84c70171001600180051c89000e0018e4f072a393400680071c95003600183971c9d001e0018e4f000e0e64729400780d2000c7278e4506ca00fc6dd80071caa0e6c72b823101760ffc6b684b500561c9c71f40079c8a0d9401f8dbb0736395c25b853b1cbe196414c8e5905c9000e7228365007e36ec02680071caa14fc00680b71c96004c72b8067074e0e840ec8e531c9a09dc0528069000638e41438d551c8d000e1fe80e91ad2000c02b400d807e36ec72a8e450a7e0eac1b2802f001a392c26d83a3073a0d6c72b85531ca6393445d81d1039e03c40818064801b12d401f8dbb1c8a14fc1b280131cae0e9c1d08e531c9a2a7c34590190cb21a8423780a1090238f40be82f31b1a093472182071485001e722803f1b76027472580a9096a135472b8e5d046214f40068365007e36ec2898025000e00ac08f8e3f0d16062c32c81bb040e091a006c53d007e36ec1b286010c1224a415b800c815302747258e45007e36ec3938e3f0056144c30386590a5602a403381d68153027472587271c7e00fc6dd802b0a26181c32c852b0152395a04ece4506ca00fc6dd802f11f20e8c71f8e5300560e9472b853d0139040e0b28e3881e700b42ed409d813a) (ReplayFast.packedGroup 6 0x2fec6268c1918662ebc1b0872a8833131439887370c1a0fbc20c87af091110562db84eb08292b060af8aeb0f9510562238ce5050e10524abc8711d5121de2e58ac08ef30aac43b454f81ca057c2db84eb1ab60c1c16c884d061a154c0b4839907560e5c2a78f9b01823f940f4828702f2035c2238415120e2dfc5c78b550ef22dca483c4ef120e2a44164895a8a9f0394426830709d6154c1cb83ab0a9e0c341cc8169177614646ad815f0b6e33940bc8287039a0a245778b0f088a255c7f281bf03d52c3e1e6841c95df16dc2c58bb315d602843908b7e95d713bc15589cc920f13242c584ef172e29242e1484d82be185e48388b489c3213416982c7109d057e072861702be1384275839b1ab5057e27580e50c2e057c270caeb0b6613ac3148127030a20dc523853309c12bb612b8629106e2a7a438c2ab0cd9213643282c91099216642c887095d70aac4344ad98b2a3d44525492d859e24b238ec01b0e392a7e14a825701de02bc0b1438f81b225da022c389008a0e3a545c7a11f35187e284861e931b36840e5461f8686187a32ac583081e2fa21a4c1d10b660d221b4c42b06d1185e27584039b3a11e46e0434984ae0b7e177829081cb16dc00285b70dca03942da84030b6e13ac0e88513153e0aac30b40e58b6e00142db86e5080613cc5b581d1080613cc2db84eb05be10ac5bc83c90b6603942398585069110461e48473082110062e58a4c8693166c2d98be909c20d2429084010caa2632201c5b7000a100c2da85b709d61b940e88513153e1f2a4bbc0d10045100e2018a8a87ff0f0c1ff440396ca16dc37285b30b6e074416f89770556272c12b8b7301cb11cc1e48291052a0b640728402958b0aac4fd4ac18b8e2b1254fc2571f361df44404a8b8b6e001227bc4f719292a2616e846d0d81220665b862885472204151888294df0f4c65f4a6d9ea2085228bc81b05ae256a07ec2cb05c6145c234811901f9182628c860894d710d430f4a698fe61e6a526c2c91aa5292625d846908e62d8a520c51909cd26860f7871a924707bc64c48199b1208a2313c95700f62682175c5251ab90b7e5c782eb17410b6e22d88ee849b0b6c52082db049a29ca16dc62705b60b7c53040a1924620644d3406d80da02823b3c58d0ecd28ee44b82a710d1190e4148643148128e60258f50941f10ac5454a058346094a4d7c2531529216e1e68cbe8fc71f8c5c647f58fea216c539435196da2d2c40f835116f5268e08080fb1bad268623081cb07a21e8a1bbcdbd020202b215dc29d11050ade15b810105760ddc1b983791b8d25be4b7886892af11840e581b707a20f3c0968956932b38c40808ed692470b1c1698922930f274c21589c492ef2e344b8c42b16c920a6153882892df068c42949578e0e0d0a4a7c95b0346273249cc91d13a51f263e48a73059e248a48ec1a312bd24466f381ea921f0ad40f8490789de22da47ec2d5166123de14e8a40914f0a8444148a38eee2dea442c4310d2120ce5d98447077e0d04354cb9f16961f0c4198b8288470f0c21186a8901324e440482d71275216e16282cb101102c605883951a15211e5dd8fa0895b13cc19a84ad0d2111ee19a847b095b15742af87ab095920ce1d68f2e8d232ddc348468f81821a3a414c2a11335208616c8d6290330b2416388fe90070b1c4c347f195da0a9c4e847eb9f32321c7cd47df853a297a113c51d00f6089a3eeccfd0f391f3e57382ad17191f2e15589ca8f930b24162893a8f872d746678b8c8f5b2bac15389ce8c870a744dd43818702190a382c70503010ff628c8f68842b0cf410a409387fa024a3d0c0d31a41074e0e98cda8f371e6c6a68aee8f370ab41508a5e8f230aac43a45df8bbe03ba15dc2bb1b890ce615589ce810308ec040431186220ce2160c55b0ac60b0233ac0d70cea161c0e5477385e20c22208c2cb08211dc628c86848e9f168c650474d82920c32375c0d70dd5040e03d81028e93035c69d8c228e5b163c53547298a361a12393c459092d1c8e29185408e2b127c27684ac8e0f012463846f98f92242c16b87de80cb1b3c36c8a0b07e60fe403246f58f9e0b5448846f385660ae41fb84e586fe3cb20eac5850af616042c381d509c91bc60ee8de48ddb2a241d68a928dd711840db465f8cbe150229fc85b10e514e629c853f1e391b9e6048c4b0f5a3182336ca0f0cda2812372c8bd19c222d2362c06d0005184e004800e83b7076c809441997da32345df431b8a4a0c6a1d7c5b5083226842bf85870d450dd62c6858f179101ce1ba83af0c2601ca35ccf5102dd1a8e53689a28627167c189468d8656353a15bc7f1056e39841bc8ed28d17285c1298ac08d130b2c16387e68d0728741538b228cdf0aac50e465182ca3f0a31cc1af02ad024e30e86510c71020604980808cdb286423989f88cd311a42338b6e8cbf0dcc285465b850e076232cc0031d3e083475146539306264c4cb8a29131114ee79f853b1e2d192662f8c6709da314a1c0c3f518d210a45c1437f87020dfa323c33515b21f0a321cc6916d919061c78a3b07110d461e4811906a118d62d084691f1518b60b6842f0c5d18ae2e485cb1359186630c87108a8b0eb42a2462785be2a5a312c9411056030c4fa4623835206c4011461f879a038a30cc60d0eed185e47b89d28c1f3d4c38f45e38bc6))) (q (q (ReplayFast.packedGroup 6 0x3b1a36fc6df1e05002654f8bbb160e00243e6881c96870d9c534481d99f22da440e8b58965715ec5264a9f801222e225dc01f00360372004c009097629263148a68897711e400488ab057e110c25d89950dca00146e087f29157200412b8b3090ab129427183a1065d12ee25d8629001229a225dc4bb001207742808a690cd3095c2d98a9e8b573f940ab44bb8012141a0e1c5971685002659580090fda245c2e0841f0f0e070c25d40ad856e0404056885489ab12541864009801218a43f944bb910622fc45788b108ea22aa059ca49097619a45c240099656165c5bc85ab060e2d740da8009099e13543a98d5901ba09040594b5d8b562d72004cb2b16f20c1c00487539f360bc2004c5ab060e00241368d590ea500262cb8fb709a200247cd80b310712df65af8b8f169a0f6c5be474f917622fc457874f11692de6595850296eb22fc69788ae8f1321143c44b6f9bee380a595cb0716561fca5b5cf990fe52d9e2ac830696c70124025815696c311e402d80d902ad25de1f48259867a096229cc5391e8e3c6c29e8f3c816f16ac557817906122d7417885970c523e6c09382570e3a06b44bb40a5816e02925aecaed05e12d2631482570b5e1c0454f4b2b8c5206ac59545858b0a0cba5a1cf9b107216cc0594aa394b613b452c4967954607bc4b34a93987e05b442547898f122e824aec1ef12d502965f88c3d08e6029205bcbe7016e02920cdcba116b62974549819b12b92cc67bc8163008e3daa26cc4d905291aee5b48b59173a1aec5c04b2f80ba141a595c9170b5e095c09386290376077454f4b1987460cba499c93302ad2c1e31c81af1656188239ec73d1739070e28181550af6070c526481d87fe2072582c4ed0c8f127c32343b38a560e7c0bb83b294fb2bd41cf852a94eb0ef46808af48def1bdc5238a4a928716742cf8b04820f041c7d042f985f2150a216c42d091924b6493842d12860b14496494394fa250a12cc25902c5213e16282cf109d249616282cf124924f649e82c914e92bf606280c90fa929de2cb8cf6901b067c3fdc22304523d3c6c4474b901a05ac3fd8b1484b3161c12c42518b22094223dc42d08f5185e30b88bc86770b4c19d41d3894e074a1fec3bd07f919d6230867486eb162c1ba4567879e159a170c3e305c108262e3874a824b172c104409d80a2049204ac0950139041e2ab8106842f165c10b483984ae37e23adc5c70eb520c641c8bfc84370b4c10d480d901a05cc418493380921882405c3a118f520066c28d1301e11f363e682d7059220023e6c93305961f3202ec05d101528be06b8a2e927f33fc1678d04924f249c49f82c914ed249e16782c5124d2a0e58c8afd0daa2c1a4a4cb2f12920b245414b2f859e0b144994aa1886210ac550480f965e2a0c165880e965f0b4416288009657010401d85eb03c5202e31c81af0ce20364405807f0bd5089e102822680bb06bc02e8fe31017348c0d781e303fa176c4054b238cfe2b4a58fc597009a32221a4c34915a52c5e0e882de9627095c2d981d1052a165c075820f196d2c3e560833d0e91096612c838f026e347a57dc7311af1224e2c383d1079e335a29dc87b058e224a29cc5390a7507560ea816295e7324464e4a7f828e088240dc81b14fe0b1c4de49318866330a277cc5109de3172497c42b08622ee2448cfe303d1193600c81a90c99089628d82251b0d07562b981d48e571cac16782c512611ebe2e585c711211dfe49787ae815302a4234877e91b714a446d406f806601ba51fc43115f51ec657987b7059e1ec2356c1eb147e07a205ec0bd0d5a058a53ec2c914f91b866a186e0958326c40d981ab150926c67bc815701a6347a485cac113620b244854a859a3e1e840b14a4d9ef2058c0c28df2921f0964487494b844a088a49ac5b70f3503a63cb80e90c3d18ce28e863290b7165442d48fd9a3e0e3c0b147e58fca0b1416789348fcb252c1648a848f8b23f43e282d30fa91bd637a8a4d05ae1f92579c2d705a22142497c2c5059e24ba577c1fd03d52bae0728ad38b6e29a2560c2c705a624ba552c0b301b92a461ea887895033d440c34a4d84c20b4c37a4947855621ea4a2c2ab10d5241e15b88aa91e305dc24c48798b6a33d2112c043044921362758456908310ac2188bb4907310c42158bb690470cd415e436186c22bca40dc2c5059a26c23d7c945059229fa395c94705922a0228bc8791881108e12b8df902bf3e0468c40e5855a057c0728ae688330ab458b42fb85f612220afc15f09de03941568ae8882b008400d81ba81cb03940af84eb082a0c1c16c84570f521824186816901060eec2aa85530baa14841d383a1074a2eec24b841f0832049c7cd80c10846034421a83e901de016c28b82b71685145e2c584ef172e2dd428b88f116cd108e12b815f0b1637e43bd84c90e5620e426287310e6618342118aa31a0e208a211c77708462f82395c4c909de1cac4208bd315a618bc610472b898a1cc4399860d0e562a9452689688e571ddc2118be28833125c20f8bbb05b2106421a80a109922bac5c7858b0e8d10665dd84188a9f0aac51344198b16028420c88390b361d1a20cc4ef10362a445ba862f16ad1056072815f0b6e13ac2a78521060e0b64426845715823e6c18680c102d20e6c2aa8519074a0e9c0bc80d7082a132434389070832) (ReplayFast.packedGroup 6 0x118c1a0404f809e00243a480638f5210fa027c0631a66018c00487a9002617043a482bf02621a14039896d0a6e29a47cd80bd061a05042428d590aa60e8402783a7012602cc7988f3901e63cea05ec0c10f52152418382d907320e5435d80b31e723d142868f0e80e7018c2e08a4880c70c1c0318f9905e1018e183875300c60e7400980090e921ea413581310d0a0c1c16c830d0b2e14642fb84eb090a35640394063802600243a487a904d604c4342830705b2151c39481c300c6366c7c3857b18ee2dd2031c0090e921ea41358a6904ee3e6c09380cd00c632dc0ee830f0cc9004e004846108ba10fc05e8f9b1002004a05ec74d001100362bf83cf009616fc1a1400980122d840064095932a044c0828dea81032d8c18f88fc80c703e43348504806705542e0857b07d2058a006c00d0c52055c00486df006501762a388e08067002413d800d1ef2161c071843b149100363f980330a6e002413d805d0b2e3e6c093825701a240ec00683e507d23e6403185f519720d0c1018d49060e0c8c18e812b1ab215642c48d97051207a42a3809501022e6c2158b68810302040828702812b013c04080939bde38446e58e1902ba37a2031c51914e9003613d805d00120034071857911262bb2006c03304f601747cd903b07fa002406882570b2e107c21d83e300c60c34183849501de0b642ac800d03d2154c1448521074216242ed849d00e62bac1a88a9480e70adc090400d84f600240198063060e01747cd903b0ab2365c186848f017a0b6406880ef092a06ac101843b083e0ff413b853709020bcc275854703ba22041878121056e0e74027800d009e024c1198073012a028c1258d6b0769025670a837d1c3901ce70b891f1b92383c08e8094801b193c0b2810100e60ed43508d9f1fa2009c00681fb1cf101ce0398ec082cb193c0b283b50d42367c013800d1ce9059675a8edf1dfe3c0473b815d82ba0252090cb4b169a020c386411d82c205946ec40739d6a03d475e4063801209ec019805d1f3640ec1fe80d1082a0dbc26a80ef120d00ce3f9800900663e6c068805d04f6012c0318f9908b21c9c03981ab011e001404486850a3e0cf4011408f83a219a2039c00900ba00cc0318f990e4e3e6c41b86e50cd214d46ac84911dba040471b406387d23e6c3f94033801209ec01980e30af23e1c53480e30af2160c2bf84591a7e09b406c859709ee062c7a84033801200cc13d843b14d100ce39e800904f6116469f805d20761d3c21d84591a7e0344240877300c60e741c5851f0d0a07fc044811d0246023c08a81210dce00cc04b8a8d00e5018e24080630cd2001429a84911e823cd47478e3706f219ca031c2f31486074418680050a6a124424780ef0c7a3d047478f111e3e3d240278edd00c608ac10686508ee712043728837011219a434285350a3e0dc42488f411e6a3a3c71b8673806619ca3a7c4d504f51cf6004827b087629a4393c5070a02077433446df87d22d0a332c47f01663cdc7a2837d1e11176e15b8b46816f38d40808eda80bb01740ab8f79016e14742a6c30d0a1e176c11040b79ef215ec2c085870b2e08e4111405d8012017405b827b0a9a146c6cb84570aea2acc282454d801209ec05b819f00ba140c1b28617060e0b642a644cf870214d4249cf4709231e2439e41d5870202cc23f8f42816f002405b839d04f6075428d875883ab06d40d688fd003e0c7c7a880e30876017459786e50112085c7db8854816f06b400480b70a360c340bc8d970b0208144a58163092614aa05bc1b5035a002402e8491099e173c28e8d8f06863d4410b831d1f6e02dc0ea83e70a0e138c1cd83a70e4d075621d83e90a0e075205bc00900ba0c1c16c819f016e0f9c372854d8e9e22e205bc491099e00242e780b70889133e0d680090b2e09ec35885811f9a058c3328493867a0e3a248c1b5035a002424885d5061a05e469f80d10926038c1e78022892700242ea8d3f0b9e10ec06883e3042e29a2248c1ad0012165c13d84590d620c342bf820501c6252c24a838884f705e41864093812637f2040c27b022604047688ed90102399213dc11302023ada056ca4f04f6020e5a68b3f08e62cf2004c0830b56020c4878629001202b40f584fb1b6902b604180ad03870d9c52440ad8386020c4878203092618a40048443087e1254400849102ae24cc24285190c42006c1b78015015a36f2024c0490689124e04186290ee5070e04180091b0e176c7bc408388f2020c0e184930b820afc0988597099e0c1c0d981e914d23e6c41c8dc105123e0455244cf8106070c24985c1149a095c5344493888605543f689170af61ab452641c38106115c00440838f9a00240e184cf057e04c4275830d033e165c4558307092615340d986df0baa1464041834105b20afc0bc849708ca0e7c15b8b7d0e1a2d2a36fc009060e22ac15f81310aa21a14009852105b203747dd801f068a16ec1d08b7d0a5a0adc5a5454d8f9a070c4558a4d04da004a249c54d0925133e6cd86de83871f3418680090b2e06bc28d881d057e141409884931782133c0e18a68903b1f345b54493892605e23e6c009088613fc27c830716920bc236fcb2b1f0d1246221843f092229342c085f08477011c2f94233846608ec70940939bfe36fc7038e051c02377c6fd820d012509f636f827d04f2)) (q (ReplayFast.packedGroup 6 0x366c56e857b02c6035c11d430f9d9204047104303841e019c181830f0682035c359430f8e921e1a181c20f09fa14d2178caaf041d0b6e3bf8927129226d416d41c58b1a071216dc92512790b465ee875717b102a62e285e4812702a404942b785a21f4214ccb8717162e3c52c834f15cd0a261b58b5716b62d7c570834f14a10a065ed852517bd09f6280800509c9096e21e868708fe0174794421f833e07fa10bc79d045508365648c4f164a314c6848c4483ff1e747b98b9316b107162c78d6712ce2f1200ac5350922005477d8f0d04223a2a0e0c1d903cd06ee26d80f0832b06ec324416d85ae0b3c408416582da05ac58d41078582041a033c00d00cd020e15b808280cf00240bb806702ca058c12d820f087203c4490416580ce083c21c8d850012085a0a9c4390f35043e07e8499073e2c6207ec3970389019e004893500ce348c0d785870b0215ec12581ff01fa3e1c087406783fe00240bd82ed01fa019c0ab81630b0215ec12d816503fa07840a980ed176606520b2c57b00123e1c49a810e80cf0034033410f97660bb40bd8a3d1c3e043c7744067801205ec03340fd83fe111c0b28157043e00240bd80fd124105960ff844702ca00ec10f862082cb00240e0816483ff003400481ff035606cc106816484b3127c11941ff801205ec0ab81ff001a019a0ffc00d02ae00240ff816585da05ec0b241ff83fe3612033c1c100cd085e1768165849a03fe0b2810f01fe378a0b2cead020237c207ec43f08120bb412680fd02f6085a07ec165054229cc5728af101fa2b8a0b2ca5702ca28c2125c59703fa009a11dc43f088e16b456e42399d8e03fc77442338b1a316210fc1e10f0d085e40b85e91dd506560b1857b0b0e165c49081db060609f40cc81951231083e004879a841b382c47e41ff886e1e6a0fbc7930072315a0f4cbab083507161ca832e838731843ce8c4e805f303401741bb89de13c42798c468337052400741958cb203ec7328ec3041a3afa0c8c5a108a5052629a80be824f16342c78bc681e703cc4cb4105978e1ddc60a40f390962a4c5d882d700d902a60548c2108ce2ffa049c0a9186d01765f281c50b7a119c602402784720882004c00d01e61ea43f980f31f3607dc07987f31f36009c004874d0e51002601387f31f3600242da8257024e18a42cb805d0d3e2b7407c823b080e0a5202ec7f3001216d40138307024e095c0798d7d0b2e186c7cd86291766111c02e810501f208ec14a86550c2e024c79981490ee20a62082c7f30012095c09386290b2e05740d581e90cb6041202ec0090fe616d4013830705b203cc7cd8257024e18a42cb8195037603e411d8191052a103c02e874d0d09065627580f30fe635f42238bb304ae00242da8597004e18a40cf8f9b15820c340ae83d3065205a40a489b30ee211940ca8b7d0e1a1b042d08b94804f1fcc0938257001203cc6be8597004e19fc7cd80cd0386083c2818917042d009e3f9812704ae00242da80f31afa165c7cd80cd0c52009c11d80f90b060a54206840f1f32066c5f48216804f1fcc0938257001216d40798d7d0b2e3e6c0668629033e09dc1fa82f304c22b04589830f065223d40ff8535042e16dc48b830703ba0b641868061092208ac1578667050224a47e98605069a087c0138e8c84572e245c88b9914522e7210fcb6f03f6384a10bc5351766111c0cd8005092507de186814716cd07562238062838726c40d681b5150906761648a308337165c283850114de2b020cacb7116a62dfc1ed8b40831732945a9414183362e62079c00904f610e40a0858102c6070c0c5867f01e6115c7e6850503ee14cc7d5418b833a050613d800903863e6c093830d0282062a0c4c43514d6179c30f41418b6a095c2cb82db0cfe075441c8b3107aa06240a0819483ab2c7c535418b838618a400485b504ae09ec0ea829503163e6c0938597106e0744211859714d603442f3802283ab002431485b504ae165c0758b31079a29ac0c7852e838709ec004843914d106762c0816320762d9a079c50701e50596528862d14a9057627d8dc0829b0e9c090414184ae165c5528b3109b104862d88a4709d104162da829503160ebc47c8d3281e71b940444063945e2ecc098404f9802007c1b740338f0229bc011400d88f216aa004c00d001211e40ab400d9fca0026004800d0066018c4bb8748806700243d48009001a10fc23080d70e9219c40b18d8f0b021a1410f87a2801b002401987a91f0e15ec0b180d704d63e6440083e7001a03ca019c009009e041408987a9070204c4524804b006600341a2801f064229a47cd8217000a04766ac89948227035c12c4105809e002403983410bea035c33a8a39039503ce29a84911c66040476c40bd84020672049ce31021e3bca027c0090f5200cc0068a49009e29a40478005099d013e0198009009e1bac15f813108c623bc00686e514d2133c41b8668809f00243d480090dd60afc0068033009e2b4c07281d4809f0efc3544033801a141c280808f14d1004e5cf8b4b075a2e0a006c04f00120034009806300e6035c019867112ee058c27f8cb90b022f52009c009088611144bb80d708c205d40a68d8f025900360278009001a3e1c2ba857b17e6058c06b8340801b013c00480130126035c33a800d0395024e02782bf068204c43b8407388c2) (ReplayFast.packedGroup 6 0x111412b8f9b01a204740e68c950aee06ac05e411d81b229b41c740ad8102003c2db8009015a1a1c1de845b02d502b6040800f0a32054c12b85b70012110c08e83bd08b6155417780ad1f3603347bc81dd1a6904760a980091f36030412b8f79033e039426485b90e2204743bf8162823b13242dc87110c1a1b443c982ad1505003e0a982570012165c08e8d7d10122eec0b685b502ee3e6c068862919ae071418f800f0bcd060e2da8a6b0d6e0624007c2ef001d05de5dd80e507ee3e842ce8b9682db05b40a9811d083e00246be818312e22eec40480e502ee06ac0d98f5101c60cc42c58db319262e420c1cc6902db054c08e8d7d1776002440480e502d904760a9800902ee067c7cd80c1023a24fc004815302ee067c7cd80c1023a2eec2db87cf01ca00240d7411d9776039416d811c82d716dc20f8b090b5220c45508ab106d2210424b82dd0a5207bc2328742823b3e842ae859d0466181a06bc2bf08860472040c0090692054c06b818302d618a46be800910122eec7cd81ab01a216d412b8597038a02040cd852e838b067c1e6841f01ca095c2db8a6b030e17440a1849d04661f8a0c1c177036606ac0cf816b0012054c06b8d7d101203947a88bbb03060cc47b989708307107c07189310466127c2198418812f034406c85970046179c04b40d780120d240a9800901ca05ac06b85b504ae3de40cf81d9030607143f281bb0e5507662db80090f9d0716004815304ae05ac0728f79033e2eec0d741bb945235cc2e94183855a060a0d7c233093e0ab451f41a785de1a5a0c1c431160105f605a887881af16dc1b48aa1161216a449788311a12149c06b416d82da3e820bbc62902a505ae004834902a6095c7bc819f01ca00240b5877f10ee3e842ce860682d705ac2ae855b0b3a1cac119416b8b721d0438886d102d505b6156894282d71f943bf80390e55059624f84cc82c703942c586d10bf215842e585c710ee12bc553819f0d1e0b020a9c009126905060b9816b1069044e6258bad188a314c2248c1681ff05b407f894c821f2e6c2948b9481ff05b415b40fd82ca2042076cb3309ba253206bcf7d18dd021e1f4804880e701cc3204071810e01c2024c4bb009102b60bb849a812f0364540408388761a9c0714073872a0e7c4784067959207bc4c1401580ce002400a8597012e0bb4039808302fe15d42c0800f15822b740b1831f01ae110c53e408380120054033845d012e03b40d7807303760bc43cd84ff06ca2b742bd8163049a0d042bb85791b3606ac176800d015a0dbc04140ad849a0d0420f82ed021e03f424780ad01fe0e845c38b89171e14a411c40ad818202b207fcd31065d02b65dd82ed0f920764056882316be2d645a88a5108ea2d3a078cbd7124e2f7c30a8bd081db025c7bc857b15ba083a04bc0671582005404b843900120bc4006824d003e03c417685350605025e1788535001224d41768a3d04f9020e07f8147091e1254041830e810f0b241678a8680e700540048152802b019c00a8ac080e324dc162894c802b0024033801506421e6a027cbd717a214a45ef40319a362b7a00ac02101da0024033804f05e201cc043801500e2044c126849105da0714796803102f901c6076804f00ce0054178825b00120bb401080730e92021c0e2817d092200241768749004201cc7968031828213b4551802985422ba200ac0ed009e019c00a82f10226096c00482ed092200a421f826b1e5500a600d859700120bb418f800f0a0216b430d83f5063a008403980871e1a3c94791803103c209b478a8e231d4e00a404d823680630c7c0078371025e098477d818309ce0e1c1c18e8b1e4e025c01880710422069a0abcbd712ba2aa200ac0670e92096c027802100e6021c178800905da07140be800904b6013c033802100e60bc428084eb010e1f2400a819f042d005600482ed00ce01cc0ab801503fa36d20e0c2d10f0a1e2a0bec77f053101ce0d78226809f0bc4027831d00e6019c3a4800905da05f40078327004203b412d82031a4606bc0e0420384060a22125c5171882311c621830b185901ce0048067009e0c9c18e874901da05f4191850100e60bb400781af1a4615ec1258367049a0bb421f840b0607124411cce2302023b2a039c06701da013c18e874906460024192404f80ce0024176804f001e08e42cb80728473013c01080ed00ce00243a4832b1a46080c18184a50472083a039c0730682035c31c8ccc8657161c2c243258042080c181c24d05130bb40e283bf09220c0c3e48f271e423c34144829917260dcc5468950864713f410741c18af6092c0e04303849a0dac181404f81da0cb4107823900ce0c7c3a4800905da0c8c691857b009e09ac21f824d09223caa027c32b009d0c8e076832d041e08e4033831f0e920d7c010800905da080c12d81c506070bb43e4849105120a644718b931e41096e004824c847313f426f40ed80120bb403380ed02fa003c1818ac1063a1d245208009126a0bb429a8359155e28f412d417d864a2b02076c00905da019c18183a1001e2904076414f84e20af43a282fd07b103b60768aaf0a6903b600482ed0742003c033830309ce24d429a8a3d01da0e1c033830308c600240be8ac1029e007c09640ed80ce1d24004817d1582007c2528c7b01da110434382388607019c10783030643)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac4374251855603942db898707ed03c615580f082d70394074816a84772b4c00c80e50c5208ec3e282ab0b6e261c126c3f713a900666c38511003201fa0b5c86d1a8e166c3c8816b021e1a444a2416b90da10c40b5423b95a618a411d823f01d21f143e580e5055606bc1fb862513ea278c3238a268497092c48881e28497191402d822100330064102423f89f63672074c43501d108ee28d8d870c9a08120f9c1f30d0108e606f83f71f42189467642378f8a0fda0e5c1cb131a0fec0c340559a8a01520cdc4a7033508561e7821484571bc42834227819e0b8210bc42507fd02b605685ec841f07742f5420d8b4611ba0eac1d513bd082616a82c70f69080e1e4845083ef0b54163880683e70b5416387fc83b322144f441d5942a11ec4f841c58a4a197a0e1c9dd066a27b20d9c33516bd06be21889c28357339c35b83a8834f118400b80d50f45066e12e8426806700cc011858706b210720c7c39903130e9c2a8417d879a1a4c4c6817c83071e5c28483cd086a05f643c80da82ef217c46c854e82db27d44f889e518ea27a20b5c3f71a8d058e218886c80ab0154484415b84a21a920a9c5dd0fb5050640189a6813f08c404f815b1f81049e434829f1105043e21880ff81fe0b5416987c681ff240c16b87d881e303c43eb40f38b362bea078c2d705aa2402076c39b074e125a06cc00f055a22a2068c429181d02f606682570b2e06b43d0852f0d1a342a043c5e7010d02b600785970be5023e1518886810f063c31b40818db62b32038c3c519bd01b61e487f6809b01347bc81ad11f9019e219842b11a1018e2e485cb125500963828dc2802b1d6c5eb400f802a00940078257001216c458b4025801e023c00a400f801e005448b8597001e00942d6806303e60024560801504ae18a456e867f033e0f4c27581dd052a0a4416c8149051612741b584910f9208ac10b8209151e07bc4ac406381da0054031800f004a16b40a94063801e065c012404588763e62012c00f01a2005412b8f9b0c52033406c400f80da00242cb806708c602b405e801504ae18a42da81ab001e14640128a8b088e043c03183b900890096036862904ae002404382de801f002400780ad002a18a40cf867f06ea01c462a8081000a1c940e1844f03ee009205ec0ad00da019c0078009002a19fc7cd862901820dd40cf80bd01fe1a1c03880f301e22f7a07fc5191f360334314825714ee021c2ba8c94817b0dfc05e8c67166e2b6c4c98c4f18c2303416e89a0817b02f44a68b2516762cb45438b33007207bc1a38c98817b0dfc01280bd01fe049c62f8c57181a0b7438d412780721b3c36c8f5307e6342425f899681ff0dfc01280bd1a4a0b743298a2903de315a05ecad1126e02f427686ff18dd00965648c451306312c11f802481e731540f440ad80da2c3c033c06701fe005412b80091662069a033c067002a01b433f83b90159021e0ee860880cf002400a867f1012003c62a853506fe080403380f301da067c3928f9d089e3d4c1068005024d019e00a867f04ae0504100800f06fe14d4004880918aa00142808db91e22050c033849d010d0506076819f001e0dfc29a8009002a19fc40480050a0236dc1bf8c5501021c947ce844f1ea602f41068127032a3034325412783ee070a082c2ef052502f65688ac900722b6a036c06d002a095c7cd8629019a02f406c869f0012005412b806d0c523e6c05e85af0cfe35f406680d908722c2c0cf80c1083e0b6c5dd8105122d043e0ed82de820b067c27581dd03fe0a4416c810f020a163c2ab8127177e2e9463981c1062a2f2a082c5f904e61cc41c28b8f0e260412087c24b182102f600a867f00da18a40cf8d7d001e002405e40f195fe03c205ec7c300e202f206cc5af02aa077464a40858b4616845fa406d802a19fc06c808500da03442da82570b2e043c31488391662076c0af85590d2d043e00a825716620a52079c58f02ae35d2036c0d1032e00540688bbb001219fc4048257001e165c7cd80c1010a05ac2c6818302f601b40798141021e2b4441f8125183d043e5cd8b4b06c22dea068c01501fe03440b1862881a3005407f85af01b2095c0688c95193603b207fc009001e005433f88091746303408780fe817b2eec0b5858d017905ae07e811282c716bc0a9c2571662326c14a40ff971a2e8c5b68b7b0b1a11cc05440fd8eaa314a076c629002903667cd801480cf019c62540bd9ee212c4385849f18ad01b60bd80ff00d9020659b8b2501da2cb203ec98f1926260a036c94d10222bdc07e806c801f2c8c0048349001d01ce2dc87110da232c4024c6db1721003e0a980e50102003c03980491afa117c2da851904ae165c7cd80d901a23f9403e80bd067a0e4431488f5011207742ac8290817b008c65b81cd03c502b67cd80d108be35f4440833d0726262c3144049801202040a980e5001e01cc02480ad125a16dc36987dd1651021e67e8232809316d428c8257001201247cd8f7914ee034c02d82ef01120774148404988b6146400480491f36021c1d940ad82a601cc040800f0a32039412b85b7015a3de411d84e703aa07846d840ad80e60204007851902a608ec02485970ba2108a024cf9b009205f4447804101b9011647a804480e7003c05680bd08be054c6be8081077a14640048072817b003c0a980ad0b6e) (ReplayFast.packedGroup 6 0x1b44436859b0d22171402b8fa104ca21aa04fc2570b2e16cc5988839164202d426881db0262162202bc86d1182064c257856507ba099c435400b81ca09dc00780570016027c29b851b02da0bcc3d483070306037c16c83bb08fa154429083a504721dec40c8623035207841e9820510ba252c20f852d0c4a0246048817f19ba320c66a80f519b1027e0058057001e03942db8501096a07440b687a9060e0b6404f851d08b620640d881e10146037c1db847d06b6125c3bd8121083e148429686250122175c66e8c8319aa2aac67140a38b2a1e5c3588f770481027e3d4800f0b6e03a412583410362074423e835b0ef6291c311880b024101460758b208017002c28d805104722062028c00b00ae16dc02884471522146c2da862307a60d542098189159d0146005851b00a2361c7f1881880a305b40058307061a14dc1038277035207740f08179040a11ac08d80ab017e04541cd890d0bde09fc123400b82da0bcc02b800f040e03942db850103a2002c5d9844700a2147440c81b103c204c404f80eb0c460f4c1ac814d159d027e0d4850103a216d45908d610ae60722028c5b7088e2ecc1df82ab03aa03c42cd885f03b21c4438b8719137e17ec1f786c71e2e3c1c04f8541091a11c411880510ec6401a005c0570b6e14040e88595079a02340d481b10016028c162826d081603ac0908a47007e0e8411340a38a0216541e6808d036206a4007818f01d6188c06d8566801716dc28080570b2a0f34005808d83a220640f185cf03fa131c102822080170efc02b816d079a16dc28081d1096a16d413b81a90362078413680eb148e188c1ac822b074e0a3c091811b015604b4046800b0266081405185ef02c214c2147c59505160c1a136c1a90b2a14040e885b5164235842c081c984be07220c7c5950a0207442da8b211ac2160412f818f1301072628081b10c46063e0198359074e08aa04dc98118c5015e04d8057031701ec28e8229107606a410240578136015c3d4816c80af003c072816d00ae072428d830d031e05a427d800f068216dc2228c6901ca05dc38c83ef10e23cc4244818a839331a415581d5138212b44e1405782da16dc222809b00ae0c34313846b028f051c7e64057813605b42db844518d2003c07285010b66074431380cf1ab2325425b80570662072438886d10966067c2a641c985561d420e1c00f1465026e00780e50b6e05b404d851d039216cc12d81d11032067c0f08129057e110c09881c3076e116c24b85d7074e0e8c2b8822a838716dc15f851d038508960e885b3051e343407741298a3a074440c81e10b660b4425a82770b2a08943588307025202fc1cd800b1b26048c08d80ab040a0e9c05185ef0a62058409942258a3a074440c8445042a16cc16881d103623d444c086031ab22c820e4c51d001e03942db8501060e0b641dc85510a420e940e480df057e110c296862519d633bc0bf818f12ad072628e855105e6081c31981291f9a002c11c81fd074e40446c981230266046c05581610531026e0b6800f01ca16dc13b8019033e07740f08225096a096c04d82bf060e0b640e4409b801e00640d881a905e6081c04d8459060e0b64121841f03973d440e542438032067c0e4cd7f0bc219dc39c826d1961026e2db8c69088a21c423f8f091e3238bc116809b0392090a112c5b70a0200640d48205044909b62cf8a98847307747f18d86838735fc2e68677062609b42ee882e82db003c5314153801e05b40bb87110556075407881530d360adc0e1416d801e0aac51a4059801e16dc34381770e320fbc3878f530e2e17ec388860d055603c40ea8059013e0b6c4ee415393e227b415b89f48277132407285b70d0e16e438c83ef0e1e3d4c388860d088208e416f813b02da054c05d876f13fd054e07281530b9a323416d894085bf099416f413b9426289c4fe89ed0fc211b409d86d485bf183436886db095e1cbc2b282d504ce0f7441242db98ea0ada16bc147041d0b4600e825d039a3252162c2151a2d0b063928bef04650ade42f871706321c44368859b093e1b6c4bc87990a4e13342658d57202a187210dc1ef04350a8e25c829f80421e9214cc22d1f85027e2258b7707da19ac2a281811b861d9404f405993f227a402c89d883b307644ec42939baa2362144c7bd0596223213ec85f0e1e3d4c2cd8d7884db166c2e2885f1f421c5c17585e080c716342fc872f0c56068c031426b8db6183c367406580ca1e4a130c5f51b05096e27d8456840711cc1014251855a226211dc61910bd06be15687b68033006431481ae8033006453141af80320a8c00c85b7001e26620b5c16b05aa0b4c3e9416b8fd20b5c48a4019803209ea087c1a31afd03c650c89f508f6278a00cc2ab15a618a407880190f2203940878d470b36096c43d886b0ea21c4438b89cf0dd217ec25081c510c1043e569862901e21e4400c80e910da10c443d84ad10d503c600c8ad30b6e092c1558ad30c521f14569862901e203940878a030b3e10ac423410f95a618a407280f10b8a162c13983f706c610ac088810d13ae1f6c59c890481e32b4c072862901d203c437c82ab13d6288407fc43107ed03c6569862901d200640b586f501fe043c25680f082d72b4c31480e901ca0aac0d783f70c4a041c4fa401995a60064314823b0f8a05ac1288d4684b7)) (q (ReplayFast.packedGroup 6 0x162001c02d0012000c02b8019005a1ea42c682ab0222043421887d913ce04944d4400380ae000c03982ab01ca0152039c02d0f52006202bc019005a015c3d4858d03060aac088810d08561f6c4fb81251355015e1558019005a000c07287a903061f141fb8a0300ae26e200cc02d0012006202ac2370c4a27d40b58106803300641558433139100660018019055623fa00cc0190556039442f871907de1c3c7a98711005a0bcc001827707ee100402a89ad0eba1d7c6d3869d08d205c40ac870d047a0b9a00cc0030dc20062033c1d11641016660d89ce8033039400c824c80af167c6af404b8b1a0b02016c00301ca298c00780d900960ab43d8802d01fe226a016c00314c6003c02587b1055a00b4072805714d60cc464988a480af000c1568a63001e012c3d880d90b36171407283b11139012e53180d9001e03946be8f9b01820ab444d889f086208ea016ca6301b21714007800301ca00b40d782ad00961c4442f84331141012e2c68ded10a100b653180d9001e03946be8f9b01820ab468a885f0e22183444d8777113d009e368833b179e261200cc2d3021d002e3c189ce8007000c0048019000618a40d6819f1f36011c12b85970016039406c800d0112009c351849d095e0bf438b885f055a3412013c5b701ad006600186291f36011c0d68f5104ae03940058027001a022400480d90b8a35f400781af08b2067c00c841f01c6025c19885b51ee60b2c507402780060024001800f004e14742ea85cf01b218a40d6819f1f36095c0168d7d0032107c03385b5012d009e0018629035a003c00580e5004e35f401684e7011208146e8402d800603642cd8629033e003c072804b04a1009e00180d90b3616dc31481ad033e3e6c023825700160394013802d01ba2cc425d80b500ae047c16c8bb3088e1c34232841680af05ec2db8687088232c42418ef2805b0dc40bd85b70c5206b40cf8f9b008e095c2cb80e507ae23f408e833d083e32c42418d3d1dda00342228df507ea16d4016832911e63bbc7788d691b9e0c42013c00301b2166c314819f001e039412880270097347409a40278006003c06c85c50c52067c12b800b01ca0064033800d0112050c24e87f5046500662cd80e51962203c6bf400394c6009c3d48003003221b40058a6308ae251c0728d47067210c413e40198016298c22b8003128e009c07283390096147400c819f0f26351c36880f280971654358805f0111000e53180270016115c17980e5013e0c1c3d482d90096147400c8043040a067c02b80df000602ec312859b19421ad2001c2771d4a3a8400185690cae3f440fd8e9b03b60a1c4d18e9680af03945318027060e0b64025800b08ae14743d480e90486107c00c81b10baa027c0e5404b8016100c0138a630f520394005804b01be0c1c16c809f08ae081429a8223129602fc0cf845b0bae33cc31280bb145209ba025c5950d6217fc044402794c6002c22b80e5010e251c6a3802702c609f419c4027810e298c6a3859b0016115c4a380f500ae16cc072859508c2012c2e78307061a0ce416c827d1942107c033819f0d260f340308026809703d42ca80870016015c0728059079a01cc1e685950b662ab48098089098e0a8c0de804b18450166043800b00b1021e02b800b080501ce111822903f20224263820480b3039403385b710e211fc2228f4280af01cc02c8a630016115c0728103010e251c3bc8d470b3a015c2938461060e0c3419c82d90e721c6c20f806703da29fc349408780b2002c04f81eb040a07f411040738016115c0728073128e1de404381631a8e04ec1fa82b6810f002c22b8073128e016400c877901ca117c6a3808707ea03c415b40879a8e149c03382b7148a11b4459407380b2006428e822900162bba02cc00b08ae03d402c819f01ca251c14f87790526107c03381630b6a0f34230898d0146351a02cc0f503520164102883a80b3002c531845701ea067c179820701ca01642ca8461020a173c18380bd0b6a0f340398187190a0a140434073883e05dc03987110aba1b2a05ec19f099202f2082c0f501ca081c531800b08ae0bcc02c84610b2a115c08283068277002c22b813a820b05242eb40f584f6298a02cc05907ea054a078c41f02f902f6634807281570db41ab832a814726040dd405183a2144c0f2898100a2188a04fc1cd0352079203bc077034d00ae2d9825716620412005c00b005603c405183bb0a662f02015c0f5001205142da80f504ae3de40cf8f9b0b6e002c07280d90b3600ac0558bb3088e003409a809f026202f4128413599621a44669402b8b6e095c7bc819f01ca35f40d78505001a04d40a182ef09a200aa09ac17b1b26026424181350f39051607a80090b6e002c07a81610d0e095c7bc819f1f36030407280d90b36217c65887110c1a05145ac416181ea095c7bc8f9b008e06b447e8d7d0b2e002c2db806701561c74222800d026105163bb8c8d119d03d6051800b01ca16dc0a2830d060e05a416c8d470b3605840b6886d02c61a4442f852d0e3214841f78bc107560ee407a416d85b203942db83cd0a0a05b45e08179072a11ac2be83970c2626920b6c52109a60e9c3cf852c82c3351c2db8145060e0b64033812190e21c3207ac42d118103c62db8504815716dc00585048147002c2db850680af058c42f87110c1a) (ReplayFast.packedGroup 6 0x106c2b2855f078e1244119808b01e2253c2eb84c5099a000404e405793e62aa4502896a80a30c1c05f851d0be216ec186404b9386011e02581a312a501062c682bd192636cc5e6403d9ee608cc24f809e80772eec20f84eb001e163418382d90076018c3928731089e02d4172809f0e261b6c13489d480772eec031873100761d9c11982e50146027a01dc565093e106c4f6809f01e500be13486108023014c186805300222abc585803b077e00bc0cb847f0a6a00d40d58461025e16bc1688205122e1654179800f017e00b4318851f040e01dc02d86b90182033c28782d7192a0884127819f007a024c052866d0cc600e201ec3bf007a38a470d8dcd1c5a38d429e823100dd00f60808eb91cce3b1411685d88077117c02980110b5e065c168802f122e13ac7cc8b0b155e00d401f830d0cf6016c23f853505a2081416c8595017e20ec01680ad03c60a0c2c481cf1f022b5404d83a900c20eac01d805706ee25d201dc535092202da01ac27b00a500be1838052805b03bc7c085de8023014c001801104f600641868169060e0b6462a802d08d602fc290811a805b0b640078c550b1a09cc7ce8ba30112046c1f78a0b09d62e0c4af852100aa154c1d5848a8033003c12d84fb047e057429981d300790046029800300220064017800f0032017422f817d083e140400285b518aa1654179858d04ee0dfc29a82731b720fbc0af812b1dc600d464988e30f3a0cc41af819f0d7a0b0c06d8143008200ec31f81e7050600b201acc3b18ca1dd47d38842805b31542c685f90e621c9425e837f000a140429a8db9079a1654007811f033200b401a8f110d7a010402386f31d1e3bf41088936805f003c0018c550b1a1c942fc844f0e6200ba00cc05d00ca0f340e885b318aa1654028830700322c846b0858104ba097c07a8137018200ec03e401998aa019400780eb050a006435e80c1163a01f200cc1d1001e0cc419f801910b613ac03a8fb080cb16cc16881d108be111410a810f1ea2008c03380ae80bb025c62a859500ba0f340328051801e02340cf81b100a213ac0f0879d00fa273c061884280cb017400983bf079a31542c68f9d05ee17e439881d10b66003c03980d50ba20c1c16c8087190a35840e3811100ca13ac5c186e7152a33ec290806c8223157425087751f15021e16c8595079a131c0e8807318aa16347ce82f70bf21cc4007828b093a01942758b830dce2a54036852109c6102c34a81bf03c901b60368c971a4a07bc4be406598aa16347ce82f70bf21bf403280190466021c665898f038a258a06ac51f079a1654007816f00ce036c01d81230bad01ce007833104c2006427581e480db130c69280728023000c62a859500a6003c2c682770e4a17e422784bd0e620354008837f0a6a00bc2da83cd0cf600142808db902be04b428080050a6a0dfc1798ee300b600d4448883a806b0dfc29a8db9001e047c0cc80ad14e23c4477e82b9006a33c41bd8ad6805f0dfc0178c65145a30146158c5f032a1e4c131806c80231184088818b002104462d9846105a2111408840d58006035404b411f932e319463384dd18bd03560018c550b1a165402e83cd0026035403b808d00a2067c0f084eb0f3a01f461d810d02121c8206ac3bf03a216cc23085950a3e047c06a8d51052903561e685951f8a03ac14280d50dee15ac091411f8a3e07442d982910b0218c208eca1712fe068c345402d866200b208dc58d0bf230d45d140d588c203543838c2280bb11fc02e83bf00260e042228f3a81bb343c6364069801e01a204dc567026e008a032c99718ca212c516806515bd00fe1e883e107c600fa02bc0930322029201fc6b900f21e8a008c3cd0b6a16540e8801102221a4c6428a9104ba131c14b80bf074e0e944d9401183a20f3433d85b5001e00fc2c08307052a016c67280bf0ab203ac7e28991023613ac1d0806b0022015c2a5403f83a2003c1e6867b0b2a131c01f80e10956292c1ac832f0742269201fc3cd0cf616d42b3809b007d02f667585d681531404002844507020efc0098f3c80d31ea40c1405383860a34585800f0b1a1fc409a8bbb023e124408e87ad0e4a17e42d080dd11c61d6c05487470416127c25e86fd0e6201a411a81670a2a150c05e80531f8504e637e87310179022e2c085af1616022c09c81df052104d6276811c823f27541538af0823b27341538ae88223085468b833f01aa06da057c60306860632033c25f015e019a087c017131a161c64a406d8b4e01b2032c1a300c9041e13282c705aa07dc51487fe820b1a244db82d5100903fe07f8913059226da07fc2d3058e24da065c58d04ea0fe44e98a9512be207c0d180cb04a503d6011803306b20532079c9691776306a078c96103462752074c1a30465038e236835281bb1714293876c81b311b417d81f4817b149c05e40d7829e15842b187ab096102f617c8712816b16345dd8db312b6306c4e640a38e2627540d981a312c9027e5a2833516ad00b6002802c80fb07440078dc100fa078a04bc535077e0014280837f00263d0203ec4eb033e1e7402589ce8033324c00c807c81132e542c6827105fa24e436d402d8b1a00b46d98988810f068c4e9407389861d6c6324059945a280414d8a0c80af2adc506821b1849015655b8a0d0c163092016c58d183636cc512401998aa))) (q (q (ReplayFast.packedGroup 6 0x364437401980023e6420f81970b1a006447d88e511ae14ec00f4019917e065c434858d0032008e1638888803f11b42d185c514ca17f42e140198b8a17e445788b90b462bea00bc2570032005c0f881850e02325200cc2570c523e6c06980cd01f23252008c0190022007c48b84f909d6000444b884f1776096445b401f80220004459889702e62eec45d88bf10a60b3c6a98679060a0b74444401d854e225a00dc873054e228200cc19f0c5200044b74017856a00560eb877d19290046004830d002a09ec00881971f32245c000805f02d22eec0dc841f09d6138400c80a717e607fa008cf99000216bc02f8f850372164c00b80a7005a080400e801b1f76004200dc37710a5005e27081691776107c00c4015861a000413d8f99003e245c20f8bbb003605a4270801900be06e405385030b5e164c183835b002e005400e8023074e10146d584d11ac1008e48b80011f32140c1ad85930402066c02f8bbb083e16bc34c83c10b0600cc011837700f2147c0a540238836215a00bc4eb002e12742708bbb04650066434801910c5007e7cc801b087d007608580fb1bb9006e000827b09c2245c7cc850308c2065c5dd81b9083e164c186816900be08040cd801b014e175c28f803f0cf6007400a86f70136008c07080aa802b3e6448b85af0b26097c3008014803b11846ac8d8b02a2308a00dc53f10b20e3429f866d08d2218a00cc58d0a7e1e3442c4017880e0a2a00ac01d002e007c68c8ad9087d00466e981011d2500060078003000200445858a331616003c186830701fe041416c825b08ae213428d8175047220640cf80150f261b3c7a98019145a0b1c56f4019802a29c40188529058e289200ac9cf058e2b5a008c00f00021e9c000800f0006004400a80010022003c55787a90bc20c1c16c8107028100563d48104802300040078003002200644e9800100220b1c00a8019801e2abc48b8f99060e14d418684eb083e0b640288169003227444e489bf091a1b242fd89d50016150200cc265058e006436b83ef00362afc376848c8037006436b83ef00362af46e18a9c803728a454b40198f26020200ac00315290046000800f01410006029800100221ea4001801500362c2c061881e802b014c00080110f5214dc179800f04ee005422b851b07761d642a883a704723ebc40c81fd008608742958af501c2024200ac0111616003c00189d30006014c0008011060e005400c401b801e2c2c4e9401996162a5200ac2d916160054129865d1416358c3d4800f103e046402a897a802b2c2c48e401180a600043d4801100a6000400780030b1a0c1c16c8c55002a36bc05c80690bf21cc400c80c3136e016408c8a0c8033212c4218c271059005600180530002004400a830718aa0c340b482d909020bcc007858d04ee09cc39285f91f3a0d8c33087311416006c00c89cf145628b415787e70d5e14943338125027a045c2d184770985006e56f8adb15ae2014292831b027a130c2268ab68033094c6a0819f03da088c28e824a802b004400780030b1a31547ce82f700ba005405c80c31096201442189230fa10056001800f0022005462a8018802b00440018053000231542c6800f1f3a0bdc392866100d2005401789cf1456006c516402f834626ba00dc923136d00662c687250cc2032c02b401592f631543e88997126e10444b940118002014c3d485af000210e416880531f3210ec20f891709d62abc2c9800f0b1a0044183830d05b205a424784950a6a08145dd8051017e17e40ff8731033e0884035864500fe078c00d828309520d742c483a907820d7c00a862501761c4c13740158b1a09cc1b18041027e106c172882b0636209a008c00100a63e6421d891709d62abc179800f000616340088625017609bc2e28d530a4e168439286dd0e8e113c01740119f3210ec20f891709d610e4557800f17760054396801116d22cd44e24015808e012a008c72d12a900060018011006a00045858c550032005422b884d0a3608e47d7881900f6087a00ac00f007635dc0278157002900ee62a800f0b1a1c94330811d00ae10bc2c687250cc209cc1c282bd00920cc428c8463077213041c44001806a00440078003000200ec62a803d033e016c030810d0b1a003c06b8331016203244f0406198aa16347ce82f70e4a113c13983ef178627cc5ef8bd70502042408680c709421c2c285848d0d3a115202dc19f0b1a1c94330800f0d16016c217858d0e4a19841398385001e1ddc3ca8a0c80b727cc1298aa8807b040c419403b8002014c008800f0b1a2abc48b8f99060e14d4275841f05b201445dd803b0bf200f437e8269139e27244e689d1137e1c8a01dc58d007617e40208731013e0cd4248871f169900ee2c681c10bf23e7402086fd0e620bdc04f82e516b21c7c41e8ba68003004400780030b1a2eec0008f9d05ee00ec02d80c900bb273c5158a2d136e248c489405b82ae2f7c5ed8c9917ad00ee5dd858d0e4a19841398385001e00ec02b404987be278419a8ba90f2900ee5d988a2805f1b6c01781648003014c0088aaf122e3e6401d8f99083e245c2758aaf006a2eec008800f0b1a118c0008725089e016c3ce804880b709a44a789cf11fe13744e8404b939e27c44f684dd1205000627585350b262eec007858d04ee1c942fc8041097a1cc402583370666) (ReplayFast.packedGroup 6 0x3441f687ef149e34ac230891b1546009c52c4033800e00bc01087ed00020a745308a5b0063410c3894007805e002401089cb001200044cd886913aa1fb44e684ed00561b3c01c819f03d635bc0fe8007044223fa017c0010047008c321402b8a4e16947a982e900561c4a016c5a50e4a1d1c25e802b84f20592012c0011051008e0008023001e220a011c2a1001e225a010c021001e22ea010c9d100020a7452e40178036005c4e2401d85c6086200dc001053a294a00cc4ff08ad005e00788ae802b163400a40138002266a008c22d13dd002e000808e800b108423683c30ada332439887370c1a0fbc07b876e800300140078000800b0014000c001116900160168049005a0014025802d00160004645400b802200ec0028001122e3e64557830710ee13ac20f843705b20c340b48017001628441638aba8017002c51082c71595002e00982c7143a276c005802480272a6c563801d15850046008851d04f601ec7d74005805a0124002400d8b4e2114266400580020014154828d001a2e3c0008de10d06006c5c484a30a4600841018022801b000400282a90b5e055414685930022003403d8d2b041e052406e400d800a000400982a910360084022804d0b5e3e1c20f88dd005500160098011040e00043d4887703e6003401a8019049606a40d8804308f2001425a81d11b8208142758da5005e03b40e580df11ba0afc7558e991d3e00c402082810add00be0f98877083e00cc5c64005860e1ea4006824b08f2000416c8501000a33941438095006a288c00281f310ee107c7d08112803300040088013001a006418387a908b614741db802f03a2339440c812903c2037c46e82bf088604c405e402f8a3a116c280802f01da02fc29c8633057d00be2218ddb02921ac2006c7a900020c1c0f9887705b20114557800d171e0214017803f143900be2fc874715f6149c620401d8a4e009200cc66f189d004e0008019070200d400e802f044a0b6400980e50241004e6188bf900260832017c7cb015100760088047107625b408140198002013c01e80190d06006c1d68001003200842148683003a11b4017828d1bc100f60008f99155e0c1c186841f05b205a45bf8b65171e11b401e404f8022011c231807b0a3a3f342f8404784f6000400c80210e9610a40008021003a168c00c846d0d061bbc36084890d863d4c63a8de1051a03f201ec0850d822dfa018c00101ca2b1439f803080670fdc6608fa0802300b40084031855627aa016c0010f9500460188011000200b421c88ea805b00c4016800111d600440008045121621dc3d488c711a6085c3df403180620044000803d0872287c21c8032807b0004018803d008e00cc50f4047800200342d78b0b02aa0a34010804d09d62e3c000868315e617142fc8047137a04e450d402b8786106c000802a809b1b8c57c4031802200c4025c43900750126585803a80830afc0f440318022000401887a90df100c600089cb007a00040208bf900622f24023c5c51621010600880011f32107c43b87a911ba2d543968b64807f2fdc5e38c43158e312455c83c30946056a01ec011000201145c6401180021f2c008803b80022e3201ac031144100ce000884880630aac629402f890e1afc3c7402d8002178a015c5c900472c34503402193f60a9c581401d964e288200dcab513b5006650882a7162900562c889ca80230004645800100222abc45a4011802a00044858b0b060e0b6400840159f32005421b800110ee242c18382d9002f00347ce8f53002e2e3c5b98635170d005e6198c2f0e2630b200acf99083e0c1c186816905b2000443b890b01662dfc7cb85570b221b04510401191da21d44748d3711cd00362c7859113d5000e0d182d3062d00060068001000622f2006c5af001a05547c3843b0872000400c84f90022095c00b8f9b002a06b43144019801a16bc7c38155000213ac21d843900220024314819f00360064465401b80e21fac35582fd0f2622e200cc001113623243c9879d0da20bfc37e85430a4a2332008c00d0002006c0008a3b001a16bc7c3843b083e10e40008bbb0b1a004400c88df0f8221fc44a83f10c5e0464352816914162084184401980e2163400c8209051221bc3d9841110c9006e3d48a3a80331ee420d40118f5e23143dd88c311161044466400d800222cc000801b0c5200240cf800d122e13ac27c87af112e22dc45f849f0db608cc36782f51ea609ac31a88da801b004400d80010032002444b801d0b5e05547cd8629036a06b4117800d0a0600ac15884d702e6051c04c401d9f36030445f8173115a1b34457401b803200044598869117e008c2e2858d04e60e144568c1d1161006600880010032095c7cd804d0042006c12b85af122e065c27c8014803700646be800902f60044006859304ae01342d78f9b0c52067c010800100361c746c98099040a05540cb881309060454275847f0f3a0acc099830114f1006e2d785031946005200cc0190002065c2d7815509f200c4017802d00363e1c20f801d10ce21bc432817315110076000801c806316bc0aa84f91f0e107c00088bf032e0c340b4830705b200b44598a7b0d8100b62d085a311a900660008019005a00be68888a8805b0064000801b0b5e1cec00081970b1a00b443482cd112d00b62e282731f3a00741f78f5310ce)) (q (ReplayFast.packedGroup 5 0x2e00780108013001c00f8f850041001e017800a800b0024003829d054a002c0018f850022006456e85ad139e003400289d4801b27f45018905001a26aa002c005000e005c152800b0006004456e859908da004c00a873720863e2a00ac011000e0a74152800b000613fc0118f8507d613d45044013800a11b400380e7053a0a9400580030022273c27f80230a5233241e489c6800b00440028007054a004c0054007800e005400e801389fe000a003c0130556001a013c2d3004d00ae2768020804f127c0744023883e005415285c100150036164800c803f14dc00140118022009c43440118012004200dc01f0036272a00fc00f1169006e0008c8e8017002c00d80090055006e0078006800b005414e801b000a272200dc00f002a0014150800911410056002800114ae008c004801502aa16b4000801f0036267200fc0150b8200b4018858d083e0004019891b033a007a019c457000500c62e0841f02aa16b40008a670012267c2c8801f058e28da00ac015005f0004569402d80022982003c00713a500ae0008127117900160008ad3000900560008a5e800b00140008a5f000a00bc14e82a5002a002443e4015800a0a9414e800f13a5001600a800100561fbc0158365005e1fb400a800901be0004001800508ae220c48d86ad0c1207f43628a4e805700541b2802f0012037c3f68001053a000c00288690faa115c356860911fe07f436289c08047005c007801d8002220a00bc0010c85005600087a90045004600088a7112d002e0058a32801b128c29481ef04aa0072005c00f0015001600287d5018a270a002cafd01862052001c003000a001e15580010fbd0016001802f0012000456989d2800700bc0048003000a2abc4344005805e000c00380210a06002427589cb002a00244ea89cd0002266c01586fb0d9e1c5419880390d4a004400b80e7000a27243d487d50ff2020c4e14005806e00244e68527093e1d842148181000a11b463a80e306223324399834b0cfa0f2c25e8245001900464ea89cd0a4e00044cd802b0df6150c3678039033e15045dd8439139226fc016821311fe14743fd4003805e00040108011002e10e434f8197083e009c557829d1776296c52c8a6114ae29440648003160a246c527851d101a35ea013c00105750046003802f004213ac0008bbb053a1da43b58883155e296c52c8a610062149c24f85a70b221cc439987350da212f42fd80390a2a13342a18263034206941a580110e12092431d4007800200842e087ed02aa107c2bc85750b5a005c00380330e621cdc30683ef053a009c1b28ab914a1009e000829d14c2164c3c38a5708da) (ReplayFast.packedGroup 1 0x10012000c52d80050051000e001800700160064008400b8022002c0078024801700140038bbb1276006c00589bb004e00440158b0b11ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28096 : (runProg 6 (evenMask 217) (s28096,get4 s28096 0) p28096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h36 h46 h54 h64 h76 h79 h87 h88 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28096 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4975 u93 93) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5388,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2210,(R Z5811 u117 117),Z2210,Z2210⟩,⟨Z3351,Z6811,Z3351,Z3351⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5089 u20 20),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1358,(R Z5516 u93 93),Z1358,Z1358⟩,⟨Z2454,Z5956,Z2454,Z2454⟩,⟨Z3635,Z6979,Z3635,Z3635⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5197,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1618 28),(R Z5616 u127 127),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6192 u88 88),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3829,(R Z7583 u88 88),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z814 1),(R Z5297 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2960 121),(R Z6524 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4491 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5407 u114 114) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2243,(R (R Z5831 u109 109) u127 127),Z2243,Z2243⟩,⟨Z3422,Z6853,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R Z5120 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5542 u93 93),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u57 Z2512 57),Z6020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z7116,Z3691,Z3691⟩⟩,⟨⟨Z620,(R Z5222 u93 93),Z620,Z620⟩,⟨(R u65 Z1694 65),(R (R Z5639 u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z6276,Z2825,Z2825⟩,⟨Z3874,Z7775,Z3874,Z3874⟩⟩,⟨⟨Z873,(R Z5323 u117 117),Z873,Z873⟩,⟨(R u103 (R u71 Z2019 71) 103),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3029 57),Z6652,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5050 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,(R (R Z5431 u36 36) u100 100),Z1198,Z1198⟩,⟨(R Z2291 u76 76),(R (R Z5853 u114 114) u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩,⟨⟨Z440,(R Z5141 u20 20),Z440,Z440⟩,⟨Z1471,(R Z5570 u93 93),Z1471,Z1471⟩,⟨Z2629,Z6068,Z2629,Z2629⟩,⟨Z3756,(R Z7243 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z679,(R Z5239 u109 109),Z679,Z679⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5656 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6352,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4121 u20 20),Z7848,(R Z4121 u20 20),(R Z4121 u20 20)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5352 u36 36) u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R (R Z3123 u92 92) u128 128),Z6719,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z4920 u20 20) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z5070 u20 20),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1288,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1288,Z1288⟩,⟨(R u126 Z2393 126),(R Z5869 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z6911,Z3566,Z3566⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5172 u20 20) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1563,(R (R Z5588 u36 36) u100 100),Z1563,Z1563⟩,⟨Z2661,Z6136,Z2661,Z2661⟩,⟨Z3789,Z7337,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1879,Z1879⟩,⟨(R u57 Z2942 57),Z6444,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4267 u36 36) u100 100)⟩,⟨⟨Z1012,Z5371,Z1012,Z1012⟩,⟨Z2164,(R (R Z5790 u109 109) u114 114),Z2164,Z2164⟩,⟨(R Z3233 u64 64),Z6752,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4979 u36 36) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1077,(R Z5392 u109 109),Z1077,Z1077⟩,⟨Z2222,(R (R Z5819 u109 109) u117 117),Z2222,Z2222⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5103 u20 20) u36 36) u93 93) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1385,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1385,Z1385⟩,⟨(R (R Z2477 u46 46) u64 64),Z5968,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R Z6990 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5201,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5623,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2731,Z6216,Z2731,Z2731⟩,⟨Z3835,Z7627,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z830 1),Z5305,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1971,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2964 121),Z6576,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4511 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5414 u117 117) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u12 Z2249 12),(R (R Z5836 u109 109) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3430,Z6860,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5126 u20 20) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1407 28),(R Z5549 u93 93),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6030,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3710,Z7167,Z3710,Z3710⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5226 u93 93),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1701 65),(R Z5643 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z6292,Z2836,Z2836⟩,⟨Z3878,Z7791,Z3878,Z3878⟩⟩,⟨⟨Z891,(R Z5330 u93 93),Z891,Z891⟩,⟨(R u103 Z2024 103),(R (R Z5731 u109 109) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4693 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5055 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,Z5440,Z1206,Z1206⟩,⟨Z2306,(R (R Z5857 u114 114) u117 117),Z2306,Z2306⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5153 u20 20) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u62 Z1509 62),(R (R Z5575 u93 93) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2633,Z6092,Z2633,Z2633⟩,⟨Z3761,Z7262,Z3761,Z3761⟩⟩,⟨⟨Z691,(R Z5243 u117 117),Z691,Z691⟩,⟨Z1765,(R (R Z5660 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2907,Z6376,Z2907,Z2907⟩,⟨(R (R Z4175 u20 20) u117 117),Z7852,(R (R Z4175 u20 20) u117 117),(R (R Z4175 u20 20) u117 117)⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5356 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5777 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6726,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5076 u20 20) u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1302 28),(R Z5480 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2404,Z5878,Z2404,Z2404⟩,⟨Z3585,Z6920,Z3585,Z3585⟩⟩,⟨⟨Z519,(R (R (R Z5179 u20 20) u114 114) u117 117),Z519,Z519⟩,⟨Z1577,(R (R Z5593 u36 36) u100 100),Z1577,Z1577⟩,⟨Z2665,Z6152,Z2665,Z2665⟩,⟨Z3803,Z7457,Z3803,Z3803⟩⟩,⟨⟨Z758,Z5272,Z758,Z758⟩,⟨(R Z1895 u39 39),(R (R (R Z5676 u36 36) u100 100) u117 117),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z2947 57),Z6460,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4321 u36 36) u100 100)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5375,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2177,(R Z5794 u109 109),Z2177,Z2177⟩,⟨Z3318,Z6760,Z3318,Z3318⟩,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4989,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R Z5397 u114 114),Z1082,Z1082⟩,⟨Z2233,(R (R Z5823 u109 109) u114 114),Z2233,Z2233⟩,⟨Z3378,Z6825,Z3378,Z3378⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5111 u20 20) u93 93) u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1389 u92 92),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2493,Z5984,Z2493,Z2493⟩,⟨Z3665,Z7038,Z3665,Z3665⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5205,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u1 Z1663 1),(R (R Z5628 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2740 u54 54),Z6240,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3859,Z7687,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5309 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,(R (R (R Z5698 u36 36) u100 100) u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6596,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4563⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5036 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2258 12),(R Z5841 u114 114),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,Z6879,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5130 u20 20) u36 36) u100 100) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,(R (R Z5561 u93 93) u109 109),Z1450,Z1450⟩,⟨(R Z2585 u54 54),Z6040,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3722,Z7203,Z3722,Z3722⟩⟩,⟨⟨Z653,(R Z5230 u93 93),Z653,Z653⟩,⟨Z1712,(R Z5647 u117 117),Z1712,Z1712⟩,⟨(R Z2851 u39 39),(R Z6308 u88 88),(R Z2851 u39 39),(R Z2851 u39 39)⟩,⟨Z3882,Z7812,Z3882,Z3882⟩⟩,⟨⟨Z902,(R (R Z5334 u93 93) u114 114),Z902,Z902⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z5752 u127 127),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u121 Z3058 121),Z6696,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4904 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5060 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5444 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u46 46),(R (R Z5861 u114 114) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3534,Z6897,Z3534,Z3534⟩⟩,⟨⟨Z476,(R Z5158 u20 20),Z476,Z476⟩,⟨(R u62 Z1516 62),(R Z5579 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2643,Z6112,Z2643,Z2643⟩,⟨Z3776,Z7274,Z3776,Z3776⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5247 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1790 u36 36) u39 39),(R (R (R Z5664 u36 36) u100 100) u109 109),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R (R Z2928 u88 88) u128 128),Z6400,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,Z4211⟩,⟨⟨Z952,(R (R Z5360 u36 36) u100 100),Z952,Z952⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6733,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4935⟩⟩,⟨⟨⟨Z269,(R (R Z5080 u20 20) u109 109),Z269,Z269⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5508 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2411,Z5902,Z2411,Z2411⟩,⟨Z3609,Z6957,Z3609,Z3609⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5184 u20 20),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R Z5597 u36 36) u100 100) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2671,Z6160,Z2671,Z2671⟩,⟨Z3809,Z7477,Z3809,Z3809⟩⟩,⟨⟨(R u12 Z776 12),(R Z5281 u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1924,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6484,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4423 u36 36) u100 100)⟩,⟨⟨Z1038,Z5379,Z1038,Z1038⟩,⟨Z2187,Z5799,Z2187,Z2187⟩,⟨Z3322,Z6784,Z3322,Z3322⟩,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4995 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u54 54),(R Z5402 u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2239,(R (R (R Z5827 u109 109) u114 114) u127 127),Z2239,Z2239⟩,⟨Z3385,(R Z6835 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R Z5116 u20 20),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R (R Z5534 u93 93) u109 109),Z1393,Z1393⟩,⟨(R Z2504 u128 128),Z6004,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3675,Z7103,Z3675,Z3675⟩⟩,⟨⟨Z609,Z5209,Z609,Z609⟩,⟨(R u1 Z1674 1),(R Z5634 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2812 126),Z6260,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3863,(R Z7727 u88 88),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z854 65),Z5314,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z3018,Z6632,Z3018,Z3018⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5046 u114 114) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2274,(R Z5847 u117 117),Z2274,Z2274⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5134 u20 20) u36 36) u100 100) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1461,Z1461⟩,⟨Z2620,Z6048,Z2620,Z2620⟩,⟨Z3738,Z7224,Z3738,Z3738⟩⟩,⟨⟨Z663,(R (R Z5234 u93 93) u127 127),Z663,Z663⟩,⟨(R Z1734 u36 36),(R Z5651 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2884,Z6332,Z2884,Z2884⟩,⟨Z4055,Z7837,Z4055,Z4055⟩⟩,⟨⟨(R Z912 u114 114),(R (R Z5339 u93 93) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u103 Z2059 103),Z5758,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z3092 u64 64),Z6712,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R Z4909 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z5065 u20 20) u109 109),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2386 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z6903,Z3550,Z3550⟩⟩,⟨⟨Z486,(R (R Z5167 u20 20) u109 109),Z486,Z486⟩,⟨Z1553,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1553,Z1553⟩,⟨Z2655,Z6122,Z2655,Z2655⟩,⟨Z3783,Z7289,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1805,Z1805⟩,⟨(R u57 Z2935 57),Z6424,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4243⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5366,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2145,(R (R Z5785 u117 117) u127 127),Z2145,Z2145⟩,⟨Z3229,Z6748,Z3229,Z3229⟩,Z4942⟩⟩,⟨⟨⟨Z291,(R (R Z5084 u20 20) u117 117),Z291,Z291⟩,⟨(R u28 Z1346 28),(R Z5512 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2425 u39 39),Z5926,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3615,Z6974,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5189 u20 20) u117 117) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1611 28),(R Z5611 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2697,Z6176,Z2697,Z2697⟩,⟨Z3824,(R Z7520 u88 88),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5288 u109 109) u117 117),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1937,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z6500 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4457⟩,⟨⟨Z1047,Z5383,Z1047,Z1047⟩,⟨Z2202,(R Z5805 u114 114),Z2202,Z2202⟩,⟨Z3331,(R Z6795 u88 88),Z3331,Z3331⟩,(R (R Z4971 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4976 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5389 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2212,(R Z5815 u127 127),Z2212,Z2212⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z5090 u20 20) u36 36) u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1378,(R (R Z5517 u93 93) u117 117),Z1378,Z1378⟩,⟨Z2459,Z5958,Z2459,Z2459⟩,⟨Z3642,Z6980,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z555 12),Z5198,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 Z1623 28),(R Z5619 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6200,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z817 1),(R Z5301 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1962,(R (R Z5691 u36 36) u100 100),Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R Z6528 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4495 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5015 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5409,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2245,(R (R Z5832 u109 109) u117 117),Z2245,Z2245⟩,⟨Z3424,Z6855,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5121 u20 20) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1401 28),(R (R Z5545 u93 93) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u57 Z2518 57),Z6024,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R Z7124 u88 88),Z3696,Z3696⟩⟩,⟨⟨Z621,(R (R (R Z5223 u36 36) u93 93) u100 100),Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z5640 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,Z6280,Z2826,Z2826⟩,⟨Z3875,Z7781,Z3875,Z3875⟩⟩,⟨⟨Z882,Z5325,Z882,Z882⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R (R Z5707 u36 36) u100 100) u127 127),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z3030 57),Z6656,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4679 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5052 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u20 20),Z5432,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5854 u114 114),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3506,Z6889,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z452 12),(R Z5148 u20 20),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1472,(R (R Z5572 u93 93) u114 114),Z1472,Z1472⟩,⟨Z2630,Z6076,Z2630,Z2630⟩,⟨Z3758,(R Z7244 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z680,Z5240,Z680,Z680⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5657 u36 36) u100 100) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6356,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4123 u20 20),Z7849,(R Z4123 u20 20),(R Z4123 u20 20)⟩⟩,⟨⟨Z917,(R (R Z5353 u36 36) u100 100),Z917,Z917⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3124,(R Z6720 u88 88),Z3124,Z3124⟩,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5072 u20 20) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1290 28),(R Z5456 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2394 126),(R (R Z5870 u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,Z6912,Z3568,Z3568⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5174 u20 20) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1566,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1566,Z1566⟩,⟨Z2662,Z6142,Z2662,Z2662⟩,⟨Z3799,Z7397,Z3799,Z3799⟩⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1888,(R (R Z5673 u36 36) u100 100),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6448,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4271⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5372 u127 127),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2166,(R Z5791 u109 109),Z2166,Z2166⟩,⟨(R Z3234 u64 64),Z6755,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4983 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1078,(R (R Z5393 u109 109) u117 117),Z1078,Z1078⟩,⟨Z2224,(R Z5820 u109 109),Z2224,Z2224⟩,⟨Z3372,(R Z6818 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5105 u20 20) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1386,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1386,Z1386⟩,⟨(R (R Z2478 u46 46) u64 64),Z5972,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,Z7008,Z3649,Z3649⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5202 u114 114),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5625 u109 109),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2732,Z6224,Z2732,Z2732⟩,⟨Z3839,(R Z7641 u88 88),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z840 65),(R Z5306 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1972,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6580,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5020 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2252 12),(R (R Z5837 u109 109) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5127 u20 20) u36 36) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5551 u93 93) u109 109),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2576,Z6031,Z2576,Z2576⟩,⟨Z3712,Z7169,Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5227 u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1703 65),Z5644,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2848 u39 39),Z6296,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3879,Z7793,Z3879,Z3879⟩⟩,⟨⟨Z892,(R Z5331 u93 93),Z892,Z892⟩,⟨Z2030,(R Z5738 u114 114),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5056 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1207 u20 20),Z5441,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2308,(R (R Z5858 u114 114) u117 117),Z2308,Z2308⟩,⟨Z3527,Z6894,Z3527,Z3527⟩⟩,⟨⟨Z459,(R Z5154 u20 20),Z459,Z459⟩,⟨(R u62 Z1510 62),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2634,Z6100,Z2634,Z2634⟩,⟨Z3762,Z7264,Z3762,Z3762⟩⟩,⟨⟨Z693,Z5244,Z693,Z693⟩,⟨Z1779,(R (R Z5661 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2910,Z6380,Z2910,Z2910⟩,Z4201⟩,⟨⟨Z943,(R (R (R Z5357 u36 36) u100 100) u114 114),Z943,Z943⟩,⟨(R u57 Z2099 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6727,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4932⟩⟩,⟨⟨⟨Z247,(R Z5077 u20 20),Z247,Z247⟩,⟨Z1313,(R (R Z5487 u109 109) u127 127),Z1313,Z1313⟩,⟨Z2405,Z5890,Z2405,Z2405⟩,⟨Z3589,Z6934,Z3589,Z3589⟩⟩,⟨⟨Z535,(R (R Z5181 u20 20) u114 114),Z535,Z535⟩,⟨Z1578,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1578,Z1578⟩,⟨Z2666,Z6154,Z2666,Z2666⟩,⟨Z3805,Z7458,Z3805,Z3805⟩⟩,⟨⟨(R u12 Z770 12),Z5275,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1897 u39 39),(R (R Z5677 u36 36) u100 100),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z2948 57),Z6468,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4323 u36 36) u100 100)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),(R Z5376 u114 114),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2183,(R (R Z5795 u109 109) u127 127),Z2183,Z2183⟩,⟨Z3319,Z6762,Z3319,Z3319⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4990 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1087,Z5398,Z1087,Z1087⟩,⟨Z2236,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2236,Z2236⟩,⟨Z3380,Z6828,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5112 u20 20) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u92 92),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2495,(R Z5988 u88 88),Z2495,Z2495⟩,⟨Z3668,Z7039,Z3668,Z3668⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5206,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u1 Z1666 1),(R (R Z5631 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2741 u54 54),Z6244,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3860,(R Z7701 u88 88),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,(R (R Z5699 u36 36) u100 100),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4595⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5038 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z5420 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2261 12),(R (R Z5842 u114 114) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3458,Z6880,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5131 u20 20) u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1455,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1455,Z1455⟩,⟨(R Z2586 u54 54),Z6041,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3733,(R Z7204 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z654,(R (R Z5231 u93 93) u117 117),Z654,Z654⟩,⟨Z1720,(R Z5648 u117 117),Z1720,Z1720⟩,⟨(R u103 Z2857 103),Z6316,(R u103 Z2857 103),(R u103 Z2857 103)⟩,⟨Z3883,Z7813,Z3883,Z3883⟩⟩,⟨⟨Z904,(R (R Z5336 u93 93) u117 117),Z904,Z904⟩,⟨(R Z2054 u39 39),Z5754,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z3059 121),Z6700,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4905 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5061 u20 20) u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5445 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u46 46),(R (R Z5862 u114 114) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3545,Z6898,Z3545,Z3545⟩⟩,⟨⟨Z483,(R (R Z5159 u20 20) u114 114),Z483,Z483⟩,⟨(R u62 Z1518 62),(R (R Z5580 u93 93) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2645,Z6116,Z2645,Z2645⟩,⟨Z3778,Z7278,Z3778,Z3778⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5248 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1791 u39 39),(R (R Z5665 u36 36) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2929 u88 88) u128 128),Z6404,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R Z4221 u109 109)⟩,⟨⟨Z958,(R (R Z5361 u36 36) u100 100),Z958,Z958⟩,⟨(R u121 Z2123 121),(R Z5782 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),Z6734,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5081 u20 20),Z270,Z270⟩,⟨(R Z1339 u94 94),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2413,Z5906,Z2413,Z2413⟩,⟨Z3610,Z6959,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z5186 u20 20) u127 127),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨Z2677,Z6162,Z2677,Z2677⟩,⟨Z3818,Z7484,Z3818,Z3818⟩⟩,⟨⟨(R u12 Z777 12),Z5283,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1925,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6488,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4439 u109 109)⟩,⟨⟨Z1041,Z5380,Z1041,Z1041⟩,⟨Z2188,Z5800,Z2188,Z2188⟩,⟨Z3325,Z6789,Z3325,Z3325⟩,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4997 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1101 u54 54),(R Z5403 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2240,(R (R Z5828 u109 109) u117 117),Z2240,Z2240⟩,⟨Z3386,(R Z6836 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z5117 u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1395 28),(R (R Z5536 u93 93) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2506 u128 128),Z6008,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3677,Z7105,Z3677,Z3677⟩⟩,⟨⟨Z612,(R (R Z5210 u36 36) u100 100),Z612,Z612⟩,⟨(R u1 Z1675 1),Z5636,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2813 126),Z6264,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R Z7728 u88 88),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5315 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3019 57),Z6636,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4645 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5047 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5428 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z5848 u117 117),Z2280,Z2280⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5135 u20 20) u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5566 u93 93) u114 114),Z1464,Z1464⟩,⟨Z2623,Z6052,Z2623,Z2623⟩,⟨Z3739,(R Z7227 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z664,(R (R Z5235 u36 36) u100 100),Z664,Z664⟩,⟨(R Z1735 u36 36),(R Z5652 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2885,Z6340,Z2885,Z2885⟩,⟨Z4063,Z7843,Z4063,Z4063⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5340 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z2064 103),Z5759,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6713,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4911 u20 20)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z5066 u20 20),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u121 Z1271 121),(R (R Z5449 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2388 126),Z5866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3551,Z6905,Z3551,Z3551⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5168 u20 20) u109 109) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1554,(R Z5584 u93 93),Z1554,Z1554⟩,⟨Z2658,Z6124,Z2658,Z2658⟩,⟨Z3784,Z7291,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5253 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u103 Z1808 103),(R (R Z5669 u36 36) u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z2938 57),Z6428,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4249 u127 127)⟩,⟨⟨Z999,(R Z5367 u114 114),Z999,Z999⟩,⟨(R Z2157 u46 46),Z5786,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3230,Z6749,Z3230,Z3230⟩,Z4943⟩⟩,⟨⟨⟨Z293,(R Z5085 u20 20),Z293,Z293⟩,⟨(R u28 Z1347 28),(R (R Z5513 u93 93) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2427 u39 39),Z5930,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3620,Z6975,Z3620,Z3620⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5191 u20 20) u127 127),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1612 28),Z5612,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2699,Z6180,Z2699,Z2699⟩,⟨Z3826,Z7538,Z3826,Z3826⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5290 u109 109),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6508 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4471 u36 36) u100 100)⟩,⟨⟨Z1049,(R Z5384 u114 114),Z1049,Z1049⟩,⟨Z2206,(R (R Z5806 u114 114) u127 127),Z2206,Z2206⟩,⟨Z3335,Z6806,Z3335,Z3335⟩,(R Z4972 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4977 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5390 u109 109),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2216,(R Z5816 u127 127),Z2216,Z2216⟩,⟨Z3355,Z6813,Z3355,Z3355⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5098 u20 20) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1379,(R Z5518 u93 93),Z1379,Z1379⟩,⟨Z2463,Z5960,Z2463,Z2463⟩,⟨Z3644,Z6981,Z3644,Z3644⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5199,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R Z1630 u64 64),Z5620,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6208,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3831,Z7602,Z3831,Z3831⟩⟩,⟨⟨(R u1 Z823 1),(R Z5303 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R (R (R Z5692 u36 36) u100 100) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z6532 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4499 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨Z35,Z5016,Z35,Z35⟩,⟨(R (R Z1126 u88 88) u94 94),Z5410,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u12 Z2246 12),(R (R Z5833 u109 109) u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3425,Z6857,Z3425,Z3425⟩⟩,⟨⟨Z387,(R (R Z5123 u20 20) u117 117),Z387,Z387⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5546 u93 93),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u121 Z2547 121),Z6028,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,(R Z7126 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z623,(R Z5224 u93 93),Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5641 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,Z6284,Z2827,Z2827⟩,⟨Z3876,Z7786,Z3876,Z3876⟩⟩,⟨⟨Z884,(R Z5327 u93 93),Z884,Z884⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5711 u114 114),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z3031 57),Z6664,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5053 u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1204 u20 20),(R Z5435 u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5855 u114 114),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3517,(R Z6890 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5149 u20 20) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1504 62),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2631,Z6080,Z2631,Z2631⟩,⟨Z3759,(R Z7245 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z683,(R Z5241 u114 114),Z683,Z683⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5658 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6360 u88 88),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4171 u20 20),Z7850,(R Z4171 u20 20),(R Z4171 u20 20)⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5354 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2089 57),(R (R Z5775 u114 114) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6723,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5074 u20 20) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1299 28),(R Z5463 u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2401,(R (R Z5871 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3570,Z6913,Z3570,Z3570⟩⟩,⟨⟨Z493,(R Z5175 u20 20),Z493,Z493⟩,⟨Z1569,(R (R Z5591 u36 36) u100 100),Z1569,Z1569⟩,⟨Z2663,Z6144,Z2663,Z2663⟩,⟨Z3800,Z7428,Z3800,Z3800⟩⟩,⟨⟨(R u7 Z723 7),(R Z5267 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1893 u39 39),(R (R (R Z5674 u36 36) u100 100) u114 114),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2945 57),(R Z6452 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4273⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5373,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2171,(R (R Z5792 u109 109) u117 117),Z2171,Z2171⟩,⟨(R Z3235 u64 64),Z6757,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4985 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R Z5395 u109 109),Z1079,Z1079⟩,⟨Z2225,(R Z5821 u109 109),Z2225,Z2225⟩,⟨Z3373,Z6823,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z5107 u20 20) u93 93) u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1387,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z1387,Z1387⟩,⟨(R (R Z2480 u46 46) u64 64),Z5976,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,Z7021,Z3651,Z3651⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5203,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R Z5626 u109 109) u114 114),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2735,Z6232,Z2735,Z2735⟩,⟨Z3854,Z7659,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z843 65),(R Z5307 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1973,(R (R (R Z5696 u36 36) u100 100) u114 114),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6584,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5027,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5417 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R Z5838 u114 114),Z2254,Z2254⟩,⟨Z3446,Z6875,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5128 u20 20) u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5558 u93 93) u127 127),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2581 u54 54),Z6032,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3713,Z7193,Z3713,Z3713⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5228 u93 93),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2849 u39 39),Z6300,(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3880,Z7796,Z3880,Z3880⟩⟩,⟨⟨Z895,(R (R Z5332 u93 93) u109 109),Z895,Z895⟩,⟨Z2044,(R Z5741 u114 114),Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z6684,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5057 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1208 u20 20),(R Z5442 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2310,(R (R (R Z5859 u114 114) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3530,Z6895,Z3530,Z3530⟩⟩,⟨⟨Z472,(R (R Z5156 u20 20) u127 127),Z472,Z472⟩,⟨(R u62 Z1513 62),(R (R Z5577 u93 93) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2635,Z6104,Z2635,Z2635⟩,⟨Z3763,Z7266,Z3763,Z3763⟩⟩,⟨⟨(R Z701 u94 94),Z5245,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R (R Z5662 u36 36) u100 100) u127 127),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2916,Z6384,Z2916,Z2916⟩,(R (R Z4205 u36 36) u100 100)⟩,⟨⟨Z945,(R (R Z5358 u36 36) u100 100),Z945,Z945⟩,⟨(R u121 Z2112 121),(R Z5779 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6728,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5078 u20 20),Z267,Z267⟩,⟨Z1322,(R Z5502 u127 127),Z1322,Z1322⟩,⟨Z2407,Z5894,Z2407,Z2407⟩,⟨Z3591,Z6947,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z5182 u20 20) u114 114) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5595 u36 36) u100 100),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2667,Z6155,Z2667,Z2667⟩,⟨Z3806,Z7466,Z3806,Z3806⟩⟩,⟨⟨(R u12 Z771 12),(R Z5277 u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u103 Z1898 103),(R (R Z5678 u36 36) u100 100),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u121 Z2949 121),Z6472,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4393 u93 93)⟩,⟨⟨Z1023,Z5377,Z1023,Z1023⟩,⟨Z2185,(R Z5796 u114 114),Z2185,Z2185⟩,⟨Z3320,Z6763,Z3320,Z3320⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4992 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5400,Z1088,Z1088⟩,⟨Z2237,(R (R Z5825 u109 109) u114 114),Z2237,Z2237⟩,⟨Z3382,(R Z6832 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5114 u20 20) u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2498,Z5996,Z2498,Z2498⟩,⟨Z3670,Z7049,Z3670,Z3670⟩⟩,⟨⟨Z599,(R Z5207 u127 127),Z599,Z599⟩,⟨(R u1 Z1668 1),(R Z5632 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2743 u54 54),Z6248,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3861,(R Z7704 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z851 65),(R Z5311 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5700 u36 36) u100 100),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6620,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2269,Z5845,Z2269,Z2269⟩,⟨Z3488,Z6882,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5132 u20 20) u36 36) u100 100) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R (R Z5563 u93 93) u109 109),Z1458,Z1458⟩,⟨Z2613,Z6043,Z2613,Z2613⟩,⟨Z3735,Z7222,Z3735,Z3735⟩⟩,⟨⟨Z655,(R Z5232 u93 93),Z655,Z655⟩,⟨Z1729,(R (R Z5649 u117 117) u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6324,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3884,Z7817,Z3884,Z3884⟩⟩,⟨⟨Z907,(R Z5337 u93 93),Z907,Z907⟩,⟨(R (R Z2055 u36 36) u39 39),(R Z5755 u114 114),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u121 Z3060 121),Z6708,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4907 u20 20) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5062 u20 20),Z141,Z141⟩,⟨(R u57 Z1248 57),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u46 46),(R Z5863 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3546,Z6899,Z3546,Z3546⟩⟩,⟨⟨Z484,(R Z5160 u20 20),Z484,Z484⟩,⟨(R u62 Z1519 62),(R (R Z5581 u93 93) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2646,Z6118,Z2646,Z2646⟩,⟨Z3780,Z7284,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5249 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u103 Z1802 103),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z6408 u88 88),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,Z4227⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R (R Z5362 u36 36) u100 100) u127 127),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5783 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z6744,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨Z271,(R (R Z5082 u20 20) u114 114),Z271,Z271⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5510 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2417,(R Z5910 u88 88),Z2417,Z2417⟩,⟨Z3611,Z6963,Z3611,Z3611⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5187 u20 20) u117 117),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1607 28),(R Z5602 u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6168,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3821,Z7506,Z3821,Z3821⟩⟩,⟨⟨Z800,(R Z5284 u127 127),Z800,Z800⟩,⟨Z1928,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6489,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4447 u114 114)⟩,⟨⟨Z1044,(R Z5381 u127 127),Z1044,Z1044⟩,⟨Z2189,(R Z5802 u114 114),Z2189,Z2189⟩,⟨Z3326,Z6791,Z3326,Z3326⟩,(R (R (R Z4967 u36 36) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5405 u114 114),Z1108,Z1108⟩,⟨Z2241,(R Z5829 u109 109),Z2241,Z2241⟩,⟨Z3388,(R Z6838 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z341 7),(R Z5118 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5537 u93 93),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2507,Z6012,Z2507,Z2507⟩,⟨Z3689,Z7112,Z3689,Z3689⟩⟩,⟨⟨Z615,(R Z5218 u117 117),Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z5637 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2818 126),Z6268,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,(R Z7729 u88 88),Z3868,Z3868⟩⟩,⟨⟨Z859,Z5318,Z859,Z859⟩,⟨(R u103 (R u71 Z2016 71) 103),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z3020 57),Z6644,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5048,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R Z5429 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2289 u100 100),(R Z5851 u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3501,Z6886,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5136 u20 20) u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z5567 u93 93),Z1469,Z1469⟩,⟨Z2625,Z6056,Z2625,Z2625⟩,⟨Z3750,Z7233,Z3750,Z3750⟩⟩,⟨⟨(R Z675 u46 46),Z5236,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1743,(R (R Z5654 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2888,Z6344,Z2888,Z2888⟩,⟨(R Z4099 u114 114),Z7844,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩,⟨⟨(R Z914 u114 114),(R Z5346 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2070,(R Z5760 u127 127),Z2070,Z2070⟩,⟨(R (R Z3120 u92 92) u128 128),Z6717,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4913 u20 20) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5068 u20 20),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1276 121),(R (R Z5451 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),(R Z5867 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,(R Z6906 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5169 u20 20) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1557,(R (R Z5585 u93 93) u127 127),Z1557,Z1557⟩,⟨Z2659,(R Z6126 u88 88),Z2659,Z2659⟩,⟨Z3786,Z7292,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5255 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5670 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z2939 57),Z6432,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4257 u93 93)⟩,⟨⟨Z1000,Z5368,Z1000,Z1000⟩,⟨(R Z2159 u46 46),(R Z5787 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3231,Z6750,Z3231,Z3231⟩,Z4945⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5086 u20 20),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1349 28),(R Z5514 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u103 Z2432 103),Z5942,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z550 12),Z5195,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1614,(R Z5613 u117 117),Z1614,Z1614⟩,⟨Z2701,Z6184,Z2701,Z2701⟩,⟨Z3827,Z7566,Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5291 u109 109) u127 127),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z6512 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1071 u87 87) u93 93) u117 117),Z5385,(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨Z3337,(R Z6807 u88 88),Z3337,Z3337⟩,(R (R Z4973 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4978 u93 93) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R (R Z5391 u109 109) u114 114),Z1076,Z1076⟩,⟨Z2219,(R Z5818 u109 109),Z2219,Z2219⟩,⟨Z3357,Z6815,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z302 7),(R Z5100 u20 20),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1384,(R Z5519 u93 93),Z1384,Z1384⟩,⟨(R (R Z2475 u46 46) u64 64),Z5964,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R Z6987 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z557 12),(R Z5200 u109 109),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5621 u117 117),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6212,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3833,Z7623,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z828 1),Z5304,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1969,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4503 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5017 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),(R Z5411 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2248,Z2248⟩,⟨Z3427,Z6858,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z5125 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5547 u93 93) u117 117),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u121 Z2548 121),Z6029,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,Z7144,Z3708,Z3708⟩⟩,⟨⟨Z625,(R Z5225 u93 93),Z625,Z625⟩,⟨(R u65 Z1700 65),(R (R Z5642 u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,Z6288,Z2830,Z2830⟩,⟨Z3877,Z7790,Z3877,Z3877⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5716 u127 127),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z3032 57),Z6668,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4691 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5054,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u20 20),(R Z5439 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5856 u114 114) u127 127),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5151 u20 20) u114 114),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u62 Z1507 62),(R (R Z5574 u93 93) u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2632,Z6084,Z2632,Z2632⟩,⟨Z3760,Z7261,Z3760,Z3760⟩⟩,⟨⟨Z689,Z5242,Z689,Z689⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5659 u36 36) u100 100) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2905,Z6368,Z2905,Z2905⟩,⟨(R (R Z4173 u20 20) u117 117),Z7851,(R (R Z4173 u20 20) u117 117),(R (R Z4173 u20 20) u117 117)⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5355 u36 36) u100 100) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2093 57),(R Z5776 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6725,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5075 u20 20),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1300 28),(R Z5475 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2402,(R Z5872 u127 127),Z2402,Z2402⟩,⟨Z3581,Z6914,Z3581,Z3581⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5178 u20 20) u114 114),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1574,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1574,Z1574⟩,⟨Z2664,Z6148,Z2664,Z2664⟩,⟨Z3801,(R Z7440 u88 88),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z725 7),(R Z5271 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1894 u39 39),(R (R Z5675 u36 36) u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u57 Z2946 57),Z6457,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4319⟩,⟨⟨(R Z1020 u92 92),(R Z5374 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2175,(R Z5793 u109 109),Z2175,Z2175⟩,⟨Z3317,Z6758,Z3317,Z3317⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4987 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1081,(R (R Z5396 u109 109) u127 127),Z1081,Z1081⟩,⟨Z2230,(R (R Z5822 u109 109) u127 127),Z2230,Z2230⟩,⟨Z3375,Z6824,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5110 u20 20) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1388 u92 92),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2487,Z5980,Z2487,Z2487⟩,⟨Z3663,Z7036,Z3663,Z3663⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5204 u117 117),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1659,(R Z5627 u109 109),Z1659,Z1659⟩,⟨Z2738,Z6236,Z2738,Z2738⟩,⟨Z3858,Z7682,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6592,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5028 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z5418 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2255 12),(R Z5840 u114 114),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3454,Z6878,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5129 u20 20) u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R Z5559 u93 93) u109 109),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R Z2582 u54 54),Z6036,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3719,Z7198,Z3719,Z3719⟩⟩,⟨⟨Z652,(R (R Z5229 u93 93) u114 114),Z652,Z652⟩,⟨Z1706,(R Z5646 u127 127),Z1706,Z1706⟩,⟨(R Z2850 u39 39),Z6304,(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3881,Z7808,Z3881,Z3881⟩⟩,⟨⟨Z901,(R Z5333 u93 93),Z901,Z901⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R Z5742 u114 114) u127 127),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u121 Z3048 121),Z6688,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5059 u20 20) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,(R (R Z5443 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2313,(R Z5860 u114 114),Z2313,Z2313⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩,⟨⟨Z473,(R (R Z5157 u20 20) u109 109),Z473,Z473⟩,⟨(R u62 Z1515 62),(R Z5578 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2640,Z6108,Z2640,Z2640⟩,⟨Z3775,Z7267,Z3775,Z3775⟩⟩,⟨⟨(R Z702 u94 94),(R Z5246 u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5663 u36 36) u100 100),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6392,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R (R Z4207 u36 36) u100 100)⟩,⟨⟨Z947,(R (R (R Z5359 u36 36) u100 100) u117 117),Z947,Z947⟩,⟨(R u121 Z2117 121),Z5780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6731,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4934⟩⟩,⟨⟨⟨Z268,(R Z5079 u20 20),Z268,Z268⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5505 u117 117) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2408,Z5898,Z2408,Z2408⟩,⟨Z3594,Z6953,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z5183 u20 20) u117 117),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5596 u36 36) u100 100),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2668,Z6156,Z2668,Z2668⟩,⟨Z3808,Z7472,Z3808,Z3808⟩⟩,⟨⟨Z774,Z5278,Z774,Z774⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z5679 u36 36) u100 100) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6476,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z1032,(R Z5378 u117 117),Z1032,Z1032⟩,⟨Z2186,Z5797,Z2186,Z2186⟩,⟨Z3321,Z6775,Z3321,Z3321⟩,(R (R Z4954 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u54 54),Z5401,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2238,(R (R Z5826 u109 109) u114 114),Z2238,Z2238⟩,⟨Z3384,(R Z6834 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5115 u20 20) u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1392 u92 92),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2501 u128 128),Z6000,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3672,Z7051,Z3672,Z3672⟩⟩,⟨⟨Z602,(R Z5208 u93 93),Z602,Z602⟩,⟨(R u1 Z1672 1),Z5633,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2744 u54 54),(R Z6252 u88 88),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3862,(R Z7723 u88 88),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z853 65),(R Z5312 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6628,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5041 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2271,(R Z5846 u127 127),Z2271,Z2271⟩,⟨Z3491,Z6883,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5133 u20 20) u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5564 u93 93) u109 109),Z1459,Z1459⟩,⟨Z2619,Z6044,Z2619,Z2619⟩,⟨Z3737,Z7223,Z3737,Z3737⟩⟩,⟨⟨Z657,(R Z5233 u93 93),Z657,Z657⟩,⟨Z1732,Z5650,Z1732,Z1732⟩,⟨Z2878,Z6328,Z2878,Z2878⟩,⟨Z3885,Z7827,Z3885,Z3885⟩⟩,⟨⟨Z911,(R Z5338 u93 93),Z911,Z911⟩,⟨(R u103 Z2058 103),Z5756,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3071,Z6709,Z3071,Z3071⟩,(R Z4908 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5063 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u121 Z1265 121),(R (R Z5447 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2320 u46 46),(R Z5864 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3547,Z6900,Z3547,Z3547⟩⟩,⟨⟨Z485,(R Z5162 u20 20),Z485,Z485⟩,⟨(R u62 Z1520 62),(R (R Z5582 u93 93) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2649,Z6120,Z2649,Z2649⟩,⟨Z3782,Z7288,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5251 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u103 Z1803 103),(R (R Z5667 u36 36) u100 100),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 Z2933 57),Z6416,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4231 u114 114)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5364,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6746,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4941⟩⟩,⟨⟨⟨Z290,(R Z5083 u20 20),Z290,Z290⟩,⟨Z1341,(R Z5511 u93 93),Z1341,Z1341⟩,⟨(R Z2423 u39 39),Z5918,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3613,Z6966,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5188 u20 20) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1608,Z5606,Z1608,Z1608⟩,⟨(R (R Z2691 u20 20) u36 36),Z6172,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3823,Z7510,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5287 u109 109),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1931,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4453 u117 117)⟩,⟨⟨Z1046,(R Z5382 u109 109),Z1046,Z1046⟩,⟨Z2200,(R Z5804 u114 114),Z2200,Z2200⟩,⟨Z3328,Z6794,Z3328,Z3328⟩,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5000 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5406 u114 114),Z1121,Z1121⟩,⟨Z2242,(R Z5830 u109 109),Z2242,Z2242⟩,⟨Z3390,Z6852,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5119 u20 20) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1398 28),(R (R Z5541 u93 93) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2509 57),Z6016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z7114,Z3690,Z3690⟩⟩,⟨⟨Z618,(R Z5221 u127 127),Z618,Z618⟩,⟨(R u65 Z1692 65),(R Z5638 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6272,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3873,(R Z7732 u88 88),Z3873,Z3873⟩⟩,⟨⟨Z864,(R Z5321 u114 114),Z864,Z864⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z5705 u36 36) u100 100),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z3021 57),Z6648,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5049,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,(R (R Z5430 u93 93) u127 127),Z1197,Z1197⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5852 u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩,⟨⟨Z436,(R (R (R (R Z5137 u20 20) u36 36) u100 100) u127 127),Z436,Z436⟩,⟨Z1470,(R Z5569 u93 93),Z1470,Z1470⟩,⟨Z2626,(R Z6060 u88 88),Z2626,Z2626⟩,⟨Z3754,Z7234,Z3754,Z3754⟩⟩,⟨⟨(R Z678 u46 46),Z5237,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1756,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1756,Z1756⟩,⟨Z2897,Z6348,Z2897,Z2897⟩,⟨Z4115,Z7845,Z4115,Z4115⟩⟩,⟨⟨(R Z915 u114 114),Z5350,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5768 u114 114),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R Z3121 u92 92),Z6718,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z4915 u20 20) u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z5069 u20 20) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u121 Z1277 121),(R (R Z5452 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z5868 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5171 u20 20) u109 109) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1560,(R (R Z5586 u93 93) u127 127),Z1560,Z1560⟩,⟨Z2660,(R Z6128 u88 88),Z2660,Z2660⟩,⟨Z3787,Z7327,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5256 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6440,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4259 u93 93)⟩,⟨⟨Z1006,Z5370,Z1006,Z1006⟩,⟨(R Z2162 u46 46),(R Z5788 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3232 u64 64),Z6751,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5087 u20 20) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1352,(R (R Z5515 u93 93) u114 114),Z1352,Z1352⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5950,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3633,Z6977,Z3633,Z3633⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5196 u36 36) u100 100),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1617 28),Z5615,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2710,Z6188,Z2710,Z2710⟩,⟨Z3828,Z7573,Z3828,Z3828⟩⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨Z1954,(R (R (R Z5687 u36 36) u100 100) u114 114),Z1954,Z1954⟩,⟨(R u121 Z2959 121),(R Z6516 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4487 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5387,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2208,(R Z5810 u127 127),Z2208,Z2208⟩,⟨Z3341,Z6810,Z3341,Z3341⟩,(R Z4974 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28096 ok28096)
