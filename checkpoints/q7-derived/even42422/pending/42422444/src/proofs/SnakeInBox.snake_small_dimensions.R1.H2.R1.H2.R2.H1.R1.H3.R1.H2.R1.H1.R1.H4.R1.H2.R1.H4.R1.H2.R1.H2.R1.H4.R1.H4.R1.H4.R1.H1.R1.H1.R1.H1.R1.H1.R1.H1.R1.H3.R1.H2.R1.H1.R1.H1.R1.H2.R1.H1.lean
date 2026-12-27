import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s9724 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 193520556818512) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1279039888305635348) (lf 3080313) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221082) (lf 3391859) (lf 855787295844221082) (lf 855787295844221082)) (lf 14027448523)) (node (node (lf 85771571798148) (lf 9076870067985174806694) (lf 85771571798148) (lf 85771571798148)) (node (lf 6644080675) (lf 140753999085758) (lf 6644080675) (lf 6644080675)) (node (lf 12953575599) (lf 119857237147676) (lf 12953575599) (lf 12953575599)) (lf 745555)) (node (node (lf 10403111059) (lf 1062978719843958954) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 3457325) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15235342531) (lf 1736788) (lf 15235342531) (lf 15235342531)) (lf 136904298930389)) (node (node (lf 14496743572) (lf 2007251) (lf 14496743572) (lf 14496743572)) (node (lf 16040452263) (lf 3490133) (lf 16040452263) (lf 16040452263)) (node (lf 4899528773) (lf 16443179131) (lf 4899528773) (lf 4899528773)) (lf 15101305051))) (node (node (node (lf 1597587) (lf 141302345441489) (lf 1597587) (lf 1597587)) (node (lf 846763051944411276) (lf 1007723) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107373) (lf 3449251) (lf 12685107373) (lf 12685107373)) (lf 14966972619)) (node (node (lf 1695889) (lf 8121032777) (lf 1695889) (lf 1695889)) (node (lf 1351717) (lf 2105569) (lf 1351717) (lf 1351717)) (node (lf 864796144299262110) (lf 116559775957036) (lf 864796144299262110) (lf 864796144299262110)) (lf 14698569923)) (node (node (lf 1220629) (lf 1957999) (lf 1220629) (lf 1220629)) (node (lf 6936768500368374268044) (lf 3424565) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 565315) (lf 1835104) (lf 565315) (lf 565315)) (lf 15101272265)) (node (node (lf 10404369013426501148690) (lf 1859795) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106114751766673) (lf 3391835) (lf 106114751766673) (lf 106114751766673)) (node (lf 7047028805) (lf 972885281047347212) (lf 7047028805) (lf 7047028805)) (lf 15101304989))) (node (node (node (lf 10000375941) (lf 843875) (lf 10000375941) (lf 10000375941)) (node (lf 990895282651824268) (lf 2105581) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 3416479) (lf 12684992669) (lf 12684992669)) (lf 1712209)) (node (node (lf 3288473613) (lf 16644907208) (lf 3288473613) (lf 3288473613)) (node (lf 11544076450) (lf 17248821441) (lf 11544076450) (lf 11544076450)) (node (lf 1153027620231151792) (lf 105565599039546) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1531270608053633044)) (node (node (lf 10537312389) (lf 16040911055) (lf 10537312389) (lf 10537312389)) (node (lf 8707709974640019669132) (lf 3408183) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696389) (lf 8043735281518988918842) (lf 696389) (lf 696389)) (lf 12765696389844703002650)) (node (node (lf 120409073885339) (lf 2040053) (lf 120409073885339) (lf 120409073885339)) (node (lf 20804255766) (lf 3514795) (lf 20804255766) (lf 20804255766)) (node (lf 7181393995) (lf 8560226107782356140102) (lf 7181393995) (lf 7181393995)) (lf 123710025195727))) (node (node (node (lf 1155085) (lf 15772442787) (lf 1155085) (lf 1155085)) (node (lf 12819095703) (lf 1153055660864929980) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 3539325) (lf 4362592287) (lf 4362592287)) (lf 114912791167120)) (node (node (lf 1812111379) (lf 131407411962059) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (node (lf 14161584323) (lf 1572928) (lf 14161584323) (lf 14161584323)) (lf 9003002017000365523092)) (node (node (lf 253975) (lf 1007699) (lf 253975) (lf 253975)) (node (lf 11745452199) (lf 3547567) (lf 11745452199) (lf 11745452199)) (node (lf 954873085387358340) (lf 126457259802696) (lf 954873085387358340) (lf 954873085387358340)) (lf 122610245001371)) (node (node (lf 981871590655615122) (lf 2023655) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105016045559963) (lf 3391851) (lf 105016045559963) (lf 105016045559963)) (lf 128656686538946) (lf 15101321375)))) (node (node (node (node (lf 1204357) (lf 193520556818464) (lf 1204357) (lf 1204357)) (node (lf 1279039888305635340) (lf 25233924200) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844155546) (lf 3539315) (lf 855787295844155546) (lf 855787295844155546)) (lf 14966989007)) (node (node (lf 94567664820356) (lf 1908841) (lf 94567664820356) (lf 94567664820356)) (node (lf 11476983971) (lf 140753998954686) (lf 11476983971) (lf 11476983971)) (node (lf 12953575583) (lf 1277980) (lf 12953575583) (lf 12953575583)) (lf 14698586323)) (node (node (lf 14161207443) (lf 1071985919098699946) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 3309873) (lf 26941055082509) (lf 26941055082509)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (lf 15101272277)) (node (node (lf 1269787) (lf 2023651) (lf 1269787) (lf 1269787)) (node (lf 16040583343) (lf 3539285) (lf 16040583343) (lf 16040583343)) (node (lf 5436416071) (lf 101166076616740) (lf 5436416071) (lf 5436416071)) (lf 14832853205))) (node (node (node (lf 1597603) (lf 1153045214564942040) (lf 1597603) (lf 1597603)) (node (lf 990878240020267148) (lf 1007707) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107357) (lf 3539321) (lf 12685107357) (lf 12685107357)) (lf 16040714443)) (node (node (lf 1695903) (lf 136904835915977) (lf 1695903) (lf 1695903)) (node (lf 303139) (lf 2105537) (lf 303139) (lf 303139)) (node (lf 175926223028256) (lf 119858310889516) (lf 175926223028256) (lf 175926223028256)) (lf 14698569875)) (node (node (lf 1946329107) (lf 16040943847) (lf 1946329107) (lf 1946329107)) (node (lf 8707709976289488486564) (lf 3473717) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704851525) (lf 1884262) (lf 5704851525) (lf 5704851525)) (lf 16711950553)) (node (node (lf 102815008792731) (lf 1859763) (lf 102815008792731) (lf 102815008792731)) (node (lf 102266595197074) (lf 3440987) (lf 102266595197074) (lf 102266595197074)) (node (lf 7047094345) (lf 7674737355146901635140) (lf 7047094345) (lf 7047094345)) (lf 14832803997))) (node (node (node (lf 13221601413) (lf 876643) (lf 13221601413) (lf 13221601413)) (node (lf 10671579287) (lf 2007277) (lf 10671579287) (lf 10671579287)) (node (lf 864795044787617948) (lf 3441021) (lf 864795044787617948) (lf 864795044787617948)) (lf 6510223433)) (node (node (lf 11879456909) (lf 13355992209000575549482) (lf 11879456909) (lf 11879456909)) (node (lf 11544076420) (lf 3260675) (lf 11544076420) (lf 11544076420)) (node (lf 1153027620096901296) (lf 116560715481146) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 186922681532436)) (node (node (lf 14295474325) (lf 16040911023) (lf 14295474325) (lf 14295474325)) (node (lf 8707709976289488437388) (lf 3440961) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117111478853827) (lf 8634058113476532584506) (lf 117111478853827) (lf 117111478853827)) (lf 12765696388194831515674)) (node (node (lf 120409073901723) (lf 2007253) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 3375461) (lf 16711688377) (lf 16711688377)) (lf 120410416439491) (lf 15101321435))) (node (node (node (lf 3020136461) (lf 195720049868868) (lf 3020136461) (lf 3020136461)) (node (lf 14966579351) (lf 16577847487) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405487) (lf 3383707) (lf 106115691405487) (lf 106115691405487)) (lf 123159329751184)) (node (node (lf 10134659219) (lf 131407411765419) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 3277083) (lf 129204361732267) (lf 129204361732267)) (node (lf 15235326147) (lf 1638472) (lf 15235326147) (lf 15235326147)) (lf 9003002018649834291348)) (node (node (lf 10604437650) (lf 811091) (lf 10604437650) (lf 10604437650)) (node (lf 12819226795) (lf 3457357) (lf 12819226795) (lf 12819226795)) (node (lf 116561655931012) (lf 136352864600136) (lf 116561655931012) (lf 116561655931012)) (lf 999920078253867210)) (node (node (lf 981886983952629915) (lf 2039929) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276699) (lf 3285391) (lf 105015911276699) (lf 105015911276699)) (lf 5033730061) (lf 14967070927)))) (node (node (node (node (lf 1335429) (lf 193520556703776) (lf 1335429) (lf 1335429)) (node (lf 1279039888305586188) (lf 9445854497302812360920) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846779546229620890) (lf 3408249) (lf 846779546229620890) (lf 846779546229620890)) (lf 16040730831)) (node (node (lf 1302673) (lf 8121032807) (lf 1302673) (lf 1302673)) (node (lf 12013854883) (lf 140753462083774) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 136349911810076) (lf 12819325103) (lf 12819325103)) (lf 14295916739)) (node (node (lf 12013756563) (lf 15906726061) (lf 12013756563) (lf 12013756563)) (node (lf 1351104630041640972) (lf 3375413) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15235375299) (lf 128657491050586) (lf 15235375299) (lf 15235375299)) (lf 16711885013)) (node (node (lf 50031738724379) (lf 2023635) (lf 50031738724379) (lf 50031738724379)) (node (lf 1369121227842879504) (lf 3408215) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7047028807) (lf 1103509465208782916) (lf 7047028807) (lf 7047028807)) (lf 14832853149))) (node (node (node (lf 106663500726404) (lf 1153045214564942032) (lf 106663500726404) (lf 106663500726404)) (node (lf 990895282651873428) (lf 1007675) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 3375485) (lf 12953559213) (lf 12953559213)) (lf 16040714439)) (node (node (lf 1695919) (lf 136355080093896) (lf 1695919) (lf 1695919)) (node (lf 368677) (lf 17249018081) (lf 368677) (lf 368677)) (node (lf 175926222913568) (lf 1409068) (lf 175926222913568) (lf 175926222913568)) (lf 186922681647172)) (node (node (lf 5704491029) (lf 16040943823) (lf 5704491029) (lf 5704491029)) (node (lf 8707655931444491223180) (lf 3506485) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 598085) (lf 1917034) (lf 598085) (lf 598085)) (lf 16711885001)) (node (node (lf 120407194837147) (lf 1728691) (lf 120407194837147) (lf 120407194837147)) (node (lf 2523172) (lf 3408225) (lf 2523172) (lf 2523172)) (node (lf 1044949476249747652) (lf 8560181070686570725444) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1826911))) (node (node (node (lf 11074183301) (lf 15772475619) (lf 11074183301) (lf 11074183301)) (node (lf 12819095707) (lf 1941693) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 3473789) (lf 1564735) (lf 1564735)) (lf 123709085573321)) (node (node (lf 14026940557) (lf 131407546245323) (lf 14026940557) (lf 14026940557)) (node (lf 11678310562) (lf 3293443) (lf 11678310562) (lf 11678310562)) (node (lf 6644392003) (lf 1523770) (lf 6644392003) (lf 6644392003)) (lf 9003002018649834406084)) (node (node (lf 117108525670533) (lf 1076488969238724782) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 3506497) (lf 12819243183) (lf 12819243183)) (node (lf 116561655931074) (lf 126456320278586) (lf 116561655931074) (lf 116561655931074)) (lf 122610245066955)) (node (node (lf 120409073868947) (lf 2040055) (lf 120409073868947) (lf 120409073868947)) (node (lf 16644571321) (lf 3391845) (lf 16644571321) (lf 16644571321)) (lf 129207314800843) (lf 123710025195679))) (node (node (node (lf 95118293082253) (lf 131407277777063) (lf 95118293082253) (lf 95118293082253)) (node (lf 14966841503) (lf 16577716415) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405471) (lf 105563585773596) (lf 106115691405471) (lf 106115691405471)) (lf 696403)) (node (node (lf 10403094675) (lf 1071986469458690250) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 3391773) (lf 129204227498147) (lf 129204227498147)) (node (lf 13624729795) (lf 119860995244116) (lf 13624729795) (lf 13624729795)) (lf 188022797254726)) (node (node (lf 14564139157) (lf 203417839222866) (lf 14564139157) (lf 14564139157)) (node (lf 16040452267) (lf 3391829) (lf 16040452267) (lf 16040452267)) (node (lf 6912811079) (lf 128657088397396) (lf 6912811079) (lf 6912811079)) (lf 999920078253867162)) (node (node (lf 981886983952621714) (lf 25233924200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911211163) (lf 3482023) (lf 105015911211163) (lf 105015911211163)) (lf 182523896823820) (lf 14967070879)))) (node (node (node (node (lf 1597573) (lf 123709890961617) (lf 1597573) (lf 1597573)) (node (lf 103914386186389) (lf 9445854497302812229816) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 3424633) (lf 12953559227) (lf 12953559227)) (lf 13893198023)) (node (node (lf 1433745) (lf 7047274569) (lf 1433745) (lf 1433745)) (node (lf 15235080355) (lf 2105593) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 105564659515436) (lf 12819325087) (lf 12819325087)) (lf 14295916691)) (node (node (lf 14161240211) (lf 15906717868) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577771) (lf 3391797) (lf 130304007577771) (lf 130304007577771)) (node (lf 1613893) (lf 1785946) (lf 1613893) (lf 1613893)) (lf 136904298930377)) (node (node (lf 10404224882845128286226) (lf 2023603) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751783085) (lf 3359067) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436416069) (lf 8560027917512914272268) (lf 5436416069) (lf 5436416069)) (lf 15101305045))) (node (node (node (lf 2483200005) (lf 1153045214430691536) (lf 2483200005) (lf 2483200005)) (node (lf 990895282651873420) (lf 3113082) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 3391869) (lf 12953559197) (lf 12953559197)) (lf 16040845519)) (node (node (lf 113261375897744) (lf 16644907238) (lf 113261375897744) (lf 113261375897744)) (node (lf 303109) (lf 17249018049) (lf 303109) (lf 303109)) (node (lf 1153027620231151800) (lf 136350985551916) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 186922681647124)) (node (node (lf 117108525670547) (lf 16040943791) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486540) (lf 3522869) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704851525) (lf 2031736) (lf 5704851525) (lf 5704851525)) (lf 12765696389844703002698)) (node (node (lf 102814874558611) (lf 1108019663920054450) (lf 102814874558611) (lf 102814874558611)) (node (lf 2523156) (lf 3490145) (lf 2523156) (lf 2523156)) (node (lf 1663051) (lf 8560226106682844512324) (lf 1663051) (lf 1663051)) (lf 6510338139))) (node (node (node (lf 13221666949) (lf 15772442819) (lf 13221666949) (lf 13221666949)) (node (lf 14966579355) (lf 1810621) (lf 14966579355) (lf 14966579355)) (node (lf 4362592303) (lf 3506557) (lf 4362592303) (lf 4362592303)) (lf 123709085524113)) (node (node (lf 14027202705) (lf 130307900137643) (lf 14027202705) (lf 14027202705)) (node (lf 15436464295) (lf 3318163) (lf 15436464295) (lf 15436464295)) (node (lf 13624713411) (lf 116561118134336) (lf 13624713411) (lf 13624713411)) (lf 9003002018649834406036)) (node (node (lf 954848892909928580) (lf 1007715) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040468655) (lf 3522881) (lf 16040468655) (lf 16040468655)) (node (lf 954873085387358340) (lf 9150539933640156676168) (lf 954873085387358340) (lf 954873085387358340)) (lf 122610245066907)) (node (node (lf 837756402579759250) (lf 16712130791) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 3506533) (lf 1531963) (lf 1531963)) (lf 119860593516738) (lf 15101321423))) (node (node (node (lf 95118293049477) (lf 9076870068535266394278) (lf 95118293049477) (lf 95118293049477)) (node (lf 53330676293661) (lf 140753999085790) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 116558702215196) (lf 12953575611) (lf 12953575611)) (lf 6107603027)) (node (node (lf 14161191059) (lf 1071986469458690218) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 3440925) (lf 129205167038635) (lf 129205167038635)) (node (lf 14161600707) (lf 123159530176596) (lf 14161600707) (lf 14161600707)) (lf 123709622493385)) (node (node (lf 12349259924) (lf 2023669) (lf 12349259924) (lf 12349259924)) (node (lf 12819226791) (lf 3473749) (lf 12819226791) (lf 12819226791)) (node (lf 113263121064130) (lf 136354877866086) (lf 113263121064130) (lf 113263121064130)) (lf 999920078253801626)) (node (node (lf 1286173) (lf 25233924200) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 3359091) (lf 855787295844221098) (lf 855787295844221098)) (lf 182524299477004) (lf 1008928926708908190)))))
set_option maxRecDepth 524288 in
private def p9724 : Prog := (q (q (ReplayFast.packedGroup 6 0x29606f80a483bb09e4125821e834b07ac0d2409783420e22022c245017e040c07f826b008a025c120403f807a00fc0ee40dd84aa063c15140c181ba03021e7c2ab078a0a8a1b7c34f062708941a5426f821e023a0dac18904dd0366012802b033102d6156820e8147028c06c80b481c307840f981dc816f038405b41a5834a06d2187c21505f10406133826500e20c4c0858100852f07ac187406580ca0a5a0d9c1b303b505860b0836e86f707ac1bd43cd85f202fc17b42f9848a0be21e5c2b1055d032e08480ca862f0ab418b43c981d2039c01740d385520784069421984320a921e3c04d01dd0e461548390878b048c090802e81a707cc106401d803a034a02fc0890082017a1e1c10f05fd0f0602981c30416022402381b68287050c0bb42b9822a0ae4076420580da0772027c193040900360f581a5001a013c0db43bf83d602420c8c1e503b504de09b818b02ed0476017801d0321046e08d811c86bf06a40bc4227844e0d7a1dec1f3062509de13b82ad038e08ac14243b3824a0ecc07f438583d606da1b5c28b05390a9e153836b070a07fa1ddc1eb050e099402981c5036d08ce1098232870b0a9c1b6818f06d50de613c82a083b3052c0c9838503b10c0e0a58302839f052c1bc406785120b6201cc03900cd069e0b881cf034d0ee6144829c80cf019c15d82b2876f010403041cf839e018c0f68187830e0e4a1d9c0dd05410e4e155811f0545081e15383b28367041c10382ab03650e3e0e281a2857f0afc1be80ee86b306840e7412d813e04b217bc26b01fd053e0a78393071e0bda0d9c11f0411049e1ac81b280e701cc09381dd04ca0a8a1dac0ad07170e2c14043af821601c41d743b384ea0a7a1d8c0ad01d904160f2810b020905160a18144875f07741308298818b02b400d80c4875b09940ee413b813e04ea03ac1ab00ea07720c3c267030d0eae0c081788413082415143a981ea017a1d3c2a706d50e96154839487470aac14f43a1851a0e02169c2e105ed088613c8220840f047c103412d825a0b4c13e40d381d2034a103c2ab040d0e66182827c8103027c0404207854a0a8c13c820686d709d4151419183d20e620b1c19102c5032e12280ca81fb089407e416b83ca0daa04bc09702d50a1e079828685e300d41784187820e061a023c097008d0dfe15383a086db0a9c1bf436b80e2077a082c07103ba09b4082420984ce03fa103c18b01ba08ec12a41d785520a8a00ac01500ad058e0b18166808f011c0eb40cb817e032a0ecc19f035905ae0ec807882d3081c104829882cf05ac0b3816906e105ae1b5816b06d90e8613a828485870b0c07742ed85da06ca1cfc10b073d05760ce815c873f07941cec07101190e6e0f2829884df04dc0bb41d783ae01f2052c0a5016905160a2826e8087010c02d43998222023c17f803d00f90e5e18281d304350e5613c829e8727053c109821a855f07a41064287855e0714143439184ea072c14341b1809206c21c7c2e103590e3607782cf06160a021bac37501d90e2e18281bd01d90e260b881ce835f067c0d7435981de0b8e16782e286070c0c0d642f185e2044401040fd84520d62049c2a9053d0106049804100b5036e04a80fd01b604a218dc20b041a07240cc40d5826603541074319833a06ba18bc1cb02b707a4105415582aa001c0ad430385c20c0a0d1c1e3034606da12dc2dd03a6086c12d81ac8373068c0dc4315817e0dda189c1e500e20772188c10905310c3e02981b685f302fc11f429d85f20a02080c29d0201020e04f808285d70a5c17582f505010bfe0f480908433035c10bc18504a901ee03b807b008e076a0a0c219042d04fe0a0813f04dd0a560cf81ce82b30094094409d813a04a208ec11d005d035606a809d061900ee01d805a827304e40ac40cd8252038c14f40c9819a0a5406442fd806a0082178c0350045033e12280ce82770a3c16b812a827304ec09c826e84030c0c177820084670a2411941cf8516073a0e8c28b03a10b6618882fe857b0c4415e42d785b20b5a167c2d9059d0bbe17882ee85c30bc417042db85fa0b6a15ac31b05690a3e18c828e86070c5c14742ff861e0a3a17dc315051d0b26189828e84bb0c0c12e42b585fe0972000c2b500010ace1598000858307ac164429785160bea142c271050906de13981b6837709cc0dd41b584e606d20dcc27303710a1e1388286842f085c006408b85fa0b02044c08b052e0222186c037030600ba184c03501210c1e013819886030c44180825c85f706840f781d085a70bd4169427f84fe0be6147830506220c3a174c31105d10bd6184830685bb0c4416e42f3830a00ba163c0ed05870b1c13f40e584ba0a3c17a82fe8187097417c82f2806300c406180e4856f0adc16142bb85f60aea17cc31b05fd02ce18882f8816302c400280b2814f0c3414740a5814a029c137438780920182163c305037b0c44163415d82ba06f21c2c20105db0b7418882ec8707027c09542c980a6023215cc2c902560ae4169438181de0dd6147837505910dfe13a82a085cf0c6c173437d86120b221bdc10f05310de60ce81ac82af000c0048156830f047c080413d827a061a1bbc10902090dd61848312830f061c0bb4373839e0a3c17382f586360c320e9c31105e9069e145817103a506560ca8197005d06960d281a70019) (ReplayFast.packedGroup 6 0xc42018c31f037209fc145832080070834008831d071209fc0938327051a0cdc0018330800309f418582d7060a06f415e804b025a0e0c00082b30232045c15b82bb00d200c4041406b815a006c1b340458562054a019c1e901bd00861548256803b086c1d540118022019c08f821e80230074033802105560d6c0738011008a00cc035835300ce09fa035c27b00ce008400e82ab06b6039c0088045006601e412480c7048209440ff806b01d6086405c827d060a02cc119820e818f09ec0338021003a0aac1ad80e700220114019807904aa063c0c3806302cd00ce15580a5048209440fe8032814b095406e818b031e09940c8407985560d6c073830d0392070c03c833b0462055401982f3031a0582022c011003a019c010804504b2019c010801d05560d6c02282a104ce004407f80c7049e09f418282e9033d011615582a503fa07ec0194011803a09ec033802105560d6c07380e900220914127804504960934052822905390296102826505f901e60f881f906ad0116122824f05560d6c074804505420a9412f826304f204dc11e822f027a06d40c4819b02da05a200ec067003901be1d683a280cf0aac13d820d06de077413c824b042a028c1508143047e0a4c0524021803a087c08682ab023e008413e830500ce0b0c13f80f100920a2c14481470359019e033820e808b043415582a503ee07e41e84021817e0114104401d87120b0c097827d003a01240e98328803b0e2413f828b0655004e12582208023091406580d1003a007c0e0811b04b609ac0a0806f0629001e0f4817306a9000e05f8021002600440018007037205dc1358079062905de1bb825b02ed083e097835c838302fc11b80eb06f6062c17f4137821e0e6a048c2a9053e085c157405585ba04da01ec1eb00aa0242011c0230079069e0f4810f041d00f60f4803d0381067e1a0834d068e067c0d3424f855609ca0d6c1b90689004e010801301a104de0d682d8817b02f409b41438522050c1214183830a060c15241dd844607741894167868e0bac1a4407982ce01e210fc21f06690936127824d005d0d46091807681770aa4125839906e2088405d8350836f05340db435183f204a2102c1fd04090046010801101a108a6145828d06a208a4097435587b200ba0b4c15502d1091e0c9834882630f14098416982c20cea0b2c24702d105860b2816085eb07841af421b801201da0e9c35501e30c1417a81d30435016608c805901e10d560a381b8855b07cc1d2415383c2054a105c2a9041502d60f480b4846f042411b4137826e08fa142c2ad05090086122802084df0a341ba425986a609fa01ec1e9078600f41374229844a0d5210cc05303d60f520bfc01902fd08361dc834c8263086409841f5830606140ea4127809a054409341ad84b206b20a9c1f50419013e04f804e801b054c00640238006008a107c229004609ba0cac1c90552082c0ca820e860307841804175855207a40ba41f1855207a40e4817586f2082c0ca417383e2076c1e5817302ea0eaa1bdc10907990c26158835a81ab03540ad427384e60dea105c1f904150bfe03583c8838301f4137411d83ee07e4090811c81bf00bc18483788017002c06f408d855e00bc01a82fe808f07ac0e0829700a6070c0dd820f0416004c023808c861b056c1bc81f9061906ce0f981b286f307a4154820e86bf07cc070835f03bd0dce03d81de86af036415742f784f204fc1e740b5839602d2121c2150496090a11cc035033108de05f82f706ed06de0a8835682d707840f9826904c6076c11c8092820b05ac0db823702090c3e125830e812707cc04942d387ae0b4c1e94125824a093c15041b3872609940f081b286e3092c1ca430183e60b8a14cc24505310a4610a824b047e0a441ca42f985160dca178c0a9071504ce158810f0265078e122823e8373078c0dc408d811a0bc404442c985160b22110c2a906f1058e10a824b044105860b1816106e106ee0f581ba83ab0e8c094414383aa06240a141bf837e079c0dd42e38552082a12dc37703160be212bc025004e07cc09482a4820f042405f80ce81ff041c07f41e58556047c1ad41af85c606ba0abc009000e015a00bc157002d01160848044803b043c00e415b8562056a0eec21503b904fe154813e838307a41e0407383fa01ca0dbc1e5075d04be0a8825a808709fc13e8257072d00ee0f381c1008600ec0db40d5856207a408780d5025d0a5e0e1829685fb0bf401781fd079d0bf60fd824d07450a1e13a828684bb0a34180421d8422097205bc21d016d04fe13c81f704a20a7a06fc13f02bd027606f809c848309e415140cd819a0a8a114c08f0022023210dc2c904ae086a113c01105f904de09b824081fb03f4114822687b307d410240d1848a02fc08480d087af054410d43d582220232097c2b1021e04ba1e9c19d02a206b21bbc245017e09021adc10f026103f607e835a85e700dc17940c184760302179c0d705e5026604c805a86a70a241a941678212059a089c113053108160f2820486a70a2c1468352802f005c02b428583960a120b3c377012a03fa0b2c22302ca059a075c1070205002e005800901d500ce08883d0804302fc08480cb01a200cc010404b809603ba1e8c3c90261030e061821a8733091410a823e871302b4163425b84b60e6210fc28d04fd)) (q (ReplayFast.packedGroup 6 0x26008800380020d240038003000a0ce40048347051601fc07b81a103de003c16c82d100b1002608581eb073900160048005050e001a002c32300020d240038339013e07140d1834703de00141d3811502560b541778202800b001c191800106920ce40e281a3068e0a2c00282a7022a04ea002c09b00c1000e0038013069e000c1c78346800700041a4800700260d3c19a81ef051a0714001833b03260802001c00703460d1c19a828d04de0bec03382db002a0c8c0028111070a06ec1df800d04d2051c00c8003008605f200ac001066a0a341a480a705ce0192009c335051a0a72003c341000e0d3c140830502a20152003c007068207341bf822304560d2c10882d2800f0d0400381270645002e19181270681001e00383390682000419d80f3048e052c0e782df05b605fc02f40078682067400083490676002c1a3800706460e7c19a828d0605001e0268006801700041a4833b068207bc0ec4007809e052c17640018002002a002c111003d000e12280bc8003072c0008347002a0d040f3820b0076004c0e581e705c607b4000834703420014191828b000e0b2c16282cf01160b9c15a835902de005c109834d0006090c19680b90189005e000834703420a2c10e834a802b001419183c7009a06ba009c38701dd0016002800b869e00041b58346800b0e4400282e9000e03d40008347034209d415481e90016071c13b809d02ea0d2c0f68211012e09741a681250669002e0f4800701ea002c00281bd01de0c5c05a81cb009207dc1db808e801700140de811107620cb2002c00701ea00041a381a104ea09c415482e5050a0c5c11181ed03ee0014023807d0682004c19d800b02ba0d2c0b1803c802700041a3828b0029001600380f504ea0a141118001068e0684145800504da0a5c1a08013002b09dc1a5821102a2030a009c007000a09b414b834103d203d4085831703ee07b413a8285044602d4172833b011e057407d834b002600f2002c10b000e03d418b81f703f207b40e580b500020d1c0d0827504e20aa40f483b3032a00bc019833b006a0124028805301de0d0409c800502960da2003c007001203cc1c8400980620d3a003c00701060d3a003c29d0516001c1a34005859a0b8416282e70032074414a806302f606c40444001800a00240f982a9000209041b8813f04f2001c0f082f5012a033403a8099075100160f081f3007e0004156825305520dc41208301027e09e400381c301a600140ef81db012a036c130802f019a0bcc01a807101f200540648164800b000406981f305520dc413c800504c209b403c4005800207cc154837104820c0413c800701c2025406683bd0041000600480d30602072406c8001000e001413280e100820ea2002c1e10002001c0f982a9054600e4094807500b60ea2000c0d3004a061418081cb004e009400e80d30046089c0f081f3000e00fc18082a90386072418d801700ae005406c8037000a00041b980c1045a03f40db823501920d9408940278046009400e80d3044e07840038301055201cc179810703960282012c1f3000e008c0b582a9040e024c152826501c2036c0f180a080470074069802501260614011402581a60c040f981e104ca076c010c0210755008e01c8255012500860e18156803b0c04069800703e6078400e826504be09d408081db01c206040438023039200940108198804b034c0f081f304ca076c0c082a905360c1c0524023800e0aa40f0829901410076154803903e60a8c0038091020a009c0f081f30126034c0c282a9063500260f081f303960b8a003c00701a6008c0d981f305520784014802500120dc400e82f48013001c01480d3032e00d41808009039603f411680b1000201aa014c1f300460aa40f0831a800f034c0f982a900520c240eb82a501ae00dc0034029821e034c180802303e60aa409183c50242023401b805c804700240f981b30552078401680290056034c0c08183030a008c1b9400983e606cc15481e100de011403d81db00120604069400983c207cc15481b300de011403d81db021a002414c825f0072024c17e823b01d2034c01a80ce808b01bc154810d03e606cc02583cb00da028c0908045011a0f2402ec05d026501160f0806903e900260f081f3055206cc037807b03b604340bc800900ee009402282f7026101ee13281ab06a20a8a037c1f30552078407081df00de09840d4818b00f605e2051c2a90612060c1e4407b821a0a6200ec01d00f5023e11c808e80470754011800784ca001a050c0b1065a03d41d880ad059e0d8c147403983e6024c07181d6801f0a2c072828f014e0e0417c8135059e0b9c07681d10142003c01c409d838e0b8a035c0b1064a01ac197408381e6072c06a407d816e01f2005c00b02bd009e013815880fb0db404e820680f305141d5403d807a0d32033c0ad065900f60ce814e803f007c01e400d801a0692008c067002101a6132817280230a0c18281bd002202a4076404b8096039c186404b82b60c2418081e50239008e0d3802300f9010e0b8834c80630bc40004003861e02ea000c20d000208941a583b50496077419680a30731000600182c7015602bc1c4801104f603d410680430586051c0a8814d02920124018827f05160a341b0833b0002012c0dc81bf0685012e199833f067a0ca415481e1048a) (q (ReplayFast.packedGroup 2 0x12400083a106690006001804900020d341448380800300141918003009200041a48339013e0afc04280190102018c003832d021202fc068810301520ae2003c00500360c8a002c003009203bc16682e106fa001419a810b05920d1c038831905820d02002c00300920e82001c003000e001400483bb069d) (ReplayFast.packedGroup 0 0x50002000c024838d069e0a1c00540018006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9724 : (runProg 5 (evenMask 217) (s9724,get4 s9724 0) p9724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5145 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u50 := (R (R (R (R (R Z5180 u20 20) u56 56) u84 84) u114 114) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s9724 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),Z3835,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u71 Z2007 71)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z2665,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u1 Z821 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u127 Z1588 127),(R (R Z4913 u20 20) u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u57 (R u43 Z2095 43) 57)⟩,⟨⟨(R u65 Z424 65),(R Z2770 u125 125),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1075 u69 69),Z3531,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2280⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R u121 Z2952 121),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u71 Z1174 71),Z3713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u4 Z1822 4),(R Z5915 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u126 Z2377 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2497,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z699 u80 80),(R u62 (R u57 Z3129 57) 62),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1535 126),Z3861,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u71 Z2018 71)⟩,⟨⟨(R u71 Z322 71),(R u50 Z2680 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z864,(R u127 (R u126 Z3293 126) 127),Z864,Z864⟩,⟨(R Z1600 u91 91),(R (R Z5063 u20 20) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u121 Z2126 121)⟩,⟨⟨Z440,Z2825,Z440,Z440⟩,⟨Z1123,Z3566,Z1123,Z1123⟩,⟨(R u50 (R u38 Z1718 38) 50),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,(R u76 Z2286 76)⟩,⟨⟨(R Z625 u5 5),(R u121 Z2961 121),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1222,Z3735,Z1222,Z1222⟩,⟨(R u4 Z1834 4),(R Z7012 u44 44),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u126 Z2390 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 (R u50 Z2509 50) 57),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z704 u80 80),(R u126 Z3201 126),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1546 126),Z3875,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2030⟩,⟨⟨(R u7 Z337 7),(R (R (R Z2718 u84 84) u114 114) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u126 Z3306 126),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1656 u80 80),(R (R Z5102 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2161 u46 46) u58 58)⟩,⟨⟨(R u76 Z477 76),(R u127 Z2868 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1127,Z3574,Z1127,Z1127⟩,⟨(R u50 (R u38 Z1729 38) 50),Z5543,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,(R Z2318 u46 46)⟩,⟨⟨Z635,(R u126 (R u121 Z2992 121) 126),Z635,Z635⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3763,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R u38 Z1879 38),Z7825,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2429⟩⟩,⟨⟨⟨Z247,(R u121 Z2551 121),Z247,Z247⟩,⟨(R u71 Z748 71),(R u126 (R Z3210 u125 125) 126),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u27 Z1559 27),Z3879,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2079 u102 102) u120 120)⟩,⟨⟨(R u1 Z392 1),Z2757,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1023,Z3333,Z1023,Z1023⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2187⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R u57 Z2943 57),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨(R u71 Z1167 71),Z3620,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1762 u114 114),(R (R Z5699 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2336⟩,⟨⟨(R Z647 u69 69),(R u127 (R u121 Z3055 121) 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1476,Z3803,Z1476,Z1476⟩,(R (R Z1920 u69 69) u102 102),(R u127 Z2437 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2477 u44 44) u46 46) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),Z3841,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u71 Z2012 71)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z2666,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u65 Z849 65),(R u127 (R Z3260 u125 125) 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1589 127),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2115 121)⟩,⟨⟨(R u65 Z428 65),(R Z2771 u125 125),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,Z3550,Z1088,Z1088⟩,⟨(R u65 Z1703 65),(R (R Z5165 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u76 Z2281 76)⟩,⟨⟨Z599,(R u121 Z2955 121),Z599,Z599⟩,⟨(R u71 Z1175 71),Z3715,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u4 Z1825 4),(R Z6363 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u126 Z2380 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2503 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z700 u80 80),(R u62 (R u57 Z3130 57) 62),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1536 126),Z3864,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u71 Z2019 71)⟩,⟨⟨(R u71 Z331 71),Z2700,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u50 (R u26 Z873 26) 50),(R u127 (R u126 Z3294 126) 127),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5065 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2128 121)⟩,⟨⟨(R u26 Z446 26),(R u127 Z2862 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1124,Z3568,Z1124,Z1124⟩,⟨(R u38 Z1723 38),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u76 Z2287 76)⟩,⟨⟨Z628,(R u121 Z2962 121),Z628,Z628⟩,⟨(R (R Z1282 u90 90) u91 91),Z3737,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u4 Z1837 4),Z7798,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u126 Z2393 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 (R u50 Z2512 50) 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z742 71),(R u126 Z3204 126),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1547 u90 90),Z3876,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u38 Z2041 38)⟩,⟨⟨(R u71 Z363 71),(R Z2741 u54 54),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z3323,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1658 u80 80),(R (R Z5105 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨⟨(R u76 Z479 76),(R u127 Z2869 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1128,Z3616,Z1128,Z1128⟩,⟨Z1740,Z5562,Z1740,Z1740⟩,(R Z2320 u46 46)⟩,⟨⟨Z641,(R u126 (R u121 Z2997 121) 126),Z641,Z641⟩,⟨(R u76 Z1439 76),Z3775,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z1908,(R u127 Z2430 127)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R (R u50 Z2581 50) u54 54) u58 58),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z749 71),(R u127 Z3255 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1581,Z3881,Z1581,Z1581⟩,(R (R Z2080 u102 102) u120 120)⟩,⟨⟨(R u65 Z415 65),Z2761,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1053,Z3446,Z1053,Z1053⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2188⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u57 Z2945 57),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u71 Z1169 71),Z3675,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5705 u56 56) u120 120),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R Z2342 u125 125)⟩,⟨⟨(R Z649 u69 69),Z3071,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1485,Z3823,Z1485,Z1485⟩,(R u38 Z1931 38),(R u127 Z2441 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2480 u44 44) u46 46) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z678 u30 30) u46 46),Z3118,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z3859,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u71 Z2013 71)⟩,⟨⟨(R u71 Z320 71),(R u50 Z2668 50),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z851 65),(R u127 (R Z3261 u125 125) 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1594 127),(R (R Z4919 u20 20) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2117 121)⟩,⟨⟨(R u65 Z430 65),(R u126 Z2807 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z3563,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u65 Z1704 65),(R (R Z5168 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u76 Z2284 76)⟩,⟨⟨Z609,(R u121 Z2956 121),Z609,Z609⟩,⟨(R (R Z1205 u20 20) u56 56),Z3718,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u4 Z1828 4),Z6622,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u126 Z2384 126)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z2504 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z701 u80 80),(R u62 (R u57 Z3131 57) 62),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1541 126),Z3873,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u71 Z2022 71)⟩,⟨⟨(R u71 Z332 71),(R (R Z2713 u114 114) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u50 (R u26 Z882 26) 50),(R u126 Z3302 126),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨⟨(R u26 Z459 26),(R u127 Z2865 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1125,Z3569,Z1125,Z1125⟩,⟨(R u50 (R u38 Z1724 38) 50),(R (R (R (R Z5187 u20 20) u56 56) u84 84) u120 120),(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,(R u76 Z2288 76)⟩,⟨⟨Z629,(R u121 Z2963 121),Z629,Z629⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3759,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z1867 u68 68),Z7801,(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2401⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z2544 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z745 71),(R u126 Z3208 126),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,Z3877,Z1553,Z1553⟩,Z2061⟩,⟨⟨(R u71 Z364 71),Z2748,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z3325,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2183⟩,⟨⟨Z484,(R Z2874 u120 120),Z484,Z484⟩,⟨(R u71 Z1163 71),Z3618,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5578 u56 56) u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,Z2332⟩,⟨⟨Z644,(R u127 (R u121 Z3045 121) 127),Z644,Z644⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z3776,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z1911,Z2431⟩⟩,⟨⟨⟨Z287,Z2646,Z287,Z287⟩,⟨(R u71 Z751 71),(R u127 Z3256 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1582,(R (R Z4908 u20 20) u84 84),Z1582,Z1582⟩,(R u57 (R u43 Z2086 43) 57)⟩,⟨⟨(R u65 Z418 65),(R Z2766 u125 125),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1056,Z3452,Z1056,Z1056⟩,⟨(R u65 Z1698 65),(R (R Z5149 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R u43 Z2210 43) u44 44) u59 59)⟩,⟨⟨(R u76 Z588 76),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u71 Z1171 71),Z3708,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z1773 43),(R (R Z5783 u56 56) u120 120),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R Z2344 u125 125)⟩,⟨⟨(R Z651 u69 69),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1487,Z3830,Z1487,Z1487⟩,(R (R (R u38 Z1949 38) u46 46) u54 54),(R u127 Z2443 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z684,Z3120,Z684,Z684⟩,⟨(R u126 Z1530 126),Z3860,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u71 Z2016 71)⟩,⟨⟨(R u71 Z321 71),(R u50 Z2669 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z853 65),(R u127 (R u126 Z3291 126) 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1595 127),(R (R Z5060 u20 20) u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2119 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z2821 u102 102) u114 114) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1106,Z3564,Z1106,Z1106⟩,⟨Z1712,(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),Z1712,Z1712⟩,Z2285⟩,⟨⟨(R Z620 u5 5),(R u121 Z2957 121),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1210,Z3733,Z1210,Z1210⟩,⟨(R u4 Z1831 4),Z6957,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u126 Z2386 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2506 u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z702 u80 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1542 126),Z3874,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u71 Z2023 71)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R Z2714 u84 84) u114 114) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u50 (R u26 Z884 26) 50),(R u126 Z3303 126),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨(R Z1655 u80 80),(R (R Z5071 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨⟨Z473,(R u127 Z2866 127),Z473,Z473⟩,⟨Z1126,Z3570,Z1126,Z1126⟩,⟨(R u50 Z1726 50),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R Z2316 u46 46)⟩,⟨⟨Z631,(R (R u121 Z2964 121) u125 125),Z631,Z631⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3762,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1871,Z7810,Z1871,Z1871⟩,(R u43 Z2402 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2550 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z746 71),(R u126 Z3209 126),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u27 Z1558 27),Z3878,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2074⟩,⟨⟨(R u71 Z370 71),Z2755,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z3326,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5117 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2185⟩,⟨⟨(R Z491 u90 90),(R u57 Z2942 57),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u71 Z1165 71),Z3619,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1760 u102 102),Z5670,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2334⟩,⟨⟨(R Z646 u69 69),(R u121 Z3046 121),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,Z3782,Z1447,Z1447⟩,(R (R Z1919 u69 69) u102 102),(R u127 Z2435 127)⟩⟩,⟨⟨⟨Z290,Z2661,Z290,Z290⟩,⟨Z774,(R u127 (R Z3258 u125 125) 127),Z774,Z774⟩,⟨(R u127 Z1583 127),(R (R Z4911 u20 20) u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u57 Z2089 57)⟩,⟨⟨(R u65 Z422 65),(R Z2767 u125 125),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1058,Z3454,Z1058,Z1058⟩,⟨(R u65 Z1700 65),(R (R Z5150 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2279⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R u121 Z2949 121),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R u71 Z1172 71),Z3712,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5866 u56 56) u120 120),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R Z2345 u125 125)⟩,⟨⟨Z652,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z652,Z652⟩,⟨(R Z1495 u125 125),Z3833,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z2449 u107 107)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9724 ok9724)
