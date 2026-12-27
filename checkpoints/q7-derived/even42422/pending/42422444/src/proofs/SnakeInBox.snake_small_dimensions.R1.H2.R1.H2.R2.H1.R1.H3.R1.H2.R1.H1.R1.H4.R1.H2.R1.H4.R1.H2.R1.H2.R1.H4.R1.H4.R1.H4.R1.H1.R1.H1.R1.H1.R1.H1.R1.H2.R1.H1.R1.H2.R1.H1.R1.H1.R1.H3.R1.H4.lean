import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s19662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94561490010136) (lf 90117) (lf 90117)) (node (lf 6912532515) (lf 1116998268757901376) (lf 6912532515) (lf 6912532515)) (node (lf 12396644405983100600336) (lf 828753601236353050) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3195163)) (node (node (lf 81000833945388945089052676) (lf 8264916049926136627228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 792714901499052040) (lf 16040452267) (lf 16040452267)) (node (lf 7181475939) (lf 972878686393663536) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 29139004497941) (lf 9150449846254446313516) (lf 29139004497941) (lf 29139004497941)) (node (lf 1144019871287591070) (lf 972881979022753800) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 61030076604459) (lf 102263909990424)) (node (node (lf 10805813389) (lf 126456722931776) (lf 10805813389) (lf 10805813389)) (node (lf 5973286983) (lf 6272613642368306118676) (lf 5973286983) (lf 5973286983)) (lf 16712130791) (lf 1106006))) (node (node (node (lf 1335431) (lf 12482723864) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 9371981927318366765128) (lf 7046733833) (lf 7046733833)) (node (lf 1777753) (lf 8560036935707285307424) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 1187979) (lf 126454307012636) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 972859988789870600) (lf 97318457409680) (lf 97318457409680)) (node (lf 1044961022799544484) (lf 7453376426261984362564) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539301)) (node (node (lf 47830836371475) (lf 12885426228) (lf 47830836371475) (lf 47830836371475)) (node (lf 4765294659) (lf 6272559594774731063308) (lf 4765294659) (lf 4765294659)) (lf 7449960551) (lf 85771235524636)) (node (node (lf 1302683) (lf 704596) (lf 1302683) (lf 1302683)) (node (lf 128107668906181) (lf 7969741118750436147220) (lf 128107668906181) (lf 128107668906181)) (lf 1007723) (lf 918836587893719098))) (node (node (node (lf 2483200005) (lf 981890277923356696) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1117015860944044118) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 7453277329477995986980) (lf 66526426865689) (lf 66526426865689)) (lf 3506491)) (node (node (lf 1140957193) (lf 85769021194268) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 792723697592205320) (lf 16644571321) (lf 16644571321)) (lf 135805324288167) (lf 3375481)) (node (node (lf 48929945329673) (lf 1026926274868150324) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 7305604284502109274124) (lf 55531042054213) (lf 55531042054213)) (lf 1657385143260479536) (lf 837764092583575563)) (node (node (lf 1008894837821505680) (lf 125358956118106) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 8560262109091584475156) (lf 1679437) (lf 1679437)) (lf 3260675) (lf 109960223178824))) (node (node (node (lf 1677795333) (lf 126450682986520) (lf 1677795333) (lf 1677795333)) (node (lf 3288719403) (lf 972867687720615972) (lf 3288719403) (lf 3288719403)) (node (lf 120410617757850) (lf 855785095410728998) (lf 120410617757850) (lf 120410617757850)) (lf 3260743)) (node (node (lf 1812111379) (lf 981879282806980652) (lf 1812111379) (lf 1812111379)) (node (lf 1532061) (lf 792726996127137800) (lf 1532061) (lf 1532061)) (lf 8121032805) (lf 3441023)) (node (node (lf 1286173) (lf 1117018059967332404) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 7305793435686459179020) (lf 47834058006599) (lf 47834058006599)) (lf 2023603) (lf 105562444922932)) (node (node (lf 12013854883) (lf 17046683754) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 6494019608349008805910) (lf 7449731147) (lf 7449731147)) (lf 3244303) (lf 1035953267949748324)))) (node (node (node (node (lf 286731) (lf 981879282806915096) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 9150593972437638709312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 7453250302382673575962) (lf 14698569875) (lf 14698569875)) (lf 3440925)) (node (node (lf 112711552868493) (lf 85767678754844) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 891794094777597960) (lf 1450033) (lf 1450033)) (node (lf 15369789635) (lf 8560181059691454447664) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 83417800140907063963435012) (lf 1026915279752036396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 175926223028272) (lf 972886377069330440) (lf 175926223028272) (lf 175926223028272)) (lf 109412288167125515646877738) (lf 109960223064088)) (node (node (lf 2214846491) (lf 119860189937736) (lf 2214846491) (lf 2214846491)) (node (lf 57729259986953) (lf 7969714097152671875092) (lf 57729259986953) (lf 57729259986953)) (lf 1693419988264583272) (lf 15033491552))) (node (node (node (lf 1597579) (lf 688152) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 8412724216084984234060) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106603545) (lf 7305793446681575456800) (lf 48934106603545) (lf 48934106603545)) (lf 3457325)) (node (node (lf 1695889) (lf 7379562406379015110684) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 101165404733448) (lf 1466419) (lf 1466419)) (node (lf 61029942616135) (lf 8781623064364780814404) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 86871553228934) (lf 704564) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624713411) (lf 7231790286609372577804) (lf 13624713411) (lf 13624713411)) (lf 110621361574202983892762670) (lf 864776894657298443)) (node (node (lf 1318945) (lf 15435874388) (lf 1318945) (lf 1318945)) (node (lf 127557845983428) (lf 7010555462912068419604) (lf 127557845983428) (lf 127557845983428)) (lf 208915397509228) (lf 981886979388424203))) (node (node (node (lf 13221601413) (lf 109956800512024) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 1026943867457142880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136904298930377) (lf 882806693040783396) (lf 136904298930377) (lf 136904298930377)) (lf 3350935)) (node (node (lf 2214731785) (lf 1116978477548617756) (lf 2214731785) (lf 2214731785)) (node (lf 32439015923739) (lf 972867685371379720) (lf 32439015923739) (lf 32439015923739)) (lf 131407143297191) (lf 3187075)) (node (node (lf 1269787) (lf 112155823800372) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 828750301761896460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 974947) (lf 94567328809004)) (node (node (lf 1008911880453062800) (lf 139652607492186) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5167947789) (lf 828750302432985110) (lf 5167947789) (lf 5167947789)) (lf 3482023) (lf 1117004865827602439))) (node (node (node (lf 106507) (lf 123151745466392) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 738667307118723080) (lf 3154468903) (lf 3154468903)) (node (lf 17114554527) (lf 972878685722574886) (lf 17114554527) (lf 17114554527)) (lf 3244363)) (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 101166881308680) (lf 1564735) (lf 1564735)) (lf 7047258185) (lf 9059893259)) (node (node (lf 18143888187405) (lf 109963645616186) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 6124994653782087483412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135255098540210) (lf 5771788299)) (node (node (lf 1351717) (lf 8412616119798322495546) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 855785094336987158) (lf 16040714443) (lf 16040714443)) (lf 3178773) (lf 774704900767711256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995041816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 1026930672914825288) (lf 3288653861) (lf 3288653861)) (node (lf 12544308436063486623764) (lf 6125057710773940551712) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 1116978477548339228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401453) (lf 1071938082556772360) (lf 401453) (lf 401453)) (node (lf 107598678076773038304280644) (lf 891820490707484740) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 85771907383428) (lf 1116987273641639980) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389105) (lf 1044946171204288520) (lf 106115691389105) (lf 106115691389105)) (lf 7315742765) (lf 9060401176)) (node (node (lf 4228112411) (lf 13422641224) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 6493992585651732906004) (lf 48933166948361) (lf 48933166948361)) (lf 136905775325369) (lf 15435874315))) (node (node (node (lf 7158066364012550996100) (lf 15301640216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 9372062994310682837068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426882121) (lf 7305658340891777351716) (lf 66526426882121) (lf 66526426882121)) (lf 3424565)) (node (node (lf 1302663) (lf 9150449837458353291292) (lf 1302663) (lf 1302663)) (node (lf 102266595197074) (lf 747685501624123400) (lf 102266595197074) (lf 102266595197074)) (lf 61029808136231) (lf 3285391)) (node (node (lf 18143619768341) (lf 15435874356) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161600707) (lf 8559955859918876213260) (lf 14161600707) (lf 14161600707)) (lf 139654017630382) (lf 85771235803164)) (node (node (lf 53330676293657) (lf 14630469718) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 891813891221798932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1720444884832141374) (lf 1144016568389681163))) (node (node (node (lf 1105927) (lf 109958276907032) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 81372115009544) (lf 97318390292645) (lf 97318390292645)) (node (lf 136354476007624) (lf 7969885242734605287460) (lf 136354476007624) (lf 136354476007624)) (lf 3522881)) (node (node (lf 270353) (lf 8486511165991677591580) (lf 270353) (lf 270353)) (node (lf 12819325099) (lf 792724797103849480) (lf 12819325099) (lf 12819325099)) (lf 9076870068535266164902) (lf 3416479)) (node (node (lf 85232590957989897477251082) (lf 125351037141044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840344261) (lf 828753600296828940) (lf 125907840344261) (lf 125907840344261)) (lf 1007699) (lf 1116987274916986924)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 112713499443340) (lf 6272631657866327261206) (lf 112713499443340) (lf 112713499443340)) (lf 3227913) (lf 7114227723))) (node (node (node (lf 1155211) (lf 1117012562409111576) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 891789696731021320) (lf 7449468967) (lf 7449468967)) (node (lf 139653010800798) (lf 8560181054193896308774) (lf 139653010800798) (lf 139653010800798)) (lf 3244369)) (node (node (lf 10403111059) (lf 119858310889516) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 1044931877552914440) (lf 69823350956063) (lf 69823350956063)) (lf 128108608659657) (lf 85763786211339)) (node (node (lf 1279038238836817932) (lf 125356808634426) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486430125394151096454) (lf 7969669061156398088212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958517) (lf 12482723851)) (node (node (lf 6778429477) (lf 1008908577555529786) (lf 6778429477) (lf 6778429477)) (node (lf 647245) (lf 7969885235038023893014) (lf 647245) (lf 647245)) (lf 3162391) (lf 918820090991050776)))) (node (node (node (node (lf 1335429) (lf 125351036878872) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 109958277021768) (lf 7046832167) (lf 7046832167)) (node (lf 47834326425623) (lf 6494001599448057430048) (lf 47834326425623) (lf 47834326425623)) (lf 3260711)) (node (node (lf 647185) (lf 10469670940) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 792716001010696200) (lf 106114751783085) (lf 106114751783085)) (node (lf 128108474425541) (lf 1044943977549987910) (lf 128108474425541) (lf 128108474425541)) (lf 3391845)) (node (node (lf 10470203524) (lf 9150593961442522431532) (lf 10470203524) (lf 10470203524)) (node (lf 12953526433) (lf 5682263784414951669772) (lf 12953526433) (lf 12953526433)) (lf 7315693645) (lf 126452897726488)) (node (node (lf 12819112095) (lf 123158993305676) (lf 12819112095) (lf 12819112095)) (node (lf 7047028745) (lf 8560027921910960783380) (lf 7047028745) (lf 7047028745)) (lf 136905708208312) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 17046683672) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1117012562409111636) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 828755800930730020) (lf 66526963769429) (lf 66526963769429)) (lf 3359035)) (node (node (lf 1695903) (lf 9150503880653881835548) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 972865486348091400) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 128108608643239) (lf 3482023)) (node (node (lf 48930482233367) (lf 900822184887795764) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 6493929530858903093260) (lf 1613893) (lf 1613893)) (lf 1144045712428351662) (lf 1144000075715018763)) (node (node (lf 106113677910173) (lf 868438) (lf 106113677910173) (lf 106113677910173)) (node (lf 927853687049044106) (lf 7305793440084505690132) (lf 927853687049044106) (lf 927853687049044106)) (lf 140204243271870) (lf 105558888153099))) (node (node (node (lf 581639) (lf 5772050456) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 693635714730115092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558312547387064346) (lf 828759099599880230) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3227973)) (node (node (lf 11879587985) (lf 9372062967922403770396) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 909818389160312840) (lf 102816351084699) (lf 102816351084699)) (lf 57731273498697) (lf 3539325)) (node (node (lf 6862900449933387776138) (lf 119852807929908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 918844288368394372) (lf 828759097855049740) (lf 918844288368394372) (lf 918844288368394372)) (lf 679987) (lf 1138740)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (node (lf 647243) (lf 6494001593950499291158) (lf 647243) (lf 647243)) (lf 3195149) (lf 125353654517846))) (node (node (node (lf 1155085) (lf 125351439925272) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 693635708220506120) (lf 12819243183) (lf 12819243183)) (node (lf 193520556769312) (lf 7969786166841337839658) (lf 193520556769312) (lf 193520556769312)) (lf 3473749)) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117039) (lf 118759604551688) (lf 140200686117039) (lf 140200686117039)) (lf 128108541542600) (lf 9328558104)) (node (node (lf 10805813403) (lf 12885590080) (lf 10805813403) (lf 10805813403)) (node (lf 1646665) (lf 6493947549655459119124) (lf 1646665) (lf 1646665)) (lf 8523800679) (lf 13422878792)) (node (node (lf 1026915284114751620) (lf 900825484362317888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 794701) (lf 6272613645666841002010) (lf 794701) (lf 794701)) (lf 3293463) (lf 1035913683047514136))))) (node (node (node (node (node (lf 155653) (lf 864785690750451736) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 981890278997311552) (lf 6912598055) (lf 6912598055)) (node (lf 5839167571) (lf 6494019610548032061466) (lf 5839167571) (lf 5839167571)) (lf 3244315)) (node (node (lf 81000834017446539126980612) (lf 9150359765465805717532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 101165002031112) (lf 12819226791) (lf 12819226791)) (node (lf 7181492323) (lf 1044936280431722544) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 46731190542357) (lf 900814489246040108) (lf 46731190542357) (lf 46731190542357)) (node (lf 1144019321196232862) (lf 891820483057057800) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 109412288176133265261609034) (lf 105562176487448)) (node (node (lf 10537312397) (lf 112163608428616) (lf 10537312397) (lf 10537312397)) (node (lf 7047028807) (lf 6493974571253223391252) (lf 7047028807) (lf 7047028807)) (lf 17114783975) (lf 704523))) (node (node (node (lf 1597575) (lf 12885426200) (lf 1597575) (lf 1597575)) (node (lf 7046832137) (lf 1144024264971468872) (lf 7046832137) (lf 7046832137)) (node (lf 53332287348821) (lf 828759099197227040) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 1187975) (lf 10469851164) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 1044917583901540360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 125909249589412) (lf 7969885260326791331908) (lf 125909249589412) (lf 125909249589412)) (lf 3359079)) (node (node (lf 10256524826167014998022) (lf 13422362676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 6493920523659648335884) (lf 5033730115) (lf 5033730115)) (lf 8523735147) (lf 10470088732)) (node (node (lf 12819095703) (lf 14630469716) (lf 12819095703) (lf 12819095703)) (node (lf 118760746303684) (lf 8560036929110215540756) (lf 118760746303684) (lf 118760746303684)) (lf 1007707) (lf 102260219002891))) (node (node (node (lf 4630683653) (lf 1035933474257109016) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 1144050653250650198) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287234073) (lf 7969786163542802956324) (lf 53332287234073) (lf 53332287234073)) (lf 3522875)) (node (node (lf 2214731789) (lf 1116978477548601372) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 101166075904008) (lf 16644571321) (lf 16644571321)) (lf 128108608413863) (lf 3408249)) (node (node (lf 48930482233353) (lf 1116998268757737524) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 7453178237092054122508) (lf 55531042086981) (lf 55531042086981)) (lf 974965) (lf 864785695783780396)) (node (node (lf 1008911880453079196) (lf 126458467762266) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5167996997) (lf 6125012669280108625942) (lf 5167996997) (lf 5167996997)) (lf 3318163) (lf 109960491614280))) (node (node (node (lf 4899151881) (lf 7114227736) (lf 4899151881) (lf 4899151881)) (node (lf 3288719399) (lf 101166210785318) (lf 3288719399) (lf 3288719399)) (node (lf 17114603739) (lf 882806693175001126) (lf 17114603739) (lf 17114603739)) (lf 3342663)) (node (node (lf 1812127763) (lf 1035922479140732972) (lf 1812127763) (lf 1812127763)) (node (lf 1581229) (lf 101166478606344) (lf 1581229) (lf 1581229)) (lf 7047258185) (lf 3473791)) (node (node (lf 18143888236565) (lf 136347495776308) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 8560181039900245147660) (lf 56630687899719) (lf 56630687899719)) (lf 1859795) (lf 9060384820)) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 828759098526138390) (lf 7449731143) (lf 7449731143)) (lf 3260687) (lf 1117018060974129252)))) (node (node (node (node (lf 286739) (lf 1026915279751708696) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 918844280784126024) (lf 126455045701766) (lf 126455045701766)) (node (lf 119860928987282) (lf 8781415875692177211418) (lf 119860928987282) (lf 119860928987282)) (lf 3490077)) (node (node (lf 112711552966797) (lf 981870486713958428) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 909808493555515400) (lf 4362477615) (lf 4362477615)) (node (lf 15369789603) (lf 891817192172601406) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 83418980732527781374738436) (lf 1116987273641623596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028256) (lf 1044943972181000200) (lf 175926223028256) (lf 175926223028256)) (lf 893035) (lf 112159246352408)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (node (lf 5973286981) (lf 8560009907512451268628) (lf 5973286981) (lf 5973286981)) (lf 1693419988264583256) (lf 15033171979))) (node (node (node (lf 1335443) (lf 704536) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8486511192379956658252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348809) (lf 8560181050895361425440) (lf 53332287348809) (lf 53332287348809)) (lf 3522861)) (node (node (lf 1302667) (lf 864776895999770652) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 891797393312530440) (lf 3959857203) (lf 3959857203)) (node (lf 61029942616103) (lf 8560262136579375169606) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)) (node (node (lf 86871553228934) (lf 14630469684) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 7305577262904345001996) (lf 14161584323) (lf 14161584323)) (lf 140203773452495) (lf 85770967351324)) (node (node (lf 35736342732825) (lf 868436) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 7969786154746709934100) (lf 1663051) (lf 1663051)) (lf 2089087) (lf 1008908580441292858))) (node (node (node (lf 11074183301) (lf 109956934729752) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 9150621011627589025888) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15034163400) (lf 891813892295540772) (lf 15034163400) (lf 15034163400)) (lf 3408193)) (node (node (lf 3288473609) (lf 8412697168098940895260) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 1044925280483049480) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9076870068535266394310) (lf 3219847)) (node (node (lf 50031738724379) (lf 1117004865827602484) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115943860034904068) (lf 7305631306099873546252) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 974931) (lf 1008900883859898412)) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (node (lf 7315496973) (lf 7969714098252183502870) (lf 7315496973) (lf 7315496973)) (lf 3383707) (lf 1117004867103031372))) (node (node (node (lf 221195) (lf 136347495612440) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 747674506507681800) (lf 4228243499) (lf 4228243499)) (node (lf 139653010899150) (lf 1044936279760633894) (lf 139653010899150) (lf 139653010899150)) (lf 3342667)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 891809487940616200) (lf 35738356244527) (lf 35738356244527)) (lf 991337) (lf 1105931)) (node (node (lf 10477894764999764770828) (lf 12482953274) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821735768226848774) (lf 6272568606372032331796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 991349) (lf 123154631229492)) (node (node (lf 55528894275619) (lf 9150503897146556252218) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695943) (lf 972878684648833046) (lf 1695943) (lf 1695943)) (lf 3195157) (lf 10469212184)))) (node (node (node (node (lf 1106053) (lf 5637570584) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 109958277005384) (lf 2617548809) (lf 2617548809)) (node (lf 12544308434414017740820) (lf 6493992592248802672672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244321)) (node (node (lf 7527046286980976582794) (lf 1144000075715215388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 720658405899026440) (lf 4362477613) (lf 4362477613)) (node (lf 107598678076773038304280612) (lf 909834889216999492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 10470203538) (lf 8412724198492798189612) (lf 10470203538) (lf 10470203538)) (node (lf 106115691389089) (lf 1044953867785797640) (lf 106115691389089) (lf 106115691389089)) (lf 893029) (lf 123154362794008)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 828752501322055700) (lf 57729259970569) (lf 57729259970569)) (lf 136904835801273) (lf 15436177510))) (node (node (node (lf 872488965) (lf 15435874328) (lf 872488965) (lf 872488965)) (node (lf 837765199746654346) (lf 123151745466452) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48934106505241) (lf 7969741127546529169444) (lf 48934106505241) (lf 48934106505241)) (lf 3473717)) (node (node (lf 1433735) (lf 900805693018800156) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703204) (lf 792721498568917000) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 65427854647335) (lf 3309935)) (node (node (lf 13745439023113) (lf 868404) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (lf 131407076245678) (lf 1008892084880637963)) (node (node (lf 87045020344130017658339344) (lf 15033172054) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291179273090748661770) (lf 972878684514615316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1720444884832075838) (lf 900825487650652224))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 127551201411080) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007624) (lf 8560181053094384680996) (lf 136354476007624) (lf 136354476007624)) (lf 3547567)) (node (node (lf 401425) (lf 1008892085552283676) (lf 401425) (lf 401425)) (node (lf 12819325083) (lf 101166210138120) (lf 12819325083) (lf 12819325083)) (lf 9076870067985174806694) (lf 3441021)) (node (node (lf 85232590957989897410068490) (lf 126450682986548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 828755799320117260) (lf 125907571875973) (lf 125907571875973)) (lf 1007667) (lf 1144008871808172043)) (node (node (lf 3422871587) (lf 139653010145376) (lf 3422871587) (lf 3422871587)) (node (lf 13758972044) (lf 6493992586751244533782) (lf 13758972044) (lf 13758972044)) (lf 3260681) (lf 139646433132555))) (node (node (node (lf 1269899) (lf 1026943867054456856) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 972854491231649800) (lf 7449600047) (lf 7449600047)) (node (lf 139652608147614) (lf 8781695105466144456742) (lf 139652608147614) (lf 139652608147614)) (lf 3342673)) (node (node (lf 12013723795) (lf 125355869110316) (lf 12013723795) (lf 12013723795)) (node (lf 96114251527134608856825886) (lf 104465953177608) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136904835915977) (lf 85771235328024)) (node (node (lf 1279039888305586188) (lf 126456320278586) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035937878814244998) (lf 8559964871516177481748) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023543) (lf 12483387450)) (node (node (lf 29140078338053) (lf 1116994970223034426) (lf 29140078338053) (lf 29140078338053)) (node (lf 647241) (lf 8560181045397803286550) (lf 647241) (lf 647241)) (lf 3211543) (lf 85767678558232)))) (node (node (node (node (lf 1597573) (lf 126450682724376) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 1117002666804428872) (lf 7046750217) (lf 7046750217)) (node (lf 65426780905495) (lf 828753601639006240) (lf 65426780905495) (lf 65426780905495)) (lf 3309863)) (node (node (lf 647199) (lf 10469687324) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 101165136265224) (lf 106114751766673) (lf 106114751766673)) (node (lf 128108474179749) (lf 1071965575314260038) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 1237015) (lf 9150611975841031946284) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 5903624713299868942348) (lf 106115288670369) (lf 106115288670369)) (lf 7315693613) (lf 774704907143184412)) (node (node (lf 1319071) (lf 125358016593996) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 6494001592850987663380) (lf 119310502125765) (lf 119310502125765)) (lf 1121531562716496056) (lf 864793387331960843))) (node (node (node (lf 1409392645) (lf 1008908577555300376) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1117015860944044116) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332377) (lf 7969759141945038684196) (lf 53332287332377) (lf 53332287332377)) (lf 3391803)) (node (node (lf 1695919) (lf 981870486714220572) (lf 1695919) (lf 1695919)) (node (lf 1573049) (lf 1044923081459761160) (lf 1573049) (lf 1573049)) (lf 131407277777095) (lf 3359091)) (node (node (lf 48929945346057) (lf 1008908577555300404) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412128323) (lf 6125012663782550487052) (lf 46734412128323) (lf 46734412128323)) (lf 909417) (lf 94561490010123)) (node (node (lf 123705863938193) (lf 16643981398) (lf 123705863938193) (lf 123705863938193)) (node (lf 981897982156300426) (lf 8560172037099036901396) (lf 981897982156300426) (lf 981897982156300426)) (lf 3162371) (lf 105562445103168))) (node (node (node (lf 1237127) (lf 119852807913496) (lf 1237127) (lf 1237127)) (node (lf 11611185293) (lf 720657312494387220) (lf 11611185293) (lf 11611185293)) (node (lf 12765696388194831515674) (lf 7305703377987562766374) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162439)) (node (node (lf 96767761850508) (lf 11543150636) (lf 96767761850508) (lf 96767761850508)) (node (lf 855786745484361882) (lf 972868784883023880) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047274597) (lf 3359103)) (node (node (lf 8043492070650799079562) (lf 136347495612468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026930679425286276) (lf 7969786150348663422988) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 111830139851395718072385586) (lf 102258474123275)) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (node (lf 647239) (lf 828753600967917590) (lf 647239) (lf 647239)) (lf 3244301) (lf 136348502523990))) (node (node (node (lf 42333143932933) (lf 1144039658134208536) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 720657306387382280) (lf 16040468655) (lf 16040468655)) (node (lf 15101272225) (lf 855785096081817648) (lf 15101272225) (lf 15101272225)) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144299262110) (lf 127555697704968) (lf 864796144299262110) (lf 864796144299262110)) (lf 136355080093896) (lf 1105944)) (node (node (lf 86322065875085) (lf 12885606464) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528773) (lf 828747003763834900) (lf 4899528773) (lf 4899528773)) (lf 8523800663) (lf 1106004)) (node (node (lf 125355399856260) (lf 8412616123096857378880) (lf 125355399856260) (lf 125355399856260)) (node (lf 630801) (lf 828750302701420570) (lf 630801) (lf 630801)) (lf 3408153) (lf 85769020735512))))) (node (node (node (node (node (lf 548869) (lf 94563637493784) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 9150566950839874437184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 7010528444612839030810) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 95118293082253) (lf 10469408796) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 855765297221763080) (lf 16040452263) (lf 16040452263)) (node (lf 6913024035) (lf 1071957878195994672) (lf 6913024035) (lf 6913024035)) (lf 3359067)) (node (node (lf 46732801155093) (lf 9150503889449974857772) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 972885277557686280) (lf 1581121) (lf 1581121)) (lf 109412288176133265261609002) (lf 105557411430411)) (node (node (lf 720662262378037388) (lf 13422461000) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4899528713) (lf 828750302298767380) (lf 4899528713) (lf 4899528713)) (lf 2039929) (lf 1138774))) (node (node (node (lf 1204363) (lf 13422362648) (lf 1204363) (lf 1204363)) (node (lf 1333122667527831560) (lf 1117004865827668044) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48934106603593) (lf 7969786161343779700768) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 747682203089190920) (lf 105564995960976) (lf 105564995960976)) (node (lf 127558718357668) (lf 8560181070686570725444) (lf 127558718357668) (lf 127558718357668)) (lf 3408231)) (node (node (lf 84023517438318590189256710) (lf 13690830900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 828743704692031500) (lf 5033746499) (lf 5033746499)) (lf 8523735143) (lf 10469212171)) (node (node (lf 1302679) (lf 15033172052) (lf 1302679) (lf 1302679)) (node (lf 127556839325892) (lf 6494019607249497178132) (lf 127556839325892) (lf 127556839325892)) (lf 1007675) (lf 102263910203450))) (node (node (node (lf 10000375941) (lf 1116998268757737496) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 8412724223781565628506) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526963769369) (lf 8560081973902582349860) (lf 66526963769369) (lf 66526963769369)) (lf 3244351)) (node (node (lf 3288473613) (lf 1144000075715477532) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 891802890870751240) (lf 1531963) (lf 1531963)) (lf 131407143526599) (lf 3449251)) (node (node (lf 10330573011789929414664) (lf 109956800512052) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 55531042021381) (lf 8781343810401557757964) (lf 55531042021381) (lf 55531042021381)) (lf 958563) (lf 900814492534374444)) (node (node (lf 8265006124671624773776) (lf 14630600794) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5167996941) (lf 6125039690877872898070) (lf 5167996941) (lf 5167996941)) (lf 3326211) (lf 1008916276754251848))) (node (node (node (lf 79791760533807327459983364) (lf 136347495596056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 101166210834470) (lf 4228259887) (lf 4228259887)) (node (lf 17114603727) (lf 891813892429758502) (lf 17114603727) (lf 17114603727)) (lf 3162443)) (node (node (lf 3422740499) (lf 1116987273641361452) (lf 3422740499) (lf 3422740499)) (node (lf 1581213) (lf 891806189405683720) (lf 1581213) (lf 1581213)) (lf 860261) (lf 3506559)) (node (node (lf 18143888236557) (lf 1144050653250650164) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 5903633724897170210836) (lf 56630687883331) (lf 56630687883331)) (lf 1859763) (lf 5637570571)) (node (node (lf 12013887651) (lf 8043645209526441345082) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 7969786155846221561878) (lf 13893198023) (lf 13893198023)) (lf 3293455) (lf 1117018061242564708)))) (node (node (node (node (lf 548883) (lf 1116987273641295896) (lf 548883) (lf 548883)) (node (lf 126455515504774) (lf 109956934828104) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933972254741) (lf 828759098794573850) (lf 48933972254741) (lf 48933972254741)) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 1026906483658752028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 972858889278226440) (lf 4362477615) (lf 4362477615)) (node (lf 15504007331) (lf 972881985465417790) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 1008900880974135340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926222913568) (lf 1071965570347876360) (lf 175926222913568) (lf 175926222913568)) (lf 7315742821) (lf 9060384792)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (node (lf 7047028805) (lf 8781370836397368541204) (lf 7047028805) (lf 7047028805)) (lf 1693419988130267224) (lf 15301927012))) (node (node (node (lf 1597587) (lf 14630469656) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9150593979034708475980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769431) (lf 6494001601647080685604) (lf 66526963769431) (lf 66526963769431)) (lf 3375413)) (node (node (lf 1433739) (lf 8043645193033766928412) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 972862187813158920) (lf 3557187619) (lf 3557187619)) (lf 57731273252903) (lf 3539307)) (node (node (lf 10134634630) (lf 15033172020) (lf 10134634630) (lf 10134634630)) (node (lf 15235326147) (lf 7453151215494289850380) (lf 15235326147) (lf 15235326147)) (lf 140203773452463) (lf 85767544340491)) (node (node (lf 53328528777241) (lf 16643981396) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 8560081965106489327636) (lf 58829979623499) (lf 58829979623499)) (lf 1720444884832141422) (lf 102261695397899))) (node (node (node (lf 13221666949) (lf 1008916274136809496) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 1117015860944126048) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16644833497) (lf 1044936279626416164) (lf 16644833497) (lf 16644833497)) (lf 3440961)) (node (node (lf 139273) (lf 8486484144393913319452) (lf 139273) (lf 139273)) (node (lf 11585104751532957843482) (lf 1071946878649925640) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9076870068535266394278) (lf 3375485)) (node (node (lf 85231410240267290920763402) (lf 5772050484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 828752500785184780) (lf 125907571876035) (lf 125907571876035)) (lf 974899) (lf 94567328989228)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 8560009908611962896406) (lf 112713566560397) (lf 112713566560397)) (lf 3178761) (lf 5772050443))) (node (node (node (lf 352267) (lf 139646433148952) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 765688905285599240) (lf 7449468971) (lf 7449468971)) (node (lf 123159933730974) (lf 1071957877524906022) (lf 123159933730974) (lf 123159933730974)) (lf 3178833)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 909823886718533640) (lf 69823350956091) (lf 69823350956091)) (lf 860233) (lf 9060401163)) (node (node (lf 1279039888305635348) (lf 119859250413626) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217821735768159698950) (lf 6493929535256949604372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 958565) (lf 9329000500)) (node (node (lf 3557138469) (lf 981886979388637242) (lf 3557138469) (lf 3557138469)) (node (lf 16040714439) (lf 1071957876451164182) (lf 16040714439) (lf 16040714439)) (lf 3227925) (lf 864776894657298456)))) (node (node (node (node (lf 1138821) (lf 5771788312) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 1117002666804412488) (lf 7046750245) (lf 7046750245)) (node (lf 12544308436063486509076) (lf 7305649331493499338784) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3277089)) (node (node (lf 7527046286980775231620) (lf 102265050841116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477585) (lf 738672804676943880) (lf 4362477585) (lf 4362477585)) (node (lf 107598678058756990325784612) (lf 972885284000301124) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539297)) (node (node (lf 10000416900) (lf 8486511174787770613804) (lf 10000416900) (lf 10000416900)) (node (lf 106115691323553) (lf 1071984262045827080) (lf 106115691323553) (lf 106115691323553)) (lf 893005) (lf 123154631229464)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (node (lf 7047159881) (lf 7305649324896429572116) (lf 7047159881) (lf 7047159881)) (lf 136905708339416) (lf 16644104312))) (node (node (node (lf 1409359877) (lf 868376) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 136347495612500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526426882073) (lf 8560036937906308562980) (lf 66526426882073) (lf 66526426882073)) (lf 3506485)) (node (node (lf 1695879) (lf 900805693153017884) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703188) (lf 101165807435784) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 108203214782563847118798886) (lf 3408241)) (node (node (lf 48929945346069) (lf 16643981364) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 6051207673089068548108) (lf 14161633475) (lf 14161633475)) (lf 139654017433774) (lf 85769020735499)) (node (node (lf 87046200935750735069642768) (lf 15301640278) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113813212455107) (lf 1044936278552674324) (lf 113813212455107) (lf 113813212455107)) (lf 17114783983) (lf 105558753935371))) (node (node (node (lf 188423) (lf 112155823800344) (lf 188423) (lf 188423)) (node (lf 11611234445) (lf 127551604064264) (lf 11611234445) (lf 11611234445)) (node (lf 1794139) (lf 8781695104366632828964) (lf 1794139) (lf 1794139)) (lf 3178821)) (node (node (lf 10805715085) (lf 9150593952646429409308) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276715) (lf 855775192826560520) (lf 105015911276715) (lf 105015911276715)) (lf 1908841) (lf 3473789)) (node (node (lf 120407060603027) (lf 136347495596084) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 7453250294686092181516) (lf 125907840311429) (lf 125907840311429)) (lf 811091) (lf 1105972)) (node (node (lf 6644097059) (lf 126459138850916) (lf 6644097059) (lf 6644097059)) (node (lf 13758922892) (lf 828752501456273430) (lf 13758922892) (lf 13758922892)) (lf 3326217) (lf 123154362794070))) (node (node (node (lf 1400971) (lf 1035951066443415576) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1044912086343319560) (lf 11879702699) (lf 11879702699)) (node (lf 1843297) (lf 828759099868315690) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719620923834398) (lf 107764488110088) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 136904835899593) (lf 94560952975371)) (node (node (lf 88521223397525) (lf 136351925076026) (lf 88521223397525) (lf 88521223397525)) (node (lf 1035941177416278150) (lf 5903651739295679725588) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8523817079) (lf 12886007872)) (node (node (lf 94569074278532) (lf 9150593969139103825978) (lf 94569074278532) (lf 94569074278532)) (node (lf 794703) (lf 8560262110191096102934) (lf 794703) (lf 794703)) (lf 3227927) (lf 981870486713761816)))) (node (node (node (node (lf 1138823) (lf 136347495333912) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 9150566955237920948296) (lf 3288637449) (lf 3288637449)) (node (lf 12618104419557713788998) (lf 7305658338692754096160) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3408169)) (node (node (lf 647215) (lf 119857237147676) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 882787994900283400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 127558718603460) (lf 1071975470918910040) (lf 127558718603460) (lf 127558718603460)) (lf 3457381)) (node (node (lf 47830433718291) (lf 1116987273641803820) (lf 47830433718291) (lf 47830433718291)) (node (lf 869299194036617376) (lf 6051198665889813790732) (lf 869299194036617376) (lf 869299194036617376)) (lf 7315497005) (lf 85770967089180)) (node (node (lf 10671579287) (lf 126457528238156) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147973) (lf 828753600833699860) (lf 128106595147973) (lf 128106595147973)) (lf 136904768684216) (lf 864793392365174842))) (node (node (node (lf 2483134469) (lf 900825483422728216) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1144050653250650196) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 828759099465662500) (lf 66526426865737) (lf 66526426865737)) (lf 3440955)) (node (node (lf 7600842271574581133446) (lf 1026906483659014172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 747687700647411720) (lf 16644571321) (lf 16644571321)) (lf 131407277777063) (lf 3424627)) (node (node (lf 18143619751945) (lf 1116994970222805044) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042021443) (lf 6272586616372495335436) (lf 55531042021443) (lf 55531042021443)) (lf 909361) (lf 94567328546860)) (node (node (lf 123708011454621) (lf 17046683734) (lf 123708011454621) (lf 123708011454621)) (node (lf 981896882577490058) (lf 7969885233938512265236) (lf 981896882577490058) (lf 981896882577490058)) (lf 3195139) (lf 105560230330379))) (node (node (node (lf 1368199) (lf 123151745450008) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 101165002874900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569931) (lf 7969786164642314584102) (lf 14698569931) (lf 14698569931)) (lf 3211591)) (node (node (lf 1204243) (lf 864785690750517292) (lf 1204243) (lf 1204243)) (node (lf 1581243) (lf 1044926379994693640) (lf 1581243) (lf 1581243)) (lf 7047274569) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 1117012562409111604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026932878448541828) (lf 882806691430170636) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023651) (lf 102263909990452)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (node (lf 909391) (lf 7969741119849947774998) (lf 909391) (lf 909391)) (lf 3162383) (lf 139647037456470))) (node (node (node (lf 42334217805837) (lf 774704901304713244) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 738671705165299720) (lf 11745452199) (lf 11745452199)) (node (lf 15101264032) (lf 882806693846089776) (lf 15101264032) (lf 15101264032)) (lf 3539285)) (node (node (lf 1220629) (lf 8412580083304722071596) (lf 1220629) (lf 1220629)) (node (lf 1144019871287689390) (lf 130854232637448) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 136355080077512) (lf 1138712)) (node (node (lf 10537361549) (lf 119859653066816) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964805) (lf 8781343814799604269076) (lf 48933166964805) (lf 48933166964805)) (lf 7986798679) (lf 688139)) (node (node (lf 1026915284114751620) (lf 9150503900445091135552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 794697) (lf 7305631313796454940698) (lf 794697) (lf 794697)) (lf 3522841) (lf 1116978477548142616))))) (node (node (node (node (node (lf 155659) (lf 94563771711512) (lf 155659) (lf 155659)) (node (lf 95668720124038) (lf 8486511185782886891584) (lf 95668720124038) (lf 95668720124038)) (node (lf 6107619411) (lf 7305676349792728727578) (lf 6107619411) (lf 6107619411)) (lf 3375389)) (node (node (lf 112710479126669) (lf 900805692213329948) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 882786895388639240) (lf 16040583343) (lf 16040583343)) (node (lf 15504023779) (lf 7969876242132420296752) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 46732801187861) (lf 981879282807242796) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 1044942872669356040) (lf 35738356162593) (lf 35738356162593)) (lf 109412288176133265261412394) (lf 105562444922904)) (node (node (lf 1302559) (lf 13422477384) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 7453205263087864905748) (lf 48933166964745) (lf 48933166964745)) (lf 13872496543863466164312) (lf 14630469643))) (node (node (node (lf 1335435) (lf 13690830872) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1117004865827684428) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 8560081971703559094304) (lf 66526426882133) (lf 66526426882133)) (lf 3375405)) (node (node (lf 1433745) (lf 9150422815860589019164) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 792718200033984520) (lf 105564995944592) (lf 105564995944592)) (node (lf 1892455) (lf 8560262135479863541828) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 10256777031044682629126) (lf 688180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 7010429357724455305228) (lf 13356277955) (lf 13356277955)) (lf 7449927727) (lf 837755301926486044)) (node (node (lf 1564831) (lf 15301640276) (lf 1564831) (lf 1564831)) (node (lf 127557845983430) (lf 828759098391920660) (lf 127557845983430) (lf 127557845983430)) (lf 1007725) (lf 102263910219834))) (node (node (node (lf 11074117765) (lf 918844280247222296) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 8486529217773582450784) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426767385) (lf 855785095276511268) (lf 66526426767385) (lf 66526426767385)) (lf 3277119)) (node (node (lf 139277) (lf 981870486714236956) (lf 139277) (lf 139277)) (node (lf 34638576050203) (lf 909817289648668680) (lf 34638576050203) (lf 34638576050203)) (lf 135805726941383) (lf 3539321)) (node (node (lf 10330573015638421438472) (lf 109956934729780) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 97926090784102505085681668) (lf 6272613637970259607564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 958547) (lf 94563637493771)) (node (node (lf 1008911880453079184) (lf 136354072559706) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7315497029) (lf 6493974572352735019030) (lf 7315497029) (lf 7315497029)) (lf 3350935) (lf 1035937874518523976))) (node (node (node (lf 1138699) (lf 139646433132568) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 666609712007053320) (lf 7449485359) (lf 7449485359)) (node (lf 17114603679) (lf 909828290939273254) (lf 17114603679) (lf 17114603679)) (lf 3195211)) (node (node (lf 5570224147) (lf 102266124582956) (lf 5570224147) (lf 5570224147)) (node (lf 1417373) (lf 972870983906312200) (lf 1417373) (lf 1417373)) (lf 8121032805) (lf 3539327)) (node (node (lf 15944730714125) (lf 105565599039546) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 6051207677487115059220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 9328820276)) (node (node (lf 15235113123) (lf 9150449853951027707962) (lf 15235113123) (lf 15235113123)) (node (lf 1695947) (lf 8560081966206000955414) (lf 1695947) (lf 1695947)) (lf 3326223) (lf 126453166194790)))) (node (node (node (node (lf 548899) (lf 426008) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1008916274136907848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308436063486623812) (lf 891813891624452122) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 1035913683047710748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 1044916484389896200) (lf 4362477613) (lf 4362477613)) (node (lf 1876069) (lf 1071961177267748926) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 85771907383428) (lf 1026915279752052780) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575609) (lf 972888576092618760) (lf 12953575609) (lf 12953575609)) (lf 7315742797) (lf 9328820248)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 6125057704176870785044) (lf 4899512329) (lf 4899512329)) (lf 136905775456473) (lf 15436144742))) (node (node (node (lf 1597603) (lf 15033171992) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1117004865827848268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332287348761) (lf 828753601907441700) (lf 53332287348761) (lf 53332287348761)) (lf 3391797)) (node (node (lf 1695883) (lf 8486367050803601473564) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 738678302235164680) (lf 3557187603) (lf 3557187603)) (lf 56631493189671) (lf 3244399)) (node (node (lf 10604437638) (lf 15301640244) (lf 10604437638) (lf 10604437638)) (node (lf 13624729795) (lf 7969660049559096819724) (lf 13624729795) (lf 13624729795)) (lf 139654017630414) (lf 85771235786780)) (node (node (lf 53330676293661) (lf 17046683732) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 882806691967041556) (lf 58829979639883) (lf 58829979639883)) (lf 14093884496544902529086) (lf 102263910383674))) (node (node (node (lf 13221798021) (lf 1026930672914726936) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 81371712356360) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16644776136) (lf 8560172045895129923620) (lf 16644776136) (lf 16644776136)) (lf 3506497)) (node (node (lf 3288604689) (lf 9150566931048665137180) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 765703198936973320) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9076843046387410583718) (lf 3391869)) (node (node (lf 85232590831888008332066826) (lf 119852807913524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 7969732107153134878732) (lf 125907840311491) (lf 125907840311491)) (lf 1007715) (lf 1116987273641295879)) (node (node (lf 2885984291) (lf 15033253984) (lf 2885984291) (lf 2885984291)) (node (lf 13758972100) (lf 6125057705276382412822) (lf 13758972100) (lf 13758972100)) (lf 3211529) (lf 123154631229524))) (node (node (node (lf 614411) (lf 1026940568519524376) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 792710503452475400) (lf 4228243495) (lf 4228243495)) (node (lf 139653010899102) (lf 7969885243834116915238) (lf 139653010899102) (lf 139653010899102)) (lf 3211601)) (node (node (lf 14161191059) (lf 11543429164) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956079) (lf 972874282441244680) (lf 69823350956079) (lf 69823350956079)) (lf 136904835916005) (lf 85770966892568)) (node (node (lf 1279039888305635340) (lf 123157785346106) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 927851487757353094) (lf 828744804740546580) (lf 927851487757353094) (lf 927851487757353094)) (lf 958549) (lf 139646432870411)) (node (node (lf 6778363941) (lf 1116994970223018042) (lf 6778363941) (lf 6778363941)) (node (lf 1958095) (lf 7305793441184017317910) (lf 1958095) (lf 1958095)) (lf 3277077) (lf 900805692213133336)))) (node (node (node (node (lf 1204357) (lf 119852807651352) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 1008916274136924232) (lf 3288653833) (lf 3288653833)) (node (lf 48934106488855) (lf 7969732118148251156512) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 253969) (lf 109961632350236) (lf 253969) (lf 253969)) (node (lf 532529) (lf 747680004065902600) (lf 532529) (lf 532529)) (node (lf 107598678076773038304034852) (lf 972886383511928902) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375461)) (node (node (lf 85771907383428) (lf 1008900881645305900) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526449) (lf 5534689831825006821388) (lf 12953526449) (lf 12953526449)) (lf 892973) (lf 125353386082328)) (node (node (lf 10805829783) (lf 13690896460) (lf 10805829783) (lf 10805829783)) (node (lf 5973286921) (lf 7969732111551181389844) (lf 5973286921) (lf 5973286921)) (lf 136905708339384) (lf 16643981323))) (node (node (node (lf 2483101701) (lf 16643981336) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 1026940568519524436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287332425) (lf 8781397866791225835556) (lf 53332287332425) (lf 53332287332425)) (lf 3522869)) (node (node (lf 1433759) (lf 918820091528314908) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 891800691847462920) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 128108608643271) (lf 3457393)) (node (node (lf 18143619768329) (lf 17046683700) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 6272568601973985820684) (lf 15235375299) (lf 15235375299)) (lf 1144045712428351662) (lf 1116978477548142599)) (node (node (lf 87046201075363972919787536) (lf 15435874390) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8043708269824413548682) (lf 1071957876316946452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718399) (lf 105562445086784))) (node (node (node (lf 319495) (lf 1008918473160097816) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 666609718919331852) (lf 11879686309) (lf 11879686309)) (node (lf 1558312547387064394) (lf 828755801064947750) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3195205)) (node (node (lf 11879456909) (lf 1116978477548781596) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 891803990382395400) (lf 105015911211163) (lf 105015911211163)) (lf 7047274597) (lf 3506557)) (node (node (lf 120409073868947) (lf 139646433132596) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878649893058) (lf 7969759128750899150860) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 811059) (lf 425995)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7969732112650693017622) (lf 1695823) (lf 1695823)) (lf 3178765) (lf 123154631229526))) (node (node (node (lf 1663115) (lf 1117015860944044056) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 675621309442588680) (lf 11879702695) (lf 11879702695)) (node (lf 6510288929) (lf 7453277332776530870314) (lf 6510288929) (lf 6510288929)) (lf 3424597)) (node (node (lf 12013756563) (lf 11543593004) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117051) (lf 108863999754248) (lf 140200686117051) (lf 140200686117051)) (lf 136355080093924) (lf 9060122648)) (node (node (lf 88521223397517) (lf 109964048269376) (lf 88521223397517) (lf 88521223397517)) (node (lf 1035941177349128326) (lf 6272586620770541846548) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147479) (lf 12885426187)) (node (node (lf 125355869642914) (lf 9372062984415078187066) (lf 125355869642914) (lf 125355869642914)) (node (lf 630857) (lf 6125039693076896153626) (lf 630857) (lf 630857)) (lf 3277079) (lf 1026906483658555416)))) (node (node (node (node (lf 1204359) (lf 139646432870424) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 1035937872572366920) (lf 7046832165) (lf 7046832165)) (node (lf 12618104419557713788950) (lf 7969741125347505913888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3522857)) (node (node (lf 81605370723245044590002182) (lf 123155772080156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 891795194289242120) (lf 105564995961004) (lf 105564995961004)) (node (lf 127558718603428) (lf 1071984267011932264) (lf 127558718603428) (lf 127558718603428)) (lf 3506533)) (node (node (lf 47830836387863) (lf 9372062976718496792620) (lf 47830836387863) (lf 47830836387863)) (node (lf 1597507) (lf 6124985642184786214924) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 85765396856843)) (node (node (lf 12819095707) (lf 136353133035596) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906183) (lf 7305658332095684329492) (lf 128107668906183) (lf 128107668906183)) (lf 1040507) (lf 900822184887795723))) (node (node (node (lf 4630618117) (lf 105558753935384) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 123152416637014) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972287513) (lf 7305703376888051138596) (lf 48933972287513) (lf 48933972287513)) (lf 3473723)) (node (node (lf 1187857) (lf 1035913683047972892) (lf 1187857) (lf 1187857)) (node (lf 2031801) (lf 765702099425329160) (lf 2031801) (lf 2031801)) (lf 135805324288199) (lf 3252619)) (node (node (lf 48930482233365) (lf 981890277923356724) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505183301) (lf 828747003226963980) (lf 55530505183301) (lf 55530505183301)) (lf 860209) (lf 11543085067)) (node (node (lf 864779649745649808) (lf 123159932829786) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982089117834) (lf 8560181044298291658772) (lf 981897982089117834) (lf 981897982089117834)) (lf 3227907) (lf 1144019866924613643))) (node (node (node (lf 1630343) (lf 125351037141016) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 765696606900404250) (lf 1433647) (lf 1433647)) (node (lf 14698504347) (lf 8560081975002093977638) (lf 14698504347) (lf 14698504347)) (lf 3227975)) (node (node (lf 1543675923) (lf 94563637559340) (lf 1543675923) (lf 1543675923)) (node (lf 1532077) (lf 1071947978161569800) (lf 1532077) (lf 1532077)) (lf 860263) (lf 3408255)) (node (node (lf 8043618172539877081226) (lf 1117015860944044084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878649892996) (lf 909828289194442764) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2023635) (lf 105557411659787)) (node (node (lf 11476983971) (lf 16643981418) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 8560036930209727168534) (lf 5302214727) (lf 5302214727)) (lf 3211535) (lf 1117015862219309152))) (node (node (node (lf 80999653353768227677749252) (lf 774704903452196892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 747678904554258440) (lf 12819226795) (lf 12819226795)) (node (lf 6913040483) (lf 891813893100847152) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 29139004465171) (lf 8486367059599694495788) (lf 29139004465171) (lf 29139004465171)) (node (lf 1144019871287689374) (lf 891817184522125320) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 59930564976683) (lf 102258473893899)) (node (node (lf 88521223348365) (lf 125357211287616) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 6125039689778361270292) (lf 40136939708425) (lf 40136939708425)) (lf 17114800375) (lf 1138772)) (node (node (lf 125355869642884) (lf 981890277923520576) (lf 125355869642884) (lf 125355869642884)) (node (lf 794641) (lf 6272640667264605274138) (lf 794641) (lf 794641)) (lf 3162395) (lf 1144000075715018776))))))
set_option maxRecDepth 524288 in
private def p19662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168c22c42cf8b4a0b3a166c5a5059916362b5858c881f15bc20745af8b3e16ba2d9c59f0b65125e2b68496892315b424844938ada124a34dc6c50d4d1a0636286808d271b1434d46658da21b3a2dfc6bf0b7d17b635f85ec8bbb1b242ee45bb8d9216ea329c6c90cc9194632986508c87194c32146378ca618da315c6530c55187e329861e8c1b194c30645fd8ca617f2348c6930d211a2e349868a8d071a4c341467b8d2619ea305c6930c151aa635c86aa8d3b1ae434e455b8dba156a351c6dd0d5119ce36e86a28c931924339468d8d1a1aca30ac6b10c2916f636585bc8caf1b2c32b45a98db216a2369c6d70b511b3e36785a88d771b542d445c58da616a22adc6bb0ab500462e280108b83170400845bf8b7e00422dec5bd002116ee2dd80109a2f038c02a8d169b43012c0874d9d8312367269ec05d1a7934ae2b88d2a99e701d46794cef809633ba1dbc077076d02560388094812301c404843b980ee0ee21dec0770779082e02e820a84130174104423780ea08da117c075045d08c603a8230997f01d465f423580ea08d21b8c05f06e1023e038808e811b01c4046409380e2024a095c05b0255056e039815a82b301cc0ac437380be0dca1bac05f06e9335e1978cd6841f01741074d9f828606d230cc05b0c31367603580e102c605326cdc6330c531ae43144d99832e04ba6aac05b1aa9365e022810e9b2b05fc02281189b27066c23d81c086ef017c1bb4d9188f6363e0cd847099cf339c238466b8c9219aa2ffc6c90bfd363603480c5048200f403f420780ba00ac1034d8b81be04c40914d0780ba341a660c1d7050a34621aec02f06b9178e03a8cc0813f178c04f4d219a42020a6c4c27b054917be35885ee9b0f01b468f4d858cb617322e3c05300de171c6b64d83809a04426c0c65d0ccf1b2c3334d7f80ea09d405e43bb80ee0eea6bec0d71af50efe03b83be9af7017413b80bc9af30e3c2004d779a4a06da6b9c19100d635ca6bac0a901760a826b9c0e31a3d083602e820c9ae300cc0414d6f81520a926b6c3d900a60c941c283689ad70a1c29a4d69850214d22f3c5e7013d359e0298137024935960528d63816e0a826b0c5d10ce1357e05b80b1040d17762ee809e9abb0c9c1ac439380a600e41c980649ab702dc0588d068c8f1ac43234d5984720a72689c011013e344c2de4d5780b603a46aa46598d7e1962096c05b025935560cb812a8cc719243314d5386220a926a8c0e902293486690809e8bbf177c04f4d15858e027c68a814c9a9f00d402980c902c601942f581089a9b014c060807f00ca352e2e885da84570b1c1154d3380ba34ca6a2c0b71a893526036822a9a6315ac6984d47851e0c3231dc6df0da218ea6a2c0a5054934fe06b8d3e9a87164c1614d4181b20a9269bc04b0229230606b82590539218e13b82a48ff71fec080810511811fee43181070ff5228e69b88a29a7f09641504d3d84ee081a69dc5891a7316a436186d10d9d34de4998107135534d602d80e9025934ce13b8d069a6315d42c445e58bca027a697c6830d261b9233ac6d10ce934b62b882ab056934ae15582b28bd717ac36585ce8253016c0d181288c431b243104d2983a212c410246178d7e185a693c1a3025d349630985d18d7e1742097c05b025d347e02a809f1a3e049a31cc6dd0c71176636585d88b63172c2d84cb399661a5a311c6cb0c45348e0c48165013e0204690c5dd0d92175a2e3c663013e171c2f345e18bc2027a32fc6bf0cbd347668e809e8beb1afc2fa4d1f8bea1afc2f04d1d8bc6338409145f18d9217c2685c09f1a16173268dc2831a33017410346058d62181268bc18f0245180636586008cb71b2432d4d158c02344e36585de9a23183c0da415d80e6057230cc0e9025117de2fb86b10c31343e2f886c90b993436308861b8d9617aa0ffc07503fd170e2e1861a8467186c04f85c30bc907fe13f823283ef07dc00c81fe9a171b242ee4d0980ba0a0c683c1d7040d1ade2a085c98b921ada65ac05f064e0dca36dc01b005e07d22e5c6db0b961b3636685a882bf01cc0af42ff8aea32d217ec2ff016e0bf267eccfd0c71078e0f081e30ad134160a5816c8c5f1b443174d038afa0d8c20e4d0183ba00c267fc59f0b6133f636e862c99b30ad4318c5a919b218c22c5c56b0b1519de362867699f715fc2dc46858dba1a1267cc1bd08f91af62ad86870d8a1af233fc6dd0cfd33de3048cf58d8a18c2679c27f045d33c600b802d06b133be076810e88df0cbc2374ced80ee0f9419783be99d733941c18b0899d30294054846c99cf02a405c81c099cb0e541c08b0a86df017c1b74ce38cc2338635885f699bf0dc466ec4b7097e15a266dc5a90d36336636286d283bb076c0ee856899af017c1f2836e99ab01dc1f383be99a7017c2ca858106ed33461f780bc999f066c236459b8b02166a0e4c02d022d070e0e480a5038533362bf8598999713e4664c5810b31331e06c831b0549331613d853688df01dc1f283b688d711bc05c846a998716a418486cf0da2192a660c281046532fe0ef822e997b168c28783ad0a0d32ee2b5858909261b0c34cc6d10d3132e62d486290d721b5265bc5a3075a116a65ac5890b5e1b04659c6dd0db532c62b58577086a162a107c1df04fa083a657c5a3080e115a656c2930a2e092a2c3c56b0b0d) (ReplayFast.packedGroup 6 0x1f023e2c42f08661f1274fc7130e1210ac3884e95816a02c474a4e9d8cae0d1a74dc7810df610bc3c44e99882e1f0274bc0b50162166474ac57f08e13a465e48e911506016c749c13115353a4602d8ab517932f2409b813d16dd2f265c28133179117de10285f7024d3a3e00f801302293a3605880a3038e0b940e044d18a6a1342745c5250b591b9e18486510dcd3a261088af09d0f2ac410c8ab29d0b02cc05182a49d07086c1118c188def1c7437b4b7f80ba2e2c5bf821b14f53a065d68a8104362e6a73fc217042630f273ec05f00ba39ee24384ce9cf3085c63f4e77802600840fd4e75820a385a739c5d30cc20e141b3800500c90df6190837d06cd309e32c866886e30fb41b84c21984e085c6104e71817202a40e34e6f879a0ede19483b6917b078c68c488d85c2023242fc3370ad11fde22f846e8ec709a410246898d521a22395c72b0ec61fdc08288bc8ec70404083885e8e572064446810312a11bde377870d020e1bda38ec7630e3a04143954763820604043b14e6d8aae0ada735c341090212422a5c54b0a9a396a2f5c1990bd539862438e6086a714842418502869b0d341a980309cd3012404a46318ae218c2733c5810b2d399603b807107a5398e0818e5c9cc313c424e4b5384822d4a72fc0ad1c47009c68c4b7b856215a25bbce2308f12d1e5c28b7b02ca2c923c2c69d0c650d7e1af85a88c6318c4695477f8902124a3b9c07516ee1dcc0b2816717011dce5bb807100ea2c840b18b468ecf15ac69c84eb0b111bf617286fc8e1f139424946fd8df21dcc37e87590efe0aac15a86350cf639743c246f99cbe1d9c37c81070e1d1d9e08181010ecd397e3798721020a1cba72ec4030852104272dc4111cb30ad472bc6370cf9395635b86ba96ef01c403a8073167a2fe40b48b769ca702b405082a49bf337e42824e518b4a1992165c5a50595393e1558cd89a9700cc0328d4b0d61393605680a10541392e2e486ba9c0338042e24e499c16103a1c9c3931a1e048a723c0490121091e2b8862f0cca091c15c42cb8a2208a436686390595079e0f281e70ad11aae19386aa9c8b088c6354e4381ae094c04842d7833e0b5c0ac4e418af216ba71fc0d9033202f271ec0d91c77066c05e4e39871e2eba71bc3ed06e938d613a82a09c6707641174e318a263862717c293198537766ee83669c5b2cbc09d8b169c570aec2cc4e2980660f140404e2789920822712c18f01c60532711c6910da5362e0218d8a8bd701d413f80bc87230e4420685eb00c9388606f80e3163117ae2f5810a9c3f126c0fd4d49839e08fc6a44e1d833a03c40954e1187ca384270dc19f05ae09fc17d42a781ae024214fc2a7014e0a7a326ccf50c99386623f84929c2f100c21184108ce719cc34b41138232005c0894e158a4616ba709c56f0d753846197837086bf18340b8435786ae006c1af4e0f80920f3419483589c1b16542ae849e9c1719ec3694e038a16380a704c2ed0599381e28886cd0d46141a702c6bb0d52142231ec63d19ea34b2701c5230a0d122e24580308d0f01ac0378df1080a1a1c700c677082137fe2458489006137f6149824c9bf7041c0b84df98d521aea6fbc6390c0d0b3e36682ab0c720b3a6fac2ab059d37ce0ec823082df01ac03481af02dd37c6202845a9bdf01c406a80bc9bdb005c0fa4deb864e0e6c1b74de98092023a6f3c3bb077e0ca41ea4de5809607ea6f1c5d90cb9378601d80550186378435c85f10bad37860b4807e9bbf00e41bf83691bbb36140324ddb81e235526ecc1930245131e063803f0792020a262c4c5098e15a2239c5ab08e50cce19983310ad13456036826b1a29375e19583588d570e741b8432d80960cb43554dd580660e3c1e480651ba7352c0404dd184f60a826e7c31504f235026e6c1a705f5372e1888dc984f20a92668c1a719a1371e19083669b8b013c1ac4dc3825600b41b74dc1836a02042ec86109b6f0fbc6db4dbf87d60dda668c28719a136f61f583749b770c9c6dcc3eb06dd36de2db8da29b6b00ac08a4db385560b2a6d8c3c9010136be01781fa9b5b11dc0da4dab873a0dba6d4c4bb06ed369e193836e9b4b164c2274d118bba34426d1c2870a6d362e206810a9af30c9c1bb4d73804207d26b8c4a706ed359e0ee81fc9a9f0c841b44d4d87da02f2694c04701aa096c691c1810119348624d835a865b00ac08b432b865a0cac2b445cb8b9616b2675c39f06e9339609b8d1699bf164c27d46dd808a354236cc0691a4116c62cf85b08daf030c69146d580be337a2e3c3df0b8d08ae036822a8da303346bc46cf84de35ca365c0591a511b260708d4e8d8b01a46a642ff8b3e0bfa35fc4d519d51ae60c58d8a8d67062c6b346b180d235c2355c04b03e91a9e1cb8ce480cb014c03245078b42141a284c5a10a1114162d085048a07168428144578b46115a24ac56d09290536035814c810701a4041422d80da08b20a7c06b029d054e035815286d301641b4407f80d201fa1d9c06f07650d9e02c836686db01641b6436b80b20daa0a8c06b02a1081602b8204824f0154093412580aa0492091c05502450ec603783b0810301a404042b78ae20ada15ac57105690ae62b882b8882b15bc20a44138ade104a208c56f08210ace2b882b28b1315ac2c445ad8b3e16b2165c5a50595116e2d1845a88b3)) (q (ReplayFast.packedGroup 6 0x2b1411c8ae5039a08aa61fc03b02ce042a60fc05f00b62a7c06f81610302042c01d8a708bdb0c6402f80b301620b4c55582fb00be016c54f80df0146004c16282df111a29c401d81671c4a042c2f6860285a702c400f817905a60562385c05f0f82039402d8a9f0e1604c423d8ab68e171f0423d805f0f8211d457b80e5156e0cf6068833c8c230fdc385433d80be016c54f818b01be02cc058833d036a184c30885f50c02376457f830f05f60b141698d9d15550cf602f816914e202c4051805f003e004c0b08163067a02325cfc1691b811f0602f8af700be0de43e08b0908a2164c60f8ebe972b0e0c554c37b160d2a761bd8af485af0b5c5544a9180b60dec54e40838482020a545c48709392a1610b821d171d29e61098b9094a30c5c7424a4f8b261f8e1bc844e8fbb0c4474247db8162007c0af86ed85c2056a360c63705711a5e5418385176119fe10b8c8086db017c1b68385072e325a2c3cbe5042e2f72259c2b9092b1e1424b441b8512085c6184419842630fa1b6c05f15ee0e0457c433d95560bfe16f815883ab15fc2ca40e59d1e03920e9c397073232aa072c0e500be2a241cc8bbf067a01745cf837917be084c5ca40e78046004c1ac40e5870a0de407282570f82114454640e580ba29fc02d8a77150602d402887dd14f6062c6f18a8d067a19fc1ed838306f603442c980e506c6106420d80e703aa074c034806f00d6299c5458a7908be39ba0eac05d14fe02cc051826f04c62a146a98a8083a7062c2f285c30409039e5468a830b26294402e8a7f149e07340ea80e714fa1a5c360849b092a161c3f140e783aa074c2ad40e594a2017453f805b14ee293c02886ed0fb639f417f826f0bc2347c32f800d01ca039c1b684b3095e39da17fca91149e0bfa73ec4b104e2178432f836d001a347a73bc5870ab61b026f1c1391a43105c38847dd88f60e0454642ff950a0bfc2db87dc9a07121c24f4c919d122b72619c4fd09f6121c25146d780d61b5a60bc62f05712ff605880a3038d2fde0c58bf697bf008c0098d209773126c73b4b7f806602042ed85f502452d2e5bf8bfd02ce2d2a5bfc16902c62d023c7c08b07a91e3619283b08e2f18bc15947138162028c0e38202868b2f9c57b42578df6305c12b8593068a02c4051801f0026071c08a82028cff017c54783831511095e389867f04ae04cc09b80b1068a028c0e3801f002604545bf471384ae02c41a280a30cfe071c02e805b0e262f3410d8bc48e27017402d801f002604f408a8b7304362da212bc345014602cc02e805b0e262a8c54b8219042a2a6454a825705391c4e05883450146071c38980b301460a947588ab28e270d14051867f0166017400f8013026204545478a7f04320a94540470d80be016c5518383153d1c2602f8abb07062ada33fceb50cfd1bae2bf85968cff305c1a2842100be1c4c38483a50e221c3419c8403081e19e434e805f074a0ce438180b30146017433f83510e2e0a9427282970a26317c5788213092d19fe1fc870a8b2300e403283490cae173a20ec4031a050ffe1b18bb0868b047437d433d80be0cf41c2838f17710cf602f8a8906f62a1a101c05b1d2104762c88bdf083a305c2258eb7182e164c27983a10f021dec3c483ff07ea1e34375878f0406080402d805115362bd408f811d068a0cf4689441d8b222f7c75b8c1709aa108422584f30f021dec201878d042e084c289878f0afa38c434b86990cfe1ad420e84b10a812f9e1c2838f19212f7e60b85910b262f7c02e805b003e004c5ed8133022a2e725efc05d15a51c766f180808b23305c02e805b003e004c6198591022a2f9c38e8e7d04463a545ef4e7d80ba016c73e8b6917b204f418d8bc49cfb017409b813316fe0c6c5cd471d80ba007c009811514fe0b9438e4be7982e30cc2c88be71d2e086410a801f0026045402f80211d362a2453e84ad03f639f43c74e9b9d36004c01081311d5e3a7c5604eaf8026008418d8aaf1d3f0b8c0fa4e9b80b60c5c54c4e9780b63a545514be7803e004c08a805b0436085c74a8be716e60c6c09e8bcc9d2b007c009811500be3a5c74a8bbf02662c2a74bc05d174604cc56e4e95803e004c08a80211d2a39f40fd8e97151e2b2c098821115760c6c5784e978266084c5cc4e9587b6007c009811500a21e043aa811f023a1bac3bd878f020a080c1008365151e03340308d1298673a542cb4c1f80be018c2768b0a982f017c7618c17074e1de260bcec30ef213d437d8eb31d5e3a6c02e801300423a5c0fd8c17183e3a7c6194c178426085c60b831b18853ace15d8e969d5f3b0c74d8e950b2a004c0108eb303f63abc5644ec39d36017c011801306f23a542ca8ec316120dec5828eb706b53b0e0318ebe9d830a5c5774ebf87fa1c4a75ec403081d3aee3258eb9852e0c3275bceb31d6b0ff43c44ddf8642377a618c05f00ba2b5c618821d18b51ece14b87b29d6713d43bc4eb1852e1dd2757c75503e21e32756c21104262bba755ce311d531e141594ea7814602cc152805d179f2b6c5e78c32982f016c5eb8ac9026e305a752ca7d026a2a52751c21702822e42750ca99026a2a0260fc05d00b62b6c5ee8137183d3a7e18d8bcf843a31723eac05d00b61f5454b814116d11f5602e813b026a29fa3e2c05d00b62af409d8bce8f833a7c3e287d50886) (ReplayFast.packedGroup 6 0xcbc1f283b896ff1684240850d16c3336c2494b4b81720c02588c56b0ada258216bc2d7061902d6016801b0229008e01180b5077d1d9e67e8db28e1f16942b88e4e8a8b19ec34f45098e1e15142a385090d12116a387c6cd0ece1a143874b0f86a23982580c58b0d8618bc33a8a5095ff15642084aed8842396a56ec4ef090e2b72573c1af02e52a2e2778a8a95cb15e47454ae38ec6150410884b495bb16042654ac79c722a0a3ffccf5057110de08381050ffd0ec621d843683a7074c1d847ed820e04143f6464d8c9a0c32556c01b03f52aae6fa8cfd1a55134e26984cd09e60dba548c56b0ade255253ac5251c811d9e2d08e048aeb15d43b34a7384ea0a9220ac41514e3395c15c488d89c622320b6c1af02d929560758116886f10dc211884a885b10b442c4a53832a0712528c411149f156415a42cf8b4a0b3a1afc56f020e0d7a51dcd390b19288e26b8eaa9443064468a410d8086043250fc0cd1ce523067418c208d4f03246cf45c7819a171a041c5130d4d00f601e8082911b143473547e3818e36c23eec2791c7d1f6e0638dd48d9709b436546c9827a1b22362c0330d890e1e027838686c30f641b047d1834204721f9c03b07e51f0613d8cc686a7142c1a9476389ae38c2389c2851c4d1ac606086b08e2309f465f470f8aaa116a386c06b00da37d2385c3ef050202f2384c709158e085c62047098422084c576470387d637aa377c171020e1f42374c59f0d751b3e2b885a50d751afe2778595099a132c14183eb1bd6341c250424d9972093235cc1051cb91a9e0f8870e8cd7168470346118af616b22f6c27704190436206810c8b8300ac00b81fa8a630354691452f83ae082a28ccd0f00c9114e0e8876288a30e1420d4419883228842908a22883314942918a1e83a7074c35f43b183a61a9c58941d3870a074a1c3c25109360dc60ec81f886c30c8c1e183b086070c0c16e830084ab12ec1b8422b8a5e02ec29841cd809202320bbc429085e10d451d411f86420f6c1e4803f098e1b642ed811f0cbe0d9a07ec2e3037d039e28c84908083084454a40118022095407e822b00821c341bc805b17be2a540738a511531039e02d805d01a7084454b4041870a2a42008c22b070a004406980fd045601043f140e582ee023a020c59317290046072836102621844072836102620ff437480d1031608ac1c1838501fa02cc02e83c108320e1c53a8add079a2c440738af100220c5c02088c11595039e098826301cd00461158325070a0e0c52a8a5300ba2b740728131031603441fe841914ea1ba41ed80df01fa02cc0288af1062e23043818acb039a00442e0866b19c20ecc6ec850b1985106601d8b9e870f034c52780fc86db144c24b43618456034c07e83791b4a0e141b0847b0e110d861bc84530b263a3438440e781a2062c06f805101ce0b4e14b81b6823b117c0ad40e78c26183c2fa85dd06c20492069c22b070a0394069822b026a3482069c22b023a034c1b0871081a7047407280d3157203f4374818b01be014407380d11a39039e02e8adb04c609bc57787dd1601034e08e80fd045603941bc837b07b62c141c380d301ce064c1698b0081cf037c0288d1d00d201bc5398b0f079a039a069c0b301a60db2169c18f05a62ab21c3c05d15b602cc131836d998e2bba16bc6910c9d047607280fd02622ae418c822b01ca04c455c80b1014606fc0b083db01be02cc0588051004206040bc82e705c229cc556822f018e063c5738d1505f62c0207ec0e505ae03f408e8133026a2be208ec0fd0456016c54d838717d503f607280fd05ae080c1bc80b1014611ec0e3811d08a10cf623d871285af0b5c1b6847b1d690b5e12a822b07b6039402d8a9b00a22ad437480d107fa0b5c2fa86b885af016c54d818b00ba2b4c028801f0c2617840da826f04d205840b18af305ae2b8a12ac3850457017c115825517ce08ac02f8255067a0e6464c433d80be0954115805d18ca004c01082131c3e312a17fc21718e1095620c822b04aa0bfc2f68bb9067917b617f805f00ba0e64638821719111066115805f083608ac02f8a4f0831106e1c78399194910661cb838f19450bfe18d8e8484ab08ac12a805f00ba30741bc8213043630546158bdf071e30a212ac22b01ca017c1bc80a30026106c17f816102c60e3c12a8b4b011a096c6078a5106790bfe11580e5027a1bbc17282e70166028c20c425580be008c00987db05fe117c12a8b60883708ac072813d01fa0de40588023003e004c03c81690dde0b840c2815f08be0f4c1c7835902d204f4064805f00b62fbc65080df03160f145bf4419853a0c4c19e42ff8162028c00f801302fa0bfc046433d8836017c20c8c308627004c6b9422b80be039457b822b06262adc3e0847500be016c54f813106790fce0b480c301010c4e02f85ed1612016c54f80df111a2ff402f805b153e0c4c57f819300ba2b5c18d8aeb04c61c2c06983f31a3e1b3c0348aab02ee29c2446c05f0bda11ec584470b8146364a2f6c05f00b62a7c09a87108457039402f805b153e037c57b83790162028c011801f00261f043858b09026a10941c58b0308fa17b457f8dd90be6186c60f822b15561f6c0ac845f05be223412ac3d306b108ae02f805b153e037c02e8ad71bb217cc30d8c1f0c4609bc0518013187e29c4694808d04aa))) (q (q (ReplayFast.packedGroup 6 0x22f22a4c1f10a911ace3598cfa988b0fbc63c4c35986a32445654c35986a085c1098c44986b30d410e8c5e855b0ab415a4c2786460ecc613834897f70fbc6b548138ade15c44094b3f9d7e2fec59f4ebf82d22cfa5a4c3ef0a652cfe5a48163167d2fee0b38bfa9d6f07b40f789609d6b3ad449781ed11e53ad60f881ef11b5388e71180bc97cb00dc0324bd797ae050c09b8be497af3ad454c4a95952a050c5eb4eb582722bba54acac902722a5203fc03300fd049607181249d67038c0a74eb183ce08ba1dbc3e708be0eda650c45519413abe1c28bbe9d570c941ef83689d5300cc0324c39834a04ba5b6cb6d18722a0273bc06d00d62cf2468c02f005a39da457c8d10ff206c44574dad81a236b2682c48709de127a13ec1df04fa346267bc20d016e04ba53ac3e5065e0dda373ca75052e1b9a638c3291b3d1c5e142820c8b1333dc68245498b12152463845898e2e16221aec04f06ba07f2751c04f03f90cde2b18461066e367a695c5fd0cf907ce0f98d2a92d7379c4b54ddd896212ac64c4d2589861aaa5e4c03501c2058c064814f1792019268ec377005e082a1bec3db082e0df21b3c3df064a0d9a66dc0e10312053a078c0f10fa10e4601a839096db04f409b8b6c84af095c3c04bd7826e2f5a658cd2d0f13395c70b425784ae1e243aa86fb0f2a32c436186751cea1dea2c5c58b0d8e194475c4ae3991e12c46454a1f819206cc69280648dc704cc0988aba8ab71694155855a8d372b4c2588af6899f121c02f805d099d172623f85130dbe1b8437186990d36172457140c587b6287a01ec0c500792c462b88b10823f015408f4ca580aa347235fc2131d451ace2c086be8c9b0e3c01c8064801b04dc50f838519c21acc00680031bb9169e1228ca4848f193469642458b4e09141238cda994b19942e2864b19ea32941864e078d720aac7034e9f810e0ed274dccf11ce53a5e2c1852d0b713a4e0838d2c9bdb01341ac4c7984f638f25f5c1af08f128be2858515145d2ece5d98af902662faa61dce11079d157e2af856101f530e609e813115312f2630085ce96b70bb44104b5798c2084c579424b8452092a55acbc9156a3a4c5414b5398ea2d4c61c403180ee00c25a7cb4f18f22d6c11f8c42969f2d3c11d824116ad2d3e5a7823d1875239e17688e68fc7013c24e4235807e1f8a0ecc1d90469285e2b281db142d2dc60158dec80630ca40184aa195422e24546813716e12f2e06f812495432ae4550813d17952ae609881331571258e4b188e4845b14041164a918ae22a4274ac2830411102620481551b3e1182748c2ed12d139fe28e824e955707b45554e7d9cfa2b0c73f8c2e85970aac1654e8d83da34aa745ca0105da27ba744c0f50ad1258e49e822912c539f67448e7c99ff0a14104463b85da33fc31d82cc9d1308741088ad29d072bec4b5cc83042e31aa167c571059d10ae176896a87630ec42154e7d98b239fc5744e7785620caa739c04d022939b607680ef0ad1395615d8596899f13bc2c084ce9bcf379c62c821b15d125be155896e8f6700443d94c17982e1ad26f3c21904462b4a50dc2971ca928561f583a690a72854429843f0852286a1dac3d31bce0ed466a443d887a111c42c4e6b884a10fc40a4a15946a21942198a1490a7214c212886a892b1254159474580221d125bfcc810a7a3272180c0a7014a0c022d6c57b16fe16b26eac581089234be2798594996f11247154c29880a30a2344c689196d31c6638849296ff34bc20f451b85220892282c52309ca146c2b686650d9a2dfc35a86a30a8208ec282445988b218b2184c6a10d32194435a83091baa150272dc6751cb9396626a8db08d271a4c3b14aff887604142e28cd90cee2bfa727c13317c9141624085048eff3aa43bf4cbb852638bc33282e90d6a32ec67d4e49905a1ae44d84e4187ce11b271fc3e910be0efa6a6c05f1a9938ae2bf8e2a9c7306c423c4e3186660dda712c56d16fd38662a284969c0f041472c4415820a105250bc49d009e07d2215c42b141a10bc42444438886285c214884c8d7f121c35f4e0587de11b26fac0f50259378e2c185b89bab147c1748cfa9b8304c423c4db585221502434c2931ca9116634284588887109421f8868885710ac22188589b6700646da4d2387f2348a6d8c2bb0dd53696015802f08152f7e0828bde88e302a42384d9f87ce0ee26b9c4271365354e1fc89248aef15dc4d84c1d8882307269cc487094134a60d8830c9a470ff44c14d21803200bc1ac467f98d219fc57c4d15890614842824d0f8aee24a251dc56b147533662b88cd899fb0ca41dc4cab8a1632aa2d7c6e70b5d133626784cd07da0dba607c5a3181d336e325830c997f06bc620cc4102e532ee28f85409957145c48e4ca584820ae2650c32907791c5e65d86c30aae1c5a638c54d1d5131062b886090c1a33d42d48553056930fe67a8e6c891b12342b44c3180c6051a614c407146930860828410983f34642674c0f880a303a60ec1050a95207e081881e8917129424f835509151e163c282b8982b19446a34c0f8ade39225f7c56f17de1b4a5fec1050fdd2fbe33d86b897bf396435c4095808e025242fc33510bd1b0636085a897730fa405e4b8d820e152a580c0110ef1152e2a58b0096fb2df45c6816516652e7e0f88e18949f041c5278412972b) (ReplayFast.packedGroup 6 0x77c590806d03ae2c7458b87af0506069c0e584a70f760c0c0908b2c860702a40f08283034e0cd424683028f772c7458b81cb004e008405e83e7165a299c090c32500b200dc6b685c70cba04842de47af83be2c840eb8b1d004e00841368b3319a209b4599826116461eec3d747d99a3200ac09647d79a662c723e7c3d906460eca3e5c00702451f0e13b8b230bef0a143b540098326015400485e11a3e185c00582048013001c00485f68f77299c25e822116611ede0798e888f5f1ebc5338213163e029c3dd8b2b0f6e08223ddc0d91636299c09b818b00da014c05f838517ca17342e885dd0f3a09b45938db716651ede01780a906ed1ebe1ec83db165a29d45954793826e1e4a3d5c22316611e9e128829e8f4b063413285dc8f3b01b413585e08e930f6c1ec83dd16562cb4599807714ea31143a48b228f330c44592479382562c5a3b9c53d16451db618d8b248ed714f4599476186422ca23aec53f16451d660c6819303222c6c58b8ddb16311d461f383348e9b2c8470d8b188e97117c6764749899212ec58f821916611d0e10e8b1c84ab0e7412a473d86f60e145824731967e2d1a397c97f05da25c2393c98105da25ca390c8e911ce23ea27fc4ff10711c6e09d814102862d9238ac715047e08ec59c4715966a08f45e94713940222c408389428e0f10dc43347018e021c1c43f810510f91c1e080810311bd1c0640287e9020e200237ec3c907862cb21f6c3ed0e26132401783768df3037c65246f38182352a357c66f0cce0eca10ac215189a31ac1098afa842b1abc10d821515851abe617822115a515263fc88bf020a223a29acde71d0513fe5ad882289cf23047438aba886f10dc40f889289a3085410d8acc82db3a040b68a8f042e2e8a0b6c16d043229fa185cc3509a214d41858c3509a214d456044d1986a087c110821515a10c2e10c8abc85af06c416b847885e70b9408942c9870a2aa2151c35b005e3a8a0fec019005e0d6a0eac04d1aa1045e176845c815f041c66c401d89d60074057802906ee045c2a4801d03aa1f7c0e28b0f07f21f2a0eac7e5022f00740578029022e0dda0e2c0af00520dba0b6c21b04462e6a08bc0af005200741b78abf022e152405580a1038e01c40398015004a04540c286f900ee0bcc0e2816d03fa0aac15187ab03aa1eba0e2c2f3015602840e38015004a04540388073030a1be418581c509a20aac3b58721035e1dcc1648b7489a31d743d387a517de1c02185c07100e606142d28a5914ae296c0b2872685e71d843dd87070f6e381c3ce416d80e201cc00a8025022a061437c81fd056a18d4317860b0c960a8c0b687150f561f3c70387d685471bcc398872f1c0e1c9a0b6c077035e1dcc0b68b87061613fc16387ae83fb01c4039818500ee1dac390876d03ab06bc3b984ff170d07163ac80ab0142071c0388073002a009408a81850df2336208bc54903fa075416f80ab014201dc0388025002a01cc39e87430e960b843a681c5022e1c6c3a481af020e1dcc5c3850116f907560fe801d0a9202bc03b807109aa07546f583d105be1d2c1fc88ec83fb08e42a4801d015a02ac05084d505c207141518239015e02ac0148025002a009c6698deb022e04ac37c8e6103fa139c17984d1047e08f45c84549803a02bc014879906de37541bb453980520dda20dc5610aca132a1c4c5171c5d053626a83890835007600e814c89a301d43b98b8116d604dc379401d803a2afc15d401d803a02ac05780a1015a388c55f84d5015a028426845358436088c1108c2c89a30a944b5414d829a393426882df0df91346729814d829a134416f853505ee005401384d503ea139c6d887508a6b053405680ab0605139e038807509b329b426c8a69047629ba26cc23d047e2b020a6c799029a02b401384d509b215fc2738487183d139e67d80af015a14ca26cc14d09ce1e4c05680af0a72009c10484d90a91139e05780ad0a6a2b7226cc4ad09b1134605680ab0dfa0bea179c07100ea2c8458e823b1645053626884e7029a0bcc26cc0ad015e14dc0568027041201dc56c8075161a2b7c25487e6829b02b4013820900ee01d42d5814d05e62b3c56c8b0d15be0f7c19284a904da14a43f086af0cbe138c1b442f3895a1e4a0a6c14d095a13943f0414d8f26009405580ad004e08240a6812b152d05360568027041201dc56c83df00e229ac0398aa500ea2b3c02c80af0156019c071818f0b6e2b5413582c7029a105c56d82f308da11540a98605018e027a179c47b1562031c0b28a20829b01d45678073154a2b54163826b031e038c03b8ad907be01c453585ab00b202ac050806709b20de41b3865d0cc2197c30086470bc2053417980c302c20c140df8ab089b31f0c26c87d8961b2b3c2808ade95c305940da44d195c21f9426a8581015e02b472f84d095c31f9472c8abf85ba1bf23f2c4e50fc929b65368abf04822b82273c0ad004e346456b801509cd152658684ab15ad139e10a81fb1589075605780ad03aa14d2158c02f005a0ac2246c58309190abe273854881ff0abc07f82b49d7f203c41481070fd536be0668dde9b0b117c667496192c207bc4724d6b809e36bc1ad4cc38aae0aca648cd8506cd31e632d865498bf03343264859918604144484815902a1fcc083885888bb16946614335866a11741df48bd8506)) (q (ReplayFast.packedGroup 6 0x77e25385ec836f09ec6a6419f94ce086c11087d7163d06760f1820882af0c5458d415596462c740a9c27503bd03e61ed837b1a9d026e2f683eb16460ddc0178cff0ed500960c6802481330c9c12a40618eda2c6a012c307036d003e6838742801300b404c8b2b01362c6400483d707be14a2004c0091666067458f801f004a003c58d8c450d5d003e3ef800f01322cac3228761162d00263ef800f01322cac3228b1700121d8458d4009801214f4591800f0c8a2c5c0ce8b1f0fbe0b4404c8b2b0962055a004c00f033a2c7c04c8b2b0c8a2c5c16880f900c22ccc2588009164e09e43b940f9801e067458f80991656191458b80dd012e0944591827b04ea049c5998b210bf212c40cf4061801e191458b82d101ba0a1c1408b271642064c6c3400f8fbe02645958645162e105c597819d163e026c58c801f004a003c0c5819316362c9c23d8a6700c2085c5918e3d062a39c2030c47b014e02ec6c88ccf05f20554529400f81322cac3228b1700aa0b4406e8473001e2ccc0a985df194a03e41b2819d163e191458b805501ba08042de806114cd03e63228b1705a2037465280550bc2185c32f819d163e026407c8b2a801f067458f80991656191458b805505a212c428c85e10cbe185c102800f05f60da228cc09b163200b40378b2d07ce1462294cb2d0a33117c1df447388e62c8c0ce84cb8c8e2c7a239c19d163e02645958645162e0154168827b04ea2ccc59084b1046701b4119845288370fbc2db8d90840f0f9c6c2419d80561f0c68c415780122c9c59283111a81054e04d8b19005a00ac036806f16422cb41f4823702ae0efa04dc09b163e1abc0a98b330c8a2c5c0c7806b01322cac16880dd003e00940cb827b0fbe067405e80d914ce2c6c09b83db1949067628c81538fbe026459583e30c8a2c5c0c782d100d601542f386630bca170c04d8b1f0962037465280f9840a003c1b4806314cd026e04d802b0415026e0158d1b094e2c9c04d8b31097a02645958b3307c6191458b818f00d6015416880dd005a00ac0cb87c11646094468c827d0bbe179405d8b210c021a34163815308aa0efc596850108e614a204dc6450132052426a809b050a081a04dc55f0836132c2b180fa81330fac016836f0c8a026c67085d314ce026458f80f916460674716839f0f550676128864d04462ca46928b3081f300ac36a82770f950266533809b19c2174c10b80f91646026436a40f98c8a086c598839f073a38b40ce409b8c8a2c5c3a4809b031e2c6407b80f90daa2c8c0168377098a1daa3a4c749164e191458b80dd003e00940918a671c5a04dc1cf8b1b16621f743ae47498c8a2c5c06e801f0326048c5338e2d026e0e7c58d8b310e921d7436ac645162e0154168802d0daa09dc13c8275163e2c9c590819300da1ebc3ef85e08dab191458b82d101ba00b400f8025032e02f405f80d914ce2c6c09b818b02463294670806b0002174c58c806501ee03e41bc83990daa2cc23e5c3dd1c4e2cca3e0c277040d1ebe30b8d7108a51d6610d8a668d5f2c8c323c21714cd19160cb812e85a3097c0158d1905a117d60938ce306cd0bee1c28a6685a32c7c1378269164e2c841688b1f04c62c8c0cb802504be17d41378b27003e02f41348b21005633cc14d82fa8beb2c7c138851987de2cca181c3dd165a1bf4181850106461aba195c7df0c9a2ca4195806506f20e141cc8b2b1662130c1b9405780ae2c8403685cd0bba12363ac8b2686071f7c59686fd07b21002136c0c902860192116c26d04590bd625382f50bda2c7a17ac4a709622ccc1f781cb84f614ca0d1c26f00b62c5c0c98b250f823a1458d8305026e0bd432286470bea1f2c04f419f8b86114a0cbca67032e1ebc59580b9072e0e3c2468b2e832f1f7c3d78b2b03962c7c0cb83dd07b22ccc59681a50342066c1978b1716322c6c533813719ca086c6708b310ba609540cec64d1651065e533819716361f7c0d1806b0002001c58c819d033e2c5c59381370a3237620d1c1cb163e1f640e58b1f034609bc0d38b26834702e43d78b2b03462ccc25d86ab16521f7c0e58b1f00ae061c2f085d10c9a2c94181839f19bd068e3ef87af1656072c58f8057030e02e40d182710bc217443268b29064e36aa0cbc7df03962c7c0c38197032a06645338b1716323884593806b04de329410b8b2503462c8c3e08b328fbf033453347d984362cc23d7c7af034a2c5a3ddc37b1b8d1ebe1ed81cb163e061c0cd8b1b01a2069c0d08b2716323884137806b194a04dc5334761801a299a246cdeb1651079e0f3823684a3032c53341cb816e34640eb81cb14ce068c1288b328397299c05280b71a32075c58e821d16460a945338b25043a2c8c18d831103962c6a128cb1d0442094459843359a322c7a0d1c1a306072cbc7168143032e2c6a0d1c303016e04dc58b81a30fb22c7a0d1c0b907ba0cd45988137162e2c942c987af165603240c3805303462c9c139819d163201ac2f0865f091a113c1bc83a10ec20da23d7c39f089d123625384b119d62caa19ac0b704362c7c19a87d9162d0cd609b830396362c9405b8cc70ee5072e0e58b3114ce03245938187016e014c683827d041a2c7459084c3097a2cac59983e30f3a17441c28be484a302e405b84bd0a65072e0e58a6683bf094415041cb9abe08840eb8b1c8243) (q (ReplayFast.packedGroup 6 0x11660a584591a5905de0bb885b020e205a2e3c3c507b21b622c4cd2d035616222e1c5c310b2040c08089548b8721943fe8107103916f65c58a7b04462e0a2b5cb8b0dc62f32265c2ab04df07c4265426b84de09ac62b42b79cae0ada288c72f13b1079e2b0856703cd04a607981288187062406142f783120bda164c3830591092e288824a8abf085c722454987be1e3229cc3c30f9d14a61ed87ba8a3316dc5fd450980e235f2282c0c11d5113ee0b18cda846705fc119423782ea08da269c0691ced13462d18508823f0dec08f44cb8a1a1dfa260c59f0a0912562c084d2892704d455c442b8856214a072c0d501c9054e22f8152891b012c68040c381862b82092c18f024901fe11e807e85030a046f9409b81360e0439e409b81360e2c1cb8b028137026c651448b86a20f3a23cc28304190c5623f831509ae151407342d7852e0b5a239c58115ba39ec6608d0288a70ea46bc83a6888b13cc73344438336339a21ec1b1087611e221cc5250b922b920cfc56f033d10c628b85c4849f01f465c824e885b15b42b78a10885710ac218843c885710ac21a8441141910ae424842710950ec61d88443141e21742198a32883301341ad427184e21c5459b41c781b2071a199c2b10665103e3c2876287c307c43c2808287af306c5ed813715a50f561d686890a050efe2b78e00870f15ac69d436583e20cd62b886bb0b521a7431b8cc309250cae2b88afe862b108c00743038b3e2fba006c3db00190bee0c581b485ef04f45e442f58202041445542d185561252159c4bd0e2d068e1f381a28533013405a835a84e301e438a8bd104822f82134c0c700661c746b6426380f208f45a9425586660dba128c2831b9900ae015802f1a42122c1ad42498a920924081810710350926430810112a5091e09f8dad1a1a362a02bc22900ad08de075819502b508ce06a8045808a023a103c42b12f5081610282071566084c60c4207843a0844558420598262abc10b8c10840308046398c5504262c52100c4d115be088461b40e78686039a0f0c1ab0202091a0efc513055d07461ea83d303470ca41df419f820638020bbc177117604044a7417782060414445415582ee055422084451465065e03b805d050a2ee20abc07707ce38ea0aac177148205dc21d8a34813b027443b8865084621aa0a9c1a11c8104865d9812116de050454d4121827604d4541409d813a35cc42e409d887210b204dc73d071e2c22030c2491b360aca02bc50b1a29003e2018343081d001e0898ab4800b012401840038006299c0028b1f04c609bc134821316462c9c5908b1d164a0c443d34005800602740028b2704ca015c591400580060274007400380060f6c595800501520f7459983d9000e2cb458f832f0eb236a4598400787b62cac1ee8b330992026a001c00700062c7c007c645162e001405f80a714ce34641068d09163a08741108b23166203642618b1b165604840064003800e191458b8005017e299c029821716462c9406c8311163604dc0c580610bba1734007800319490186036806b0e99003e00280bf0152299c326806516520e5c1c28b2f1bd62caa003c645162e001405f80a914ce014c5938193001e2c8c06c8b1b026e018458f821b04262cc40038b1c80c3003c5918b2700af299c6998b1d006e00142f68645162e036458d8137032602fc02982211a7a09f459881e1164213043ce85d10655003e533821d042e003c58e81d7163d003e00280a714ce085c19a400b88f6081a003c0070bba178465285cd0c2e000c005864d00ca08145948385094e1aac5954007800a191458b80bf14ce01b40038b2102460e1c6708b290ba61932004c37919ad001600284cb000a17dc002800f14cd0016591819f166200140048b1f098617b2004cb23000a017c0cb805700120f741ec8b33165a09ec03b80bc80132c8c0308009164209a43ef8a6700a608cc5928b231b96123202bc1df16450026533821302a900160ef8b2b00c2065c0028b2d00122c8403a8d7f1af62c7c02b805b162e299c0a985c704de08020a9c18b0326055a004cb2b00c2054c0d18009163d068e0ef819700ba09dc7114153800a2cb4595815310c62c7a0a9c06114ce35b432e862303a209a42e38d891666123411682791ab1001659583db14ce1f7c0ef8053032e01dc6bd8b1f000a015c59082a51b1209e45998b27091a1e7430b86ca80af065c7428d7e800b077c0cb80771af62c7c59583db0fbe01845338053000a2ccc13d80bd004200245908d69046e16ac17b81a3164d00261ed8a670fbe014c5928311164e12343ce861708a500161ed8a67070a1f7c03080530012065c1388213163a2c9418d831116362c9c0c681531642015c3ce865f06d200143c9806484031e6459341df81760a9418b8b2482af055c593406180c229cc0cf8b3100c2362459981df163e12c459584a7040238445968a671642094465a8b2884a314041f08039071e1bf4613848f09f108061bc819f166201846c48b33073e0e7459483eb032e017c6bf8b21165e129c53a8197060611d423b81c7163501860ef8b1f094e067c5988a67040237441508b330176097c13c827509622cac3558b290072018427d8cfb14ce0e3c20c4061833e2cc45338379073e2cbc3ef83dd00ae09b40304201894e065c14c82f51656017c1f585390179) (ReplayFast.packedGroup 6 0xe1462542a389360a8a2c3cc2f16a208fc62b4585872e0e0456b457995b60e1463744bf8a4621ea12ac4bf04a9151605380b703810b266b181c0800700d40198002829b053416443458a8a0d122adc4ef1ccd15165f38a9c839301340e484188a630a142dc43a394ea0e8a252c50b0cc910e661984a4886b10e42c28434887310e441a8933183a26aa28dc0630a3510e6275850b087114b61cf83a115d231fc6d78c7c85eb1fb417a883e8913085c63d44398b4228ea069c1f103de237202ec0d300ba221a204c5710ab501fe2bc84388057030403f4027804e00aa006c0c900190b6628982d887c700b4204434f89120d3a16ac06b07c5079e16a81e68a5715c42d3451d8b4237e2287c4e50b91047e063811e88e713bc23943d58a1e0f5221cc4e50871098e144826284d30f14134402b803200aa067c0cf0f490e460a0839089cf169431844d9990e14f465444cf86820cfc42a42a782662fd212cc259054d124639389dc874b29d41d2414d829a0e0c1c68b02869f0d3c24e448d96e21b6c0fa840b03b911c62438e7b064e1332228c29f01b510b645781ab035e21d21a6c565142e127a1a3c107077d0cf60528470849f147412743138a5a14ac02f42b78806041c15b84108047008c50542bf92ee3a444ca429d969216e20f0c29703c10a5623f83e085170a2c1e283c316b90a2e64983c916bd057e233815e80bb034c5fe405b80b60b7402e419f8806067a008c0110c9909c6008848c82af00440ab402b802200aa002c0110009095e0088dfe845f00446224031802200c2102c0110699080e00885ea83f700446bf41bf802238f20dec0110fb905ce0088dee817b0044668405f802202f202ec05d00be016c170883d13f6144c21680211c1622a40818e5d13f1049e0d78eb881cf29c435c405f80be016c216898d05be008428986d30cf6182c073812706ca2042093c0210356040c0b98e5d128e169c48140e780421fbc45a8bef110d034e0838103102102ce1a1884680bf0b8402dc05b130a248c4128e07130d017650889450a2600841b2405b804227a428983651271008e1fc8a0e8043168449985a11426154c50c8bdf10a1003e0738545001d007e06c8a7280271edc09540118df606fc0098023003e045400882570042016c5508127037a1bdc05940118022034c22887788043008400980d303ea07ec2678011040601741738e8f0dee017c3e3871908a213d4093816c80bf034c010801303f607d417386f71d1e080c02f805d1602114427a8bbd174212b45e042038df606fe3bd84290f0104e61908346824f008c02d812106362a82087c403077d034e069825681670174059810f14fe0844540410f842608745cd40d381a61c8c01181bd057e1bec747820281a70afc3ca86fb02c2016c00f8013021e1d540908421171a1dea059c05d171e29f410b8b9081632e6c53c8a80814710a475e4023867a12446a18139004501467278baa8047008c0288ac90d323a14577405180a2085c742827080a33a9c011c6fb0166034c09c8d41004609c410b821d0f89008e05980d30272350402e805b00462a64020c041152d008e05980d3016204e41028d41014606fc0bf817502c21bec3ba805f00ba01440118ad115ae2a9453587c5052a0a2c035818f1b1a175c1ed85dc804702cc06980b1027208146a080a3037e05d40b0805f045e08445758aa7082e038c0c7805f15d6004409385f50be61c24300814f08aa008a117c0b301a604e46a08775052e2b02102c6fb0166016c3ea822f1a8208141088ea4845f050409d821316cd081602d8ea082730084117801303f6124414e833c81a708bc24886fb067a016c01080d30626179c36640d39d0a1bec02e805b040a2f5c0a1813901a62a52189cde5053b13d4161422f9d0a00443ba805f00b608bc14e829715323a64575429d845e3b043ba422f845e1bec00f829d062604cc3d9827117560b9c6d0431380ba016c2c3429d845e1dd414b86fb0276050c02d86d5178d08be37d87750166028c02d829d0e8a0a3c5eb822f15662f1c09d8c2484e31bec02e82710276310c1098c5c84e3017402d8bd304262f62117c0b1014606fc3a280b3053a1bec02d801300420c4c1708531045e13645a7813b04e11246010801309ce017405180b3053a1242273c05d0166028c15286fb0eea016c14b86d509ce3a3c5b646d58162028c17381be8d9b016c38d8a93026a29ea34cc05d043a084456d44d78d3218bc6618082892307d41854097812e019219ec6fb00b6007c009811502420cf455a44518892095a16cc47f09ae124213fc56905b23ac20f3c27f03cd0b2622882c916151b2e1a8849c8d5f16542ae84a0847708ec5a64539879200fc1bd832101f231e41a443e380d201bc5a1436b87c60daa1dcc3c107711406280853882ab145422e409d82aa0272355cc7f082e2f8a346c19b08f91a263448189031e2f12344cbf7178519762b881070d81193603a870a878f0f1c1e185028c8f327c6ee8c6a886b10d43238837084e20aa323c429088226ea21ac829134210d44d6426180da09842f046458a9236041b346238a260d92168c1f109ca0b4230bc5150d990d96272836482bb06840ae45f989e2340a2fbc68f1c71171e06385c68bcf1c6c09f85e5827229da2efc209041e09dc12e4437886e1c1c462810112ad))))) (q (q (q (ReplayFast.packedGroup 6 0x54460d81bf18b211743e58e7d0c0616d4631460383d2028405480a7183606fc62c87cb09aa00cc3e083210c06176c32f86590a5203e41a4853d0afa12d433987628c07028405480a7037e316423d8033017e1ac40408239047a058462b81c305ba38ca2dac3a10936016a22ec3c101122d4419ec3c918c60a261e28c7118cd05465a88ad300660f6c21087c1017e29940d4860f01b60cf42ed86030c2619a433882890a0a17342da8c6302a2100406183c1078a0ede60081b3876e319a0a8c06907b6016405f8a6308ea33a422a8619078a0f2c633845f180205940c481b302a21774175845c8c3302fc05283f3010215243e245b58a0a173c32b85cd0cb600cc1e484c70a520fcc09c8517021d022612a80d701aa2b4c62c833d0a66318c0248e7d044631ac1d0858501120a8a299c0d718b22b4c63283db017e02a40538ddf094e14f42998c6c867b306c3db8ad284ab02a412a8c6b067a2d4406b84c58a7e316219ec0a904aa31ac3818c6307921f6462c80d915a6186429d8c6d067a38c42da8cc4867b318c1e4807918d61f0405f84c50ea2319c1e883d9080211d419e86eb09d6267a30ccc1b0ce219bc2e885d90c321eba3ecc0a90f9609561cf82551b791f5e6ab8bda8c1f06a43e080a50ba2183a3eac53d18d918663e080a50a0a18641eb47cb8abe2b4a133c7c1017e10041e283c316a2318c06b8c5904ce1f2a3e7ce1d18011f2e29f8c6d013231aa3e3c239048208f46178df318ad1f0605483790f8231a41c5838118c6369c63247c5973a1f0e0758c668f8312b405487bb1bd6318a3ddc38f15a5047624d8d6a81d705840b28c0101d60472140c28118ad1ede1eb813d1a6a2e72307c60f0a091ece6008e1d17b51ebe1f98b9c8c1f0f5c09e82d38c322e72065c60f019611dc169440b8db62dc420547ab8456327a3d3c593076217aa366c581089d08062c0859480bb017442488b3020225120e5c20103960c2a216c42d0d991076212841c8f4b14843ccc43513bd1e560d5852b18811a4628b86908a3b15c42d0851d0aae33623bcc0c91a21161624d83568ac71de445240fb8ac6159407d42ff97e6164c5f8402985fe0e0c1cc8ab6802b005401483588af316142bc47938f263adc48d479383e225823c6cdf71bf50d1e28b83468ecf145c6da44cd8ece34b2142c48709de16042668d0701760a141b78adc83971dcc0e545f7820a10ec2fb828f8c5e19d415a85591841092e147824a8f0b142c28e47818ae239422f9c291049707b41258d9b1d190c061808dc880070e1400145ad852e16b22f3c5e7072e0e0456245ad852223f221bc59f086e2972001c00300c90bfe2f98aba843724b449389290b5a203a10cc21b05fe2c2c10c8ad685ff088c17f421b99122bac10d8c5a81a7034c4a081ed11f910b6457842d035a281a3bac2b30ee91b9648481ed12a1076617081d88c03144c30042d985b22b92348c1ed09cd16b621184030c2216b436f86e50cea1a446e08e5c8eff084c57b477b83d2139a3bcc10713591b062b886c08e3712ec71b46bf87b20f0c36841dd9b4a07722f2c291052e200a249c1410d7e04ec5b4413f95421c6c2f28493027e2a4a2f2c71b0bca29ea3bac25119f51dce05d8d6e854f05b41538773026a050454c8219152d1dce0288adb04322bba153c2a7026a0504551425d84fa17b412e464d802e19323b6c27919f51dae23c871719f51d86029805915ed0b2e2b882ca8ebb3a5467f8cfa891710941a343a5961e122c1a883a48eab145c26f85250ea91d6628b87559c9636d2104c56f0ae225120cec2091b4a0672018c03107a51d36485810711051d260f88e248e8b07c447146d583e207bc470456d83de07c440042d999660b62270c56d09c1171636f8ae48a1b31ec623821d15e513862e28c3f0da90e1e0758e72855f00bc55641df89c2077c1c3850d055d0e1e0ef850d0b420e1a0efc1df12651d0e1a18412899f167c2e240b3899e02ca073c10501cd10b6182842c85a3144c168417782c205da259c10709651cf6158885e8813100c204472f97322eb410e8a8e870f343c1c344f189e234e215fc207057e0d8c248472796ae311a0f1cda503c51c6614b87188e47137c5254259808e096228ac51514511c7617c8e968e330a4448043d58906052c1ea4715922201f451347098a2e21a2349c685195d180634985c4803300640464453942a114a268c3ad09a114c61048e950a6107fe2f181ff0b7117d62fa8600896b11fc25a43a387460f3a371c6e30e1206c446a470b9d5e2a3a384c8450dc622c236cc429033d18c636c87fc8ad715ac3188a8e81672124059884e8e0f145c289880a8dfb20ac4148833104e20c418a882e8df702ec5a54207840e26f22e5c59f0b951bde2918a3c8dc706b40d58a088db321dc0d788448dab15b45b046cd885a210a153cbc1054e2c4a34cc07d1cfd17ce1c28c2a8ad715ac09e813716e50e5634c83950be5084653e821114fd1a662f9838b072e2c1a326c02d06b517ce2f9838d071e2c4a318c6e31545180642383f9109917d61fe83f710ad12b62fa8ad2895731a409d8bda895312a425584ad193512a663284a918d917d61c28c648be7329c1cc8b048bd72f3c7568ac9042e310a2f3cac9070a3142264c4c91c6d01462f3821700a1179e5d0813317b9172624d809a8b4f) (ReplayFast.packedGroup 6 0x346708c1b024a08dc60040759a6a2f6a02accd718cd00fe62f83c306463a742e7403d84662d42012cc910a09007e2938c6c8027004c0128c1b003e36545ce401f804a306c56981330095004e5a880251836004c0ca8c01007e2f6c5698133173a038c0cc8c61007a02ac0428055018e044c0b081b91442007c62b4013807e004c2558ad2802700f40128c1b002611ec0e340138026318c01f8bdb15a604cc5ce804d05ca0462039c53b18d900fe0128d99183500f60128c1b15a600f40128c1b007e012e6cc8bda807f00fc0b0801318c62b4c0998b9d0a6a012c62c80990fa9012e1d08ad316a23194039841909f20ca4253826918cd00fe0098c6315a6316429e853f18da31ac04c84ad007e0e840258bdb02662e740e48073893639f2025c3a103aa01745ce403f95a631a42558141173a03a46c1403d98d212ac0a08d571739004e3dd8b5107920ce40128c1b002600fc0568dcf007a350201fc02518362b4c0298dcf007e009460d8239098e175c630808500e609cc025407398c2031c0348072807f009460d8dcf18c202145698053018e01a4002803f02c208d42eb82a104be01ce2ee819303221eca01fc0251836373c630808515a6014c1e480c700d2001401f866f0cda199c150825f04ea09ec2ee8c5718da064c0c8850117b630040788c66807f1b4423a82c8807b3184039807500ee0b746008c5707a20b1c3d0401395a62d4462c803d0cb22b4c62c8b51002600f61e485db0d6200f429e8239047a30bc1408c6c8027316456983c9007e009460d865f0abe088c73e8013173a032c6328d5709560e7c29e871b18d9032e19083db06d204e429483490afa396c352853d0969004e0128c1b028204cc6348bdb019631941cf80131aaa00b407a8cdd06e5032e1908349091e17046aa40bf9aaa2f6a050c5fb028d02161ee804b845e31b2012cad303521eda009c0f31aa9001601287c1017e012c60d80cb000a318c569801318be00e42e685cf0ba617fc2ec861501aa30040428235143e06d45a8847501ae33a462c8455060e053c63080e3014102160678b510096306c06a8c0102c62e7401280ed010a365a06ac00518c6004c5698c5f0b9a194c0428025014a03dc0ad87d10365033e0028c630096004c5698c5f0b9a194c0428c1b004a02940b280eb1802319c07b815b08aa0d82042c085180205840028c63004a012c60d80cb0f8202fc569801318be00e43ed85cd0ba6287c5a885ff0c2a035c0da8c5908ea0c1c6748c6108aa04a40a780e317b502160b0800518c600940258c1b019615942b08567017e029c569801300a6317c3ed85d116a2035c2998085010e316413f87f718ae319c1ec8260800b001456940cb831a062c63080a182522f6a002c04b183602a40528053002602845ed818b000a31a423b800d18ca0c9c1b7839d01aa17342e985d50c2a192435380cf18ce032c075c16901d5033e05f806f07b2099c2ee400d882e0032002c04b183602845ed818b0026014c01280bf0e0631941ed815101ae012462c811f0ba2098462b81e5019e01bc0358c67180203dc00240cf804a012c60d870318ca054406b8c5900a602845ed818b07b602fc0098049023e17441308c57019e079c630411f804a39f406a81db1c3d033e0258c1b0e0631940a880d718b20f6c00980530f82033c2e68e7d0b6a0352050c025014a03cc0954013809600942b28561014a004c1eb404b804a15942b080a9014a2b4c0258c630142004c2558d9108f6113422583a10dd502860258c63014202a405381bf18b202940b98b5115a6047c1e08288823f1f041b8404b814202a405381bf18b202940b98b5115a600942b085670f8202fc1e481431802047c3ed86f302ce08e41208b9d185e03b402582711ace0c7c2478590823f050c60080a5014e02a40b98b5115a602840df8c59004a15942b0801317b612ac099818f173a14f4636841b18c2099408f8239048208f46178c5703b233ba08fc0530a7a31b40128561014a15940098bdb0066047c2e38c6518ce29d425d855e8287029405380a902e62d441e480a1037e316456987c102861ac437985d704aa194c23d8ce902a606ce22a81b284ab38742554143804a15942b08567014e08e411e814283670d84633414384fe315a06acad30f821414065cb5101ae14d2044c477028635dc136402583662d4406b8c590faa095463283db03662d440448c6915a6035460d80d718b21f04012826d0002032c28c8c608197050c029818d019e032a012c1b316a202246348ad301aa306c0a1847701ae316405f85d30c2a14640128c6084ab095463181b316a2035c62c80a9064e0dbc1ce87ca84ab02246348ad303662d4406a8c1b028611dc06b8c59067214cc62f85d50c9214f435f8c6d18ce0cbc66b8dbf09760ea20d9cad3011231a405282d304aa028405480a70366306c0df8c5915a61f043e386f286e31bcc11c8241047a30bc62b804f06e2126c3e5433d87b2319a169c4ab02820b4a12ac3c1067906ce5698033011231a43e0847704da050c2e785d30baa176430a86490186300412a8c6307e60f041e281b287e71f0405f80a507e602042008b9d07b21f0a12acad3011231a401987c104da175432485cf0bb211dc05283c9046a1afc1f987c481d703ac5ce408981122d4412a8c650f8202a405380a115a6)) (q (ReplayFast.packedGroup 6 0x45ce800b1836005c60081630312038403583e7004a0f040018c6300ee004c0028a6314ca1e3c170802b04be017c0d38c6104e609ac2f18c6c80570dec1ed832100b2034402185dd0bc2344c2f486550cbe04241a480f903d6180200bc17d000a117c3e8815d002e0b7c046402587ce002c60d8001173a01140128c6508de1fdc22a8c0105ee2b4a012cad307b6000c631832100b201140058c1b01a200045ce80430756004c5318a6518be377c2e6865b0bfe14a42be802508ea054c600806b01c206240b186c9029e36742dd8caf080e0aac24286bc804b004c0018c6318be174c30a83db00b2002c60d80d100ee00045ce80050156017c12f80251802117c1dd402580d606240b187788017000c631802500ee004c0028ad3019a002c0158c6507ca335c1cf8c6b1b322f6c019805f030e0e4a019c01300ee00940158c6507ca335c1cf8d9917b6000c6318ad318be174405b8ad3019a014c002803318c2064c04c808503f61e7462b403398d60a1c039402b80960f6c01280130006318c5698c5f0ba20334029800508f6054c0ab8c0104be01ac0c785e0801700045ce80dd01be02fa001c02500022e740158b51000605a40b38c1b00163002015c02b004a383c1d08c6b07d201ca015c3cd19f900960008b9d004a3004070802b16a231a40028033079a318c01d808b15a603341c881631836066c07e403b800200ac5a88033079a318c0028b9d004a300407083c1007602340b0801318d2362c2f785d3010100ee0008b9d18d21034021838b0026011c5698c2f18be173c32b861b069607c408640338066006c6cf403398e2318c1f38001173a009460080e100562d446348013000a023c0b08d8b0bd217fc0198c1b07760f8c22a814f031e02fa019c001173a31a40128c0101c206241234025804a31a40158b5107ce117c7378c6300022e740098e1d17b6037c6c585e90cb60df43a58c64805700045ce802b1802059c001402b800600960b0845f0fa200b466a400d80022e74004c169000700045ce80c3004a00045ce803b0026000c634802b06520024569800d0d8a0f0411c80750066013c1ae835909360e9a03ac001173a00ec009800318d200ac0048ad3015a0032019c23900f2001473e8e350b0d00261c0800918c900ae0018c6900022e7401d801318ce0f1456983970019000e0128001173a00ec0098ad30006319c1e280750019000e5698421004a031c0008b9d007601e400980c118ca12b4001800d0b9a173c2ff861b021600cc60d83f90002004c06380790182319400185d50c920f6c194807708f602240a9802a8067004c0008b9d007600341e58025067200cc23a8153181e13ec6004025804a318a02ac0550895030e06f80e10f6500ae22a802b180103061cd8cd6805700045ce816701c217342e785ff0bb2053c0008b9d02ce00140c88c6107ce080c0de802a80ab01541938db915a603340008b9d006a004c1bc839d00ca31ac2e986150182007600e80050a7e14ec62c81b718d9030623a80ab80022e7400981a5033606845ed8c1b1802058c17d405588ea00045ce801318c60154055818715a6317c06685d30c2a11ec0d08c1b1802058c0da40ab80aa11ec05540ad87822e52055cc6308ea00045ce8013183603445698c5f013e174c6338615025e2f6c17d81630e96300204fcc5f1ac21afa02acc6308ea004c5698c5f00aa17541d486490d7e319c19783e514ea12ec63683dd07721b4204cc4c518d502261f383bd1cde0f045a880c70801000600081128103317c569404d88aa33b2000c00103062d4201cc3c1079a0cf420040018002058423a803918c62b4c0268c1b010200ca015cc5700563162040c47d00eb1c0c256404d82c205d460087d7007a2b4c06080130bae1734714850518ce01161bc8cd7095900f600985f11a2d00e60b0802580261f6c569400d8a0a03046e940018072318c0268d5117b60004634804508ee306c04c8379002601d4632841715a60034062845519c20494600845f18ce191401283c1007901d6022800118d211dc60d83eb1b1e333404e4045802620ba019c0d1002600cc28285cf0ba6176430a80811c52030c1e083b68073001401c8c1b03362b4c05681c0807301d4569818b000231a423b80d101320de400980050072317c04485d30baa0c1430a864905f6058402286d107ba0a5c6368d8918b100060658ad30002044a022c00507820f240228b508003004c0008c63183602641bc81610fb62d440bd8c0100d6062405540019836033c00081d517b5000604c839b18ca0f6c3b08ad3074203441bc80130316113437580d50ba614140328b51000214d410a809f04be34fa06ac46b08aa062c0b086051d660e1c60040cf81320e6c63283db0ec20e840268c1b01a20de4002811114aa037407780e918021a24035844d0dd611ac22a80cf0c0a053c0b28b511bd20f3423040cf95a6004c2e9809f04be14145a885351a7e0852065c09906f200140658c631b262b4c066801302c205fc0ba8b51180200cc28285cd0b9e17fc2ec80811c520f046338e7303aa03745ed818f1942053a065cad3022602b6009816102fe1f6c5a840ab81a2004c0028ad300a600e462f8a1f0b9a174c1828615036a0fd42ee825f051a0a9462c409988960ec463440558026317c2ea86490d7e0152006c013018a) (q (ReplayFast.packedGroup 6 0xb8c1b182e509460cb436d8373176103de2ce80f301da149407284d50b32157425181e901f203da07ec3fd136503e660b876681e703b4292859f0ae2167426a80f905c603ca07cc0ed01ca0b8c75a840e81ef0b8c47740f38eb223ca076ccc901e627341fe859d199203b427a898e81db03b4072859d09aa332466689dd13aa07c42cf851309c103d6665859c81e703cc28b8cc905c623d2079ccf901da16746648ccd01e613d44d489dd136e167c20188a10916263a079ccc9199a27742cf80ed01ca167426a80f303e21382079ccc913a903c6148869881df0d0c70c874281db332449840eb820e04143f940e98206203a072c2e501d2039408381050fd5039617280e51131038e4d2807f01c6269a074c0e5199233344428937126233e4292821a81cb00dc4078037020e20a2071c4f507fa2612042c2e311e624bc28b808481c30fe44cd40b183da243a020c0b10926038409a8040816302c4542821081c3124c75040df84f61db206ec4f50dd5003e23f800e81ab0d0420a40918b0234ba013c44909ea0aec2ce401f890e13bc38e801f094202440138d1881a7168425240d18a1615d2059c72b06f20cfc1a080b3116e04044a440cf8aba1b2a066c52f04b9032e231815e819303cc09640c78a2e37f2062c04f0545030e083840508b103061208243197d02ae2778d38803f13bc142834f003d023e4ca898d011e13544c6857101560304277898f0a4a030c47582e312ee0a5c4c8850b0d6e1ba2061c8970042145c0f6865d13090306055889709aa264c69886c30c5e19d406081e908720ce452789848183225c15c81071309023e04780bf886a264a047c8250042023c0558897020202f617188eb015b15c421881ed0ffd02ae17382e111d625a42f98990811f265415d855b131e149426f808e813f150c2d740998b4e2b0a04bcd65025d02462c084ef08e21282047c6eb0f550236289851481170e3c5dd4075927625bc03a408987c2153c311408597be154c5f7408195d2164c578407980c607c414b822509ae187203bc105134901d64f889a517be20ea039c0e7134901c638a88c880cb203447281051215016614b811680ab13bc1004047890e340c023848c80a701741248363102901360988a9e809721c451c843f1439011e3f1849e808b109464b404389122bca01fc4a90c8d00662b68018807b0fe44cb403b8af6100c211859f0ade2ddc08786d30b9616c40c680d10d060f7413986f9083d00e61c68a86806f040c0808926806b277429089e080672bf410b8c8480571a6c57e401d89ca0072012c59f0c45007e5458d0508e6013c6ae401d8a260a5c31183090a9e020a00bc51303e20d942a98a2280270e7465a400d8026077c14f85ad001a005c0fb82c3187a308c00c8ae9027605045f18d57174d006640581ed1031005e00b84fd06f213dc00685ad00260a7c15e84a703ee30f4574803704da084c2e680010cb612f42618c8518fe00741b540178b5a005c14f8018803b109c372400d8b5a005c14f800d09ee006615e8c82801b16b400980170b1a1b1c328800d01a60c3414f84a70586320c64084fd07420e7c63e8c7f15d214e41ed8b590a5a04f409b8ba70dba2f8a006c5ad03ee0a7c006401789d6004e14f871903ee1e4c006c2bd187900265048a4d123227d4125895e800b10d438c4003861639f427987a68003001460d800118c6003400b839d18d6066c00e4001801231a400b837900022e7456980350006319c009840d007d002600b837915a600340018c6700260e7c1cd8c6b18c603341e183230011005e0018c670032318c1918001173a2b4c01a8013071e317c00b85ce80330034193836f07d600360028c1b1b32002e5ed8c650006319c0008b9d00262b4c01a800b095a00341b3400b95a6002c5ed8c65082e31a42568005183611ec0cd8001173a00d40018c6718ca0c941ef8013019a01942e6865b0ca63aac2a483b30a4211547028c6c8017002c5ed400d8cc2198c67085d5012e2f2a005c3c10006319c0028c1b078a0f0c5a88c6300920394600800b019a2b4a005c001173a004c56984ad006a019401e85cc800b000c63383d9001600640128c6d001a31840c6800b18d2000c633806f00022e740028ad3006a0324136801f0ba609ac30a801108ee02aa00fc053003d00960058019001a3184139818d001631a40018c6700de00045ce8ad300a600d4064801f9a1609b2006c00b18d2000c6338001173a004c002800d01a211dc5a88071017a31b45698035013e0e5c1368c630b9a175429e80490c42192462c80390122390c12c823918ae30bc0e7822c803331a41bc838b0702318c6dd8c648017002c256801300022e745698035019201942e685f100322f6c06f818b024500660068b51001631940098001173a2b4c01a80c900ca17340d2801903121f3a00cc0710006319c1ef83250cb60da402c806f000a177412f805f07de007a00bc65707860d24247805a8017000c63380130e06318c19180d1078601541bc839f15a631ac004c4e50b21000e0008b9d0016306c001800916a1000e0018c650016306c0008b9d19ae1d2c1bc8c0115a6013417b40038016306c01283c100022e740018c630026298c5328017180201ac070818902c600ac01983e700ee001412f805f034e3184135826518b2094c00c82308067) (ReplayFast.packedGroup 6 0x19043058dfb0edd0246020809080cf019c0b786070c721c3404bc76502de183434a876908462faa033c011011a01ac03480670e51021e3c6870c80cf1d7c38686410c1637ec3da404185be019c037806d1c061ab43218087011a0102043c06f00da380c356864300d638243b84067811a0b7c008806b00d201b439a87ad0f7a3824320860b0dde24ca008c797011a0044170806705ce025c3b882e700da1cfc035809b0af618ec043409b8f720b9c39f82ed00d601b4166863f0c5201a4063409780d201b43df87530f62025c3b740678192026c1f382e70afe01ac03680e101c633ec0338c04810f2aac3af40678e7a147c035806d14be134c03380e508d2367c0c0808717f2017c189819704f61e4453a8bff1806301c18384af0f0a1ef2072ce3f05623352071c06b00da0324173809b01c2134c2db8c0b034e0f9c2bf806708da038c19b808700be09e429e8c0281c71d442b4806d00d6302c158825117fe12543c88a750962301a070c57f03fd03260a9809b85ce15fc035806f00da026c0ff8c0881370b9c0be857f00de01a403681ff16a90246386876e80831e6c386875e80230b9c04680411baa1124170879100d601a4036847d0d1a06ec0c08179167a0b540088711168a2cec2588a7516810106020875f0e760b843ad80e10ec90106170809b01220414020879f087e0322048c2e101210326064875f0e761d6c070c5a50ade033e034806d018e145c65c40c980de01a4036809b020a1a1c02087a90e821e6c23187b1018e189c3518e030f59026e034806d0e0a1bd437f80978e1a18fc31480c6812301ac036874715561e8a046c7970efa000c210808d05ca1c92046c0850c1233d433b808d020e2942046c80f1cc61da2042c06b00d237ec0748170808318f4386403d8c1219dc70b8782806b203c69688208047170c5c240198dc618c2007c2e71955000e00785810b2a000c25c84c3006a0acc1798019012e024402a83570762026c412898d019204fc18d802309b20d0c4c14003801e015400182e303ed000e61c8035012e003c001831b0122006417980e2801f025c00c80e50082003c27a803d010a269441781051316033c05a8ded01e50216020800f09ea0064691403d925a0ff4491400f807a249c497803d01ca006404b804109aa003c4928315126100f60728019012e010426a80e1010a00f4289808c807b039404b80190082135401e800e810b006404b86fd134e021407240e181ca006404b804109aa003c0708019012e1bf40728019008213544d4851303e2100c08280ef133902365cf869f0cf61ae437e400f925a269400780f70df9003e046800f0d7219e434e80f9148e28ac0f8834306d903e65cf89ca801f21cc42b800f10e9010600c804108a60d5c1ca805a8083114c2ca855d0032020c41280410a5e12746788e73025a03e2020c0350032020c41286af19e23484739812d0416010207cc035027e0c6c15340f380aa0dcc04d40cf80c610cc54640c5841a02ec68e4019806a30e400c880f05e60c6409f40518e0207bc3954019806a014400c4097806a014618c847c80330b8c00c8051019e07da028c01901220b8c17282f300a2039475a80c501ee00dc079882e80a313d4706401985c60b9417983b100a2006404b80c5806e2e5a04bc1ed0e022eac10e8a8c80330bcc17282e300a200d41d8831b018a135404b84ef1aca04bc09f870700322e5c53083350e55025e17982e3006a0ec417280510bda025c02088251aea0dd42f3857903da084c3808a8c818b00d418d85950b02031404b813e818b020c4124051806a1b6c0fb8b7100aa04b41b98051063604fc41285c90105014636d81f700aa0dcc2978b71025a03e4062805081f308640b682a700a503266fa80c90ad101461d8809b104a01740288a8c81ef10a421789a481eb044c69b82e716e103ce2178831081e20ca076c5450419039617280f301ca26e424083e101da20aa072c0e50b02165427789b481e70b9408980f301ca16042ca84f3130e203c031894d1cd62a32079c2e5111203cc40740e581ca24a2079c1031299039617280e5105626dc4da889b08fe04041f040e581ca13d42ca855d093e20ac01a852f05ca039408984f501e60c6c6cc82a681e70b940898c39027d033e27a80cf0b29010609f831b008100de75f80371132041444240e590560b9407280ed9252040444d40e5930e018c1728113151a10fc4d04041808217aa071c13f0be902c60f880b08107074c65a8394808b167c3aa4035806a03b42ce8ccd125224dc022892f09ea248c57286e10d0210744934045806a333449b80ed0a4a16642b9850f15c900d601a80ed01ca167402284f501e62b9436f862f1a5a0b744b84045806a020c19c80ed05b203940768083199232d40228ccd011e00d42ce84d519f2149408982e307fe23bc0f680f8808b03d42478cc9010632d401a80ed0b3a038c6668045011d038e07e8986808b0d8c02280e2806b167466689bd0212123c27a808f01ee03b466689bd0b3a13d4247808f06c6332401a4109999a2764079c0ed01ca0a52041c0ed199a03cc4de810913b211fc041869f0cf626bc35c88388213333407989bd01da33242ce848f09ea023c1b1803501ef10944d74035992e38dc01a8c9c81e703b407285990aba33242ce8ccd01e6123c27a808f01ee)))) (q (q (ReplayFast.packedGroup 6 0xf3c66b80e0808f15fc067844905ca0b840238049030605f402988d106b5014e01d80cf1cca00a438180df08c615fc61c84730212014c15d81031cf9014e07d8256808f118c1da403b9cca1194233846300be3a7c732846708ca017c023803b019e164c2328449004200a40fb80531b7a37ac66b83d101ae0152029c1f70226026402886968077011c06781130892008401481f700721c0c07e872b00a213a4034403983ee044c01c872b00a213a4565838f189d0076089801d0b4603f401d82490e02203c40984dd02220bd2023c05300ba1bac1aa802908c615fc023819d091a022e185829d06220a7a02ec0cf0e06044c23d844908c615fc277849b187206740054053819e11240108a8b1b7a0382027c571143500c623181a10dda032a014c0cf089200a46de84651b4e2a2c04584490052119402e402988f60b9c045825b0116118c2bf81dd0892008401480e10062007c07b40298116118c2bf81dd0892008401480e100630d5c027864d006100a6089808b08920084210823901c2126c375802901fa092426e8c390ad6014c17f8de116c5022e231808d011602a406b81d1019e1124046808b01ae036414d80a9014a02446d38cd706de370c01680b505ce118c0ad8db10b26043a048c0cf08920084046808b01ae036414d80a501c20d5c6908cf11ce6341417385df0256002c07e824903961484451400b8042164c34b80990016001c029877e8117023406f82e3054900e604583990071022e0458a8e811b033c2bf82df05c639542c987751cf901e62c98e7c80ab164c2618e7c809b118c00e404b8b420132013c3450041007649589a3003a07b44168105057218d433d8e48803b23c4173801c804b0fdc010401d905a00740128c1d1345007600e80250aee222c4a781ab0882162a00ec01d00960234012859f01a2280a012c9c712560074064804b0042009401389c0804b012c012808c80970154048807902ee01541bc801d013628140258a3903560462026c50b0099026e22380bc80f3015444588cf088e026c2a588ba80ab040402a88cd023e0de446384331b7a0d8c64b84dd00c6035202ac01d020222b408f80f300aa232c27180788203044c0798101023e00740318a8d087e25e40d581e11d7227b4325862f05720b7c0f68906823f018c079809b02262a0c2768593151d046604385fb186103ce4ac801d127e222c0d58063129e03cc6958e6281e7253c0bb843f028d032644e801d125625f44df8571024e192c06989c4817f1084026409b8202041445d401d803a026a05ec89d171a268a00ec9b1134600742018003084202f42cf82e305ba03243fa8347101102f62cf888b101e253c4ac86d90a2e0b8c4704097853e1c6415e8b58811f0e2c010405d855e0dba02dc1b1010e3aea010c05b0042023c311892280b702fc02d857f00ba2a2c23986b309de0fb4238405d931e248c02e899101e6023a02ec05d017e008410480bd12ee23ac28b83890cca0ba435a8cfb0a3e025a088c517197502f6412805d017e38ac26f892312ee26142fb898b05ce044444b405d80420b9402e80bd1245045e27284ca81fb1c2c1c180fc8223041461c81610356044c23d8b8b0b262ad2059c113189202cc5c9406d935624cc45189cf137207c4036410f8e620a2c00387f0821b10d449a410b886a26b2084c1e30a610386070814c810b2d4c042823b16b1040e5b881dd08162dea07eca8907322efa07cc57d0811023e047892281ef13bc2c08e5481e7136c3a4404d99b215641df403b8ad600a41cc8383009a2a22008c011007503c60088d1081df00442df40e9981a31d41638c7a81cb0a0c13b831c81c707b407840e18b260d1206acb090b262c2a00ec82d01aa00744e040d59392000c0468379003e36f44e189b109da018c1b18b0b0b262bda00ec9a301aa038400e89c881c3035414b89c901aa0234271851312660c2444640d581ca03844d186d50a2602342718341092e1a8430f80d511c2146c40740d5811a000c21086d501aa20b2070c0e50daa144c04684e313fe24fc1a080e105c2038a072c92b011a268c0f882e3108210fc06a40e385a22792070c4b31159033e0018e2a8193381c4b6408d9392023404dc435138d025e26f8766812310d44ae408d925626242bf808d060a007404b8091146d025e00e8097060a17dc04d8cb71489026e2bf83050121025e182857f003a21bc048c4f51ca9023641689b11346381c4be82dd12d902060408aee810f0414147408596a6098c11f8c3c80df10d441b406d8f120ae2035c43513b501a6565838518a5019e2d2862280c3235c29188d880470b0408981c30032008a020c56f0b5100f612683c50cd5004621a8011011a1dda008c03d00821cec0208011007a01ac03486f5035604040b5860b0c9e3ae2020c04103da1d5a020c7570ae20a4c034806d00c2154c067401180221c9201ec06b00de0104303868500ce00f43c340418022010439240679be2116c20387cc808302143be403d808200f43b7803d00220234231871f0ebe025c496403d807a019c02082df0f6100f6231878b010e02343bb877d02de041c01e4087811a004439480410e72118c399872d0bee1bc2033c0110b4a019c38f85710e1a190c2d480110a161cd2033c06700d601a40488463125a021c4d24091808201ac03487d30122) (ReplayFast.packedGroup 6 0x6402685a3001201bc01182df00aa25ec03481390f29008e007814100320134004806f0046049c026803b81860152011c09b12f21624024400f801201bc00781308033002403780470032003e170800f0076049a00cc009024a01bc02381050876008c16e8113038600642268b8880470024093806f008e00ec09c82e30045011e098800982160024037810500961e62004c06f08420274215842908fa06a402380090a26055c0a94047809a168c2b880470e1e026c16f80ad01ad011e02685a302ea05044bc82e70b52305406b4009821e0fe400482e30012013c3cc804702a62c4403e8057009a0eb42d286170d0a04ea02bc07d022e040a023c07d008e0b9c02b810301de1c3a02bc2e700fa1e64023805700d604343bd85f90049015e02683ad00fa1694023852106a61aa436786bb00ba151c1ea404f80fa011c49684e703d2013c26a805702a6340c0a34057925a019c03e404f925a011c03e84e70b4a04643cc862303d203ec2d28153004a013c2fc8190801301f41628057001201f4023805f01260194387409380be01343cc807d045215c42d280470d9e1e0416782cb0b5218a4354864b05d218dc0498cbd0a0e03cc07e83af05d6031c6a381f30dad017e06f804d0f32040c1d6807d058a053c02f85a5152219ac1c482e90125015e3cc807d00ae24b42f980d48127147c29081870b71015e03e8799008e0134049822900ae040c172805d0296134202bc07d045205d402682c51a5a133431982e90d52015c0358de30a3e32f40c2409382ea013403e804700be04240aa8d2d075a18cc31686a90d0a140c2aa845680fb02ac052810f05ba0b8414f82bd001a0094049807d012d024e0498e69012a029c278820d1cf902ae0238799019e02ac09480db0ae2168402683ad0c2e1a8c1a9806b01b6188c0a980250bf20b9c0f4808b0cba026a094c3f900e9033e0238799031e1684170804d019e04342b886d30cf605440858e1702510646290806a831f1e64023810f075a04342b885a10da61a2c09dc13b08ad03a614f85e501d22082099cac317aa04cc5c94021804205a457d417982f22eba0c6c50b0f3105de0bb80ac81df044408380ee82ef05dc059407d80fa014a0c5c1ed012106260af8af682bb19446944155809a147c0aa81750f4a01ac6f182e90f320eb415584cd056a08a4316869300d1055602683c10a3e15c41628799075a148403585831bc607fc0ae82e9053e00140aa8c77045203420c3c58300d5061608481030be602aa0bfc213172505ee26080b280fb024403e810e82c7058c5da4179950605ac5d8416382c62ebc65a8021176105de04c810700f105d6172803682bb0f9c0ae417381b207b406b4171889e1b342cb4021870600820b7c381004105ae1bf802082d30e140104167871e00820b2c3990041018e031802082c70e34010416187fa00820afc3970041057622a83ba82b7044c21b415786a22c3c1d140838106008200ac1af0029054e21a89d6812f10d404b4023886a008a030c43500c101c621a807080cb10d40324019886a0062004c4350011054621a8562829f10d44b1414d886a1d320a3c4350e45050e21a86f6828310d42e1413f886a1c4a09ec4351d1504ee21a8c28827310d46554137886a1cda09ac4350e9d04c621a8a34825310d44dd4127886a27ca092c4351481048e21a895a823f10d44f34119886a2822088c4351449043e21a899e821310d44824103886a252a080c435144d03f621a89fc81f710d451640f3886a1f22077c4351171038621a888281bf10d44a140db886a24f206cc43512a9035e21a890a81ab10d448c40d1886a2402067c43513a1032e21a8a30819310d44fb40c1886a290a05ec43513c502ce21a8a3c815710d44f540a5886a25d204dc43513dd026621a8964812310d447c408d886a22c2045c435114d01e621a88d880d310d4488405f886a239202ec4351121015621a88c880a710d44524049886a230a023c435145d00ee082870e801f10d40074039886a2474291891e806310d418189e2805f0a4414b88fe805303bc312401f89da008200ec4490005005600a852b197d00561228ae70c12182c67a864f05720304186400b819e1124010800b01c200540678449005236e4017801b066200742bf81f50616132445e8cfa803b033c2248db9003600bc6de80150052164c27784c303f239f200ac00b019e112401080e1038a037c233846500be035c00580cf08f61124010802901c236f46dc802f005a006c05a8031030a005401c81f5015500560678449001600840708db9016a36f401d80290b2613bc56381f700a202ca005c0290076002c72380a70029002e005803b019e112474d8cf108f600c40c24015819e00ec22483571a42005423d846508ce00a42bf805f003a0a7c06d80491bae03dc0fa875d00f20d3200ec2e50017033c224803b19e204b474d83570e0611ec0148463003a029c00f80470db6002a023ce6908a1007e0538e6906ae3a6c6e280db053e002e2bf801f033a002c04586ea803b033c224803b002a1194233805f019e11ec01d8449005233c423187030afe04b469080df003a1c7417c82dd063a1d742c988d11b8a0c2a00ec3571d3600842bf8473021200742c2800a807700a401d80a7008e014c0e683d300a6118c0d14047808e014e06784490042)) (q (ReplayFast.packedGroup 6 0x349c006c013008a00cc036800d00f6368c01c80010cfe01dc1bb802b001e26dc10b86aa801b01e40098045006601b4006803f06ee00b400d806500920abc08a81210e4e0b7c03840778a6a39f402482ae807f0fac006c033008a004c16f800100d201b40068075007e012403f8076801b2fa45718c8b001a323203cc045011d00ce0228079013611e429780c50e2e33dc16f809d0066026204ecc7f1896087457b403380d201b4019850d0a4a01d2019c06d191e00cc5f6409b8112022c2844079808a0332034c06500260124036806913ba24dc00b89d880270194009804580be0112019c41700f100ae0008033005612c473c406980a601a2041c013010502665bf808f80da08aa009c08f0132004c0c48c96811f026c047815f15e9026e64a816715f102660b7816915f1002e7368d368007000c074400580160012017c003005d025e00182be812b000c2164093800a000c07b409181ba0012040c0810009023600185ac8117000c3b940898006351203ec55b000901ee00186fa80f3000c10340778006144203ac003092101c600184fe80df000c390406d999a0012035c6eb000901a62cd800480cf112400240658b3a0012030c58f0009017e2c0800480bb000c4bc405980060bf202bc0030549015600181c280a713cc00240518006208a027c00312410136001829e809313d400240478b2e0012022c599000900ee00189668073000c18040358ed60012011c0030575007e001897a803b39cc14c80050b1e1264736400385ca008c002801d02ea000c01a859305e6007c01c88288047001400180350b26008a01cc2e5007600e402285a10ff5011600285530aa200ec57680028083188c418403982ea00e428b850b05c623da01cc005000602fc01d403585ca00dc020800505ca044c01a803d003a00e408d8443000d0106002800305ca044c01a803d003a01040008049008a100c21084110cfa17f45b78145025a084c1718b711725010602382e501da010201ac005008a012420180030842104433e863705ba00d2025c01302ce2eba024c829000a0b94089803d003a269401c8443170a06b4024404593420b9401d80eb000a011c02289b705ca044c02584f509be2ed2025c2e305ca044c01d81f701622e4a022c03905ca044c023803b0ae226dc0ba8a8300c621b402282e3100d01261728898808f011c002855b05c63ad2023c03b02ea022400281751cce156c222803905ca044c5c98d6b02f22a0c25d8063176e12fc43c404181ca083201cc047000a010417181f705ca1114089876b006e00e40bf80008083001402080dd02c1011e0b0804185c6001400582dd00ea00ec17289a50dd60104023855b0092220448b891509063a4c31680f91219012600282e500160b7403a803b0556269400184210092234c0f682b7147d0126002800b05ba01d42f9803a808f00ec48985f314910106002803b05561354005826f00d9007e031801e807b018c541403b85ca24cc4948927110a00142d0880f00061084285819e807307dc0898a8300a22b0a018ca8302d22ec2014c0771259008e0028003061e0c5c16e82e30632008c225401f803e2a3a011c113004600dc0148075104206b42de4029806e2afc089816d005200c43978223043e29f2018c52f03ee2dc40eb82051cc100a60b6827d175a2a045d48ba504420b1c5c88b7916e2356c0ac4023806e22644428895113e32c444d4021804232d457b802102ca326200cc105010e028200ac04b149100467338004801f2a6c57b802b001b105c4db40098e4e14342618d3d03fa009a002c10d000a0b8c004818d001a02cc060803100dd00362cf800502ea06340c586c0800b00440c687990b42001406c805d0032048a002c0090f32005400280110b42023406f813f0ade06342d48637015a3a4c06882df023d00160c68011002a0014086856f0f3216842d4863701a61b7c00680230a46003a011ce930191003e2b785a1015e15342e5400d80f2022c03082ed0b6500163cc85a100220b7c0028523007205dc04c4005802a15bc3cc82df01a61ad436f818d001a00142a0801f09aa003c1d280cb0c220402006c2df0019005600787990b4202cc4bc81110286005416f80d702f6054c548870909aa0e9400f400f8f32003c4bc85a10166050c00a82df01ae0a4c0088049152205cc127401592f2063404d813d052e027c02c400f8f320054007818d0022022c2d0812700331b64037400f803202f42b787990b420b7c06986df001e38542bd838900d1003e00c8799031a02f4291856f099e19dc67a801505e20bbc08682df07821684008818d00460524007840300e20d7c02a400f8b4206340088e130d5215bc069864b0052003c1fd83f11a8e00ec0838105026e03c201dc413056a155c1e34029802216840c6813501c205341af86c1082603fc156851d00f6352419d80288047004416f818d01220ba42d0856f052600f411382db00a60aa40574019802a1e640c680110b42047c04682df01a2010431580e301bd00560c68011017a15bc2678cf5002a023474980de802b063402c401185c2004400a82e701a100560528691021900460868571031a02942d286bb0c521e641738091045207b4656400f8656003c02a801100f1003e08380148013003c00c802305ba01340048127007604c2011c00f0282) (q (ReplayFast.packedGroup 4 0x164000820f0bda14bc173850d00de02140c0818302fa2ad4001400185ce000402c800d084201340218de70a6a39f403784f9093630ec148808118fe05ac63e400b800e01ac005803505ce013473e849b1876009a004c02502c22662003c005000e002402480550226004401b8bb5170a137c04a400b89f201aa003c00500aa044c01b8a5d000e004a004c44b001900160028009001601f40ad800f00270104407400f8012044c007800d00ce00f2007c009006d002e00680090226019c01b81631506012c0068009006e044c033803080130b840028059001a019c005800f0026047400d8093001201c41738eb50265006e0028059001a019c65a801b15ee025c579401b800a0164006806700c605a40388c8a8027003403381710041003e0068067004e003c0b88dbc801f0034033802700c20ccc6dc400b801a019c05a800f004e0dcc1b7805f02e2130c05d80a900ae12dc0058e7c801f00346d980670532007407a807d04160852006c0450106003c0068049074d003600681f7009a004c0468eb51879004e006804d00d201fc0178c3d03de1d12007c00d009a03141f583770db639f2006c0330026003400780b9011604ac73e853500921702007c00f001a00cc022806d025a04bc01680b701120ddc16f85370002010c0158074801f) (ReplayFast.packedGroup 3 0x118c39001a0014225800100be014c0234001800e000400f805d00a2013c70382e10075000600280010016000c006842105ae20a2001c0050002002c0068421000620ac02d89288007001400380010016000c40781b1087a1a3c34a86750ca2028c6a3833911b61e3c6a94003801a10840018833001e002441c400f801a108400188330b560b8403886e680170034210892d134a26cc4e6882f0016021c2e2400b801a00a449689a5084201cc0f889d301220052004c091002e20c2001c1b11cea039c00c867d043a0572000c0050012002c00382e1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19662 : (runProg 6 (evenMask 217) (s19662,get4 s19662 0) p19662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h90 h91 h94 h104 h106 h107 h111 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s19662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4768 u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z921 20),(R Z5615 u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u40 Z2052 40),(R Z7322 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3443⟩,⟨⟨Z269,Z4930,Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z6737 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2512 57),(R Z7693 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨Z452,Z5245,Z452,Z452⟩,⟨(R Z1604 u91 91),(R Z6852 u68 68),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2735,(R Z3996 u76 76)⟩,⟨⟨(R u94 Z692 94),(R (R Z5438 u27 27) u91 91),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u40 Z1823 40),Z7070,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u121 Z3046 121),(R (R (R Z4334 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4799 u27 27) u76 76) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),Z5701,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2242,Z7421,Z2242,Z2242⟩,Z3517⟩,⟨⟨(R u71 Z318 71),(R (R Z4961 u27 27) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6760 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2610 u122 122),Z7797,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3783⟩,⟨⟨Z506,(R (R (R Z5314 u27 27) u90 90) u91 91),Z506,Z506⟩,⟨(R u1 Z1663 1),Z6889,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2826 56),(R Z4060 u90 90)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1858,Z7103,Z1858,Z1858⟩,(R u62 (R u57 Z3129 57) 62),Z4380⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4830 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5800 u107 107),Z1088,Z1088⟩,⟨Z2258,Z7516,Z2258,Z2258⟩,Z3595⟩,⟨⟨(R u7 Z335 7),(R (R Z5017 u106 106) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z6795 u68 68),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2648,Z3858⟩,⟨⟨Z561,(R Z5346 u90 90),Z561,Z561⟩,⟨Z1726,Z6925,Z1726,Z1726⟩,(R (R u56 Z2900 56) u64 64),Z4199⟩,⟨⟨(R Z806 u76 76),(R (R Z5482 u27 27) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,Z7168,Z1924,Z1924⟩,Z3323,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4863 u76 76) u106 106),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1132 7),Z6387,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7588 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R u1 Z392 1),(R Z5200 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6818 u68 68),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u56 Z2677 56),Z3883⟩,⟨⟨Z652,(R Z5406 u90 90),Z652,Z652⟩,⟨Z1770,Z7009,Z1770,Z1770⟩,(R u121 Z2957 121),(R Z4264 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5505 u27 27) u91 91) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z7227,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4776 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),Z5636,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2128 121),Z7337,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3454⟩,⟨⟨Z289,(R (R Z4943 u90 90) u107 107),Z289,Z289⟩,⟨Z1182,(R Z6741 u68 68),Z1182,Z1182⟩,⟨(R u121 Z2541 121),Z7716,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨Z461,(R Z5271 u106 106),Z461,Z461⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6865 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2744,(R Z4002 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5446 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1828,Z7078,Z1828,Z1828⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5732,Z1032,Z1032⟩,⟨Z2246,Z7461,Z2246,Z2246⟩,Z3531⟩,⟨⟨(R u71 Z322 71),Z4979,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R Z6769 u28 28) u68 68),Z1235,Z1235⟩,⟨Z2619,Z7814,Z2619,Z2619⟩,Z3801⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1692 65),Z6893,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2851,Z4071⟩,⟨⟨Z758,(R (R (R Z5468 u27 27) u91 91) u106 106),Z758,Z758⟩,⟨(R (R Z1870 u68 68) u104 104),Z7119,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4391⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4839 u76 76) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),(R Z5839 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2285,(R Z7523 u28 28),Z2285,Z2285⟩,Z3613⟩,⟨⟨(R u7 Z339 7),(R Z5027 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1464,(R Z6802 u68 68),Z1464,Z1464⟩,Z2658,Z3866⟩,⟨⟨Z599,(R (R Z5363 u90 90) u106 106),Z599,Z599⟩,⟨Z1735,(R Z6936 u28 28),Z1735,Z1735⟩,(R u57 Z2939 57),(R Z4216 u106 106)⟩,⟨⟨(R Z810 u76 76),(R (R Z5487 u27 27) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u40 Z1937 40),(R Z7192 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3335,Z4545⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6717 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u111 Z2443 111),(R Z7593 u28 28),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3665⟩,⟨⟨(R u65 Z415 65),(R (R Z5209 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R (R Z6829 u28 28) u68 68),Z1553,Z1553⟩,(R u20 Z2682 20),(R Z3895 u76 76)⟩,⟨⟨Z663,(R (R Z5419 u27 27) u91 91),Z663,Z663⟩,⟨Z1788,Z7040,Z1788,Z1788⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z864,Z5526,Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z7248 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3412,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4787 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),(R Z5666 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2159 u46 46),Z7398,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3470⟩,⟨⟨Z296,(R Z4950 u90 90),Z296,Z296⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6747 u68 68),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2581,(R Z7741 u28 28),Z2581,Z2581⟩,Z3762⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5283 u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1637,(R Z6872 u68 68),Z1637,Z1637⟩,(R u62 Z2781 62),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,Z7084,Z1833,Z1833⟩,Z3107,(R (R Z4351 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4807 u27 27) u76 76) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5752,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2250,Z7494,Z2250,Z2250⟩,Z3566⟩,⟨⟨(R u71 Z327 71),Z4989,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6780 u68 68),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2632,Z3823⟩,⟨⟨Z547,(R (R (R Z5322 u27 27) u90 90) u91 91),Z547,Z547⟩,⟨(R u65 Z1700 65),Z6899,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2873 u117 117) u120 120),(R Z4088 u107 107)⟩,⟨⟨Z777,(R (R (R Z5473 u27 27) u91 91) u107 107),Z777,Z777⟩,⟨Z1893,(R Z7130 u28 28),Z1893,Z1893⟩,(R (R Z3234 u47 47) u64 64),Z4419⟩⟩,⟨⟨⟨Z88,(R (R Z4845 u76 76) u117 117),Z88,Z88⟩,⟨Z1103,(R Z5959 u68 68),Z1103,Z1103⟩,⟨(R (R Z2293 u76 76) u107 107),Z7548,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3619⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5037,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u94 Z1475 94),(R Z6807 u68 68),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2664,Z3875⟩,⟨⟨Z623,(R (R Z5376 u90 90) u106 106),Z623,Z623⟩,⟨Z1750,(R Z6961 u28 28),Z1750,Z1750⟩,(R u57 Z2943 57),Z4248⟩,⟨⟨(R u1 Z823 1),(R (R Z5492 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7203,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3353,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4881 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6724 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7616,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,Z3691⟩,⟨⟨(R u65 Z424 65),(R (R Z5214 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,(R Z6837 u68 68),Z1563,Z1563⟩,Z2695,(R Z3975 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5425 u27 27) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1814,Z7049,Z1814,Z1814⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4315 u27 27) u91 91)⟩,⟨⟨(R u20 Z879 20),(R Z5552 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z7274,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,Z3422,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4793 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R (R Z5676 u107 107) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2204,Z7412,Z2204,Z2204⟩,Z3503⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,(R Z6753 u68 68),Z1210,Z1210⟩,⟨Z2589,(R Z7752 u28 28),Z2589,Z2589⟩,Z3776⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5296,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1644 94),Z6885,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u62 Z2789 62),(R Z4030 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5457 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u40 Z1837 40),Z7093,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4364 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4812 u27 27) u76 76) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z5766 u106 106),Z1076,Z1076⟩,⟨Z2254,(R Z7502 u28 28),Z2254,Z2254⟩,Z3589⟩,⟨⟨(R u71 Z331 71),Z5010,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6789 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2643,Z3830⟩,⟨⟨Z553,(R Z5328 u90 90),Z553,Z553⟩,⟨Z1712,Z6906,Z1712,Z1712⟩,(R Z2877 u117 117),Z4119⟩,⟨⟨Z787,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z787,Z787⟩,⟨(R Z1920 u117 117),Z7145,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3259 u125 125) u128 128),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z6107,Z1114,Z1114⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7578 u28 28),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3635⟩,⟨⟨(R u71 Z368 71),Z5056,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,(R Z6812 u68 68),Z1490,Z1490⟩,Z2669,Z3879⟩,⟨⟨Z646,(R (R Z5382 u90 90) u107 107),Z646,Z646⟩,⟨(R Z1760 u106 106),(R Z6982 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z2947 57),(R (R (R Z4256 u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5498 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7216,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3373,(R Z4600 u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z4890 u76 76) u117 117),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z6732 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7639,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3712⟩,⟨⟨(R u65 Z431 65),(R (R Z5220 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1588,(R (R Z6844 u28 28) u68 68),Z1588,Z1588⟩,(R (R Z2715 u84 84) u120 120),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1818,Z7057,Z1818,Z1818⟩,(R u57 Z3029 57),(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R Z913 u84 84),(R Z5589 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z7295,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3428,(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4771 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z924 20),(R Z5628 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u57 Z2086 57),Z7332,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3445⟩,⟨⟨Z270,Z4935,Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R Z6738 u28 28) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2518 57),(R Z7695 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨Z453,(R Z5249 u107 107),Z453,Z453⟩,⟨(R Z1605 u91 91),(R Z6856 u68 68),(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2740,(R Z3998 u76 76)⟩,⟨⟨(R u94 Z695 94),(R (R Z5443 u27 27) u91 91),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u40 Z1824 40),Z7071,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u121 Z3055 121),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4800 u27 27) u76 76) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z989 20),(R Z5704 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2243,(R Z7434 u28 28),Z2243,Z2243⟩,Z3519⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),(R Z6762 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7799,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3784⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5315 u27 27) u90 90) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1666 1),Z6890,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2827 56),(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1866 u68 68) u104 104),Z7105,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4833 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,(R Z5816 u107 107),Z1089,Z1089⟩,⟨Z2260,Z7518,Z2260,Z2260⟩,Z3596⟩,⟨⟨(R u7 Z336 7),(R Z5019 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6796 u28 28) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2649,Z3859⟩,⟨⟨Z564,(R Z5350 u90 90),Z564,Z564⟩,⟨Z1729,Z6926,Z1729,Z1729⟩,(R u57 Z2933 57),Z4204⟩,⟨⟨(R Z807 u76 76),(R (R Z5483 u27 27) u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u40 Z1925 40),Z7175,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3326,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1135 7),(R Z6409 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 Z2430 111),(R Z7589 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3651⟩,⟨⟨(R u1 Z398 1),(R Z5203 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z6819 u28 28) u68 68),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u56 Z2678 56),Z3884⟩,⟨⟨Z653,(R (R Z5413 u90 90) u117 117),Z653,Z653⟩,⟨Z1773,Z7020,Z1773,Z1773⟩,(R u121 Z2961 121),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R Z5508 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R Z7238 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3386,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4778 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5653 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7342,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3456⟩,⟨⟨Z293,(R Z4944 u90 90),Z293,Z293⟩,⟨(R u20 Z1187 20),(R Z6742 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2542 121),(R Z7734 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z462,(R Z5275 u106 106),Z462,Z462⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6867 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u56 Z2774 56) 62),(R Z4006 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5447 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1829 40),Z7080,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5733,Z1044,Z1044⟩,⟨Z2247,Z7472,Z2247,Z2247⟩,Z3534⟩,⟨⟨(R u71 Z324 71),(R Z4981 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z6772 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2620,Z7828,Z2620,Z2620⟩,Z3806⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5319 u27 27) u90 90) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6894,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2868,(R Z4082 u106 106)⟩,⟨⟨Z770,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z770,Z770⟩,⟨Z1871,Z7124,Z1871,Z1871⟩,Z3211,Z4396⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4840 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z5845,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7524 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3615⟩,⟨⟨(R u7 Z340 7),Z5030,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R Z6804 u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2660,Z3868⟩,⟨⟨Z609,(R Z5371 u90 90),Z609,Z609⟩,⟨Z1738,Z6939,Z1738,Z1738⟩,(R u57 Z2940 57),Z4228⟩,⟨⟨Z811,(R (R Z5488 u27 27) u91 91),Z811,Z811⟩,⟨(R u40 Z1940 40),Z7198,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3341,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4874 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z6718 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R Z2448 u107 107) 111),(R Z7595 u28 28),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,Z3670⟩,⟨⟨(R u65 Z418 65),(R (R Z5210 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,(R Z6832 u68 68),Z1555,Z1555⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z3915 u27 27) u91 91)⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5422 u27 27) u91 91) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1790,Z7041,Z1790,Z1790⟩,(R u62 (R u57 Z2966 57) 62),(R Z4288 u90 90)⟩,⟨⟨Z873,Z5540,Z873,Z873⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7253 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3413,(R (R (R Z4736 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),(R (R Z5668 u106 106) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2161 u46 46),Z7400,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3471⟩,⟨⟨Z297,(R Z4951 u90 90),Z297,Z297⟩,⟨(R u56 Z1197 56),(R Z6749 u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2582,(R Z7742 u28 28),Z2582,Z2582⟩,Z3763⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5292,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1638,(R Z6879 u68 68),Z1638,Z1638⟩,(R u62 (R u56 Z2783 56) 62),(R Z4022 u76 76)⟩,⟨⟨(R u7 Z722 7),(R (R Z5452 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R Z7085 u28 28),Z1834,Z1834⟩,Z3117,(R (R Z4352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4808 u27 27) u76 76) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R (R Z5754 u106 106) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2251,Z7497,Z2251,Z2251⟩,Z3568⟩,⟨⟨(R u71 Z328 71),(R Z4992 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6782 u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2633,Z3824⟩,⟨⟨Z548,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z548,Z548⟩,⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2874 u117 117) u120 120),Z4095⟩,⟨⟨Z779,(R (R (R Z5474 u27 27) u91 91) u107 107),Z779,Z779⟩,⟨Z1894,(R Z7133 u28 28),Z1894,Z1894⟩,(R (R Z3235 u47 47) u64 64),Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z6021 u68 68),Z1105,Z1105⟩,⟨(R (R Z2294 u76 76) u106 106),Z7550,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3620⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5038 u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u94 Z1476 94),(R (R Z6808 u28 28) u68 68),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2665,Z3876⟩,⟨⟨Z625,(R (R Z5377 u90 90) u106 106),Z625,Z625⟩,⟨Z1754,(R Z6972 u28 28),Z1754,Z1754⟩,(R u57 Z2944 57),Z4251⟩,⟨⟨(R u1 Z825 1),(R (R Z5493 u27 27) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7204,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3355,(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4883 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6727 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 (R Z2453 u107 107) 111),Z7632,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,Z3696⟩,⟨⟨(R u65 Z427 65),(R (R Z5216 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1577,(R (R Z6839 u28 28) u68 68),Z1577,Z1577⟩,Z2700,(R Z3976 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5426 u27 27) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1815 u107 107),Z7051,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3018,(R (R Z4316 u27 27) u91 91)⟩,⟨⟨Z881,(R Z5557 u107 107),Z881,Z881⟩,⟨(R u56 (R u40 Z2036 40) 56),Z7276,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3424,(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4794 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R Z5678 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2209,(R Z7413 u28 28),Z2209,Z2209⟩,Z3505⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R (R Z6754 u28 28) u68 68),Z1222,Z1222⟩,⟨Z2602,(R Z7753 u28 28),Z2602,Z2602⟩,Z3778⟩,⟨⟨Z493,Z5301,Z493,Z493⟩,⟨Z1649,Z6886,Z1649,Z1649⟩,(R u62 Z2790 62),Z4056⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5458 u27 27) u91 91),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1846,Z7096,Z1846,Z1846⟩,(R Z3121 u122 122),Z4371⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4819 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5772 u106 106),Z1077,Z1077⟩,⟨Z2255,Z7508,Z2255,Z2255⟩,Z3591⟩,⟨⟨(R u71 Z332 71),(R Z5013 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z6791 u68 68),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2645,Z3833⟩,⟨⟨Z555,(R Z5333 u90 90),Z555,Z555⟩,⟨Z1717,Z6919,Z1717,Z1717⟩,(R u56 (R u40 Z2884 40) 56),(R Z4191 u90 90)⟩,⟨⟨Z799,(R (R (R Z5479 u27 27) u91 91) u107 107),Z799,Z799⟩,⟨(R Z1921 u117 117),Z7150,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3317,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4860 u76 76) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1119 94),Z6111,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2320 u46 46),Z7581,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3642⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z5193 u27 27) u90 90) u91 91),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1499 u125 125),(R Z6814 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u20 Z2670 20),Z3880⟩,⟨⟨Z647,(R (R Z5388 u90 90) u107 107),Z647,Z647⟩,⟨(R Z1762 u106 106),Z6988,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2948 57),(R Z4259 u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5501 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7217 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3375,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z265,(R Z4893 u76 76),Z265,Z265⟩,⟨(R u71 Z1165 71),(R Z6733 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 Z2487 111),(R Z7688 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3713⟩,⟨⟨Z436,(R (R Z5221 u27 27) u91 91),Z436,Z436⟩,⟨(R Z1600 u91 91),(R (R Z6846 u28 28) u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2717 u84 84) u120 120),(R (R (R Z3990 u27 27) u76 76) u91 91)⟩,⟨⟨Z683,(R (R (R Z5434 u27 27) u91 91) u107 107),Z683,Z683⟩,⟨(R u40 Z1819 40),(R Z7058 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u57 Z3030 57),(R (R (R Z4330 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5592,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z7297 u28 28),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,Z3433,(R (R Z4747 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4774 u76 76) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u27 27),Z5630,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2089 57),Z7334,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨Z287,(R (R (R Z4937 u27 27) u90 90) u91 91),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z6739 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2522 57),(R Z7696 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩,⟨⟨Z456,Z5266,Z456,Z456⟩,⟨Z1606,(R Z6859 u68 68),Z1606,Z1606⟩,Z2741,(R Z3999 u76 76)⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5444 u27 27) u91 91) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u40 Z1825 40),(R Z7072 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3071,(R (R (R Z4336 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4801 u27 27) u76 76) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5715 u106 106),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2244,Z7440,Z2244,Z2244⟩,Z3521⟩,⟨⟨(R u71 Z320 71),(R (R Z4964 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6766 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7801,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3786⟩,⟨⟨Z515,(R (R (R Z5316 u27 27) u90 90) u91 91),Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z6891 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2830 56),(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1867 u68 68) u104 104),Z7107,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4836 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,Z5817,Z1092,Z1092⟩,⟨Z2261,Z7520,Z2261,Z2261⟩,Z3609⟩,⟨⟨(R u7 Z337 7),(R Z5020 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R Z6799 u68 68),Z1447,Z1447⟩,Z2651,Z3861⟩,⟨⟨(R Z570 u28 28),(R (R Z5353 u90 90) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1732,Z6931,Z1732,Z1732⟩,(R u57 Z2935 57),Z4206⟩,⟨⟨Z808,(R (R (R Z5484 u27 27) u91 91) u117 117),Z808,Z808⟩,⟨(R u40 Z1928 40),Z7189,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3327,Z4486⟩⟩,⟨⟨⟨Z163,(R (R Z4866 u76 76) u106 106),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z6411 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 Z2435 111),(R Z7590 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3661⟩,⟨⟨(R u1 Z401 1),(R Z5206 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z6822 u68 68),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u56 (R u20 Z2679 20) 56),Z3885⟩,⟨⟨Z654,(R Z5417 u90 90),Z654,Z654⟩,⟨Z1779,Z7038,Z1779,Z1779⟩,(R u121 Z2962 121),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u65 Z854 65),Z5513,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z7244,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4782 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5663 u106 106) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2151,(R Z7343 u28 28),Z2151,Z2151⟩,Z3458⟩,⟨⟨Z294,(R Z4946 u90 90),Z294,Z294⟩,⟨(R u56 Z1191 56),(R Z6744 u68 68),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2548 121),(R Z7737 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z464,(R Z5278 u107 107),Z464,Z464⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6868 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2777 62),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z5448 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 Z1830 40),Z7081,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4805 u27 27) u76 76) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5736,Z1046,Z1046⟩,⟨Z2248,Z7490,Z2248,Z2248⟩,Z3563⟩,⟨⟨(R u71 Z325 71),Z4983,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),(R Z6775 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2623,Z3809⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5320 u27 27) u90 90) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1695 65),Z6895,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2869,(R Z4083 u106 106)⟩,⟨⟨Z771,(R (R (R Z5471 u27 27) u91 91) u106 106),Z771,Z771⟩,⟨Z1879,Z7126,Z1879,Z1879⟩,(R (R Z3232 u47 47) u64 64),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4842 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u30 30),(R Z5848 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7529 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3616⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5031,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1471 u30 30),(R Z6805 u68 68),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2661,Z3873⟩,⟨⟨Z620,(R (R (R Z5373 u90 90) u106 106) u107 107),Z620,Z620⟩,⟨Z1741,(R Z6949 u28 28),Z1741,Z1741⟩,(R u57 Z2941 57),(R Z4240 u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z5489 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z7200,Z1957,Z1957⟩,Z3351,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4875 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6719 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z7596 u28 28),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3689⟩,⟨⟨(R u65 Z421 65),(R (R Z5211 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R Z6833 u68 68),Z1557,Z1557⟩,(R u56 (R u20 Z2685 20) 56),(R Z3939 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5423 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1791,Z7042,Z1791,Z1791⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u20 Z875 20),(R Z5543 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2022 71),(R Z7256 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3415,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R Z5670 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2162 u46 46),Z7404,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3472⟩,⟨⟨Z298,(R (R Z4952 u27 27) u91 91),Z298,Z298⟩,⟨(R u20 Z1199 20),(R Z6750 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2584,(R Z7744 u28 28),Z2584,Z2584⟩,Z3764⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5293,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1640,(R Z6883 u68 68),Z1640,Z1640⟩,(R u62 (R u56 Z2786 56) 62),(R Z4024 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5453 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 Z1835 40),Z7088,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R (R Z3118 u122 122) u128 128),(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),(R (R Z5759 u106 106) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2252,Z7499,Z2252,Z2252⟩,Z3569⟩,⟨⟨(R u71 Z329 71),(R Z4993 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z6783 u28 28) u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2635,Z3827⟩,⟨⟨Z550,(R (R (R Z5325 u27 27) u90 90) u91 91),Z550,Z550⟩,⟨(R u65 Z1703 65),Z6903,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2875 u117 117) u120 120),(R Z4107 u117 117)⟩,⟨⟨Z780,(R (R (R Z5475 u27 27) u91 91) u107 107),Z780,Z780⟩,⟨Z1898,(R Z7135 u28 28),Z1898,Z1898⟩,(R u111 Z3254 111),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4849 u76 76) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 Z1110 94),(R Z6023 u68 68),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2295,Z7566,Z2295,Z2295⟩,Z3632⟩,⟨⟨(R u71 Z362 71),Z5040,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1484,(R Z6809 u68 68),Z1484,Z1484⟩,Z2666,Z3877⟩,⟨⟨Z632,(R (R Z5380 u90 90) u106 106),Z632,Z632⟩,⟨Z1757,Z6976,Z1757,Z1757⟩,(R u57 Z2945 57),(R (R (R Z4254 u27 27) u90 90) u91 91)⟩,⟨⟨(R u1 Z827 1),(R (R Z5494 u27 27) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z7205 u28 28),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3359,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6729 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2454,(R Z7633 u28 28),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u65 Z428 65),(R (R Z5217 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1578 u27 27),(R (R Z6840 u28 28) u68 68),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2706,(R Z3983 u76 76)⟩,⟨⟨Z679,(R (R Z5429 u27 27) u91 91),Z679,Z679⟩,⟨(R Z1816 u107 107),Z7053,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z3019 57),(R (R Z4318 u27 27) u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5570,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z7288,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3425,(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4797 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),Z5685,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2210 u47 47),Z7416,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3509⟩,⟨⟨(R u7 Z316 7),(R (R Z4958 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z6756 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7765 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3780⟩,⟨⟨Z497,(R Z5308 u117 117),Z497,Z497⟩,⟨(R Z1657 u128 128),Z6887,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u62 Z2792 62),(R Z4058 u90 90)⟩,⟨⟨(R u71 Z742 71),(R (R Z5459 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1847,(R Z7097 u28 28),Z1847,Z1847⟩,(R (R Z3123 u122 122) u128 128),Z4372⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4826 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5788 u106 106),Z1079,Z1079⟩,⟨Z2256,(R Z7512 u28 28),Z2256,Z2256⟩,Z3593⟩,⟨⟨(R u71 Z333 71),(R Z5015 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6793 u68 68),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2646,Z3837⟩,⟨⟨Z557,(R Z5338 u90 90),Z557,Z557⟩,⟨Z1720,Z6920,Z1720,Z1720⟩,(R u56 (R u40 Z2888 40) 56),(R Z4192 u90 90)⟩,⟨⟨Z800,(R (R (R Z5480 u27 27) u91 91) u107 107),Z800,Z800⟩,⟨(R Z1922 u117 117),Z7154,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3319,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4861 u76 76) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R Z6131 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u111 Z2332 111),Z7584,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3644⟩,⟨⟨Z387,(R Z5195 u90 90),Z387,Z387⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6816 u68 68),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u56 Z2672 56),Z3881⟩,⟨⟨Z649,(R Z5395 u90 90),Z649,Z649⟩,⟨(R Z1763 u106 106),(R Z6993 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2955 121),(R Z4260 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5502 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7223,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3382,(R Z4618 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z4921 u90 90),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z6734 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7689 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3715⟩,⟨⟨Z440,Z5241,Z440,Z440⟩,⟨(R Z1601 u91 91),(R (R Z6847 u28 28) u68 68),(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z3992 u27 27) u76 76) u91 91)⟩,⟨⟨(R u94 Z686 94),(R (R Z5435 u27 27) u91 91),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1820,Z7067,Z1820,Z1820⟩,(R u57 Z3032 57),(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨(R Z915 u90 90),Z5606,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7300,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3439,(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4775 u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5633,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z7336,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3451⟩,⟨⟨Z288,(R Z4940 u90 90),Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z6740 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2535 121),Z7708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨Z459,(R Z5269 u106 106),Z459,Z459⟩,⟨Z1614,(R Z6861 u68 68),Z1614,Z1614⟩,Z2743,(R Z4000 u76 76)⟩,⟨⟨Z705,(R (R (R Z5445 u27 27) u91 91) u107 107),Z705,Z705⟩,⟨Z1827,Z7076,Z1827,Z1827⟩,(R Z3092 u64 64),(R (R Z4339 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4802 u27 27) u76 76) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5723 u107 107),Z1023,Z1023⟩,⟨Z2245,Z7442,Z2245,Z2245⟩,Z3527⟩,⟨⟨(R u71 Z321 71),Z4977,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6768 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2613,Z7813,Z2613,Z2613⟩,Z3787⟩,⟨⟨(R Z519 u27 27),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1689 65),Z6892,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2832 56),Z4068⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z7118 u28 28),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u62 Z3181 62),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4838 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5838,Z1095,Z1095⟩,⟨Z2262,(R Z7522 u28 28),Z2262,Z2262⟩,Z3610⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5021 u107 107),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1461,(R Z6800 u68 68),Z1461,Z1461⟩,Z2656,Z3864⟩,⟨⟨(R Z572 u28 28),(R (R Z5354 u90 90) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1734,Z6934,Z1734,Z1734⟩,(R u57 Z2936 57),(R Z4215 u106 106)⟩,⟨⟨(R Z809 u76 76),(R (R Z5486 u27 27) u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u40 Z1936 40),Z7191,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3328,Z4494⟩⟩,⟨⟨⟨Z194,(R (R Z4867 u76 76) u106 106),Z194,Z194⟩,⟨(R u7 Z1139 7),(R Z6713 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 Z2437 111),(R Z7591 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3663⟩,⟨⟨(R u1 Z402 1),(R (R Z5208 u27 27) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6825 u68 68),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u20 Z2681 20),Z3886⟩,⟨⟨Z657,(R (R Z5418 u27 27) u91 91),Z657,Z657⟩,⟨Z1787,Z7039,Z1787,Z1787⟩,(R u121 Z2963 121),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u65 Z856 65),Z5519,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7246,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3390,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5665 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2157 u46 46),(R Z7355 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3469⟩,⟨⟨Z295,(R Z4947 u90 90),Z295,Z295⟩,⟨(R u20 Z1193 20),(R Z6746 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2560,(R Z7740 u28 28),Z2560,Z2560⟩,Z3759⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5279 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u94 Z1633 94),(R Z6870 u68 68),(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u62 Z2780 62),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u7 Z716 7),(R (R Z5449 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1831 40),Z7082,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3105,(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4806 u27 27) u76 76) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5748 u117 117),Z1070,Z1070⟩,⟨Z2249,(R Z7491 u28 28),Z2249,Z2249⟩,Z3564⟩,⟨⟨(R u71 Z326 71),Z4986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),(R Z6779 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2629,Z3821⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5321 u27 27) u90 90) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1698 65),Z6897,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2872 u117 117) u120 120),(R Z4084 u106 106)⟩,⟨⟨Z774,(R (R (R Z5472 u27 27) u91 91) u106 106),Z774,Z774⟩,⟨Z1885,(R Z7129 u28 28),Z1885,Z1885⟩,(R Z3233 u64 64),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4843 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R Z5957 u68 68),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7544,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3618⟩,⟨⟨(R u7 Z342 7),Z5034,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z6806 u68 68),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2663,Z3874⟩,⟨⟨Z621,(R (R Z5374 u90 90) u106 106),Z621,Z621⟩,⟨Z1744,Z6955,Z1744,Z1744⟩,(R u57 Z2942 57),Z4245⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7202,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3352,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4877 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6720 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z7614,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,Z3690⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1562,(R Z6835 u68 68),Z1562,Z1562⟩,Z2694,(R Z3974 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5424 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1813 u107 107),(R Z7043 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4311 u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z5549 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7265,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3417,(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4791 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),(R Z5673 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2198,Z7407,Z2198,Z2198⟩,Z3501⟩,⟨⟨(R u7 Z304 7),(R (R Z4954 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6751 u68 68),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2586,(R Z7750 u28 28),Z2586,Z2586⟩,Z3775⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5294 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u94 Z1643 94),Z6884,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u62 (R u56 Z2787 56) 62),(R Z4026 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u40 Z1836 40),Z7091,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R (R Z3119 u122 122) u128 128),(R (R Z4363 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4811 u27 27) u76 76) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),(R Z5762 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2253,Z7500,Z2253,Z2253⟩,Z3570⟩,⟨⟨(R u71 Z330 71),(R Z5002 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R Z6786 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2642,Z3829⟩,⟨⟨Z551,(R (R (R Z5326 u27 27) u90 90) u91 91),Z551,Z551⟩,⟨(R u65 Z1704 65),Z6905,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2876 u120 120),Z4113⟩,⟨⟨Z783,(R (R (R Z5476 u27 27) u91 91) u107 107),Z783,Z783⟩,⟨Z1919,(R Z7136 u28 28),Z1919,Z1919⟩,(R u111 Z3257 111),(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4852 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 Z1113 94),Z6031,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7568 u28 28),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3633⟩,⟨⟨(R u71 Z363 71),(R Z5052 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,(R Z6811 u68 68),Z1487,Z1487⟩,(R u56 Z2667 56),Z3878⟩,⟨⟨Z644,(R (R Z5381 u90 90) u106 106),Z644,Z644⟩,⟨(R Z1759 u106 106),Z6978,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u57 Z2946 57),(R (R (R Z4255 u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z5497 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z7211,Z1977,Z1977⟩,Z3372,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z6731 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2472 40),Z7637,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3710⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1583,(R (R Z6841 u28 28) u68 68),Z1583,Z1583⟩,(R (R Z2714 u84 84) u120 120),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z680,(R (R Z5431 u27 27) u91 91),Z680,Z680⟩,⟨(R Z1817 u107 107),Z7056,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3021 57),(R (R Z4319 u27 27) u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5586,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7294,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3427,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4798 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R Z5698 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2212 u47 47),Z7419,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3515⟩,⟨⟨(R u7 Z317 7),(R (R Z4959 u27 27) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6757 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7768 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3782⟩,⟨⟨Z500,Z5312,Z500,Z500⟩,⟨Z1659,Z6888,Z1659,Z1659⟩,Z2825,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5462 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1852,Z7100,Z1852,Z1852⟩,(R u62 (R u57 Z3125 57) 62),Z4375⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4828 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5798 u107 107) u117 117),Z1082,Z1082⟩,⟨Z2257,Z7515,Z2257,Z2257⟩,Z3594⟩,⟨⟨Z334,(R Z5016 u106 106),Z334,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6794 u68 68),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2647,Z3854⟩,⟨⟨Z559,(R Z5344 u90 90),Z559,Z559⟩,⟨Z1724,(R Z6922 u28 28),Z1724,Z1724⟩,(R u56 (R u40 Z2897 40) 56),(R (R Z4195 u27 27) u91 91)⟩,⟨⟨(R Z805 u76 76),(R (R Z5481 u27 27) u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1923 u117 117),Z7156,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3321,Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4862 u76 76) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z6245,Z1129,Z1129⟩,⟨(R u111 Z2336 111),Z7586,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R (R Z5198 u90 90) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6817 u68 68),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u56 (R u20 Z2673 20) 56),Z3882⟩,⟨⟨Z651,(R Z5401 u90 90),Z651,Z651⟩,⟨(R Z1764 u106 106),(R Z6995 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z2956 121),(R Z4263 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z7225,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3384,Z4668⟩⟩,⟨⟨⟨Z268,(R Z4927 u106 106),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z6735 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2509 57),(R Z7690 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z446,Z5242,Z446,Z446⟩,⟨(R Z1602 u91 91),(R Z6849 u68 68),(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2729,(R Z3995 u76 76)⟩,⟨⟨Z689,(R (R Z5437 u27 27) u91 91),Z689,Z689⟩,⟨Z1822,Z7069,Z1822,Z1822⟩,(R u121 Z3045 121),(R (R (R Z4332 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5609 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2050 40) 56),Z7320,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,Z3441,(R Z4750 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19662 ok19662)
