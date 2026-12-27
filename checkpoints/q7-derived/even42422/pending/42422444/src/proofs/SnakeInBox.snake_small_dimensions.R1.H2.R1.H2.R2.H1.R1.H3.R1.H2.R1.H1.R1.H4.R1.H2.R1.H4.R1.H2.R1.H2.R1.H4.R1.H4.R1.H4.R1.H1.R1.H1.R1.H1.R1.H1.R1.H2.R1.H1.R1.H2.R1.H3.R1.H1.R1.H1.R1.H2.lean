import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211583) (lf 891813892027105312) (lf 90117)) (node (lf 11544076450) (lf 981896878281670732) (lf 11544076450) (lf 11544076450)) (node (lf 1646665) (lf 139646433263670) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 6125012663782550487052) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552835717) (lf 3424613) (lf 7453277330577507614758) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 15435874328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 9150566955237920948296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 8191264172823892541452) (lf 7449976881) (lf 7449976881))) (node (node (lf 10256632915856673923090) (lf 119856096296984) (lf 891817192172601406) (lf 10256632915856673923090)) (node (lf 11585104751532957909034) (lf 864785692227010604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 134702523645972) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812360920) (lf 1044936278552674324) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117414157133615890572) (lf 1106006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691323553) (lf 13690912844) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 134704134553680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260685) (lf 8781559988681230073878) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3227975) (lf 8560226086891635212320) (lf 1204359)) (node (lf 3288653861) (lf 9328951380) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013061) (lf 9371864826031473524794) (lf 119311039013061) (lf 119311039013061)) (node (lf 860233) (lf 6493974566855176880140) (lf 860233) (lf 860233))) (node (node (lf 1302663) (lf 3457393) (lf 7453376409769309945894) (lf 1302663)) (node (lf 7449600047) (lf 109957874253848) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1008918473428697164) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 972859992816402452) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 864776894657298443) (lf 118761215950928) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1035922479141011500) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 936833392740794394) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007229) (lf 6125012669280108625942) (lf 2007229) (lf 2007229))) (node (node (lf 10671579287) (lf 17046757502) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 819286) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 936857581996605510) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293463) (lf 972867689800564762) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 7010528450110397169700) (lf 2483134469)) (node (lf 11745468587) (lf 1008926172627337306) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 9371846814931498893376) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248842) (lf 7010528436916257636364) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5436219409) (lf 3219847) (lf 909828291207708714) (lf 5436219409)) (node (lf 401453) (lf 123155772080156) (lf 401453) (lf 401453)) (node (lf 6510223437) (lf 1035951066443415638) (lf 6510223437) (lf 6510223437)) (node (lf 991349) (lf 7305631310497920057364) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 11543863340) (lf 8560181070686570725444) (lf 8043618172539944263818)) (node (lf 69823216672815) (lf 17046683702) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 1103512761596231716) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 828752501456273430) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87046201075363972919820304) (lf 864793387331960843) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 136354877866086) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 134706148081774) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 8191147086930162090010) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3473755) (lf 7453340379872779288612) (lf 1138699)) (node (lf 11068532859376786292748) (lf 918820090991050776) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531337228) (lf 9371864833728054919240) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 936849886958714892) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 85771235328024) (lf 118759605272624) (lf 1220629)) (node (lf 102266595197074) (lf 85768618557468) (lf 102266595197074) (lf 102266595197074)) (node (lf 5704933443) (lf 9372063005305799114848) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7453232284685629177876) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 94567328940076) (lf 1044953874765250640) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 119859653066816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612319) (lf 1044926381270302758) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 3422904355) (lf 918839882200645643) (lf 3422904355) (lf 3422904355)) (node (lf 43435608825923) (lf 109956934729782) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777063) (lf 7453151215494289850380) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 8781587012478017601562) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 999900283084193824) (lf 155659)) (node (lf 11544076420) (lf 112159514984524) (lf 11544076420) (lf 11544076420)) (node (lf 5436416071) (lf 7379562422871689527354) (lf 5436416071) (lf 5436416071)) (node (lf 8121032807) (lf 7010456379322219577356) (lf 8121032807) (lf 8121032807))) (node (node (lf 918828891447050372) (lf 3359079) (lf 882806693175001126) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 105557411676184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 9150593976835685220424) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 8781587004781436207116) (lf 7315726417) (lf 7315726417))) (node (node (lf 86871553228934) (lf 9328951320) (lf 999903583229689918) (lf 86871553228934)) (node (lf 105016045559979) (lf 9150449846254446313516) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644776136) (lf 1103492969312894996) (lf 16644776136) (lf 16644776136)) (node (lf 9445854496202495295672) (lf 7305793440084505690132) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228128799) (lf 14630469643) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 126457528238156) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179297) (lf 122058139721822) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 8560289131788860375062) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1071975469308297248) (lf 1335435)) (node (lf 7046832167) (lf 119852807929867) (lf 7046832167) (lf 7046832167)) (node (lf 972891882211819716) (lf 981886980059775034) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16644907238) (lf 7453205258689818394636) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695903) (lf 3391859) (lf 972888581327110182) (lf 1695903)) (node (lf 16040468655) (lf 119853479051288) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 6711590996) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 6272586620770541846548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421711769747) (lf 918820090991050763) (lf 127557845844072) (lf 87421711769747)) (node (lf 864795044787617948) (lf 1116987273641754668) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 120410684874907) (lf 909815093511405600) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153055660864929980) (lf 8559982887014198624278) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14966579351) (lf 105557411676171) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (node (lf 9445746396616225063072) (lf 1103509465343000646) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162395) (lf 6494019610548032061466) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 7010555471708161441828) (lf 11074117765)) (node (lf 11745452195) (lf 1144034161448697946) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1144019866924793920) (lf 14698504387) (lf 14698504387)) (node (lf 130857051963562) (lf 8191120057635816423436) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812127763) (lf 3441021) (lf 8191210146121038413866) (lf 1812127763)) (node (lf 105564995961004) (lf 139648446742556) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858317001) (lf 1117019159478976598) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 8560009907512451268628) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 837764098019508268) (lf 999917877686157380) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 12482936890) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001951) (lf 134702523793446) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061708313116862) (lf 6494001593950499291158) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 123708011454623) (lf 102260219002891) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 102260219002934) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1103512766159634536) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211559) (lf 7453340374375221149722) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3244383) (lf 8560181053094384680996) (lf 614411)) (node (lf 97318390292621) (lf 11543085080) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 109957874352200) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 7305766414088694906892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182728842672787832836) (lf 1138712) (lf 7453340386469849055280) (lf 10182728842672787832836)) (node (lf 11437512784544503578662) (lf 102266124582956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 7453250299084138692628) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223348365) (lf 442379) (lf 1044957173837004894) (lf 88521223348365)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161129118) (lf 101166881873968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1008911876090232843) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512367419458) (lf 112155823800374) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407143526599) (lf 8559955859918876213260) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506477) (lf 7453223284083444187168) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 972885282389524512) (lf 548899)) (node (lf 6912663591) (lf 9060401236) (lf 6912663591) (lf 6912663591)) (node (lf 7047094345) (lf 900822185693216826) (lf 7047094345) (lf 7047094345)) (node (lf 8121032805) (lf 7674539165976971395084) (lf 8121032805) (lf 8121032805))) (node (node (lf 385041) (lf 3211631) (lf 118759605190694) (lf 385041)) (node (lf 3288719399) (lf 119852807667736) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1144024264971419720) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260282928) (lf 8781695091172493295628) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 86871553228934) (lf 139647305891864) (lf 118760410644548) (lf 86871553228934)) (node (lf 102816351084699) (lf 8265042159511796252716) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 101165137092630) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007725) (lf 7674755343157132083220) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 15033524320) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 14630469716) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709890961617) (lf 130854232744046) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326223) (lf 828750302701420570) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3342667) (lf 828753601907441700) (lf 1597603)) (node (lf 860197) (lf 6711590923) (lf 860197) (lf 860197)) (node (lf 1044953874766045380) (lf 1144016568390025274) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040960227) (lf 972867688861040652) (lf 16040960227) (lf 16040960227))) (node (node (lf 2214731789) (lf 3375481) (lf 8560226090190170095654) (lf 2214731789)) (node (lf 12819226791) (lf 10469425180) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 126450683117652) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 7305604288900155785236) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 85771235803164) (lf 7453367415764194721854) (lf 120407060603027)) (node (lf 35738356244511) (lf 13690830902) (lf 35738356244511) (lf 35738356244511)) (node (lf 990912328639266970) (lf 1044923082735419424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 14093884496544902529086) (lf 828750302432985110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528793629) (lf 9328836662) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 139652607492186) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 1103509465611436106) (lf 1892579) (lf 1892579)) (node (lf 3293467) (lf 7453250302382673575962) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 8781442902787499622436) (lf 13221798021)) (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 9371981922920320254016) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 7453277316283856453644) (lf 892973) (lf 892973))) (node (node (lf 12013707411) (lf 3359103) (lf 972888581595545642) (lf 12013707411)) (node (lf 12886352046) (lf 900805693153017884) (lf 12886352046) (lf 12886352046)) (node (lf 1008921229322191048) (lf 8486511200076538052698) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 7010501419716539875348) (lf 8121147447) (lf 8121147447))) (node (node (lf 10477894764999764770828) (lf 94563637493771) (lf 8191264204709729747014) (lf 10477894764999764770828)) (node (lf 140200686117051) (lf 12483067962) (lf 140200686117051) (lf 140200686117051)) (node (lf 105784551419033653416149022) (lf 1103490771497566246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249067201) (lf 8191102048734865047574) (lf 17249067201) (lf 17249067201))) (node (node (lf 1008911880453079196) (lf 981886979388424203) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342723) (lf 1035930175722176566) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798918) (lf 6051198665889813790732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424553) (lf 8560181047596826542106) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1663115) (lf 3408225) (lf 999917875538673700) (lf 1663115)) (node (lf 130303739125901) (lf 12885426200) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 981894675970048072) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 7453367388276404027404) (lf 16040911023) (lf 16040911023))) (node (node (lf 10470203538) (lf 105562176487448) (lf 972888581998198832) (lf 10470203538)) (node (lf 1573049) (lf 11543412780) (lf 1573049) (lf 1573049)) (node (lf 1531287650685304852) (lf 134702523580428) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956299993) (lf 8560081965106489327636) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 121506840682637) (lf 12483387450) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 13422477384) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1103490772168654896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 972881983183503382) (lf 3178761) (lf 3178761))) (node (node (lf 15235080355) (lf 109960223162440) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 139646433132598) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 828744804203675660) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473719) (lf 7453232291282698944544) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 972888580924456992) (lf 1204357)) (node (lf 1035923583015338118) (lf 119856096297044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 9371846811632964010042) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032805) (lf 8781343810401557757964) (lf 8121032805) (lf 8121032805))) (node (node (lf 9961593105864873607178) (lf 3342703) (lf 7453340380972290916390) (lf 9961593105864873607178)) (node (lf 4228243499) (lf 1144016568389681176) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1117004865827668044) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 6124994653782087483412) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 10470121500) (lf 1044943977549987910) (lf 2214797333)) (node (lf 846779546229620890) (lf 8265060173910305767468) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12765696388194831515674) (lf 118757323137046) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105565) (lf 972891878654083092) (lf 2105565) (lf 2105565))) (node (node (lf 10805829787) (lf 15435874315) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 16643981396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709622460577) (lf 936856482887630916) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 7453205266386399789082) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3490125) (lf 972868789983297572) (lf 172037)) (node (lf 90067113590792198824411146) (lf 136348502523990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 900825484362317888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7453232280287582666764) (lf 16040878283) (lf 16040878283))) (node (node (lf 401425) (lf 3473785) (lf 8560289140584953397286) (lf 401425)) (node (lf 4362477615) (lf 112160655638556) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412361) (lf 119853479051350) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 6272613642368306118676) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 85771235917852) (lf 8781560010671462629438) (lf 120409073901723)) (node (lf 69823350956087) (lf 15033172022) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 1103492970386636836) (lf 14832853149) (lf 14832853149)) (node (lf 141304358756543) (lf 972865490508840982) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53330676293661) (lf 9328951350) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 139653010145376) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1071971068376105040) (lf 1859747) (lf 1859747)) (node (lf 3473693) (lf 8781415875692177211418) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204805) (lf 3539287) (lf 909828290805055524) (lf 204805)) (node (lf 26941055082509) (lf 139646433263627) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 8265060189303468556360) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941709) (lf 8560081960708442816524) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 3473791) (lf 882806693846089776) (lf 14161207443)) (node (lf 3691405347) (lf 918820092602056732) (lf 3691405347) (lf 3691405347)) (node (lf 123159329734856) (lf 9371981937213971415130) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798679) (lf 8560027921910960783380) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 981879282806915083) (lf 8781587036667273412678) (lf 88521223397525)) (node (lf 140200551866527) (lf 109964048269376) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 118758396878886) (lf 123710025195679) (lf 123710025195679)) (node (lf 1157564758855778496) (lf 828759098526138390) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 2885984291) (lf 102263910334522) (lf 2885984291) (lf 2885984291)) (node (lf 109964384813188) (lf 1035933474257109046) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108608643271) (lf 828743704692031500) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195179) (lf 8560199061995336056858) (lf 3195179) (lf 3195179)))) (node (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 8781695104366632828964) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 704536) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1144024264971305032) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 8560181039900245147660) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830433718291) (lf 9060384792) (lf 1044953872617766960) (lf 47830433718291)) (node (lf 16644571321) (lf 11543543852) (lf 16644571321) (lf 16644571321)) (node (lf 52232641372183) (lf 1071933684980760588) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185305) (lf 909828289731313684) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117288054694580748428) (lf 13690830859) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421857) (lf 126457259802696) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457250336) (lf 1103512762401538096) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326217) (lf 7453376400973216923670) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 112159246434380) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 119853479051318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 7674521151578461880332) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 7674638256163890004000) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 909828290536620064) (lf 155653)) (node (lf 94569074278532) (lf 1008918473160097803) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 1117019159478976566) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 3457381) (lf 972874287675736102) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 16643981336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 9371927884122838220872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 8560199054298754662412) (lf 7449944145) (lf 7449944145))) (node (node (lf 10256777031044749778962) (lf 123154362794008) (lf 909831590682116158) (lf 10256777031044749778962)) (node (lf 11585104751532957909018) (lf 8265006130714777223212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354476007624) (lf 101165002874900) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445854497302812360888) (lf 1071957876316946452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 704523) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 119860458373196) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212065) (lf 114361558327376) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293453) (lf 972891878788300822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3260743) (lf 8781587015776552484896) (lf 1335431)) (node (lf 319525) (lf 126452897726548) (lf 319525) (lf 319525)) (node (lf 128107132035269) (lf 981886979388637242) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032777) (lf 7010483400919983849484) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 3482023) (lf 972886382303821862) (lf 1433735)) (node (lf 11879702699) (lf 1117002666804314136) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 1035940071327170636) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 8559964871516177481748) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 900805696441352220) (lf 999913478834339920) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 9371927868729675431980) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1103509462390210586) (lf 122610245066955) (lf 122610245066955)) (node (lf 1941725) (lf 7231817313704694988822) (lf 1941725) (lf 1941725))) (node (node (lf 12819095707) (lf 17046683659) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 15435874390) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 1103496271203270726) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326231) (lf 6272640667264605274138) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 7453250307880231714852) (lf 4630618117)) (node (lf 102815948431523) (lf 119853479051275) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698520779) (lf 918839882871832640) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248810) (lf 7305676342096147333132) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1204243) (lf 3375485) (lf 936849888971980842) (lf 1204243)) (node (lf 4362477613) (lf 10469802012) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 1117015860944044118) (lf 5436448785) (lf 5436448785)) (node (lf 958565) (lf 7453205263087864905748) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 94561624227851) (lf 8560199085085080240196) (lf 8043618171440365453450)) (node (lf 69823216672799) (lf 105565599039546) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034775) (lf 1103475378334548006) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061708850118878) (lf 7453223278585886048278) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 87046201075363972919787536) (lf 900822189384204346) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 139653412798566) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 130856380227694) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 909828290133966874) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106507) (lf 3490139) (lf 972881984123027492) (lf 106507)) (node (lf 11068532857727317475340) (lf 85767544340504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 109956934828104) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 999900281742016524) (lf 7449927727) (lf 7449927727))) (node (node (lf 46730922074131) (lf 94560952975371) (lf 999900284157935664) (lf 46730922074131)) (node (lf 30239992635415) (lf 1035913683048103964) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 1117019159478976612) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 972868788909555732) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914386186389) (lf 1116987274916986924) (lf 1071975472529522768) (lf 103914386186389)) (node (lf 1144019871287591070) (lf 123158187999296) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465621479630) (lf 1103512761730449446) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163))) (node (node (lf 6644129827) (lf 105558888153099) (lf 6644129827) (lf 6644129827)) (node (lf 47834058006599) (lf 981894675969933366) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288199) (lf 7674512144379207122956) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391789) (lf 999917874867585050) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 1044936279357980704) (lf 286731)) (node (lf 1368103) (lf 1117004866834595916) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 864793389747929146) (lf 7047028807) (lf 7047028807)) (node (lf 7047274569) (lf 7231817308207136849932) (lf 7047274569) (lf 7047274569))) (node (node (lf 918828892453707914) (lf 3408231) (lf 891813892429758502) (lf 918828892453707914)) (node (lf 8707709976289488437388) (lf 109955995058200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 9371954905720602493000) (lf 5436465227) (lf 5436465227)) (node (lf 7047094321) (lf 1071975467966119948) (lf 7047094321) (lf 7047094321))) (node (node (lf 86871553228934) (lf 126452897726488) (lf 1044939579503476798) (lf 86871553228934)) (node (lf 103916399648923) (lf 9371810775139363586092) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354476007624) (lf 936830094205911060) (lf 136354476007624) (lf 136354476007624)) (node (lf 1040507) (lf 7453367392674450538516) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 14630871130) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 136353133035596) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 134705745166440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244303) (lf 6051252716781923729434) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3195211) (lf 8781695102167609573408) (lf 1597579)) (node (lf 860199) (lf 119856096297046) (lf 860199) (lf 860199)) (node (lf 1044949476249747652) (lf 8486484160886587736122) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638249672) (lf 7674566187574735667212) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695919) (lf 3424627) (lf 8191264187117543702566) (lf 1695919)) (node (lf 11745452199) (lf 126450683117592) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 136347495612500) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 85771235786780) (lf 130856380727406) (lf 102815008792731)) (node (lf 1564735) (lf 12482723894) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 936836691275677728) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2089087) (lf 6051252714582900473878) (lf 2089087) (lf 2089087))) (node (node (lf 14966841503) (lf 5637586955) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 14630551642) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1103512763877933126) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 828755800259641370) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 7674638258362913259556) (lf 13221601413)) (node (lf 12550791339) (lf 123154362826848) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 9150593972437638709312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 8560054939110678544396) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 3473789) (lf 972885283060613162) (lf 3422773267)) (node (lf 105564995961004) (lf 85768618295324) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573325) (lf 1144040757645852758) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 6125057704176870785044) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 864785690750451723) (lf 1044953873959944260) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 12482953274) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 101166210834470) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148553160883421374) (lf 828753600967917590) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454621) (lf 102263910203450) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021381) (lf 981886979388424246) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227943) (lf 7674701303260138422298) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155211) (lf 3318163) (lf 7674755351953225105444) (lf 1155211)) (node (lf 130304007577771) (lf 864785690750451736) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 1035937872303784008) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 7453340366678639755276) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980732527781374738436) (lf 9060139032) (lf 972881984928333872) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 105564659515436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119860928987282) (lf 1103473177566429196) (lf 119860928987282) (lf 119860928987282)) (node (lf 206716307161204) (lf 828759098391920660) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 103914654638229) (lf 1138742) (lf 1071984269159415912) (lf 103914654638229)) (node (lf 175926223028272) (lf 139650862661696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 134702523875376) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3514795) (lf 1044936278686892054) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 105559827677195) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347394) (lf 112156897542198) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143526567) (lf 8781316788803793485836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359031) (lf 972867690203217952) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506497) (lf 8560172043696106668064) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 5772050443) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12101532530700077023300) (lf 900822185827434554) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047258185) (lf 972862191302819852) (lf 7047258185) (lf 7047258185))) (node (node (lf 253963) (lf 3244399) (lf 999900283486847014) (lf 253963)) (node (lf 4228259887) (lf 6711328792) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 9150620998433449492552) (lf 5302214727) (lf 5302214727)) (node (lf 1657384043480219696) (lf 5682272796012252938260) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 18143619768341) (lf 774704907143184412) (lf 936857586492899398) (lf 18143619768341)) (node (lf 855787295844221098) (lf 900814490185564204) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765696389844703002698) (lf 909809595953266710) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 208915397509228) (lf 972888580119150612) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 4228112407) (lf 819211) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 15033172052) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890961569) (lf 1103492972131467326) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7010510435711887654948) (lf 7158066364012550996100)) (node (lf 860209) (lf 9328951382) (lf 860209) (lf 860209)) (node (lf 1663051) (lf 9371981919621785370682) (lf 1663051) (lf 1663051)) (node (lf 16040960203) (lf 6272640659568023879692) (lf 16040960203) (lf 16040960203))) (node (node (lf 3288473613) (lf 3408249) (lf 8781587019075087368230) (lf 3288473613)) (node (lf 16040452263) (lf 102265050841116) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 136347495727188) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7453178241490100633620) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 981870486713761803) (lf 7674755366246876266558) (lf 120409073885339)) (node (lf 69823350956091) (lf 688182) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 1103473179177041956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 14093884496544902398014) (lf 7231844335302459260950) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 35736342732825) (lf 123154362794038) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 15033204832) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 118761215451216) (lf 15504007363) (lf 15504007363)) (node (lf 3326235) (lf 7674611231267590848538) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 3408215) (lf 855785095276511268) (lf 1237127)) (node (lf 26941055131685) (lf 1144037459110920203) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 918844280784126024) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7674638245168773726220) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 3383707) (lf 8560199070791429079082) (lf 14161191059)) (node (lf 12886352044) (lf 8265042150715703230492) (lf 12886352044) (lf 12886352044)) (node (lf 114912791199944) (lf 1035947767908565082) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 7453223277486374420500) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279039888305635348) (lf 94567328809004) (lf 8781560015069509140550) (lf 1279039888305635348)) (node (lf 140200686117039) (lf 126456320278586) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 1103492970520854566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249018081) (lf 8560036930209727168534) (lf 17249018081) (lf 17249018081))) (node (node (lf 123158188531870) (lf 981886982677020730) (lf 123158188531870) (lf 123158188531870)) (node (lf 112713432342661) (lf 900825483422728246) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457321) (lf 7674755346455666966554) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3440993) (lf 1044953871812460580) (lf 1155085)) (node (lf 103915728511141) (lf 13422362648) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1008916274136924232) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 8191237151226128269324) (lf 17114718415) (lf 17114718415))) (node (node (lf 10000416900) (lf 105557411430411) (lf 8560199074089963962416) (lf 10000416900)) (node (lf 16644571321) (lf 11543429164) (lf 16644571321) (lf 16644571321)) (node (lf 12544308434414017740820) (lf 936825696159399948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956299961) (lf 855785094202769428) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 103914386137229) (lf 12886007872) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 119860189937736) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818512) (lf 1103496269726875696) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 109960223178824) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 119852807929910) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 7010438364923710062604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 972868789714862112) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8191264183819008819232) (lf 1335429)) (node (lf 126455045701766) (lf 123154362794068) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311039013063) (lf 918836584202731578) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258185) (lf 6051252709085342334988) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302667) (lf 3375473) (lf 972881984257245222) (lf 1302667)) (node (lf 7449468971) (lf 900825483422728216) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1144026463994544204) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899))) (node (node (lf 1261025489527685140) (lf 85765531074571) (lf 1071965575314260038) (lf 1261025489527685140)) (node (lf 855786745484361882) (lf 918828888695078956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825607806998102042) (lf 765696606900404250) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105533) (lf 999917874464931860) (lf 2105533) (lf 2105533))) (node (node (lf 10805829783) (lf 16644104312) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 17046683732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345441441) (lf 118760410144836) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3178833) (lf 8191102056431446442020) (lf 303109)) (node (lf 10994466657705893576714) (lf 139646433148939) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 8265042170506912530496) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 8191102043237306908684) (lf 16040878251) (lf 16040878251))) (node (node (lf 663569) (lf 3506553) (lf 8781650069469870669862) (lf 663569)) (node (lf 401455) (lf 10469670940) (lf 401455) (lf 401455)) (node (lf 6510223439) (lf 1035947767908483158) (lf 6510223439) (lf 6510223439)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 1116978478823964700) (lf 999917877283504190) (lf 120409073868947)) (node (lf 34638576148527) (lf 819254) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1103496268921569316) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388959) (lf 8560009908611962896406) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 53330676293657) (lf 126452897726518) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 15435874404) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 122060287205470) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490077) (lf 828759098794573850) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204817) (lf 3359067) (lf 936849888569327652) (lf 204817)) (node (lf 11068262641749675245580) (lf 1117019160754192486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386436) (lf 918844281857867848) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941677) (lf 8781442889593360089100) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 3506559) (lf 891813893100847152) (lf 12013756563)) (node (lf 3691405331) (lf 85767679016988) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1117015860944076896) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 6494001592850987663380) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 981879286095626284) (lf 999917877820375110) (lf 88521223397517)) (node (lf 864796144299262110) (lf 112163071557696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140202833862863) (lf 1103503965637296166) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 972874286601994262) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 1035930178205564986) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 1144019866924613686) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608643239) (lf 7010429357724455305228) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244331) (lf 972891879056736282) (lf 3244331) (lf 3244331)))) (node (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 828755801064947750) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 14630469656) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 8265123239698251857992) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 8781541968785162420236) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 30238650343447) (lf 9328820248) (lf 1071975470382039088) (lf 30238650343447)) (node (lf 16644571321) (lf 126455380754476) (lf 16644571321) (lf 16644571321)) (node (lf 12618104422856248672326) (lf 1103512759985618956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185273) (lf 936849887495585812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615939732) (lf 1106004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389105) (lf 136352864600136) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 134703329247300) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 6778298403) (lf 112155958018059) (lf 6778298403) (lf 6778298403)) (node (lf 1035937878814244998) (lf 123152013983798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 8191029985643268849676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473723) (lf 972874287273082912) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 936849888300892192) (lf 286725)) (node (lf 11074289796) (lf 1008918476045942860) (lf 11074289796) (lf 11074289796)) (node (lf 57729259987013) (lf 1144040757645852726) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 6493947545257412608012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774704907278172292) (lf 3506533) (lf 8560081975002093977638) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 17046683672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1008916274405441608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 8781559983183671934988) (lf 7449944113) (lf 7449944113))) (node (node (lf 10256777044239291973655) (lf 123154631229464) (lf 936853188446388286) (lf 10256777044239291973655)) (node (lf 11585104751532957843482) (lf 864785693166534700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15034163400) (lf 882786899080019988) (lf 15034163400) (lf 15034163400)) (node (lf 9445854497302812229816) (lf 7453340371076686266388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214846491) (lf 1138774) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 123158993305676) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179345) (lf 16443441336) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 8560226081394077073430) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3342663) (lf 999917875270238240) (lf 1597575)) (node (lf 7046750245) (lf 136348770959444) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906181) (lf 1144016568389894202) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 7231844329804901122060) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695879) (lf 3506545) (lf 8191246172719034187814) (lf 1695879)) (node (lf 11879702695) (lf 112156897542168) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1117004865827799116) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 900805696709787676) (lf 1044949475108126800) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 1008900881242652716) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 1103473178908606496) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941693) (lf 7453178242589612261398) (lf 1941693) (lf 1941693))) (node (node (lf 14966579355) (lf 102258474139659) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 16643981398) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 118760544362566) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490073) (lf 828753601236353050) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 972870989006585892) (lf 4630683653)) (node (lf 11611234467) (lf 1117012563684425818) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 9371864829330008408128) (lf 13893198019) (lf 13893198019)) (node (lf 130857723052202) (lf 7453250294686092181516) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1543675923) (lf 3391869) (lf 1044936280029069354) (lf 1543675923)) (node (lf 532529) (lf 126454307012636) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 126450683117654) (lf 6510223433) (lf 6510223433)) (node (lf 958549) (lf 7674566191972782178324) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 94567328563244) (lf 972891881875308612) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 109963645616186) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 1103478676869480486) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153061708850118846) (lf 972867689532129302) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 106113677910173) (lf 918836583665713163) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 139654620758136) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 1103509466953613406) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277089) (lf 936849887898239002) (lf 3277089) (lf 3277089)))) (node (node (node (lf 221195) (lf 3539291) (lf 972885282657959972) (lf 221195)) (node (lf 11068532859376786243596) (lf 85768618082328) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323595) (lf 981894675970031688) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 1044936278015803404) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190542357) (lf 94567328481304) (lf 1044936280431722544) (lf 46731190542357)) (node (lf 34638307581975) (lf 1144000075715608604) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 16443179131) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 8191102047635353419796) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1144008871808172043) (lf 8781650092559614853200) (lf 103914386186381)) (node (lf 1144019321196232862) (lf 12885721152) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1008928926708908190) (lf 101166479269930) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 981890277923356683) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1117002666804314166) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 972858892767887372) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440941) (lf 8781650062872800903194) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 7453340377673756033056) (lf 286739)) (node (lf 3691307043) (lf 1117004867103031372) (lf 3691307043) (lf 3691307043)) (node (lf 5436416069) (lf 8486367067296275890234) (lf 5436416069) (lf 5436416069)) (node (lf 860263) (lf 7305604284502109274124) (lf 860263) (lf 860263))) (node (node (lf 139275) (lf 3424615) (lf 909828290939273254) (lf 139275)) (node (lf 1433647) (lf 112155286749208) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1035937872303915080) (lf 5436465223) (lf 5436465223)) (node (lf 1657385143260479568) (lf 8560289126291302236172) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10134634630) (lf 136348502523928) (lf 891820490707484740) (lf 10134634630)) (node (lf 105015911276699) (lf 7527172396562072010796) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1103473178237517846) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 139651667968076) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 127555697860712) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260687) (lf 6125039693076896153626) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3244363) (lf 6272640672762163413028) (lf 1335443)) (node (lf 401445) (lf 123151745466379) (lf 401445) (lf 401445)) (node (lf 1044953874296258756) (lf 9371927876426256826426) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136355080093896) (lf 8781370831999322030092) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 927837191354269830) (lf 3506547) (lf 8560199068592405823526) (lf 927837191354269830)) (node (lf 12819226795) (lf 136347495727128) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1035947767908483156) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 85770967367708) (lf 1044957171689521246) (lf 120407194837147)) (node (lf 35738356244535) (lf 12885426230) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 936836691678330912) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 69826438225983) (lf 6125039690877872898070) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8191210140627843104918) (lf 9060401206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 936859781019861066) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 7010528444612839030810) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 972874287541518372) (lf 11074183301)) (node (lf 12550758563) (lf 123152013983755) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1035933474257403968) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 8781415867995595816972) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 3506557) (lf 972886382572257322) (lf 10134659219)) (node (lf 11879694508) (lf 7379562406379015110684) (lf 11879694508) (lf 11879694508)) (node (lf 123709085573321) (lf 1144050653250650198) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 918828887084204043) (lf 1071975471724216388) (lf 15944730714125)) (node (lf 106115691405487) (lf 119859250413626) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 1103486373450989606) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067257) (lf 7453232285785140805654) (lf 17249067257) (lf 17249067257))) (node (node (lf 105563922088092) (lf 102260353220619) (lf 105563922088092) (lf 105563922088092)) (node (lf 97926090784102505085681668) (lf 1008908577555300406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 8560172040397571784730) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1269899) (lf 3342687) (lf 972891879727824932) (lf 1269899)) (node (lf 103915460059301) (lf 442392) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1117002666804412488) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 7674701295563557027852) (lf 17114718439) (lf 17114718439))) (node (node (lf 85771907383428) (lf 102263641554968) (lf 972885283463266352) (lf 85771907383428)) (node (lf 11437512780695877238806) (lf 109962706092076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 46734814781461) (lf 1103478675124649996) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307144808) (lf 7010555462912068419604) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 121506840682645) (lf 12483354682) (lf 8781695136252470034526) (lf 121506840682645)) (node (lf 175926223028256) (lf 112163608428616) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 101166881923120) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1144019866924613643) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854519879) (lf 1144026463994478646) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135805726941383) (lf 5682272791614206427148) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408183) (lf 8560027928508030550048) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 8560181050895361425440) (lf 1106053)) (node (lf 127005338427555) (lf 9328836692) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614661) (lf 8486403096093294919738) (lf 114912455614661) (lf 114912455614661)) (node (lf 860261) (lf 8191048000041778364428) (lf 860261) (lf 860261))) (node (node (lf 385035) (lf 3285391) (lf 1044936279760633894) (lf 385035)) (node (lf 7449485359) (lf 139646432886808) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 112156897607756) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 5903633724897170210836) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 10470088732) (lf 118760544862278) (lf 1677910037)) (node (lf 855787295844221082) (lf 9150485875051465343020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765696389844703002650) (lf 1103492969447112726) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105589) (lf 8191264177221939052564) (lf 2105589) (lf 2105589))) (node (node (lf 6375596055) (lf 1138788) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 819284) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890896033) (lf 936853183950094398) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 7231844337501482516506) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3391821) (lf 7453232293481722200100) (lf 1089541)) (node (lf 1333122667527847972) (lf 126452897726550) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 99739700883462732043010058) (lf 7527172407557188288576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960171) (lf 828753600296828940) (lf 16040960171) (lf 16040960171))) (node (node (lf 5435957261) (lf 3424633) (lf 999917875672891430) (lf 5435957261)) (node (lf 16040583343) (lf 105563585773596) (lf 16040583343) (lf 16040583343)) (node (lf 44535523156041) (lf 1117019159478976596) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 1008892084880637963) (lf 972888582937722942) (lf 102815008776339)) (node (lf 35738356211759) (lf 704566) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 1103478676735262756) (lf 15101305051) (lf 15101305051)) (node (lf 141304358887647) (lf 7453205264187376533526) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528777241) (lf 123151745204235) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 126458870415456) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 999913474338046032) (lf 15504007331) (lf 15504007331)) (node (lf 3375389) (lf 972870988335497242) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3424599) (lf 882806693040783396) (lf 1368199)) (node (lf 26941055131661) (lf 1144037459983581280) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 918844280918343752) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 972874285930905612) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 3408255) (lf 999917875941326890) (lf 10403111059)) (node (lf 1466419) (lf 900805694092541980) (lf 1466419) (lf 1466419)) (node (lf 123159329751244) (lf 1117012562409193562) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523800663) (lf 972867689397911572) (lf 8523800663) (lf 8523800663))) (node (node (lf 1279039888305635340) (lf 94563771711499) (lf 972891882009526342) (lf 1279039888305635340)) (node (lf 140200686117023) (lf 136351925076026) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 1103496269055787046) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249018049) (lf 7453250300183650320406) (lf 17249018049) (lf 17249018049))) (node (node (lf 123158188531868) (lf 1008908580441292858) (lf 123158188531868) (lf 123158188531868)) (node (lf 112163609419970) (lf 918839882200645686) (lf 112163609419970) (lf 112163609419970)) (node (lf 108203214782563847118569510) (lf 6272559594774731063308) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522857) (lf 972888580521803802) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 1071975469576732708) (lf 42334217805837)) (node (lf 97318390243469) (lf 13690830872) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 109957874368584) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 7453376395475658784780) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 109960223064088) (lf 972891880533131312) (lf 85771907383428)) (node (lf 16644571321) (lf 119858310889516) (lf 16644571321) (lf 16644571321)) (node (lf 1531287650685190164) (lf 936825696562053132) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905775456441) (lf 882806691967041556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 12885426187) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421881) (lf 123158724870216) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457250336) (lf 134704671359024) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227913) (lf 972885281718435862) (lf 3227913) (lf 3227913))) (node (node (lf 15235113123) (lf 1117002667811340360) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 6711590966) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 7231799293808627335180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 8560036935707285307424) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 8781559994178788212768) (lf 1597573)) (node (lf 126455515504774) (lf 123154631229524) (lf 126455515504774) (lf 126455515504774)) (node (lf 128107132035271) (lf 8043699252721969889338) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 6125039685380314759180) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 3408241) (lf 7453367402570055188518) (lf 1433739)) (node (lf 4228243495) (lf 1144019866924613656) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 112156897624140) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 7453160227091591118868) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 837755296490422283) (lf 936859785516154954) (lf 1269787)) (node (lf 12953559227) (lf 9150503889449974857772) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 101165405528090) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007277) (lf 8560289130689348747284) (lf 2007277) (lf 2007277))) (node (node (lf 12819112095) (lf 16643981323) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 14630469718) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 1103509465208782916) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227927) (lf 6493992588950267789338) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3211601) (lf 8560036937906308562980) (lf 565253)) (node (lf 10994520702000933650442) (lf 139647305891926) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 900825485301841984) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 8560036924712169029644) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 3539321) (lf 8781695105466144456742) (lf 3288604689)) (node (lf 4362477615) (lf 10469687324) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 1117012562409111638) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7010483405318030360596) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 1144000075715018763) (lf 7674737355146901635140) (lf 6862900449933387776138)) (node (lf 34638576148511) (lf 15435874358) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304989) (lf 1103509463061299236) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 6272631657866327261206) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87045020344130017658339344) (lf 139647037456438) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 16643981412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 134705745428584) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 7453277323980437848090) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598041) (lf 3391835) (lf 118759605174308) (lf 598041)) (node (lf 11068532859376786292772) (lf 1144050654123114616) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 8486421118188385828936) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 855785093665898508) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 3539327) (lf 909828291610361904) (lf 14161240211)) (node (lf 12550824099) (lf 981870486714220572) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1144037459110953056) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914654638235) (lf 1008900880973791243) (lf 8560289158177139441734) (lf 103914654638235)) (node (lf 1144019871287689390) (lf 12885590080) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202833862815) (lf 999890384996515878) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 8560081966206000955414) (lf 3195139) (lf 3195139))) (node (node (lf 3422871587) (lf 1116994971498381370) (lf 3422871587) (lf 3422871587)) (node (lf 112163609419908) (lf 918844280247222326) (lf 112163609419908) (lf 112163609419908)) (node (lf 135805726957799) (lf 7231790286609372577804) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260715) (lf 8191291202118238208026) (lf 3260715) (lf 3260715)))) (node (node (node (lf 95118293049477) (lf 3375461) (lf 7453250308979743342630) (lf 95118293049477)) (node (lf 103915460010125) (lf 15033171992) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 981894676641169480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 7674755338759085572108) (lf 7449976937) (lf 7449976937))) (node (node (lf 47832447000599) (lf 9060401176) (lf 8781695110963702595632) (lf 47832447000599)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672278) (lf 1071933685383413772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956054201) (lf 118759605043220) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8117414157133615939724) (lf 688139) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389089) (lf 139651399532616) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556703776) (lf 134703463465030) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195149) (lf 972888580253368342) (lf 3195149) (lf 3195149))) (node (node (lf 6778363941) (lf 112159514869836) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 126450683117622) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 8781325796003048243212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 8560081971703559094304) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 118759605141536) (lf 548869)) (node (lf 94569074278532) (lf 112156897542155) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 1144050653250650166) (lf 4899528773) (lf 4899528773)) (node (lf 7047274597) (lf 828747003226963980) (lf 7047274597) (lf 7047274597))) (node (node (lf 918820095354028164) (lf 3539301) (lf 855785095410728998) (lf 918820095354028164)) (node (lf 8707709976289488486540) (lf 102258474139672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 8486511190180933402696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 8191291194421656813580) (lf 7449747505) (lf 7449747505))) (node (node (lf 10256777044239291965458) (lf 9060515864) (lf 118760007991358) (lf 10256777044239291965458)) (node (lf 11585104749883086422042) (lf 8486367059599694495788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644833497) (lf 909808496441638932) (lf 16644833497) (lf 16644833497)) (node (lf 9187586568371679461560) (lf 972881983049285652) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214846487) (lf 14630838362) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 13691027532) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 14497022075) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162383) (lf 999917874599149590) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3408201) (lf 1044953871544025120) (lf 1204363)) (node (lf 401447) (lf 139646433132555) (lf 401447) (lf 401447)) (node (lf 128107668971721) (lf 102261292974138) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 7305631306099873546252) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 3359091) (lf 7674755353052736733222) (lf 1433759)) (node (lf 12819243183) (lf 6711574552) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1144026463994675276) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 918820094950866972) (lf 122060287705182) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1035922479141126188) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 134702523744288) (lf 122610245001371) (lf 122610245001371)) (node (lf 1810621) (lf 7674539171474529533974) (lf 1810621) (lf 1810621))) (node (node (lf 12819095703) (lf 102263909990454) (lf 12819095703) (lf 12819095703)) (node (lf 6644342851) (lf 17046683734) (lf 6644342851) (lf 6644342851)) (node (lf 9445746397715736690848) (lf 999907976779907142) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522841) (lf 7453232287984164061210) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 828759099465662500) (lf 10000375941)) (node (lf 12550774955) (lf 1144034160575987723) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1035933474257272896) (lf 14698537163) (lf 14698537163)) (node (lf 129757540335786) (lf 972870987395973132) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812111379) (lf 3416479) (lf 7453340383171314171946) (lf 1812111379)) (node (lf 106114751783085) (lf 136349911810076) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 139646433263702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 972865490374623252) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 837764092583575563) (lf 8560226106682844512324) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 112162668904506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701911) (lf 101166210785318) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708849987774) (lf 8560027923010472411158) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 123705863954589) (lf 918836587893719098) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 900822184887795766) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1071978764957499486) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 999900282681540634) (lf 3326241) (lf 3326241)))) (node (node (node (lf 352267) (lf 3162463) (lf 8560172045895129923620) (lf 352267)) (node (lf 97318390292645) (lf 1035913683047514136) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1008916274136907848) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 7231979437793722482700) (lf 8523735087) (lf 8523735087))) (node (node (lf 46730922074117) (lf 1105944) (lf 1071957878195994672) (lf 46730922074117)) (node (lf 11437260579116744491030) (lf 11543167020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569923) (lf 134705744666728) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 8560036929110215540756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506572230797) (lf 1105974) (lf 8781695128555888640080) (lf 121506572230797)) (node (lf 1581121) (lf 126456722931776) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479582) (lf 1103492970789290026) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3449251) (lf 118759605059606) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 1008911878707740736) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1144024264971190326) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 8191020978444014092300) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 6125057710773940551712) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 7305793446681575456800) (lf 548883)) (node (lf 6912532515) (lf 1144026463994478603) (lf 6912532515) (lf 6912532515)) (node (lf 7047028805) (lf 7527172404258653405242) (lf 7047028805) (lf 7047028805)) (node (lf 8121032807) (lf 7453178237092054122508) (lf 8121032807) (lf 8121032807))) (node (node (lf 253969) (lf 3457383) (lf 936849888703545382) (lf 253969)) (node (lf 3288719403) (lf 5637586968) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1117002666804543560) (lf 6376005711) (lf 6376005711)) (node (lf 1657385143260479536) (lf 8781650055176219508748) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10604437638) (lf 139647037456408) (lf 936856486981271620) (lf 10604437638)) (node (lf 105015911211163) (lf 900814489246040108) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905995) (lf 134702523662358) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007675) (lf 7453376399873705295892) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 15033171979) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 704596) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490593) (lf 134706147819630) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293455) (lf 6272613645666841002010) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3293515) (lf 6494001601647080685604) (lf 1597587)) (node (lf 7046832165) (lf 123154631229526) (lf 7046832165) (lf 7046832165)) (node (lf 1044953874766045382) (lf 1008908577824047162) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16644907208) (lf 7453223273088327909388) (lf 16644907208) (lf 16644907208))) (node (node (lf 139277) (lf 3252619) (lf 972891879862042662) (lf 139277)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1117012562409111636) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7231817312605183361044) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 85767678558219) (lf 1071984267011932264) (lf 102814874558611)) (node (lf 35738356244527) (lf 13422362678) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253801626) (lf 118757994225696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 14093884496544902529118) (lf 6493974572352735019030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 5771804683) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 999910175803162698) (lf 6913024035) (lf 6913024035)) (node (lf 3277083) (lf 7305676349792728727578) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 8560081973902582349860) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 123154631262304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1144019866924908608) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 828759097855049740) (lf 893005) (lf 893005))) (node (node (lf 10403094675) (lf 3539325) (lf 7674755355251759988778) (lf 10403094675)) (node (lf 105564995961004) (lf 900805693018800156) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 1008926170010091610) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 828752501322055700) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 918828891312324652) (lf 8560289157077627813956) (lf 18143888187405)) (node (lf 106115691405471) (lf 123157785346106) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1103489671985922086) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067233) (lf 972868789043773462) (lf 17249067233) (lf 17249067233))) (node (node (lf 123156108132508) (lf 102263910219834) (lf 123156108132508) (lf 123156108132508)) (node (lf 97926681079912863791333380) (lf 102261292744758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1400971) (lf 3375457) (lf 8560226089090658467876) (lf 1400971)) (node (lf 95119232770189) (lf 12482723864) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1144024264971288648) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 8191210129628363997196) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771907383428) (lf 102263909990424) (lf 8560172052492199690288) (lf 85771907383428)) (node (lf 11437512784544503480342) (lf 112161729380396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1531287650685304900) (lf 792710508485935116) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956300009) (lf 972874286467776532) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 103914654638221) (lf 12482723851) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 13422461000) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 1103489672657010736) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 7453340372176197894166) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 918844284475113544) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854511682) (lf 6711574582) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424567) (lf 828753601639006240) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7674755349754201849888) (lf 1138821)) (node (lf 95668720124038) (lf 119852807913483) (lf 95668720124038) (lf 95668720124038)) (node (lf 119310502125765) (lf 9150485882748046737466) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 8559982881516640485388) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 3309935) (lf 1071957877524906022) (lf 647215)) (node (lf 3154468903) (lf 864793387331960856) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1035940071327039564) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 6051207677487115059220) (lf 1007735) (lf 1007735))) (node (node (lf 2214797335) (lf 10469212171) (lf 999907981276201030) (lf 2214797335)) (node (lf 855787295844155546) (lf 918828887621337132) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696389844702937114) (lf 936831193717538838) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105581) (lf 8781559987581718446100) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 15435874388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345441489) (lf 118760007491646) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227925) (lf 7305631313796454940698) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3457357) (lf 7674593222366639472676) (lf 106501)) (node (lf 1400875) (lf 126453166162006) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 900825484228100160) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906463915) (lf 7305658327697637818380) (lf 15906463915) (lf 15906463915))) (node (node (lf 270353) (lf 3449251) (lf 1044953871946678310) (lf 270353)) (node (lf 1450033) (lf 109961632350236) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1144050653250650196) (lf 5436465229) (lf 5436465229)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 85768618082315) (lf 8191264200311683235902) (lf 120407194820755)) (node (lf 35738356211743) (lf 14630469686) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853197) (lf 134702523777060) (lf 14832853197) (lf 14832853197)) (node (lf 141304358887615) (lf 7674566193072293806102) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53328528777233) (lf 6711328779) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 136354475212896) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 1103509466014089296) (lf 1859779) (lf 1859779)) (node (lf 3440925) (lf 8191120065332397817882) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3490135) (lf 891813892295540772) (lf 1630343)) (node (lf 24741897609229) (lf 136348770959460) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8043699260418551283784) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8191147079233580695564) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 3441023) (lf 855785096081817648) (lf 12013723795)) (node (lf 3959873587) (lf 8486403079600620503068) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751240) (lf 1144034160576069722) (lf 123159329751240) (lf 123159329751240)) (node (lf 8523800631) (lf 8191093040436098662420) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279038238836817932) (lf 94567328825388) (lf 8560226107782356140102) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 139650460008506) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 134704671277094) (lf 140202833862875) (lf 140202833862875)) (node (lf 17248821441) (lf 8191120063133374562326) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 102261292744715) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 105559827677238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 6493920523659648335884) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162411) (lf 8191264180520473935898) (lf 3162411) (lf 3162411)))) (node (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 8560289139485441769508) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 688152) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1117002666804428872) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452495) (lf 8191246158425383026700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10470203524) (lf 112159514787864) (lf 999917876343980080) (lf 10470203524)) (node (lf 2031801) (lf 123156845821996) (lf 2031801) (lf 2031801)) (node (lf 47834326425623) (lf 999876090942701580) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 891813891221798932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6936696433977169445004) (lf 13422878792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421873) (lf 13422592072) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818464) (lf 1103509463866605616) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260681) (lf 8560172038198548529174) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 112159246417996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 136347495612470) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8781695141208057757862) (lf 7453160222693544607756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 7453250305681208459296) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 972891879459389472) (lf 1138823)) (node (lf 1035923583015338118) (lf 6711574539) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 918836585276473402) (lf 128107668906183) (lf 128107668906183)) (node (lf 991337) (lf 6272613637970259607564) (lf 991337) (lf 991337))) (node (node (lf 1695883) (lf 3441009) (lf 8560172046994641551398) (lf 1695883)) (node (lf 7449468967) (lf 109956934729752) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1035940071327055948) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 7674521155976508391444) (lf 1007699) (lf 1007699))) (node (node (lf 50031738724379) (lf 837755301926486044) (lf 999910180299456586) (lf 50031738724379)) (node (lf 12685107373) (lf 94564711563308) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 1103492969715548186) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007261) (lf 5903651740395191353366) (lf 2007261) (lf 2007261))) (node (node (lf 14966595743) (lf 16644137080) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 15033172054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005191888) (lf 1103512763743715396) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277079) (lf 7453223280784909303834) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 102816082665643) (lf 1008926169741606923) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 9150485886046581620800) (lf 120410282221763) (lf 120410282221763)) (node (lf 15235375275) (lf 8781397853597086302220) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436088337) (lf 3187075) (lf 972874287944171562) (lf 5436088337)) (node (lf 4362477613) (lf 119857237147676) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 123152013983830) (lf 5436448841) (lf 5436448841)) (node (lf 1108019663920054450) (lf 7231844334202947633172) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043492070650799079562) (lf 11543085067) (lf 972886384317087812) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 16643981366) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 1044925281758674980) (lf 14832738461) (lf 14832738461)) (node (lf 140204310257855) (lf 6493992586751244533782) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87046200935750735069642768) (lf 139646432886795) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 17046683748) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 127557845344360) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 7674638252865355120666) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188989885655154692) (lf 3440987) (lf 1044936279626416164) (lf 1188989885655154692)) (node (lf 90673421184014633310388236) (lf 10469212184) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 9150503904843137646664) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 909828289194442764) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1105931) (lf 936849889374634032) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 981870486714236956) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 7010510426915794632724) (lf 17114800375) (lf 17114800375))) (node (node (lf 121506840682651) (lf 1008900883859898412) (lf 8781650087062056714310) (lf 121506840682651)) (node (lf 1144019871287689374) (lf 12885606464) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140202699612367) (lf 1103509463195516966) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675))) (node (node (lf 6644097059) (lf 1144016568389681163) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 109956800512054) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 7305577262904345001996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309867) (lf 8560226083593100328986) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112710479093893) (lf 3391845) (lf 828759099599880230) (lf 112710479093893)) (node (lf 130303739076749) (lf 819224) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8486484168583169130568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 972888579582279692) (lf 7449976913) (lf 7449976913))) (node (node (lf 47832446984211) (lf 119855827861528) (lf 882809992917844030) (lf 47832446984211)) (node (lf 34638576050203) (lf 139649520484396) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104419007622332438) (lf 1103473178103300116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136904835801273) (lf 999900282278887444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117414155484147122316) (lf 1138772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744825) (lf 13690896460) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212121) (lf 108864000188486) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244301) (lf 8191264178321450680342) (lf 3244301) (lf 3244301))) (node (node (lf 94569074278532) (lf 981896874993221643) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 136347495727158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 6051225687487578062860) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 8781442900588476366880) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p36589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15410e52ff806e01ea97ec48b07524bee20483eaa5f3166426b522784ea489a952c03b03b24a9411e47918f22026297bc25105994bd608b8102a5e7029c16652f18eea20fa977c0a70142085a3c3c78701314b9e97380989153231c45486a8a5db106c26b52eb807a103c02f52e986ce0b42973c78d100b22544025251813249440e152e584a20b22971c38d25c309d416952df90d61f7a96ec0cd0223014c08852cf831e019496752db80a6033496b481b915e206a96cc1e7050d1f3606687cc821b014c08652d78336042a412c80910494b561bd82d0a5a71b9417b52d1819a03ca967c3450242201c43587b0a4e749cc04c52cd809209bc0f381fe8f131e2404c525785fe026492b81208f2b00e405b814900be1e5407452cb815e01dc02f92c98eea1dfa963c0c9020108e617f8238a58b138c2a18514a587150c66e529980aa4a62960c0a705a14afe0338238a57b08d43e988b8a52f1b0494b52bb857e0dca95cc33306d54ade46a87f7918e1fda95ac8950fb94ace37f82faa563210c404878487ef015c25083ab07ed4abe02680f2a55b1f7c4358782a55709d416452a9854a0b4293dc06b04ea49ea953c8b5101d4a963ef801310d61d82951c27505994a8615282168dd31ba494fc7131166231c46247d391461f4a94ec6ff05ed4a6e02980cd02191bae36084df0dd54a661529242a3db47b42bb52978d961ba294ac8d510bb231c42e5293883a134a948c2c506d522d645b88b48f1f1e3c04c484790ae21e446d480b918e211a3fac36b10161fd2399c6d50a8e1cca8c7c603231d48de16b833f0605234646988d1246d1e563ca88c10ee54a3e25280aca51b12c42b4528b83460d92922c09b24891f3602981a7021119a63c687cd013219a4109525584761f6604c92550fb11f5e45f87d6a51302a40558364a50f076c2e782128f9722bc3e552858f861dd64578774a50702649338106a503234c3fa477d91821df28c9c6a90e26464c453527f8ede1cca93ed17f10f91f3e35487cf10f949ee0248084a4f323043ec527783960e7a93ac1850296026403c92738f0e22fc3bd4765904a02643b287908f171e2c04c527181320fac3c58821915e2082937c3a909f20fba936c0c924c949ae0389269893e02b2932d26501311e76457879ca4cf1e74457878aa4cb1e348ea8100a4c701ac0b492448f3322fc3cc52478132491c3b852618562497e02a8216a4bb22543d7525b831a040292cc8c10f55207645f881ca4af1eac92ac8c10f11494e3df81bea4a3491c3df414180da0502927c0cd02111e7e3cf88950f9949363cc88bf0ee1492e3e0924991821e523e7c8d3114d1d8e3b187ce84131f3c04c87630f1d0806100801b0411051603680d50289491e45f8786a48b011c042524383ca085a920c8d911431a3c3b4c769114148fe3658731247b4604373523b854e46b28c1c7310edf23443b788c391861c4a3f9c06d02890d7e365918286bb0d7c053835c8edb1db43f9476b83de07c435f46eb89e22134375876b117548e60da857682a7047c0a952378d96485a901d2030fe91d9e45a8767101e0daa91ac6c509ba13c2919c6d907ca13ea918c0ab0ad5486e389857924362312917c577245b21dc3b5881306d948ae0f5803290171dbc40552298d8a1374439884909e1489e0248202a44b1b5c399522390161fae46987eaa4430b148d1521f8ae64876423921b918e21c290cc1b906d9485e3858732a42b1b043755213898a15ca908c5370e51483e26e91f8a41b03f4175520b8f6e212645b884890b7216c46987b4a4131b7c3a247a58ed61e92903c86310f21ff2902c8d310b5480e46988b0a403072c2d451ff8ece1fbc17548ab8a2a1aa442f88b7115547f627d91fb908a21464698850a3f31b7407e84fca3371ab48cd51f7864a1ca28fac2ad049d47ce32c8537088611f28f8c70b0e5e1a3446888d3113547be2b991ed916a22dc43951eb8e9a1c0a8f4c6c509ba13ba8f3c019005e0f5a8f2c3510629469e1d991a68e131d4c38451e381da00b410251e1863e0c628efc75123bb0c8c39451db8152073a8ecc05707ed475e41191d5912a1e7a2f1c5d90bc61afa088c1a90221474e04f80a50065474632686c30b8a473e3898881116e23220f5c1e903d61afa8e6c057094e0fda8e5c6df0ac5472602b87010dc20ffa8e3c4b10159471606984eaa38714ec24151c1894646fe0cf85648e0f1b8438351bd805e03d2433c8bf10cd46ee06680eea37314ec24351b78d8e1c228dac6c70dbe1c128d9c58d2363128c26b51af85a2029c0e851ad871a0b428d5c6df0dc6189a8d4c2a90cf5469e03884a7089546962ce85950e51162e2c585810e51160e0cf81cd039e1d5c2c187288acf01c41d691a48ac7159c0548562a34b118c24f844aa3471c4c1b588c5118e20328d0c65d0d5e467e29f83270e514676357919b864a466629f8728a32f144c8cac71310b6464e46988c2a32307b4127518f8d821ba42e0918d916621fe463887e84bb09748c5c7130fce228c46551898d5e197429d8728a30f034c06e817aa30b133405651838dd21cc48c0c8b122ff234c468517d8d821b3c375517b81ba04fa8bcc6c10da21baa8bbc65105861a4a8bac70f05ae0cb4180421f83da0aac10f51738e1a150c2718512a2e3193c22d516f842208d2373c6c10dcd) (ReplayFast.packedGroup 6 0x4ef633d93bb8b62191a9aac18526a943761d183e8a15b196c1445081a10242b486e535b834e014c9ad53b9837e01e49dbc77d0f814ed61d783d8a72b12c49ca53b3895a0ffa9d8c2b5238d4ebe25683fca75b1e5c3bf53ab8b6217e29d4c4ad23b14e563a09394a74f00b4079536184ae4d8294ec037015e4d4a879c45700f143c673a85cd1d0542068569081045643cc94e90f0a74b12848ec53a3883247629d0c79f04254e7e0ce810e84fb09fc13e872886ff0dfc394539d85ae0c0c94088c2a7370eac8ec53998dfe14229cbc4f9020d494e3c39252a72b0ad433d5393835615929c2d38506b542b611390aca7230eac1ff538fa7161eba9c6c23d27170bf41ad53898b8e0ffa3d7c1210f5e08f280ed0170922123c80e874120354e1e0c687891e26123c2c48f14a70b0ad43a1538387460faa9c0c4a107fd4dfe23b8088a6fb196c1414285902a1c4a140c2850e4a0a029bdc64d10694de61d5841907b14dde41d84c6a6e3196439450ad84664dc4856537584a208029b9c1a7021d4dc6846929d21514dbe01680f4a6db1dfc9b5c79701d14da62398088a6cf100420490a107560f629b2d2df04754d8e32d8286a6c301040ec935380ee4ab411d43b18e2620541b643af87620ebc35f532f809209fc23d8088a64b06443c35319856a1cdc1b151b58e9a46d2988c76f0e5d49fe0a6927ea6132324981c8770ae54c0641c88c8a5ff137c1e184eea5f7107c1fe52f5822e496a965c6ff0c594a9626b935309a5200611e9279100149fe06391e28a97065c2a547df85321f7a93ac01d237949be385927e8cd30a7c334523f816249d291bc067254948962499318a3c70a64980423980ce08e28e4c0bb261145c6034931091a70a7498148cf892a49ba3cac0c70f29233603192ca86bf1c2c1af48cb8d8e4722463c04d23c523160c3932e9183015c99248bf830e4bd245bc48d25f522be03192fe91471c3c91b4899809a07fa44bc70b247d225638592248a371c3428d45178e1a145a289c70d0a25170e36185c282430194090407b80c601ea11dc0670475048e0328122824f0194093407780c601da21bc069086d04960328124886b01a421a407980c601e2446c4c122e113d636284f489e71b1427944f18d8a13c211ec067047910e603484388e5f1c2c39743018e1e0c0228cc70d0a3114563868514860f1c3c18343058e1e0c12181c70f06051bb636086ec89df1b1427747318e161cc22e2c6c30b8916fe36185be8b831b0c2e04881916e223242ac8b710a91fbe45b87ee8fa322dc3e84879916e220241ac8c7118920a646388348fc7231c3f14797915e1e5a3c3c8bf0f0d1d6e45f875a902f22fc4144815902e20523ffc8170ffd1f5640b87d48f7b205c3de47a7902e1e9a43bc87910ed218e43c886290af21e442b484d90f2213241cc87910711eee43c87ba911f228c4474837914620da441c8a311051d8646987609113234c444480990122262436c80910d9210e404884290d721ac44b47c5912a1f123aec8c10eb9206646088188e27233c38948c9919a1c4a462c8c50e2522b64658712914f232438946a9915a1aa23b0c8a70d51004e3b080128ebf1d7c009475d8eba004a3adc75b00254d7e17f818f05320d1292dc0c924b54d660c29358a627128498952a180aa4a82962c70d25891cce3858732a3eb01bc8fa51eb8d8e47aa384c6c70e111c1e3638706889701c4225408980d6022210dc0550435086602a8218849f01bc127519180de4642380c6c70e010fe602b83f8810f01ac043408580d60212045c06b0115042e029810a8e071b1c38147058d8e1c128bdc06d22f504fe036813e827b01b409e414380da050a1fdc05707f50ff602b83fca39b0ecc8e6421f80aa087a9aec74f0e514d6e15a928ea49f014c927535980ca031c0a481208213014c0cd81090032030c9a753578b6e00ca3f3c8a30fcd4d563d581bca6a711dc8d253518cba0c8c141534f80d64c040a38087010a073c0e6865d0eae14ec191934d8e521ab432352d78336043e029810e82f3014c96b417782f21c9c0bb534b81860334980933ba676052c0a48de0a67738a40a68ec28fbf019c17f823d0fbe21ac3c19301000601da980c067031e0bfc99d81208f57019c3e287c1112a23043ee87ab26014d2632e847ca58f063c17292c6a38316348e053478b56191a99ec06526794b9e39585628a97152c94181070a9e1e841ce834a8a9715342a592e706954d16032814702d204840638e9ca68705a402380f6a683067c2c481cea67f16240ea43ff80ae0ffa99ec12726771ebc11e53398b124cde0cf856aa56b476c2b54807863e0c5a3d7d2b50f5d0e764358806872b0e7438d8394a66b4234999c2e51ec520c64048830a6631dec3d4c8bf0f51085e02a802d042d4cbe062811302014cb601783daa65701b40d29322a4870154921532983ca08123ecc7d904791e3625685fc81331e3404c5327871a0bc2992c4a101594c8e25180aca6430aa4168531f86d206f298ec06725054c6e40e8770a63301a43b292fca62f496440f5315828e0732989c055083a179c1fe5311875210e2987c81f10572304415530d80de0a8c05652678132499c081530b80aa0a940565309881a131a981c18f00ca4c0a983c0ab05994c16258856ca60703241729282a60308f40068120843b)) (q (ReplayFast.packedGroup 6 0x416417f80c724f6051c3d752a5a5ee031c95281db05fe08f43ed879d258e478c0a3927b26aa3d0a97bd0a71da53f660b88fd9235f0e4c1c587288213076c0844fd982de469416882d30156020c26a47d789420fe225cc27b26fd0cf60bf832705910cc68408331067a4f1486044b589be144a19ec33121820cc47d890c7031e0e8414e80652102088c82190a71c8a0cf402684b9096a4b1c9688f54896b00dc3cd91d50efa1ddc04c807900be12242268401096a134c86744b982964c9c7fb433da086429c7228fb1031e0a74774814d067a4b1c7aa8fb12086429c7228ee9029a01943eb8ff7097209449e9814d018e00dc9b587c2897300dc466807708021dec3c087870f8a122425c81bf219e15bc26b47d7871a066c9eb81cc867b00dc3cd877d26ea01da198c3a12102076c14b8331054e0cf497b8e0f006e08ac7ec8fc306f64f7c02f87710fae46ba97bc33d054e088c7cf8fc306f64aaa19ec29703b60cf49e28e5f054e0b4415383812006052c97b929c9cfb4b7c8d744b9897212d49dc44bd854e38bc73e82cb0922123c7428e810e824f1a1f1c48f0f0d0cf6153822305a20dec951905886630e8414b81db210212f47e490ab07c606247cc93e10ee21f5c11e8331067a3f0c1c68a88a7c3383c01b805f04563f649ef8fc2a7b716340e943e3897a42041d090ab1f924f6c1f153df88024e647ea43e39f32088c7cf8e0f006e0a5c0ed83e300be1dc43bb87d70f8a08ec12893d3028e053c7598899809a22621f1cf9904463e7c7078037052e076c03393e307c6051c9ef43e3809a0a5c0ed93e11e4a0b941f1823b04a222669b7889887c7100414b81db00ce1f6c93c879d0f961e24082821309120f8c2e383fd1f9d4f8e7cc8e0f006e0a5c0ed80671d66053c9efd29d04a24f4c20087c10f7e1df43c380790912113425a84d31fa54f6e9938fc2a157088c85552e3870e1ca2684c037081a115c02f87aba59201e225ec3a1052e076c8408223097a063c1f087ab20c2440c1c6935525c6051c9ed8e6a897b0e84111829703b6420468484bd20c2440c7359327201a052c9ba929ca7bb05349edd29d27b3094416944bda1020e841118d09052e076c03382ff047a1f6c3ee927925be1dd43ce925d0f8a1e243c192c709124f6c25e93dd27be4f2c001805f27b2013496853df828e4f7c9f0c04d23754f7e717814b1fd14f762448df71e6a00dc0a581bf00be01e42b784b9080211342688f7a897b4cec9e58003018e017c6f08ec3080201e40df844d097a15bc2688f10a7b70e8414b81db05fe08f43ed879d258e1f744029081044634249ed90a925b60bc47b153dba5c2066c93f938d071a4d549ebc1d30a7a4f560bf827305a54e369c68e5ea6ab066c9eb527f9c5e49fc76952e19bee49fc74e4d099a124a9685390609a130a5c0ed806705fe08f43ed87dd24f21dd43ce925d0f8a20143c492c727aa342495293cb024a030c001805f26aa0d9c97093d9880212247f481bf0ade12e426b906aa6ab0bfc9aa83470a9e044480d52a5828e49ec7f481491da6033402380ee9a13014c244806b033602b415493d9028e05bc9e58003018e017c20081690912342478b8491254a3c429ecc19b24f641649ebc38d03994f5617f8f4324f609d40a393451e6a4f4e0de836705a54f3e3b682eaa7931964323538fa4460daa9c6d27f1df14c563398742a46f4c5491b5227a44e1e228d7d1af05914d9e0c2818d1e6948ee14b81db00ce1e3c96f938ca46f06741c082a7052e076c0c680c9271d489e1649279235f094411d50ab9f3e429e13a8200a13b0e347e1509985520b3281ad1e3018e3be23d5c18f031a3dba1f0c18f030a40321d0d08107c20e8471c80af006e41f47d3908121320a6417f818f21564d849e687ab206a1dec3b8807700f2017c128844d080246bc770909d214e489c7f89355037e0d9c2b782c901561342913d07d21320a641d08e39015e42ac9b09035006e3e9c9e6877100be1dec03c807704a246bc770909d214e1004226818f00ca420426980ab09120b2404c880521514276026840d26ce42728d7d3cd0f26031c93f80eb03ae0f0c0ff8051213942ae7d383a11c7242040a3814b1fe242341c681cd014e46b2854c367071a4d7c96d9334874342041d083e1854e4b5484643a1874241f47d39099279e3e9c83e83e11fe2426414c83a1016e0bfc9aa8367030a1eac0df93cd0ee24204032805f21524b8481a50a9880215bc0ec823d24f21e2424484b909ae429a1f0c3a1210241f47d390a902d23b841f0909921430a9c1c082d087c3031c91391e28743420484693c52102051c7d390a91fe205247708047010a094405b818524f640d401d907d03b2019484c829905fe08e43ed92790eea1e2402f83a1018603ba1d0c401091241f491b83a107c2476485050a9a102423483e8fa71aa60e342ce90a7017642a491d9098a15349ec81a81d900ca0a6417f818f047a1f6c93c8775215116768d782d30b3a165413c827b0e5142a693d903500761e2402f93c9214e123c854934121554f460d5835aa79f000c00291e2a79b0bfc14c87a90fae4f2c006823ca44f075c0ec922720694f2e17f818f02414f262008d53071a0b4416980ab04f24a929e3c2a704ee4ef29e2c37b27870a9c16853c1869e02b29dfc2a703564c8a9d8c1ab2761) (q (ReplayFast.packedGroup 6 0x397c0d682ff0742150411e87dd24ba1f1440287db022e3df47bd8d151ace3d8c2468f790bd24b041b3838f070e0d1c39585ed0ac614346c981248bdb34542b7857f03821ca40a3814b1bee09ec92245e9805e034406983ff0bd217b435f47db83b60a5c17f823d0fba20143ed879d202e3cd424680c905ca4cf4083935f06961b5427184fb06e6205442c454ba49e0f8414b81db00ce397c17f83a10fbe42a4064811705ca4cf42a5901a8fbf076c72f83e10742122471483671d86045c0d98f7b1ace12341548f7900ae02b403587df1bed3b0e0ed829705fe08f43ee880509123cd406482e5267a0d2c286872b0ad9397e80681171edd38a614b81db05fe0e8411e84890fba4974402935f068e0b943958f350ada143409381250186364e0a3814b01de011c6fb4d1f8a1a4cf219ec1db052e0cf41788d929003405c247901a897b0aa4056433d9b260cf41b3837b07c2200417f83a1097a08f405381a90fba497440283471a3e1cac24483e11e2a3c5c2a78125277a196c32c814701164cea6c9cef90232400a68fc0c702324cf42a7901a90033c1408c900c897b014c1d084890216009c00c80c32696478c0a380ad058e021219ec33d1e6a046474e433d822a045c76141098fb20a5c198908102120cf47598d1f1fa6427425e80a7015206740cd819f1f923c947eb88011faa12642cc84d708363f3a68fc33d1d660a5c84e8d1f1f92067425e4d1fa13a0a5c68f84bd897a3f0a68fc0a7033e3f5c247880103363c92400c29703b6019c0c99226897b347c0e681d3028e05a40b6816b1dc2383c9b08f9e867b045496b8f24821342043ec833102120cf49e1908106621f64084833d097a364c40081830336067c881829703b6019c17f9335223e3d347b1480183b607340e981470b32200496d8f628fbf4b943ef4d93a5820a5c0ed81cd03a6051c0b4816d02d6166440092db1e1d20060649058867b0a5c0ed8381067912f684083310fb2042414b81db10020e040ce81cd02d212f41c0819d039a051c1538d931cbd12f60848381033a07340b5816d02d2051c0e982a7052e076c03387cd1e1e0634913819d07020a9c0e6810902d2051c14b81db0912088c16484bd04a24a726c9d2e5253920064008d93258207340a3910303b6478c06180c902163d8a6c9d2c1052e07340e9814702d205b40b58ed31b263b847144ed383b6063c1d091e301924c847694f0f9bee34549b08ee11e853b4e96d8d679ef612447c04801852e076c19ec38d1002440a084d0a1067a40d40cd8d6702120a5c0ed910305fe063c1d0823d09121f7492e8ed3215641ac9c64ed383b63b4c9c6433d82120e3419e819d03a616640878f13022a3df219ec38d03b642ac7f481cd03a63c3c2ca806b06793fa60ed81830336067c7f480c7022a3dbc7be91e30b32051c0ea4fe9852e076c0338f051d3a3fa478a4f4d81923d32787d0ab039a074c46081470b3216348308f051e2a3c3c0c78499074142ae05382a9039a074c0a385990b1a3c5c830c0c720b3478c89a4f179e0a3c5c78a818f093a0e82084d0a1021140d66b38f62821304240ed9103271a076c14b810922060bfc11e87dd24ba063c6b38ed3206a029c0cd90ab268a49ea81ac10922063b4c0ed81cd028e40d2769c1db052e0bfc11e87dd100a063c1b3834526663be40cd810b018e00649a74d67822a3be2084c38d02120a9c0ce81cd03a614f419e838d021206740e982a7039a0d8c3a7853d273e05bc6b38d15219d359e0ce818d022a3c4478985892476123c78a4109871a0a5c0ed81091ace3c149ee8e6a9acf0e3417f823d24f23b4c970819b26aa074c0a3853d27aa359a769c067022a41647888147270e0752084c38d20c2006402481091e0a04540bc8f6e82130a5c0ed82ff031e42ac11e80a70fba073492e8ed302124d12830c38d052e076c83092ab21563c146c981151ede44d40cd935503a605c40b7859b219f1ca413d82cea1570a5c0ed82ff031e0e8411e84890fba4974769906b0336067c854cf7b091e3dfa835c06b039a02b402993449da704541118ed2a0c3019c05382a9039a074c0b8816f0ade41848998d932272124489a859b0b121ca489b827b032202243c3844d08f620ec8e49130a0c3063c1d0934f018e3c442488f16a0b3032408a91e31e09410e13c87289fe3029c0854fe985fe3f6606482e51e9b152c99e4ee185f61d4c394827705a5200617f8801215138a6735936120c1359e8f1927f018e4d846f04d39a58207323ecc3310fb23fc408c81171dc24a6c7a643b7876e0ed435f47d9a11a4c9c840459d80ce0a6492b43a180ce0a6417f87d8866342041d083310b3a02dc05d80af1fee433c7228d670446410c93d804909723f622cec33107424204057859d2156383a3d7c59909b1167619880af016e02441d090810b3a38a43d78d391cd606741c087cd246e37da69cc1db05fe08f43ed879d258e4b6c6fb47af9bc2031c3d790a11cd51ebe0ed82ff23c608f40a387db0f3a4b1c97093552719167619880bb016e0e8484087af04463fa4931816904ea416469c906b071a16723d7c33121024bdc3d74fe9a14e3fa297bc0b721424a969e290028f5f0cc405b83a103b6023c0489081254a403476182ff018e1ebc0a3927b04463fa2952c3a103b60cc404780912102088c95291031df2) (ReplayFast.packedGroup 6 0x6d47638eb70dfe08ac76454198dba03f407284fd23f613c27cec06b004e005c03680f302ed3e6e035806f00da37fc7cd82551f393c7e192806b00de01b41408289071a1c8c0be4deda8320b947498f1f029e37b2a0ec09b004e042aa0dc5d70d7d5066035806d1f1a3a9c0a78e00a82f22b43b4868ca82b0c8c035801700de00a4a09c2050511228645088aca81322b444185be9d5301ac037806d1c063e3c0a78ea8a3ff005c01482049d7b22b43b486909d5b1c3c41a4e2380d601b475694091d7a05347114f93a3fe235a756cead1f253e4632788c89d5701ac0368f911c0e053c75549b98caa26e2a08c5450a294b2601b805f259222baa07c76911593fa67f488a6a81b42ac277540b8d821b9c459887f106a1a742e04ead9d5a053c70454098292052c6ed53ff854a4ffaa03c04b0111501638a940383e607d435f540180ce0a3c3c753ff83ca08629fec089064e021a9fdd30f08714fe624b83a90b9e0fba9fbc069092a1e1a9fac23321294fce14e81970f1540468a4857120214fc61348088a7df068c187813ca7db1b4c39853eb833a02b29f4c53b08d21ca29f3c19f01594f9625783fca7c70a8c16653e18942134a9efc2a304ce079c12753dd833a0a9c1c0835aa7af193491b48d191a222c29eac4df0a29463630885c5231a1b9a9e9c05127694f1e9a780ad00da0c629dcc6d10dcd4ede228844f1bb94e7e16191a2a71b1a3c9c3c7691171200640083e8a6eb4a5428a536b8c92196422542ef85e21c12173c2e70d360bba9b3c03708a201e29b0c51108694ab612a8077255a4afa9abc5f104314d560c680c902414d4e43b88c8a69f01bc15680aca697469c9a2c6590c854cee06280c91b994cd606d87f2a6670eac025847b07b54c9e0288204a5ef1d3c3a152e7893617241f552e183424b7606a810aa19f129c86752ab83460c3c156835aa54f09ec04452a5873205b4394529d82e209f2945c33f22f2460490b527f8a7e020c0c052578c3e18545de523ba4760e7a922d17f0e5d48ee9df85a8a46f16b42e052278ba6478e444887ca3af16b43b0517b8e6644e62bb913790ee236a89ac7550e5103c607b801901e144ce32688c2a2630ccc88fc7130ffe0c12881c2471c05434e1568362a1a312c433d50cf87660fe21eec65b0e510f561ea801d07b9430645687690d2542ae42688c8a15315142bb509d8e1620d2840c80b10fe16fc35184eea0fb0f2422f451b8a9a146a835c4dd20c3202c2775059877e47ca81ac3330609407632788a69e6b193c79a501b8eae167a80cc24723c13fde7fb84f0a02f072c1cc4f7d8a6e3df2806c8710ae5400e341872e8a2f151428b4ff7909a22ec90a4fe9909213c2183c6a7060d3f6636592149faf0ab41b04fd5858a1a4a22ec4c10c9e11727e7c4f109de03841df8181090e06bc7e4c4b30af93f0e18f87289f334a9c1b64f81838e02b27bfc2c304c13df6221852a9ef70cac1b64f79848e190a7b7c8630a313d8e389869724293d56123831290c320dc4304f3580d2018c79a4f4d8d8622b2131c1fd04c53d0e94f92149e6b130422e4f2580ca018c78bc1b902a93c5645a92149e27137c28c4f0f855a0c3c9454f0580d602b277cc01903fd3ba6392872708f93b8629b85309da70eac20b91d89d8706f49db80769d67012c043434b85fe0d2a73ec04d0409397e3be881e9c53067c9914d9389f2233c8eb81069acf16c4320434585260da43c7839d0689347e29e81809a2b00f420383eb10034c6c02f47dd9d0a173c73a47d980da156c2ab80ad004204fa3c1c1a101aa04f22f6c65d0909169e292917a8b43169c38c85a08a970a9c16644bd83260b9408043e1819e06640ac813c868f0a5c0ed9352866302d4021845700f5049609e814101ba14aa02dd0810662016c83e81251fee046408b8ee925363d5219ec2cd0156134a165c04701e50496860838d0456434c17d86ff21a104260cf84bc80b70cc402d8331021204947cc8119022e3acc94d8f24824b04243ec833121020cf409287cd054e4a9408b92d51ec5049684083310fb20424165833d024a0d1c94d81ac868f493c1f0829703b6397c17f83a1047a122496f8783068e045c7be8f7f093a12647c08f790552230420d806b09a637dc2268037029601e21a3c2ff052e076c0338f351fb2406a092c10907c2420419887d905960cf42f681a91cbe152c08b81a91efa16140ed8297014e0b4417f823d0fba201492e81a90142026c1b383470e56158c286933d024a030c0a3814b1bee011c922827b0c8e1f7e2dc93568bdb493c25183e1052e076c72f82ff047a1f7492e88050a96045c7be85850bda1cac1a381b3024a1f6e28685648bdb16142f4c4a30ad5152e0ed829705fe08f43ee88051e6a0324172933d20320d2c286858525cd0b2e14b81db00ce152c15382cb0306069c0d585e9054e17b2165c54b067a0b2c92782a7052e076c03393670fb617a608b8f63215217a23edc2a7052e076c2f6c0671002400c2f4c78f06f639f2165c33d25ba152c153829703b6019c9b385e90f1e4b7c11d82510bda045c1658f628bdb076c14b80670f1e4b7c11d8251054e400c165c37b059517a615385e9022e3d8c6b3837b0e820d8a2f4c48926ce0a9c79a901d0192400c1bd83610ada0bf468f454b867a4a6c19e854b01520f8414b81db056e)))) (q (q (ReplayFast.packedGroup 6 0xa41668203058207f4108902e8baf27544a4809f013a005c014862513860b3426b89d904060b040fe84c52095164e42884fc8a1f269ca0e807100d6009c00b806d130a247c4e7850f139603bc47784dd01ca03f4a0c8e931d3a3a542a085110b2614bc4e9450f92821d5447d405b928250744b5850f0eae26142eb805b12ae23ec489807100d6009c00b806d01de254c47284dd01ca03f4a0c8e931d3a3a542a085110b2614bc4ad405b92821d5c4c2941d00b624c40158017127624e438285011256238449283d901fa0f1c7af405b92821d5c4b08985283a2404286811f00b623ee49d870480b701b40358e0700ea009c00b850101de3aac2c985990b12016c7e348f780e201ac015801711f5016e00b8071005601bc0368a4f00b60f644fe88f701fa2412480c9410eae25844c2807100de01b402d893b0e0a1404a0e806b0056005c1ec89190a7614d42c88a2b1402240407e89109233293c48c493b813e0274038806f0d661b8436f8e22923350740358027002e03bc48c8a2b14322804480807501ca03f46e54919a83a027404d807100da3aa429783650b1237b2354c0e52469175e287898512d625144a0896312765094035806d141a01d435485d714891aa652b8a0d013a026c035802b002e14d47548a2507b60d9452e83c9067e399a2ebc11f1c0d143e4a2850f12c625ac16b870f144a1b142eb86a90ca201c403786590c8e16ac2d891930db6296a484c32b0e891aa6038806d09b6137c7708a448baf027c26a8941128a143c5288a0d144a00ac00b84c114ae0f6c1e4910e8a1f1d54354850f0bae0c94363870f12ae28bc50a89190d8a01ac0368909284e137c0d78a2b0a7205f248cc64b233225c2484c6c500d601b4a1388c9035e21340bb80e109e1175e35489410bad143e35489410a82143c52085d68a1f1aa44a0850f0baf24644ab450f921214fc39189410eaa1aa44b0896b00e201bc03686450c8e016c50287030bae255c4b8850e92130c943aa86a9140a1504363896b0e52192c48489ef0e8619b42874a21897e1a32287c2d70e1e28ac51b8a330a1e1b6c50ec5ad0d86464a4f7c7551282027404d89ee940b1b7c5158a2f0a8a28f24f7c365059a0e5a484c96100e201bc036805a920b01ac0368911140227bc2888f27081a3c8a354c9410eaa25844b5941d00e201ac037806d0d5224242a08a411442241436f80fd0e061c142828427084a016c4888a1d14092906038806d0a7214ba488c9111bf2113c6fa4a05940a150c500491188a2114c7b949098d5225043aa896112d6507404f809b12221b7c3818705148215940358e630bfe01c4037806d00b6253c4848a1d8a7e2872484c70f11ca23dc484845303fa4742520c32500d6009c00b806d0a724d1a488c941283a027c04e809b06ca15ac037806d1f8e442419f82ff122203f47ab4a21944229042a38a489443150c2a68a54920b24042a18904929f03f47b446a992821aa448c894e92c302744afc02924bd253e04f809b0aca01b44af891312b6047c2a18fc68d531d54387894100e201b4a1487030e0a1aa42978541143a24644af8953129e1b144b084c12611246601380170052080c07789191f363b3a50ec07100d62874213842508fd287604f807100d600ac00b84d711f70f6423f46a992d61b7416b870f0e4614dc47d8a1d140a1b1426e86a891f714dc4b5870f11f6244c4a9894f0d8a2584464884d246a039447248fb8e4650a436e82d700e201bc47d86b90c8d23ee03680710a66150429b89710e1e50ac49588fb0d86288247dd427036a23eaa15c53712e21b1c01380290d8a13748c985ab05c21afaa14c09f013601c403686b50dbe15ac2995427a6a615daa12c53b149d40ce26785a89c3f1c3c8194a4f80e201ac01580170cb2387a354c07100de191c52785ab07921aa4a11c84d09dd50860358027002e01b49a3c0f302fd412642686a8a08314fc24149718cae25c2819c835116645e2711c67b0c9126c62b28748928b2514360870f13621b4490a88b30ca220d24dcc65f0e6126c636089b9106a22cc90a86cf136125164a2895305ae1b443878e22a05b14d47544e238d8201c40379215116620d43258961129e388c9a388a89c4701c403684db09be3b844ad4e1f890a120c26783d892c3194c4b04ded9c3e388c17f8dec9f3b01ac03791ff05012616192806b00da261279ec65513b13c7e435878e9d733ad40a58dd086bf1b0419f835e9bdb01ac0368ded1c4525064a082f69d5301c403685570a5d387e0378ea91c3e052c0a68eb89c3f3aa4035806f1baa052470f4a098d823d0a4c2c53d039605f24b8c65514112506a0e809d002e00a492f89851f3a0e341be896b12e23c7c0ff89411e7a3e6e0fe89949e7b01bc79e4f1f802e00a41028f1e9e7b3e6c79e82ff2066089c8244f3da0823cf4172902c9ddb137c2784985923226144b54919923223a4072897e930b25fc48c8971004e005c076941d1dda2612a0fc1b51d8d3a567498dcb02963a524c2c8e900da262c4c2811f01fa3a4a906c6dd24193bb6013801701da0274014925f013601c403694210a5e14c42a084db283e155c1b2942312220cfc76f8e23044e0e347765423a8322612a0fc027002e03b404d81cf283e2414a0c8a2ea843009c00b80ed013614d40e78991013a00a492f941f91d2) (ReplayFast.packedGroup 6 0x15ee3aa851f0966015c02a80530042005468e842b077e15ec07989bb137a08cc4768f52937b015402989bd1d323d2408c838d1e5926f602a8117022a3b3c1c68eda937734743aa80570a3e12cc21583bf0af6008400a80f300a608ac11388ed1eba3a8c1c681191e7523b6010801501e623b402a81151dcd23b6010801501e6008c102811504463b622bdc7030d921b842bd88ed137a26ec2e6912c937726ec5118a3509ba03f47544d1d8a0a29764738a5d00aa00540118d1d040a41b48048f9b207141b6111822720da0e348264a5d85e2297285dc2c506e534561d18d14a14b259c475c211132d147e28f88eb210742941119082a14b0054011820501460b4402a8a5b94b640e2841c2270146005401182d1040a4132836c05320973d1408b8feaa01301540298e9b9e9e045c7f948eb9d36147c02a8053002a008c4758f4f040a239c81c81171fe63e6e1c68a5b845a420a2bdc0a5014215ea475c51f11d600540118223040a41b2475ce9b11d6147c00a8023040a0294050856b14b63d461138223209923ae28f8055002a008c85a8223040a41c22bac57511d53a6e28f8a5da24e02940508a5d0e9a15aa52ec0a50142297268ec0a50142014c8938f67022e401c0e9875514bb1c142bdc6df0ad5147e05280a10a3e15ac2bd49b39366045c08c8e9a93673aec08a8f30929f084c3cf81069217008400a80f28af715ec48586ff14b9242e2bd8d1c9207045c80448ff9ed2045477f457b8af6028428f80a50ad6242c02989b3120623fc4dd894f1469240e28f80a1014a15ac2bd890b137a014c481822b1f11240e37b851f014202942b5857b121626cc48180fd13013c761158f1c937b01540298021002a3d4408a80f31dc926ce05280a300ae01542e3867b135b26b485c90a50b9242ea4d6c9ad22ba172c8af49ad8b9a173c8b6490b8dfe109c891457b8a3e029405180a10af6242c2e389ad084e19ec2b5890f0cc245924d6c57b0a3e0284052856b0dfe3472485c57b0dfe147c05280a11216189426b856b2245240e02b8055136626b44de89bb0daa17ec2b9865f248a21ba47fc05700aa1b849d548ed80ae445a2bdc51f014a0284481890f1f3623ac82587550a1e1adc47e856b0af60cac7b988948af7240c0509109067e23b418e8315073204740d781cf0af604cc43888ff10ba4b12825c8eb0a3e243c05280a3014223c41b183390ad6442281bcf73242d4006330872e9f37147c48789030dee23ac36b8f9b1ee61cba7cdc05700aa197c2fd866112153dce98188da9eaf0ce444a8f3d86d6205446e4e9f864e49fa749c539026605ea6b2cd6523f1398608b81191d3d297600a802314ba081473045758422242a28fc51f0dfe15d242cc0a305a115d674982f114b615d44c6874d035e2164793c351063a0e6a42cc1af0e9a239c0da8967130225ec4b6891501fa0b5c36e84dd064a47e41cd885906564f3a4e5c9cb11cd296e3a686df014a028452d837b0aca1d1a2bac97b131a15d4439885512ce239c90789809e4714e43944ecf80aa3b241158eb69d573bc41158eda9d5313f48fd84ee9d2737d4730c0551cc208c4733c22b206d398602a90b1044641ba28fc74d0dbe1b1c05280a30142015c02a91eb0a0a10942138e93221e448c889908f0aca089c111803d21be416c166827504ce399c13b8e6121861ca403182970a72147428f81cf223a3f148028453092648fa733c055211e014c7b283770716441473382e511d53a7602b80531ec2045c8004e95844e088c8234e9380aa423c05182d1044e437a733c0531eca045c8024e6380ae37e611390da9beb005401182049bdb25248064d6590a221ba68ed12314bb029426b4a5b8eaa1b1c05280a3059a1354191865d2421295e390941294ab1ddc411840907d2001c02f4a518c7a18fc2f94a4fa4460db20fbc6b90d7a07da524c0db01a205ea522c31f0629289605a8191029a14448799331144928f629c8180946f12bc1fc4a338b621922517c46b14570eb42254a25818e05340914a0d8a4a1fca090c76b24bd001617f8255000a0484001800d141900163d8925d25be1e0411c800500ed28661909198942b14440934a0d851e4ab2502c18d0192041a500c15b010927f61dd86be93df149c8d349dd852e084a4edc04f07b52766193817d1a3e033c3f949d59f02255a4e9c11d0605273e53f8ac301ca2e524e5c91501ca25ea4e1c055043200a405648ab916621fc2df485b8e1a0b5c08f88aa82ab216c0aa49a7863a1ca24b8c6e30e8525ae36686e692c71d5c8ee4961885a4e04218495b8c561c024abc53d0b49254e0ce934e929319343098945878e4202276c6a309da170a49dc17d02f6011c044493988861212498c839110924ae38c8717087a120a492c5450a25247e980888c92330c9c32e8083050d244e00c932c92230ce41b6490580e201bc9dd4901856e1a3a47dd089080e422a477c879113d2396108909491c3185452b45d78dc2143e3aa87028407016c191806b00de47fc856405b80b6080c4ee8941134e1b44a0e850f0656485436886c112923cf4037806d116622c43f588350e1a1a846b28d111a3a0ba414b81db031a032499e450f80b625044d38949283a027401482c124be0b347ac907f05ca435a101c05b134e25043aa89610a1e24ec38185d713b627644a4809d002e)) (q (ReplayFast.packedGroup 6 0xa0aa6dc84d09e931263678c48a9b313a409d852ca9af1adc8f254d58c061b9a455c6531155534e85584f4a9a3151ca135439a8721d1aa67c4e3232553368e785c0a99702041434e5b9d12396c3458e90a993127c26b54c78dc217f2a62c54d0a25530e2a19426a98302a41b154bf8c9a22aa65cc54719713c563658f14a97b0c8c89a54bb865a3c0aa5cc74d28d927d683689f4a96f0ab4a5ac1a306c145068a08372a01b217480654a38c9a528aa59c02f003a03caa58c6c70ea61ca269bc2fb1a6d52be36b83390e613f3e29f88b31176202c43b8fcea95b1d3c4b854ab8ea21d0aa54c84d1109529e37185fc92d718244b554a58342035409f546f86a251baa51c61128c5528645986eca93f16b4300864d2811527644e868ca0031b4c800549ba7ae1a3ca4cc2210ba5525e37085f2a92b2d6419c8b2ea92713bc27d84030ae533062a68cc0a9230074102548f8d561ca27fbc4dd1fed51be3a8946ea26b1b1c89a4285850a0dbaa46c0a703a523464689214a2f7151c19981b922f5522e1e391e8a91317f42fa862523b1521e26785010b3d475e36c91d6a90b18942fa4ff78d9e3fdaa41c051090d3e661e984869e073e648bc4ef39de63c0c3968efea9031b043628b98a8ff19849f6547d833202b2a3dc5cd247951e6385883511664a5a4bbd06d12ed51de38586cb141151d615182d0a8e722cc3734923a0da248a4f8d06d13e151c60dd8a5ea8df18f43a4546d8dbe1d1aa35c0cf01e951a60cc81d0a8cf4adc39854659d8e3c642b88f1aa8c74a7c37654618a8e48f2a2fc6cf1e85517636586d11681516e1798d84a3bb06e48ee49d98a7a2762002c29300094a2e36b928aa8b301441ed459d831e16721d0c18f0741489e30092269157180c4554a578e3a295a52ac0bb14a9239630788e4a8af128c26a4d93832a364a1a5c29906951f660d287d8a44b02ec91253bb89664eea980c65b260101ee020807a91ef14ec47b4a158322285249cc537127143ce05a90f2a8ab0a9c9f5541989ba506228dc4e30a35342605a8d0884730a6411c5453892645c2943c29b250d1e5608c8794919b00dc46654498a725122a28c1ef04354e062459380a67b069499e5199834a4662861c03f218523c629f88f0a89f0aa48d653d78c024f5aa26c2b326ad512e19c8894915f02bc45751e5863a4792506c1a514193a663a68e988b4f06942d352098e9a48228c8c2ab23215126099852ea88f04cc29686bd063151162589443855e02b2a20c4ad1da550fe2608572a87b1c2c3868a46a8771c3445654398d6e0c4aa1bc8b50dcd50d60e58956a867462c130425f84be196c160893e8fcb20e4452425f8c96196c32c825f127e264c4bc87e503fa185443c94330b89097e325806300ce097aa19c3c912f9097e32d893f132607f412f543186a21d1291bc60703fa195491b542f854a0872a16c02d00320812a15c1e5043550a632685bea6d74dac321541d8d264e1c376524da49a017a4eec1db13b9504e3a78746a79f184c305861d19c54eee204911ca75b187c3068c92a757188430f8c8e941b0374506523d8d9648f43975381874a113c21a535386ca0d8c18e8318946f177c51b534781ba14a43f952dd83464b7299ec4a90a4e15a2998c6590b6e1104320532d955e07f45615303834e0d8a980c24705054b8e330873111ae1fbc44082e90d4a174a913c5ad27ae198491352ad84d249fe0258084a48b194c2df48ab8d9a16b445586e6a47f14fc0c052238ef6484640b8436a41f056c04351fb89be13ba8f5c72f230248528eed3530af91f6e2c287daa333149c09f516d89ae45962c885970e513b0e0588ec2a2bb26041f28996a28321dc409513d88c6134a891c19509f2040a88ed11d081a103c8ab511da27a10448a0416f82de1ca2886c64d0e25418626e86cf0dce418445951058a6e120a877c77d00ed430e0a780b100f142963cb87ac944b0114512451f807e02c428f407b84b201ea836c05d11cd410e4158436a073089c6eb5009871e4b8a7cdc66106724fb27cbcef708123bea7a4c22721c13b3e46892969d530e1c1684e998dbe1c020efc66d0e8907760ef81dd0ec1389e41587c88bf716b42df45f78bf61acc2fb4e0d830e3e3252ec407221d147e0a7851e9497292c7cb814d1c4d292e0a781491c19286e23c904293cf1b2c39749bd88861902478c65d0106121a2bdc3a90869147e03c93ad01d5009628f8a5d0af6009437f88f10146015c02a840921160b4473148f194ba15ec01289bd11ea1bfc05180550c4a23c41688575058a41fa4deca5d004a1bfc2bd80a1004200540e9890781e626f2012c907004a045408b80a10af6074c010801501e63b3a483c0a10af600940e9805500a6241c79d822b1e59241e02a80530042005408c80f31d4608ac74c40258af6147c4838025098a279a012c51f120e10042bd80a3004a00542628a1b07b2292c168861b078e0b148774e938dbe47aa483c57b0a3e12cc02b88f5085623f447c83bf09ba13bc4258883120d34761908e92920f015c259842b077e23c40518055120e0b4430a82c50c9a421411185c48af715ec4734a35807a017c1e788190ee526f602989b28af715ec4de8a5d0a0a18948524a238812103488649bd94ba15ec37f805500a6008400a8f4b022a03cc76e49bb9cbe01e2476c64d284d) (q (ReplayFast.packedGroup 6 0x30b6386870f185958be0ff8e94ac3b01b40378318a17f1c6c0c04e4780e2587212cc1ab0629094e12990bf1caa095c8264253ac5e094c12c8e46ac5f38c412a9044ac5b0ccc181562b8e5a41c2b14c5e90a5d57c609895f0ac4f15ac297562585460aa432155458546093a7fdd5451ff5588e05382c8a1e7010c879562183461fca77cc02d1df158761d68032a8f31b04a3c4ec7ac3a3b1c08b8ea0ac3f0314081561d822a046479c43b98772112ab0dc2b104315866094817b0336037ab0bc33306d944ee812913b06d243da65ed107224e1cb48954caf995632f46575607825a14b27b8c4f918e53c1e7b88f06978f0ccc5e355558072017a74ad6071d2a40c27a1c6c12aaa3d0a9b4c04b26d1581e1169606ac2b0acc10c51818d9646028f5c6cb23d5584e848822320b958460988530ac1f0ccc90b92b70609583687282272129582e0419040a8cf0ccca3383049ee304547b8560986660c0254cc32d1531581e74a907eac0b0b841d75603809e03cab00c539025a14c2affc53d296157f606880d30d7d57ee1788702ab971b2cae555f98152074aafbc233045641fa2f6c53f0bd957d629c852a9eaf0b147ab55f38dfe443aaf7c4bf2bdd57c6274852cabdf193c86055ed8c9e1ba2a8ac6e7252e5452af5cb2d067e2d0aaf4c64f1411579e26284c118ad53ce19c94f2a7830d349e055e58cb614f44b155e385521d12af0c4ad085d225e3088339112d577e0998530abbb438489086872255576e2cf85a90ab63e02aecc2a706c5575e19c836aab870f24ae155d59106171284dd0eb044e426aae9c1fd15e1574637f9066aaf355e446155cf899e1422ae6c6d5108e1cbaae5c6d50dae2fdaae4c6e10ea61404ae3c6250e014dd636a854d09c64dd439750338ea61404819476f86721dbca3f55c586420d640958314ab870f1c62f55c187920f1c62b4cab89be32aaa9dc3572a760c4aadfc4cb0159517e360945eab7b15043a455bb8daa03f4a258847908e13f2468c6cb11a13c563998f1511ad164e2c988b0aabb1504aae55b9837603f47984bf38d9e1b445f955b78fc62032a79c54528224a5444a52b1a562131a3b3c6110ecd528e40b877aa2df1b0ca514c5989c63162443c3c9110d3166a798514910f0f1c62c47d5910e1f548b755b5910e21fc40a889d06d6560434755b38daa138c2a69375242d56c64059234ab5f044c27e55a18e9a51b4ad08564ab5b21e49eb55ab823a05ea89cd139242d56a616286150d1d3d6e08a8f5aab4f1b5436b8b34ab4b563c1b5552391de1a4aa4ec2c3273e20d4195889d2a4648226f6c4c51bd90dc6ac7837092932524a4e55a38422174aad0c74d241212c4a3653a780364e9aa79d4f309f9567e2548564ab3b1324056553d8dbe54f2acdc3b707fd5666a5485c4ab2f12fc22d559582f60b2c0be559385660482ac8c05103fd460690a91810e61563e3b48810ab1b135405582ceab17197c2a094e693631d444d8558981b20432ac1c2c32b05561e6b28572ab0b1b8c3a255839d7a468cac0c65f06564822abfd4f322e54e1e9c38692aafb044c2bb54eda9da1c4aabdc2c10d1d5076260861f05825072450c2c311413af61618ebcaaf3481428a55778a8e4002452c877114955d62608d82aae71504ab8c32b297155be1959290aadb012c0bf556b89c6150c8fc5569aa86434e18c90d3062913ae016803109d5559e444889aaacb0afc3474b0385820b145815563857e3d5aab0c4c123dd557e25985410ae5557632f87428ebf49743af51efa3de48528cad19527a9504626f94108ecf0b0c3b352e38dae4b8aaadc2bf06d5556626e940c91eb41b447a516980da007caa45027a2c2409c2b89168aaaf550c1894f499e924242aaac6cb2a29554e26084c516d9554625484ab29cd553e36886cf16695536aa68bb10a862e9aaa6c5470a8a2e72aa5c19d02f5518e3609462aa930c5418b806f2a85551e036806f062d55162b890f4aa870b7416f8032aa8341c411690f6a9af535ca99553f86a20e627b1c8bd1ec554f63a682eeaa770abc3a255398e2e1d12a9bc3132a6b18ec35f524b81d6492c0df55338ea20d443a355318a8640348b9552f8a8e3dcc4f3552da71a4a5aa95c4af23b154a608e8518a98b138ca62552786561d22a92c70d29f9548e32f868eaa43151c2b952398a8e48e2a79c85510bd539e3a694e6a8df0c74a37875129e5547e32988c8aa3b138c2894cb98a8a32e2a8dc3390e6554662da86be998715342a28cc2aa2f089c8474c498d963122a8ac6cd0d9e332a374c6c10dd1544e35d8312aa2347b490a4f1780ea3c5aa87d1cd0bed543619c91a28ecf1d9c373550ba3de4a5a655c4e3195554264419236aa0f195441a5423a846221265ec4dd197954163628834aa07194c1e4940caa031b148ca54ff80a20f62a7ec4df281953ee1e49080997f153465f54f9841617e2a7bc543198d53d60728a84a9e70d44a1c54dba9b62212a78c5470e5d53be09c83590a5a1ad43a3518f8b5a1b348c7549390ee215c42686d509ba151ca4954ed902a4aeaa75c5290d7d5036362940ca9c70c8409994e28f4f03f442787a7023553a60dc81b314f9539e36f87429263117c49885c2a9ab1b34a6a54478a720c84a2349fd877227f2a72c31d2269538e29686af0e5153860248086a9bf06e41d854dd856e) (ReplayFast.packedGroup 6 0x1d1a712c3c52489382e705814d02923892705ce0b029e3e52758ceb11bbd3a9e7538dd29d633b040a58eb09d4f3a9c0a58eb699c7187c67156ab83fa2ef2b54cb3b03fa2b9a671c6150c1a338a4afc95f01595a9e01d805ead4b045c7b356a3806e01da081c0c902055a860f58e7cad3f032409142498ce20924321569d864a05f2b4dd403049d5a66254852714555a5e0d1830f02495a562869693895228aab48c187022e4a12b47d40323e95a36372862ead171d04a535689853a1e1ab43c41507ed5a161d4849307d55a0e01b805ead0319443268b12acff1b3c5f0567d8152134ab3dc2d7060559e60d2813cacef06a4087567580ce01947015605806200bcb02567382263762880d08b05ca4402b38c3270cb657fab37c61315ad59b653e8a790a8e2a12b35c7530b513fc60f682ab24bd036646f821d01b23fc2b1ec4a707660ffa79ed47f058a3cf2afbc5350aae14b2aefc2b304392c6e3268b1aab731844ab8c64d28171b0ca0586990d2e53329cbc4a9089549f6330860906bd49a632c9134985f30bc19f8bfaa00711242954f93a8fe49f49eb4a1980a2391a4cdc46709a9263643888d5200615ca4c3c835284e20342a0957106d92606afb960c92f7014caa480d5006525ce2888fa492db173c2e5911892931b5c7c98894922b196450c490b833201b4934416f82e205ba475c65d05a5237e3b5821a904f00e40638149016e048cb1e805e8ebf0ffc018821a8a93124c1d483e8874f031c0c2812285d7093c0fa864083c703548cc41dd870a0de439440ff832a4e5a073c49f08ce021c00e844a81c7131432689488143202c4134025930200944b381dd00aa014c4bb88e701fa3d3c7b382f71d321894475402592ce1b740ee80ff131a028c0508507004a1d342a085490a861d1c19588e701fa237c4c3890b12f61b1426e891506b625b4175870f05ae1fb445487f7101648d48f480e701ca038c1d383030602048c0f1875e922b03fc4c680a12a66074c4b995b91a3a06ec4cd891485d71d443a39533065625b416b82eaa8f71bfc79d53a1a972141a4cdc97700ae20344078813101622d443b917d13361bfc4bd91e92bbe15f28aec0f31d8d26862d88f7883bb07744d086e50a0d26864c0898d133626842a38024a2b71b547c9873283bb242c05280a10ad6263402b805500a62684385966b0d821b2c7ec88b122fe26042a3873322b642d47c38f1b22ba0a7427b947b018a064c08a810103ba4e82b35c9a112160294050856b130226340298547004a3e1c78d81151219247e327891eacd31af418a565f840a0b4474a40ff81fe597ab33d1150b9a424290cd215117a205485d4915a4322452481c9031ed103fe4c0898d01fe02840e988e70dca0bd4adc56658266598e1908314ab73014c4b995b912cd59862198640a2bb015402990b505ca3e1a6aec4431dc1265e08f92c48bab0bdc1cc4593a8de14aa07fc98101fe164cb2f85410ea21b2490a88b91162223c3f585d52cc2259c37189970d920bb417386a506561d2432f860f0ba5175636486e3132e259c2a084f90422485445887eb1172223c2ea832b06a225b43adc2d705d117563a887490cbe183c2ea40ffacbe260436480ff22fa22c44bd88510b5f137427d40ffacbe164cb30896713021b2490a88b10fd603fc35384f705d903fe364965f131a26042c986e3132e259c8ae9215117621dc458885107ce59843a888df0d661adc02a84fd23f203fc4bd85af0aee1c3c6ae81af12da1cec39f831d06263de49f1839a8b5f1b0445988b11176202c43b91e90aee00f405b805f0ee21d6c16c85af0ec159864b386e311d5164e4c689811342151cb2f86e50b2626344c089a10a8e015405280a10ad6141c85a45938d92259c2c984dd12f551ee2e7947a8b272344172859322f9597e4c6899b1302009436f854713414a1605b81bd250a017ab2ec407228d473e8e79244a9370b5c19682e89eab0c7c7aa48818b5a193446a88d711b221fc44087692935544e7bc82472a253de632d8f78abbf0efc259842aa90f14eca4352278da6489a52ac48d14a90d2e0c7834a917f044c45f553f8ea254fa2f6c0830bd940ce29d9032a86b14e4aef53018eae50d2059c31f260101ee059807a9273196449c55f1883a4f82a36c74d28d94a9629c95f0985b1c2c61648ed8d8623b2240c32525490d160c4834488ff1204391847e917f061cb0f4801881a00f402f4003822e295420491d5117e003c0018800aa0f1b0ca8354d38d8a534ab2dc2c7015959263a785352c91596632588a68b6716cc8ec556faade4822a36c6df0e860ad4a3651e7a3ce580ab2bc791101219aab2ac6e30cf21d129c3d3872429594e3629220aca3013c1eb564f8aba1692b26c745055e54ec18b80db027d0dbe161836eabdb1824af6520b887614aa0a9c4df01ca13c49058152ac970d541a980acac93155c2d2553f863a54fab23c1b90aed3bf677e81151ecd59162a28894ac875894166564180d601c4242563f8d6a1adc06f51698642026c04e836322d10016059800492232054488563da4b21dca2f7c5ef0d7d347e19281cb1a3d2a1e1998a86ac5706ac1b05075a0c658ac83a563b9fae06740d1817cac7306643f95637830205f406792aeac6b06740bb56338446421a85bc033025e5522839d073044642dab18c5472611))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc6e750ad9ba208c41168de9215a375a8c4cde523124bbc6e75189814e045c6e591892eda374a8c4c0a92eea46246f481171b96376437f97771bbe02dc0c181a71bb60a840d08dcd00ca1e2c41092fb0a121004212974b07d55dde20f8508a5f7171c2e792fb1bbd4bbe8c48de925de3762bbad7751bc94626053822b1ba64624bb68dcaaeeb126c24884971bbe378c6f09773883647328c4c1171b9e37648c48de487db13e41f65189a3124bbc6f4434b86963752977c0a9014e46b46eb86871bc6109c97c5189814e1a148d68dd683df4bbc6f480b71bb6060c05480a719d2490c92f8ff1043a37646e8801b006207c40f78dd50b8e179c2f285e1045a1afc6ef8deb1bae126cbad8d150eea3774b5384010812378c1688ea907ae0e3c166918909ad42b605385e121320b4410f832321595dc613382cca5df4bbc11881e51ba15dbe2548de6aedb497c016810caed74a646e8576989160e9421b5401801204024a7c5c7129e378c1558dd5054a375c1598deb051a5004435866b0156029c395872d1bce15acba6c5851bc9253e1528dd705665d32006c19305ca002c3c592830f960034109400b8012002c4a74a0584261e7c50257678d0637a2bb2c1172ea15d8e27c9750aec308cc6f4575f8b8e19eabaec18905261e1abadc06705321e2a148c291052e375c9868dd4aeb312943a085850ad55d5e97481c2aeab4b846e641ed83da079418f90acaea70dec6ec57518216372aba7c38d1bb15d363438deaae970e8c6ee57498d0e378aba3c6851bd15d161168dd0ae87060c087574186120c9c8fa541b84ea4da2619c5dd2835302e20c8a36980b101c204914497b32f64619832d18092f466008c4f065a30c254eca9d17ae0cfc6054a9d86720ccc5e74a9997b20ce41998bd0952b2a1c54c8a9c950f2a1c54a573fa2f230028f0c31f23c15cf629f80f0ae7729a455780e515e1581e29c9606a76f14fc23e4f0da76e3c32788d73b1e22114c6f1573b88ae113c6f052e787464b9aa26c4af289a17c401883feae73031493257378a0e3612b9ac01b010d4b2605792c89a6f1b1c69b56f780960eb4b7b545b8d8e516ab99c4af07fd003e00783e8ae6353d482f8223212953d61158231206147868f081a306252a261dc844b2e2a1afa543ca8715114ef6a7a8ac8a73f08c47f3c22b1fcd2f36199833917993b9e2b493bd01593aae755939f044e3b9a81ec0db027940be817903c978f0ce45e3572f8ca620d2b96c1bb228215dab95c32501e15ca61ec80312b215c9e00d803107b14b4602792d0ae4b0cccb6d5723898215f218dc07100de01b418b831b0e4e1af42985203a2f2480c8ba56278a7a4d7200fc61f003d4ef604f809b00e201b4b13539f845608cc76d50aba46a1b148555353863a58728cfc65b1209447632e919e9f17481c28c4a3380e201bc5194eb98d6e1aec2f94eb58ca24e7a758d3bd0c8923862ff840b2239007e00f88e09d4b3ae47524e1b9c363e2c0a68eb4803f007c9a982f0803f007c04d809f013a257c9a985ff013a3ac29a9c203003e026c04f809d0bfe257c00b806f005201b4b8b835126a61adc287837b1f3a07fc817c22b046608c48174eb185a2260270ec14d1c39292e5258eb0ae43027404d805b06b55c7e19f926eae3b1eccb8dc8310871388e04f809d00e201bc7115719829606fab8bc06f00da4c5a403c06f00da201a98bc31d062d233e467931714295b3e37185b12d9d5c56018802f05c154663719518a8f73ce4a3d8f30acf300bc2738ee12cf214aab89c31f04d20a9c18c81a3015904ee18f813b0486555a09dc03302765522b88c65d058e596cadf843b23855c3e123831f010e0a22b83d7071b6d5c3615a8642ae075c0c5cc570b8a823df2b84c43d0c815c1e2048da8ae0b18443048bbaae070f245c54a578d621c84014806f002e01acb0e8a5700b55c0629391beadff02ec05c8d72adfb2ef40fe8afca31b2ecc0fe8af68fcb19348c644618fca1182b7dc6c70c5d4c6e98d8548adf3072c2d147cf8f9e16fab7bc46b07b55bd62398eb2ade71934b78c5ad28115bbe05d8800addb19343278c9c996b32cc3008cb4add718243088cb0add31b5c385833f23055b9e32d96e58b62190aad1c6db2b455b8e84a8f6b05ca442ab70c5b12dbf19b432154dd865a45d41b5823729b95b7619696db8e1e468ab6cc351072d24261b5865f12115b5e8a395f3abe64512a39d08128e55b56b6685fcada7197ca0b56d18cbe1a32b67c66d0be55b361588120ad971c34453410989620422b64c66d29cd548ea9185c4ad8f110ca2456c5896212a46b34259834a0962842c6e30cda17d23adc2110eb540f681e82270446413a81ed03d045a42120e0c57103815b0e05c828f01315b0619083192d7f0b7c07956bd8e461c940be56bb806200a4011801b0642555ab5cd4e7277e4822b5bc54513cd211e26e86d50e66151c423524b818a061c92556b58a6a14f409f56b3809202228fed1e909ba47f2b58c33f05ae0c02a75d4eb06315abe32d8247062e0c4c35d80db2332191ab56c6c514ed47c630086610da647c2700c06f055e4a3a606c14f029238025eccc51181a0cfc5ec549b831202fc3c847f58db60844a4d422fa2ea0cb43fa4225844a417c872822121290896b56822f044a41fab56d047045240c27cac7512c96) (ReplayFast.packedGroup 6 0x376c6ec8de71bc20dec9c588ce9b27037c6e990390bde372c06f8dd30ec637641728ddb03de377c24d818d012e01943c7886b0b9e00241bd92ef06c5201697e8de08ec707bc6ef849b0bde372c0c6809700ca1e44412878f0ec6037c6e985cf01864994334c213002201741f545d983de377c2f78dcb018600840138009017602b46f184a3093e379c6c98de081bf037c1cec02d0435037e01692611bb6037c6f485e10bb617621a2c1ef1bbe17bc6e58065031a030c04b92831bca13e46f3878f073a1e2492c93cb05fe4d7c0a3834506ce4cfc6e745d983de377c6f5849b0bde372c0c68065012e030c017802d25f6375c05c925f1fe21e240558dd524b20bfc093850d26d5037e2f781ef023a17fc06f82b3042d037eb1f8eb90be61ae406f41ef900a17bc6e58021004e07bc6e982e51bb617640ca81871bce373c2569455207117662f78dcb100a07bc6e98dd905ca376c33492e90b8e025c01780190042009c0048ce926ae089c6eb88c106f6378c1b1835b01761cac3719543045637a42ec85df0d7e37ac06e8dcd00ca595a9abc2a7207107be974802d0be2179c95081ee8cd3122497488050bde372c01380090cd237a4119822b1bae4c2c6e946698bce374c1728668a5eb17bc6e58021004e002497a52e9805e4ba41ff52f5a77e376c98582e51ba54ba6017802d015608646e9935707f520160178805094212bc6f18deb1bca4ba41fd841f2ecd4ba640284a11bc637942578deb07ea376434192e8900b00bc8ec93571ba620146eb8de5083e5d82402c02d00124bd41528804a6af08ac99dca051bd14bd62f78dcb012e00bc99d82a5054e0a8c6e98ddb1baa064c03392f50f1602ec6f191d9083637923cfc79f13b94cee0108027001202b2402c80526ae37aa97dc2a5042d4bd63e5938913b91ec63d8839d25be076c1728239057e4d7a977c72b0cd54b2e1d4971b0f2145c624484af096212ac6ef8de71bc214448b8528f8042009c00480bb015a12946f145ef8012043a04bc28d005a497c04b45eb8bd617ba50ac2231ba1025e0048027051a025c01080ac812f374c14e8ddb051a00249478365053e37ac2558de1095e377c1d484b11bce0a5c6ea829d1bb6025c06182fd061e3734288971d14294a3e14f86731bd50a4614f8deb00121294148524d8e7a54d28c4c7430d661902502c41f1bc9234e14f84f90b9e2812402c4910936125c6f18ddf1bc201c446048039baa019c3b887871003376c0c98dcb031e5d5225ec2b525a90fb6154928e86970d2c0cb8ddb07435d4c9e1434b89360a6c03383ed0742173c1a543a180ce0a6c24d80bb0f222094204800907410fb605d8791104a102400485c707430fb40878dca84770a6c11d43498b8e0d241a5d42f1ba50d262e3848d017600242e78deb09620aa48d493950e56376c1a4930d015a375403681db074237321a4c29d00a6372c0c982e51bb2513c42c8dcf06ce045c1a48803100a1e74a00809883df375c6f486851bd504163b189dc801300240828de30696377c054840d25de3792004c1051bc602ec1a58ddf03de374c0048491091e122c6f58de71bc206a40d581a5033e0ecc6e58ddb1b9a373c172811725ea08ac8ea8de90eee302c4008ddc80134bec6e781051bc602ec0f78dd311a6019400080091b9a06840d18dcb1bb6045c92684bc91a707bc6e988d30696377c8c48deb0bbe37646f2841f259546260828de301760d2c6ef81ef1ba6060c0549189053e1e2c3ba88011bba0eac9d152fb820a378c05d81ef1ba6060c0cd8199033a372c6e6933b1bb6019414e82e524ca089c6ec91891bae513c6f548d3845637a21a5c1051bc607bc6e981830152029c24688d31b96069c0d081a90336376c6e68de71b9e0a740328571017e1e2c04c87871042201441d8409098e4bec6f293991bd65db42e385cd0cf637a439584251bba3c4431e821106955db61f5822b074637a42128ddca73304146f1840903de374c4698dcb0336373c05f848d034237340328183034e376c14e878b0eea20848c485cf00be001c1f552fb83de374c6f2822b1bb24ba69cc8de8946f100c86e48d3820a378c24681ef1ba6060c4698dcf017e28dc27c8de7035606946ed8dcd26760a741728065022e499251bc1051bc6234c6e78003817e123400148d3820a378c24681ef1ba606640cf819d1b9a379c6ed80bb09f2234a082c1ef1ba60414334cddb1bb24f1481c4105a5f637a40f78dd3030602a4053829d020a372c0d081a9033637346f38dcf00ca02dc33497771bae4ba451b87bf2ed928de0c193f70f0e378424e84991bd6377c20e83b3146d5dde0f79775844e374abb6c1c30ade5d2e26b92c7884e3792334c1ef1ba64bec6f48ce9231237946f58dd92072109cb3e80a909ae029c75490990cba4592082d2fb1bd202a40828de5022e109c97c8dce820b07bc6e982e5030602a40538ce90cd24b1c0828dcd034a089c6f382231bae13e46ec8dd1059a3aa46f28ddf04ee106c8b6466983de374c172829d030602a405387a123aa0e743b18223044e37446eb8dd9059a0b448d6826706ce373c6ea8349016e019c0ed89dd0e5619a42e391a91bd54bee0f7822b1ba54bbe7698ddca15b16c431e85f483df029c92f81e503de46248568dea83df029c92f81e51ba208b46eb82d11bb208b46eb838d06f6)) (q (ReplayFast.packedGroup 6 0x1bc986930b1ba607bc0298dcb042e489414e8290842f061c0c9821683db377c1a48de3024e378411c84bd1ba60a5c0f692252e86372a25ec0a500120154152895e8473049c6f08ddf1bc608e41a5d2a91ba508e61a492fd103e49e40ed8297244a4c846f5880104760a9c97241279bbe378c24680bb014a002c00480712616374c09381ef1baa0b4499082a71bd6376c400975b0f964a1c172975083df002442c930c824f029400480712616374c6ef8349024e37ac15480ad00a6372c0f6863d1ba907b624680bb1bb20dec6ed880105ca5d6c3e589dc824f123420480bb0692002c004829f044637446ec838d06f6373c6ed8189041e3754401975b10420fac003976500bd02966ef80ab024e0b44983848906920e740f68dd32e9e373c05b80a51bc607bc6f584b1095608e46f38de1104201a49f98291aea6376a0f7c29f044637446ec826706f63754400834b244a07ba052d74f1b9e02dc24480ab014a027c005800900b24c8c24f82911bd6379c6f0818b00d21e2c410976327f108e602c84ab100a378a0f6d3070e4e1c8c0eccff125320a22093c0ab059a1224055800b0012094425e872505a209ac13b8dd51ba2019c0ec82231ba637648d6837b1b9e06046ed80b703120a643c792a125be07b411c8126897b02ac16883f999d240246ec4217842e376a1a4c39d1bd20d249908deb097a374c2e78ddf0b8e0fe21a4c4bd1ba6171c1ce8de9069242646f585cf1bbe0fe6315839d26750d261ce8de90bb20d245028dde86930e7425e8dd3058e0fe46f18251091a0d242f78dd504ce28522f7cde70176019c14b81db2ea6376c0cb92548bb30e742e3862b1bd10fe62e38de9001201646f585cf1bbe1284460841d00560fe225ec5c7285d0e7611582312ed6374a10bc3811b9d084e6eb8dd1041f0a8cbb8420d852a1e2a104c2cd04a208ea0f7d76f1bc1049e09e8dcc820f12342019382820b37540c4975a80b301646eb8de9094a0024bba82b30bc2270a07fc3ab1815037e32e82cc80b30aa46f48ce91bb23aa4166865b00b2379204bc4d30a76135a02cc4a5084e45b2008c18b27ed00369219744801733a40f78ddf01be373406d80dd0016126c24c8493091a37ac6f38de11bc618e435f873b2e9a4cf2005c021004e00240058de7001a00448e38dea802300340058de7073a375c00885ef1b96085c6e980ff012e07bc6ef85cf0979003600882171ba607bc6ef85ef1b96025c08280591bd6173c00687da820b02ac00882171ba6002c6f381ef1bbe17bc6e580c3011e02ec05c8de31bae4bd415482a3020e37ac6ea87a10b9e041202cc011042e374c2f78dcb012e030c15a82af1bb637540c982e52639004610b8dd30016379c0f78ddf0012379400880bb017203fc6f18dd70156161497a82a9054615946f58dd50b9e277471385d8802317bc6e58de5042e374c0058de701be373401080270022061c0c98dcf1bb6162402c82271bae4f9c1c095f880b316240559339237e0d4c09894688023085c6e980591bb64d5c3b182171ba600446ec80591bb6037c6e6809700121e2493c820d044e375c1bd92ab06b6375417e93d9257d004602c8ddb0016379c10480111bd6049c25887412ebe084a02cc1ef1bbe17bc6e582171ba6025c06182e5002237ac093878924ca084c1f382171ba6030c10780590eb9084e2f78dcb012e030c932878b0f96208410b8dd303de19a46ef40118412085c6e9800b1bce037c6e681ef1bbe025c01085cf0ec61e2c41087cb0426004499583eb0812378a3b1c00b1bce0084013800900d2378425480ac841308246eb839d842e5dd2104c2171ba607bc6ef809705520a8c6f58dd50b9e019c10489dc842f085c1ce82a51bae02e42f78dcb0562376c0c9894e8bb3037c6e681ef1bbe143429394531bc10d16254970081ff00840138009017602b42518de2801700b40058dd324c2376c0058dd325f6375c05c85ef1b960654016821b129e497a005c5ef1b96002c17287631bb5002e1138dd703de377c1a28deb0b9e03fc2f78dcb032a13e404b80c30bb2002c9414763844e375c0f78ddf068a37ac2e780ff0a8200246ec837b06c6539c17c40ff83de377c2f78dcb01860a8c1538dd51bb60b943cf80fe897b00346ed92d51bb10d161138dd70bde372c0ca81ef1bbe13e406f8dcd012e030c00482a9251e049c941834505ca373c6ed838106b604bc0e64345844e375c154928f0bde372c0ca81ef1bbe13e404b80c324ce4a0cb3982e5097a376a093c06700d2049c6ea40df81be1d8c6f58021004e0024154928f015a1d8c6f585ef1b96063403281ef1bbe025c24484ab096212943c88de11bce378c41283a909f210241f441278c7a378206fcdd701be02e43b18deb0bde372c0c68065012e00840138009024e1e2441591710159049e01080270012122405640df81721d8c6f580df1ba617bc6e5818d03de377c061800901560ad41578ddb1baa0b9417f87b1068a049c24c850d1bce19d42b6476381be374c2f78dcb119e1f246eb80b90ec60b943edd3571bb51f2646780ab03de377c06f8dd30bde372c0c680c300120a8c1538dd51bb6076c17f82e511a64a1c3b18de71bca1f2405d92591bc61f6c09348cf83de377c06f8dd30b9e17bc6e580c30042009c0048d93017602e42ec80ad1bc6375c17284a3093e) (q (ReplayFast.packedGroup 6 0xaf4331868ea71b16b41d086012952201281bc547206d4e2e1969338a7130b14b965385906a131443894172aba15ca292c6bd0d6a54cc29291e4a7071984a0b4dd98ea237623adc6db0eb54dbe32e83112996550a9b2c5472e3d4d8630186550dd14d7e07e9356a3db47b48be52d5a5aa47a2218c431272210ba2ebc6250bad4d7681086ff20094ad60cf92b4a6af0cfc16b915a919f193c467533f837615da99dc6611102400299cc2d7241948ee3ab853d064a48ec2ec53278a764d7298ec11f2af14c4e9c686e6a40314f4900530f89be3bb428a80e12b551ec636287b0a5f703f475052f58a7a5be2340c68106d54bbe32e8fc2a5d316b4ad152e78ca2229a972c4a504ed4b56a5485be9fef03947fb45d18b5a18142e85155881a4552963c55729cd4a3e0289728a50f2de479ecb591e7a2cba941c561250614bc29581a30d6a1d2a932d26525071c8c38c9188a4cb14bc29581250d6a1ae4a99874b2556192292ad255015a15847ca52558abe19cca55426580ea462c13252458cda359c324865b2321489636186c518d1471e3238641235b0abc33d44658cc211928d2c06724a946562cc84d0a2e3013c1ec513d858a203495c50bf86a219b4904503f9fde045c7a5503ba0f60bfc8435039858a439280bc6f90e51401e2d688049fd31b147f44fe78292509a6eccdd90e8d3cf619c8f3c9d531b443744e6786a23764a994e278ea20c74b6c4deb8e1e0b5c454476f8e161dba4dcc5ab0d3226e43214de98692379e35c8d5c9bcb0ccc3994de386920f526f0c42709b1377e0c381be904f04644134ddd8bc2577a6edc6e30ab619dc3a14dd98ea20e641cb81090e89050e09e8143034a14aa6ebc04f29660f624ddc0b5006e26ec97e4dd5876e47626e9c01b26dd374615893d09b9f2ddc6e6cb6d07922dba6e5c04f2769364e5628b9701ca2a02674c04b276933463ab89a699771b8c3a34c0ba70a1d1a54ad1a7152a10a254bc32d067e310254ac49f08952a1e24a9360942b02a426a4a0582fa011c0bd49dd914e1a742df49c38cb652f24dec047010d257e9e793ac929f1564b0349018cb226f20f6c6ab03d91d96973849b0ec923ae1878a0c91a7196c123831f0511233e260868c9183193ca3c486b90d642f4111907890d708ac118903e90b321641188fe710d615c4733486b845640ea42cc8591fda41dc2b8906e90b321641118ff50ae242e242cc223216120be5d58af5246e2eb2402c3c92489200e0d983b090030c9c0bd47dbab4a1a3a3e5c2c306de563c34747c98d2e518a3d8c0e51fd11e865c8879f81ca2afa3c8c07109524f9a3c7c7170e4a0e5a3c0c4cf23711d8e65d854719a119a60d2959e8bdf06943f945d98eae0c9480b44bd8cba134a232c64d0c0216b434688ef0b7d10deb52900687f30ce4aad43e38cb65b9c141865f12010e8626e83c909dd0e760d5856a8697196c12386468693110c9e443458e1a0aae3629194852f1974b054291891e065c3c34277856a4faa139c0f11365083605e820c84772a1c54a8339067e2a5a11cc3250735085e24780b508a2144409187b324ba20c43c08435000e01e210ac719217d084e0d19634841302fc1f141db8cf612ac323410580d60c84082412784d24f8a082c07f216d02e621e80a58cb2359a02cc589068900362c291b080130164bba8059001a0acc6f580092e91002e4108106801300341598deb00b25d1c00493131bbd0026004805928565d12004c00d056637ac1558dd500ce0ac46ed828d0156016410a800b1bc2085c6ee83a30011002e6f58dd500ce0ea4004c5c7093602e40058009045a37449938ddd080e0fac410810b0f16064c6e5400d801a016204bc44d086d01666eb839d1bd2029402c8dd30bce50ba02cc0591bc6375c05280570012049c04b8491091637ac6f082a900e202b204bc1271bb2375c05280570012025c6f582a9264202b44a0837b2e2d025e6eb8349012e375414b80591bc602ec10480670f161f2c4ee878f25be1e4440481db020a0a9c335823d067e376a104cdd91bae4f144004127812e37540ed829700b2378c05d8dd7014a02ac24484ad095e379c6f581052e8606546e5410580ce1e3c96f8208812f088c10940599bae00241ce8de9014a12840828dd300b2107426b80972be223ac16982231ba209cc6ec94b105e5041615285e7138501661ce8de9014a128420e8ce903de01646f5800900ae4c346ea829b012e57c4226834903b60b3415383f91bb611942388de11bba125c1d28437105a20bc3e592df10d6277411e833f0cd502961a4839d1bd2377c052812700b237ac08292c709a6025c11c844d09360fe423284711bc237742038437261e0faa11cc3a90746378410b8ddc83df134c04b84d703db19744b1410586960e746f48127014a377c0f68de1042e37742038ddf073a37a4052812703da378410b8ddd074601646f5849b06920fac41083a103de0b446ed8dcf054602dc0824217884644f20f7c39d024e37a40528ce904460b4c6e8827704e64694ba541ed9bbe0e7409380591bd6126c0528349075207b405b8dcf03de0fac40f927905a20b4c15182511baa076c11d41ef8802135c2cc8de483db01a41ce812700b237ac14f8ddf09360e8416882d3054609444008dd50f1e076c9b24127814a377c1a480091bc6049c6f081ed1baa) (ReplayFast.packedGroup 6 0x445484885cf225523d63ab832524ed015e02b89f511ea015c4f8906d004614244f9917d1166202c35489231206072c012490380a6008400a915c91eb015c47a48fd8a82197ca5548f9889e144a3d2d071044642d23b0c2271ea515d68ea8a5489c3084430692e285c7151498740fb8cb6190a02bc0570049015602a80fb044608b476d405780ae259a08dc70d0dd103ee02a8ecb044e3b32076c2472e92028e35d834a80af0bdc051805500a60b8c47380fb00ae28e407e8f4b044e088c1158f591e823dac1668275084e1094b968df11eca3d7c22b8a0a80af100402a805322f2015c07680fd04563d2a07dc021002a162448340eda2f222cc40584010046028c02a805300ae03f47a58f6b044e088c21384251eb23d049808f651ebe0b3413a972d1be2115c493405791761e94459880b0ade015c0298a110aea138407d80ed1ec20b943b040fb81f63da40c5811a89c3008c02980e101ca26cc0e5892c81db15bc0118053004200542708eff01da240a3b0c0231d3a3db41c08e628aeb015c02a80531e96422c84980fb022a138624c84e085c724344fb9179116245fc36886c100ae015402988fd11f213746c38f672122445417182e52ece15d427c8761242e449c2d5968b121d243648689f7804600540298efd004203b421b4869878e16b4a4594a9285103b60e580ec8047008c43492b32105249e4fb89f90d52249a777cf5b1ddd3fb69cf8fed04463fd2434c05501465dd22a8c50d08951386776855110d2208486e83e909c213ca79cc0fd1e715dde32686110dd15dd66fa82d1205d5dc619380830cba0a2a047c08f00bd56163a79584a76b194c9da576fab6a17028e7c6530b5a473a82cd05923d15db60c581beaed714248885767a20e015417290909edb015c02a80531ed9597e3708704a20314040124f6da2023db2011c0a300aa0054011965eaecb0efcbb1c4b323e55d8633694a6aebf240435c8f7caeb316b430085beacbb093418c556d809e55b2ac9c65b048e406418b86b10d7606ac39493191ef1527e361949e86231afc188969a9ccf0c741a895471ccd4eeeb258dd8a2af4eecb2e91569d731aec35b86bd0bf2564c75c57558c82191c157969aaea710cc8b9575185ae2ce2b6cd0470dfe4132a3ed67726e652e2752d5670d1d28863278a209bff37fc75250fb8d061a2c87d4e1b80da51f26ffce1b029e05246ff554daa9a5b645d453ab8c2a4eaaba7c35b29560d92707c06300d2383a936c06524d95d3629184a907714dde2b89376a073187c81c574b823e56caba4c31f062520663cd8819079d43de34390f6a4e3126c93857478e9e5952ba2c4e909ce00caba1d12b0d0e4382b96c65d0f015ca616880ab09ad5c7e32784c10d22197ca73971d8a8250fa972c74f2826168c972859eade71c34b79571b88f23aca796c34b09563de2790c049040938367068185031a3cb2706ce0d1e415c6632d85b9048a190ab80c31f048e4d8a72fca371cbe0cc2a22c06f28894c960329324a6ef122c05f801126ed40f60d1830d2079328e62e8c97078e328a0f7d099094a07bc99056f98152135ab6ccbb90a9a2e7a65fccbf19b931e62a2854318f1557e8f9955f1ef95b0e1a896af863a0c4ab52c1fd15fd5a8e897896d212943d68b1868521e955a6ab4835cad07027c223852f0a624ec435c8648acf314d42aa852eaceb1d140848746947b05dc51e8144a65301449944e4380ce018c72154db8792536c40256738d6e1aec2fa4b1d890649fc23e44138826329432b8b28882719543298b1c814347a40508412ac9b12ccb24563f864e2b1ab1ac4ab1455582e32788c2abf318142d68e24abdb110c0524a1d8c9a28720a9c1b502a556ae386870f16994e3e361864d1d591fd6196938f0fe956965b08ab5023e2d0aab2c1a50281481e903851681c7184c071555d89821a4a60ccbc71831556e3368d66a3bb13148ee55358956112aa7dc19d181553c615a8360a9df193c3268ca6a77b4ef45cd537980a24de23d0c7a114f5538e5418ac701ca2e62a65cb4311462cb234dc3330e16230c93792810d3658b2811c70f28c53ffe196967a9e773b2408a8f3a9ff33ffc7fc868520453ffe34586831ffd52260dc942697a32ecc56181b916c90a7631f86be85330a7414c907a953b2a745e8548789c6153427d4733867e1cca44ac33f112951ceae586dd180d4efe0c293bea8d31944ab252458b624912a29c65329f5209e0c28826a89f06acbac54438daa53c2a0ec43f2cf1500618f96aea3e319348f853f980ce5b0a9edc19f27b500160c78004a7eb089c9fa457b892615ea985c44f2ed14bd63ab92f483db14ec0f64a37891a28da842c06b261516d62d89084849316d412453f7815e5a0a4cdc49f13350e9e0a483a6a2d300ac8b453f38ea6521a6edc74f1bb54fae0319674828b06840a253e386ae593285bc321216d3d8e3608f629d7b194475e49318ca624c29ecc6e129114f46328941ca2d3005c8b453cf8ac253ba9e5c53929c5320e6388c830a8e31ea1fbd1cd07ee120a9e2c6410c8e12bca2146698a4e19a2915c04d24554efe058971882070634081515584aa5a8a1c1c1a3269d0dde1bb83830e5130166029155227d444e5119112a5ab0ac410e46038b5a180c96a42858e1e0a129dac3c928e54e8e2598433276d4e6636695eca723)))) (q (q (ReplayFast.packedGroup 6 0xf24301811f159e27ca544d49f18fd27ce56b853d09b2321c26091468e6f1cdc4f986df2aa22a2262ec6c70dbe19b4a6396cd24112a2622583bb0d8e2a224f9c737234e27cc62f8c5b0c22193455186cd18c631724f9c737234e27cc631c62f2d9d27ce0058c6312be193c0058c650c9e30441e495248e6f1cdc58689f2982f54244564c158c563a4a609c67329cd2c362d8866d0c91180e1e48c17182a180c60949cb98be316c62e86cd125b193437447378e6e31a449686c70e9a1b7c90494b9280619d431a863b0a82093c39486bf064e0b545b6800b18c6193c9128b7713962dbc26f83c9159e002c98e8c14959f002ca4f49cb80162b445678ad72c1613748eb492d8e6e31a4005892d1396317c5868c5b18ba1b349b049cb8e6e272c634c6e30cda54e4aad4c6598da31ac36686e8925b24b45b64be398be316c62e864d17c5318e63e8c6518fe5704a4f4c5798da2f8c6354c118c9e257c6478c8d17c71b345514bdf889e5b4a551c00b0dd11cde39b86c70dbe5a3c32d955b13e72db45bb8b6f0792002ca4f8b788e6f1cdc156832b046e48940058aa318ae093c0f98bdf13e62f8a5efd5190e3a556a4f9c2ad049e16e40f9864f07aa4894005895f0c4e31ec320871d2d361b2439f89f306da34145ef8c1118d231ac63182d70b5a533a682c00b07924e646464c7b8e8249346918db10a22371262bd22506562a8c496c65b2ab624b25f1cc7d18ca31fc1e4949e925b193c4964aa38016315c6078c5b023e193488f4737855a1cdc325871d0cb65a6c37186df125927ce8a791430a223f32496cb7b16de2de46e78b770c062dc239bc2ad07aa1cdc12782eb03e61d04336924d0d8e24b239bc2450e6e1b1c3a687292e822ada39bc3d50e6e1ab432087410cda24b64af86271b62348c6e28d9d0a2231f4ae08c648e6f091449687371ace2db44e5c00b16f64e645bc492d80161ca4ba0963f15aa2b44326945e921f0c7cac94907ac4a0b22449c893061e3572449c65908860d2432285b127291c467be96c70d721f2a005c70b00162df2184c4b10ad5002e0058309241219b432f8711121e241ca0089cb0aae24b45ac8b7516ee2adc5768b79037218044f94309920e1c444e5855700161d34363890f06561d045518309112527c69048635062d241e4e587110aae243c005874d0d8e2454483495b8dbe1d34282895a920f13641ea8b751b9e554c6cc489396ea2adcaa981b9120d1f2e29b844306925a5c297471180165b245bc800b1546539c32f871117be31a430089f08e23224c005890f13961d345f18ab7001652e4551832b29ce197c3a686c71396243c3888b7116ea2ddc9c681b90c022db43e5853725de2bb2449cb6f121e272c005874d17c603c463d844307aa224a63dc90f1396002c3a68be3297203c465d85350a5e5a5c1a48de311272adc6e78a7301ca34121b6cc6d2b86323a005cc7b0a06272c3858d110b8e1b8c2d8866d1202370c1ea84d91b3636cc248836d0e8a365c38b82a11ace19ac8e6889300163692688c95f0c4e36fa672c0152e8a400c0194cbb8a6a155c35c86b30a5618e451c4c7b925a272c3a7855712460bcc4af86271b192f8ea2493cb0c6e511a58ac6bf0fbf00543ef46a1802a155c81692e514710db649682f31546243c1ac832b13961c446c386a11ec620541b681af162a362428185352c9253640858d1116e213e46bf91cd274a139c2954b1595460cac3888f63102a0dac67289cb121e1ce43a085571b221a1c6c1830909b11a866c38aa31396243c58a86a117c6511ca2485030c7a28e25f1cd8918ee243c1ac89cb021e344427c8d7f239a499433693e4962b33944e5890f0e721d042ab83091912317c26c9574954724b45ac46a1921e2f9419586a10d661cf463b8f79162a0b0c1b5880f0fde48345514a558cda268251cc55725ed1f6e16287da942314dc9b84a0b900a52a41d043098a6e110c32c864506121ca24fcd2292c8d27de2ad931493eb0d5c33a874493e74aecac7946893e31c4434e82c51d4a568a4e5c70d16e524b600a890f0ea20d44b8b892d13e215742ad89f313961d124f9c92d13e2155c4f9870d121e1adc37196c317c631fc10f93ad0c5a08446b049f18e1a27c44f98c8118f624b42a0890f0d2e27d435b86b30e764794334864123de1964af349f58e1a27c44f98c81125a243c1a8831d0ea21a5c38887450cbe19b42588c7f0c124c4c15b91bf073527ce386890f06a242fc9048c7f2bbe2f8c108860d0c5635824f8c015125a243c1a897170abe15844d382f72412272e33a80ac934f00541a897171cce54fc35b93e704965b0a4bbc5370cb2269a0efc7510dc6077a4b3c60d0c2a3232496c90f0e1a24b44938b72925b243c1a8875129721d2465d93e529ae4b8418e9439043e140c6dd8d971ab2369468c84f905ca2f82493d5330d6a14d42c949238cda25c209ec537088619647be852f233a13a409e490f8e1e2d12452c5570e9e168a2bec57d114a45da483d22d0af9239e2d8866d0c861c5c4b84057ac72060202ac62b1d31014e3869196804b06640ac81cc8047005432d9701048e0d2c32286bb23c20fb2010c5b10cb619248c894c6802b239c00a8023004203cc02b80251bea014c76389070396272c02a405780ae44044bb490d87460f32483c02300a63bf41c68ec69207) (q (ReplayFast.packedGroup 6 0x59d26bfc0152d05358600a95689ab300549e24383802a0e0a691c0152475346600a92549a2300546ec4d05802a4dba3c8c0150f21275600a89d4820b00540824c93802a49aa50cc01514310fb600a83ec84ef005413b4c8f802a5c4a646c0152e2104ee00a813a991300547734c87802a3e52642c0152d7131fe00a8e0098fb0054aab4c7b802a596a63bc0152c95242e00a890a821300540844c75802a42da638c0151c8d31b600a93c098d30054adf4c65802a5672631c0152a85317e00a954892a700544a94c5b802a4c3262ac015269d30fe00a93c6987b0054a2a4c39802a3c1261bc0151f0130d600a8e2897c300549d84b13802a4caa588c015264502b600a80ac961f00548c24033802a00ca4e9cb6f13a62d6256ac1b925752b460dc90ba93a7274c9128b7700161934464884d156e29cc072923516e12b360728a72953f06cc1b949d38e6e1b1c010874d153624544e986c700421d3448a92250016321462d864f119220d443b889d17c92a6e39b80210d8e1d345bb891506424894aff864b16da002c464884d07422dc24f9c7df1ef1256e95d9177035e5932450c5571ef9200e00a874f2bb50ec68e685fc804300845b74303896645da010cbe100420c0c1d8853308861964aad895a8a6740b456a43b196b22d141d88b770a662dd4912864d00162adc4f98b2e8a672d641d88be1244a2d14181874d0d8e4474b4080210a662a6c2a08615001620d4438889d10060cac904865f11421a3c58883690aed2a6ea5c832b10070b14b6d45338e9a1b1c88e9681001630f45899583119212cc426905918e90ec65f0802106062ddc91286150c9a1b7c2ab94130656002c29983b118722a7c4018ad087631b7c2ab941306564b1c32f84dd0016505c2599649035e0ec454d87b1159914ce36f855728260cac3a686c7001644742998c391d6a2c3a299c64d258e002c26e865f282e5d94a06430396de14cc5f083030a8230d44e9c9d316d930d6912800b18b63214569c4c10c9e4c224e9c61515462dd2181cb7706062f8429994b929ce13641ea850526e646d474c805506fa177c4e983c916d9274e7ba9145229244fc8088f708a672f845a280210a662dba446c1250a5d14ce5bb8b6d16e21b7c2ab941306560e8442287eb165e0b5c9068a7286072ddc3268be10042489400583030aae20d4438889d0a662ddc01083030aae1504912800b0c9a229c424883510e22db41d0943f18e50c0e5bb864d17c22d1401092250016274c41a8871113a0c0c299cc53186e2f946334303a44a00845a28be116ee274c005864d29ce197c41a889d060630d461d8615119d0c0e0108b4517c22ddc91289d3187e3154326800b115a20dc4619281114e2124a5c832b0792503427a84db0d4e0c0c08e85330a5a10cc29c83b1111a05245694c3f8016193461f49d396de52e4195864d0016230c94089d3281a0f2462f8c5493a7136c35389d32bed317e0058c3f914e21241d08b6c97cb0b14b8f4be1968a0084912800b16ee2f845f18c6d0c9a30fc5f285410aae322463b84dd106a503443883bf2ec615ca5f2cbe505ae1d44636800b18ee137436e8a1d1246324a62ec65d23bd315e00a80831d3e23c42f6890b02fd30fe61f864d0016230c9408be518233ffc8ba811d046e37a25f1cb77001645ba5f0cb6f16ee48945f0864d244a002c62f88a710920e8463b4be1801618443268ea9114e21245ee83a117c12f7e32e94bc95ab005429b86df0aae51b4a5c83551f2a56fcaa8967926020492551c3c90c9a4204438889d287e562c4674967864e020c2f6817f086654a2010cb6f00422dca0a9c6592dbd008691280210e6e2a8c0a98b452d022a844b38ab695430c9429f9268951708dc321415395461cdc3a686c700420c8c32e911d264e2d140a98b730e9a1b1c88e864d156e48944b3415398fa2b5464281531541259e26f800b0f62259c5454ad782923fa2551cb6f15462b3e30a8b7695471cdc0109225168a2a8c5ac968115da002ca4e4aa395462dca4b3c11f11864c74940896695471d345bb844d244a2a8c08f864d09be002c45688c3263a1da490292810a823c4ca7394b90cbe0caca0b868f060a0a3c5ac937707612a8e363911d156d27ce19694de92cf55ccb3d488590f21a8c2e04737a7562dec5bb864d00163aa4326967f1545189e32e80830511180e00a93ba85571304633402196da2dbc32780210c061cdc15583c90c4e31fcbac8885109a0e8463846278c4e0aae32780210c061cdc08e922518fa002c46182ab2a4a48142a08f1329ce259c5ef47378dbe1b1cb6485b1141a069499a86be8c072b5c4af8be312be193c62b864f18220f240058acf29fa31fa010c6030d5e1ad435c86bd0e6e1d344f98c5d2d9219b4aad924500420edc25693d898bb2db45b7860309b62ddc1e4864f09de212c441975916f11cde39b8ad78c5e272a544d4532941272eb6785b5234e491239bc00b12be272c4af864f0e6e315a4f9c6b507725d3498a47378c06193c26d8c110792002ca0646038e6e1c8c30189f30b62556c8d38c5c93e72db45b78b770792193c4f98c7f2eb2221442691e918e127ce5bb86278792193ca9246038e6e1c7c38c87230c061b8c2d8866d2ab61d148d396d48c07002c4af89cb12be1cdc3278c570c9e189c4af83d5001630441e48fcd1512) (ReplayFast.packedGroup 6 0x4daa65cc70f18612c6e328864f16351d8e65f87630c0232e48f047638ec633642a18cca997f337c3008cbe99bf1d8c66f4c678c5e4eac2854887910e319a285c50b22513c361ea94029d8316a42d184a309a53a6e82582231d353abe79d8e0b8232045c7514a4b9496101c70580091d82052c7574f0b9e223c347854ec19d7e101c7605161805e0f628a2cf87022a3c6a6ffd145081a103c8b04c0d9bfe088c60654558eaa597a88dd4550b96173488d5455a116172484b5445a116102484741db83b6190a157c2af049d50a6a0e91a903b616dc8e9541d8c86191403887dea807238439b53e7842230328a2d14b082245127a8d2a124c20e6a52dcf5114b53d3e2f893e49ddf3d3c1138eee9e9f3b8c08a8f4ea0af415c204905aa4a302c49284257a06238d412b907aa7c7436c20390d8a2d744247b482e52125455e05381ce991747646024c83a5e6073a639cc73190631e46455113807200dc00450f9816e070a470c8e122ad297625185a29447444c5118a5ca1eb43d48b590f90d0e45829e5d3af27ca539a9e3c547258d4f161e39599291546f602791bd22e1221632686c503fa4b9c44287b08b7f1b144568883078e16fc351940c81c7038c47e8dec814312fc05053c18a960e7a9ddc0e50c0216b4a6d40a187860f9405053b1986e28129d6c6cf0dd14e7e19f947ea7331b9c4eec8b3116a21fc4ee48a58a6a22929cac70f1d514dde38786e8a6df3bb49b0d1fb269f03844b3533b80de01ac1444d6198ea3584019532b865a4a42991c2372d612c061608b00a63b5dc4a3a8626a63308445b34d61825e01546b053158d6a504a987c22721ad4c364788c71052d2bae0fe8aeaa17f42fc5dc4acd959a2ada637c02118dd4536a74914ca5ef043408780d72c3104d632f85572a4d009e01381348ab314d42ac4de386a2378a299c9270a654b963679472a5c71b54a4352c78da6492a8aac0af22a9070605f81c0a07b1adc81e52018eae4802959c64d2eb149de29b941c992300846484e0f80ca383a682c16d01e1277636189dc86170c2c682526b8ea657ea647c06b191d495605393e291031854440524b8c2a4cea4ddc451137548ee05e975c8413062c10442178322085a4bdc65b2e1d07060c581c0900f551c4bd413b900e04ea63ed54718f94536a388ac0a1db45148768687229940f635e903d2bed48b61d789da8cef19dc301522b8672442a484c8bd102a22e43b482c3121251a261fc35906ae30fa87dd4fb282543d687d90f4a453072c29e8d1f019e5a724b3c3bf12cd485e77690a926b25042906c3df29f1275638b871b050519e66ed874f295a19e44ea51f784ea02227c6c4e30a9a4c7275cc4a3094a5d3a753c6cf0da22fd270ec1a32631317e35e86b7024259ca5ecccb9197d096636886cd17f908fe09c823f0a5e1af412c423f827214c209ac31f005e006463e8c5f047e04d40564a9995322f62660c6b11d7130367538c0d1c3a3e323b1c7630a8a33028f7d5a5299515660e4855897df18645f750b5a16a0a0a81ec557207a504a8f0d4f719ad475e3658730826f366409b8ee088e311c41ea51bf8d9e1b345d151978ab602b28c2d73327661d0a89fc21f227d4576024804d0301456e3868eb4a29f14f43ab91f6a2933664295514381a6580a89fc219054a0a0a88fc0ab09a90dfe1ba837ea20346bc2d245598ab2169285fcb4f06662d8a612c70f184942de0d194f0a16b538414350838a6a1ca2667c019011132fe65f8ccea0e32814836c0892d390bae1758644a0d71ae4295505990425d6a808c0b71a29400e83588d49feb202c1d04fe9875654aa7b2c1171ec916ce2fb85f5095a16ca7e6c2831e420a1a674c47d19d2120a7cac4a11ba93e0695295949eeb1c3ca834f7187a211f2132c65704c91a8629a86a09edb193cb654f678aaa111c2954f63896202b24c6c6790cee02b233ec5470d82263433e88348d131c2c8c1467d8d1219f4a974f618ca251da629c31f2a250aae1558c5298af14fc62b4f5f80422df27adc11324953d4e224864098e7320c2a2854d18e53d0619380830a7e05f2782c8d50fee228a773c0fd22b5252607e854d12913b6e0a488a29813047c6044ecd858a575a691c757039608e260cc64d28f13026461928111452f9e0e589851a464bd24b3c53f12cd2f1e337867101592a5e5e38bd3178e2a5c6044bc798320cb45e38be687630ec46b34ecb8d8650223eac7d5246d05560aa85189d4b03f47b54e9d856e02ca733c5ab2851398e25996d09c8f59f46054e298dc619b43a54e1b81520732700c12b18f537d60fe8b768a97152c1cc4d838ea20e046c14de3ae4231da6ecd6210fe61574a09405780ae05fa6e7c2f7073d37163f9969c9b87156c2ae8dbb86a602b26c8ce65068f00dc0578346953718548274a4f8dbe3644a7349f1865a06ec52793388c4f0c9c31349d385a20a0a2d3d7151ba901560d1954a80432dbc2d3802113a61cdc28290bf00a9169e01089d306a21cdca5c92090dbe1b1c18e89270aba2a6c2d3866d13e201542bf91348b2713743d845258a4a164a2d3c5a7027e0b7ca9b4db38a1236f26d8c3511b4b0bdc2ec4803a5ea200c2ae8b10924f155c49348038a7a200a6cec0fd1ee9005600a94449b37005470d4d99802a5d126cbc0151ccd364600a92e49b1300549154d83802a))) (q (ReplayFast.packedGroup 6 0x23d619287512b7e1d143a492f3260e1aac2b28db11b8a4dacb13473f9182339c1a983512e4223d439f8d1891eb339c460875126e61b9417b861f134e23d429c8923295618a496a86b520be42548978f6b225a14ac8c6963d223225b427c8c9f27a22c82673c6e51182187c4d387512b7e1d143a486e30c5250bc17b967720be5b8cb5448f58396155cb249393067a23d24d3d5c31182269c6738e272a9e193436086e72a5322ccace86c111662a2470f4e2786461d443608bb316762e1c26086d122f2193c9c388b3117222ec15b8ead0ed221dc5a888cf06a2389a70fcead168d339e37288c11c3e1934a9495c3134e0c8c3a8865b0cda18a4aa78ce6aa5323044d395c31c3e1b94ade83230ea2196cb8c92612a521b8c6b385b12ec228e48d35529aa9e1b94314864d19cf1ba4a948ce7210556f610195bcab87269c19195c31181387e4608e1f134d56f619187510e92156c2ae8c7b2b79570e3a8958f86a254be12394012871387e37286c116762e1c36891790c9e22cc7568b5106a258cc15b95c32625269eac788c1134e2c6c70f961906a20c743a88ae715ee2bbc3689179098222e445d93870ed221dc15b88cf1c4f389c1cd865f2a5d58e65778a8915e1269e58d89a72b1e387e70f961983fa502a70fc6c115ce387c57449a78dca2304b1983512b0a46fc58d82b7134e197c989558fac32563a132c2c104c9563e58d8af9170e2ecc59d82c12b1d58ce17b8e26ac33586446055858cda56124d3c3510ea21d242ad82f7134d586658d961916a21c3c75386e8ac33249c5d08bab0d9e1c3450456078166234c035807d1c0231b479686bb0fbe04bc80c4f67930a14f47b3894eabcf0d2c796844a97e31b445f848c191822efc30c95e1971a2a245cd55db917621dcb9148c18dca495c60c88c09c03091c076931718a612ac70048f585ee23d2aebc32b2b87197c6294c9da71e2d1a56cc6611711230630f88c1170d2a965528ad924723272ae0c2c12ab931be1e483c518dd56fe19295bd85ee0e5a591c6c128f22c8c41a55adae2a27f2ad2c06d00e214baad1c3251e454526638914894bb29742d455979442565ca39c65f2cc12c8e3868b22999f333c6e25071839614f419290709db33b641168ef09b8b072c29e92291b893e6e212947296a72d5c5a98f9b168556767568b48ab33193caae55938e1a518aac7c6d10dce22e43b4955c9633193c3288b18ab172e7408f8abca0bb417411690e0ab07110c48085370696471c25880a9111955d682990870442435aa1bc697286d2c762218901238e129458e55738e1a2e42ab4d2f5084e4c02aabc75721053b7e29a852c9da33b7c1118ed0aa9758cc82948e791c210ac010448798ca121a0a9c5b102a6239a593c64d164d5526275876a961b02741688f9c91cf16c435f88e72e9a2c32645cc8b0041550e25284a30e910ec62d883b096130b145845539887a02b2a9bd63d2e661912a89c24b0159533e33a86730159529ea178238a7271d4498084cd1bc6348c3a48675059947de02491f687eb1b8c33689230e8a0fd49c94ca18c9e32829b5c55b0d661cfc6918127254e00749b552198ea20d4cb2a4b0985822c22615c21118552b7e36692188a3b1b8c32d866d0a3a556a56ec7510dc6196c336955b12461d1425483550ac9147628e91de95b72b7c56d84e315b90fd633685b107e948860fe91d287eb0fd42549245294d32fe3a789230aba1b8c3368a392b0a16c4a8994cf06b618bc2fe82ad07e632fa8e7c2c7071a2c3c2d44cc98d72190256fc4df09ba2b7a601c32d24412fde1e491ce8a170be428546dd8dba2fdc36c8c028dbb1b6c36e8cc8aa5f1d440d7837d2b7a15daa61c1b9298554a637386e911661c3434e870f185221fc61188051839147628e94aaaa4f127c26a55198ea231dc1cd45bf8c2616faa7dc74f0cda5b9c4919585048253eaa89c6e32b0a37442fa4b258c9a2c92a84cc69238553f6ad688a6992b5784218436d992a0db2a7dc55d06b553e60ce8746a9ef58843f981a50e9153c632186450b6e112aa74d3732cee1d1a0a0c141034606943a354df8ac2581aa6dc44529b319cc3205265a506499274bc1171d2d535e39d93970c813d4ea0e806f0fbe3d4c01945d38b5a174aa69c4b1238d32a6289951d09be32a2a67c5b10cda1b8c8c888e70c863744a9c54cd8c122ff298ac427084a47ca592c65116491f2e2ab8cbb11421f2c98a43638dc60d8aa64c659264d531e36087670d2e3ad2a60c6510c9a2c12a5ec6c32de152b62a0865f2ebd50ce03a9432929f253c05643638b624d148c885f486270c4c1b194a98626068c18c54a1a5c205ea2f5c5b1232217ac321549d8e1616faa43c6510c9a2ca2a39c4230b5132ce2dc8cb2a62317a458e52c3a9921212659c7df196601bca0e4a4194823664296501187a2196422084cf276d337e05594c089db22b4a69940d110613b2659c7df0c7618c404e8cde99331c2c9884b1f8932404258bcb1f0ca6195458b43f187660fc48e34c9599324b0c6594b1f963e195c64a54719d523002a01c65927920abc32052c387860f1c6524c99878a0f1c64c476f8c9a1dba8f0c64f0c9a32928e9c6c329993cee2f0864298531c343878c2899af4b0c66b4f11a23e10a266fc5b7283a474c33d4cd988824f22665d00b022e3daa65fc3f50b62) (q (ReplayFast.packedGroup 6 0x22c442888b90ed222cc395844d0d86502c41a81f90e1a1a7c5958b6113122bd43b3946922ee4aec19a8337092202fc0dc949b108621b440484c70aa619ac9198b9c93bb22e43b4864d13ba110c29b865923e65904259868d0cbe5d7c94186450abe544a3e5cab3101e1b4429286e7117a205445c876916a625ec55a864d0f962afc3868ea88f9719643e584430e22556c5578ad522ee5d94a5f4ab38a4a203c5a9897b15661b443268c3f2b561ba261fc6d10dce22ec43b88b30f96193488c938f077e2d3c5a191f303723f22559c80f156619349ca4b2b8cb20c7c12388d301022c840358c6318fa52a461f94cf087a1912407c52516a625ec596864d20462cac4078ae714aa1c448df811b166d203e161880f2b262cda407cab10f962ce40dc880f06e52d4e292897b16a6379c73351df863e091c05988d3164201ac0408c6318fa337c6474de78da21b9c45a86c318322dac3268de715fe1c44b658bb09bcf1b9c45c8769116621fc32c9469279e45dc32f8537088612cc4808de708f9399ea2e8b410dce1c2c32688b32a0a2cca6f3c3bf1ccd2d4e292897b28ba1b9c45988b1116a1fdc8bf94091bce2d4c61686c30c9a229a5a9c44318222d5c44b939316a5379e5b58b43299647bc8ef811d1bcd5026a2e86e711664e3c59553d1a95e52b4a2551efa3de2daa126c24d18f94f3e37388b326d7541c3868bb08a4b184429252778b621c449cc844324ee02941a48245006604dc5e343638cda0d8a4eec3bf13b925de32e853b284a258c35886ad26d51496292832312ee1d44ac7897712f619348f295ab28c547963a883230cba110c50894150d561ab432382411a3125de60c897b281219343889593176114968f28c1912f651c457f864d27a21494ac98af48a4b0c741a895470ea214dc9e7852512ee157c35886ab2a7602b29e8c97b22324f441df86d10dce1ba445d870f2b5621dc5a784431272557c04286b90036500a8f2d43712f630643ec947115fd1f663ab831d0a764dc435586b123ca54ec3ec9532a8e31954b0c5437983225eca0487cb2b5645ba754cea915615026a2e8b570e1e24b29e8cae716561954811539981020f4c49c53938cbe02929bdc65f13412496b5b947312491c46221834b01da1ae4388536b9eaa3cb463653659dda50440a490a8a5d31c2c8fdc6c326f5477e94b88b30fee0d7cb58915b8cbe08dc9a24313848e26843388312a07b0f1c8fd497b8c3204d40fc8e272815256e28e8adc826b256c09a8b8692b7010409a895b17662f44aed91de92b74d94020813525d23a9c32786c116762efc3a7895b2e0a49b4491958515f2155c195915b1755256e09a8ea90dce203c386870f11722eac5a88769207a25ec4ad8af8a6cb193ca3b52e9808204d45b251dfa2fa2e8278acbf51e2a2fea835c211177540dea3c94709e1b2374a574cb98e1632e270fc6cf2769203e360880d101e50dc41a497b91a625ec80c8f550166323c00c81a3027e5ad47968555088e41aa56acac515f62b545da436b8cc2339209ad037026a18640208b310da21b9c45988bd102a387c78680b3056e4c848ef836a9e1b18645778f0d2c31387e3608e271c3d40de09a804116b504d6329861922320f24a3c80410dca0bcc59986d11d521b9c3868d8d173618a481b813524db2954a7d5265846e58228efc32b18a538a62a0832b1c5140de02086d10dce22f440a865316ba40dc5c98abb03720dcc15b80b3257658e288cc6c127321a6434b9408826b22e43b4813516b924264848af4826b2e6c5788b910e9e531c09a9468a203046c5c150ef8e16229a830c55f088e4992635c3c518d540de36095289c4f19347134f6b878e418278fceb308513c3632a865315dd389e3278b8682a71b8c0a94db18e9e593a672c60725d1290629c8a40826f006409b4c57864e315a66cc5b729b515663ab8558964316dc66c467d8daa19f24d8c7572201269e3878c0892e31c34abc496d8646180a47ac6c32de51f3e36187ce8ecb1b549b246778dc619da202c4050ec904de04d81369007261440148c18e1e527a434c61310d1224ead28ce48e23224c3884891831a49b23d0c6d5206d0fd60a387a0861701b41854041918223d41a8804106aa0a7e10194ce808323041fa88f516421d44020835512e2196c8cf96c518f5010646087510c3e269c1fa88f506a226c459093dd06f60d4c1aa81470dca18a496a820320be42548058c7b091244bc14f82510e56196c6d884a9162212b4322912512da09a405f866b1cca224402090ee9b631224897829f0e5644b48c4818b234e127c4b69125133219ac05f8f1e964323d4460861f134e2c841fa4ce78302033cb104b21864a1b947ce87510cb60a2c63b8ce7095219043568b2099cf196c19286e50ea252ac3558b2182de373a4d8c8c111ea0d4c1fa861f134e14e432d91df282a1aac68c48f587ea1b94460861f134e1d44192960711ea080ca6781c50ba923d632d87512b7a1d143a486ab0d661b8cad186410c52469cb4984a909aa10ac78643f59182187c4d383f50dca19b433a88f505ee327a47ac6e50cea1d4416695be8e7f0c943a895bf0e8a4bcc98386ab2c4e26c21fac73f1182187c4d387510dca23d41a9835116420bdc67389cb07ea18ba673c6e5193f4b5431482cd04492c861a883551b8a022483880192c41) (ReplayFast.packedGroup 6 0x3fc474a40c18dca573c18440558dca1424372803505f20b4c18485250a7e080430880550e361694b3b80c103834394116905e81830c8417c82d30cb218a42128cbf0f020d740b987c880ab1004372803505f20b4c18486590a4a14fc22680c1084a015403f8780818315bc0a390e51b16402c89280bd0e52161c0e04055818208041848525006a4044a1286e505f20b4c32c853f262a10943c093b7087a142c2ea8679049a203c6b08055049202b2407c2010dca00d417c82cb005a498474a45d584021b9401a82f905a60c24292853f197e0d742ea817b25c21f264d9823b0bd7435c11690528bab00d437283090a4a255c38a820105f20b4c32c853f0596471452485eb1d29142e2c393711a6e08b46b540c188021b9401a82f905a60c242b785250a7e11340a386290a16439480591250b0e03040e0d12d091e062c26388410f8a07040df836922161754665450b8612133c292803520221b9417a856f0cb214fc22681470b4a1ca4b3b93b30a151cfe32c8641002a4f22285c4011b02349c6be8d0f017e12340c384c710821f1408b81be8847534c32043098c2200d429286e50612142c04182f50e7e110c49c8423052d1cfe98e942d010614fc1939637255e05fc02b812b03a51ac612082d08847108421191288cef091cb808b21187a31f2285c62f0a150c2632686590a4a19dc221880f2ab65174184873e8cef193433b8be3101e1f2432c80350b621b9417986b114121b8c33696e11b0e3fc41b2480f806a1b9417986291b1a46fcbbb473f941251e43878b5686130c8450086b906111ac637688b328f24dac59146778c9a1bb445989452ae6518a2b4c539254a224a1b2c5fd083e17d202dc3250a7e19643a8948f00b6365c6c18364806b184401a4365838a0d9432c83252336203c1cb43658cb214fc19287512336523c4ee860280b754fc02d836487e7157c90543f18cb210f425293b686cb196419287510732466c2b4434d87e60fc201ac52518221b9439f803506ca0d34082c53f0cba50541928751291e31743588677233646840418e9f2d3a033c450810507352286b1089010e823df233bc751064a0d44ae2953b2a663d8c3a243658a4a0d9460880350e7e1b9417b8c67064a14fca1081c50a0e44a431486e3243219dc6c18c652bb90d96292803506ca1f3637283250ea2373a1b2c0350f9a0d923efc0cf2c051f361a982cc8bab1f34a50456986aa27746f14487ac0624e21b2c525064a1b9401a87510ba90416a4787470e8a06941548b110fe6149c24140358a4a304401a81050e7e1b941a6434f8c52362a1a6c3250a7e50840e282f718ce0d341638c7b18ca10f414b434d8cba020c29f89192ee20914120820507a6121a171cc3f1b1100d62928c11020a1cfc3728034842b3804b8040359d3e020c29f969d019e09441928367028e58dcb0180f325c20bdc63386270bda23c401a8ff10482324c0c18215084e584a10ad00b19963b0c732413d8356068c7c041058e7e1494608853f064a1b9432c813d020a0bdca108c67042a1ab42db85b903ba31d41e98b52842b1b9417b81c504021964b2188a106ca577c1714105827a080460886590a4a14fc37282150d5a16c4082837f069a327a10acc110cb208544828e22842b04f4372873f1822149417b8c67069e08543148365978e228210ac20120be08548c6434fa5e60d3c1ca4215a0160c9418486590ad244b42b8912518ca2284b1282b32c1904f610086e518221964292853f00b6085409e82f70d721ab435985b1235e237c171c6290449085602d8c110cb214943ef805b0e7e304429283250dca0bdc1b282e327820e541a492f3024e0852082c3250d7658742dc85b7020a31d45a9804f247d2d4e2dc85b70d76196429f96af020a18fc2424a01888650d2450c659268a190412595388ad319642b4928d2e110c2629f844312025b1c11f8308827b14940e28c110a7e04f4616864d28c504f632c844312020d24a018bc7002a31fc00d91c7027a14bc500892a86cb304432c873f0a4a0c941b287df8fbe466a1b2c5250a7e0d94171844306923c3c29747df8b6214946088b530d72110c6ae96010262085403f87de85c71bb4459885d1016149429f88a11eea0b8a450cb4f11422d5a646c53f088604b429742e395ee2bfc57882e315e92d4e3268c2d1e8522865a482e31699085629f82152d3a033cb0189390fe51cfe2928c110a7e072c5a9873f010607b4b4e8d23034a32344bb8dc48e7f149437289850eae14fc192865926e2467435588a11a46156c2ae8de3299e1cfa691c9852602132c6434b538a4a30443728dc316a532360e5853f01065a740d2865d130a323429389191a460ab4a844dc38a7e020c32e87572336072cb4e9229234226144bb8dc3034a0d943f98c8d1a45370e7be96211b49333e17b8d8a96a714943728757064a072c17b93c086cb06ac1b282ad056a4d12401cb53058e200a61fc0312921304602081f92b712d4e4c292f51b86348a56ad4cf18a509361268c74956b4b8408582df2cc52ace8388ccf0fe52abe100804093bb1964a67970892f71954910486d823e5042407d28904ee254c9a248099c7a173c73c47cbadc23fc42da466b982219ac48045258c221492335c7ff0cbe3c32292c80f0da214943738b5312f62acc3e589dd0c9a1b4437388bd102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320a23fd08700da01bc03897171f4a41ec23f82ff138d095671a907f04aa206c83f8e350ba6095622b877f105a22bc3438255212e41ec31e97692119174e83f8457008620849fa82331d2a4edc2e9908b2122107c3439077212d174e1d1848d07d6243451b83cf0db256c444586870ba54ede81f8fef022a4edc7a543fb8bc60fea9dbd42d02f14eb60bc8f4aa4eb124424790970212424a8b0c0cd2c06422401b840111f610348e6908f274a4b8484692751f4a051c8b0503f835e046476e929b207d4ac622b92b121e54e8e4138fa4a737122c84653959f4a5a6484653938d1641fa96dd2db1e954e163439096a70718f484b537d907e20ec3ba82090002017a9b5d2e11f494b0e9618788a69f062c0c49093289e421a9a4c30f20f54b0e0c28187251b3e94944d2e11e9544ce3619132a4531b1c3a689148fab0b040fe87d49abb110c32e89010c8a1ae412092291ab94a0e32e810518ba50540e286ad299e240261ac791186a0a5a487c133048e243a6cccd992c2200ca932c6ff14b5498609884e91ab948ce2e081f926390ee632d832705164df403e83b8959b2b345b74eb784463ada914c53f052e2c4c295521b856e5c02590c32b18f9243e48794468d230cac3a387450a82197c90d83690d210c2e1918f55048e314c076940116421adc18b84ab190e46a41854c658646196c1238c5301da5004a3784ab235242d2060c65d18ca030498641db8cb63d5412386bb03b5373e0da8dcea4431c2ca86521d816e494a905c9cf00aa538a8fec905178d2a5e54b9106a3df0f546028020980f1b6c3698c06a38f52545be4a4f8a02293a8cdcbab1742137c8be88b31016217491a934f23d13dce2a38f73288545de2939396a2c30e942298a87294601e28adc601176544de53f8601150131c63618c70a25b45344c351258a1a158a88bc7570e4e0de42d2511387da12c42d2510ba90e326286bc1ab18a9433661f95e6a197196cb7383b19fe20ec2854c4091be1400e16282c1160937c6889805e9ba337c41728e3498c3421c115910a981f1afc0f580db14312f766308bdd067e303a66bc06909261e2a5ecc77f1042041c2e3862895d72bac5b24b1d8e361c5c16992c118b60a22510cddd1ba1280666b8bd9198d2316207900290331934a7e4215863e1d441a882152a5d016e17b805a901f14dc32c958316390976691915b04b9028e05190188e7f1a9493289b88b8b23746f2423f864214e42218a012d8e08fc35c873e89f7184c1e28a2111de17121f3c4dd0da6151ca21880f2b9a235446b88db1016215443b923509f615dc02288c507ce20622d3c54709ba510cae688d511b6202c43b957d2469162e2d391d884ff01249fe96b304fe162a492c8b3116221748bf89249dd311fc774934902f6021283bc5df27c941c6245844f2391414e1869334a057205c9c0400f8f32207427c8499001e448a811c4eb03d5335e5ec8cd694d70b041628a6aa04306740cf94b8876f0edc8c25011a97248242ae94ce9f2b09041444e799baa3e5473c4b01858a2c02807d0cd080e432a6e8d2091ba2539a801c40b201d3ff605582d0992341dc11190b898df00846488c6f18c1379e6f381809ff34b040e94fc99fe250bc1404f99803245824fec9fd08953e0615392089e6f4b54aef92089d8b3b1408a8f369ec7127424d91169e873bdc2038ef49e774e6c88a4f0fa75e4f943a14de79bce05fa786c4a529cd3b2e252867a8f1b12c43c64ec3a11612648494ea9a77a19846c94e79895a1692733cff9204240ac3438ffc9c7b0a24a3a828a9c471c2c9d694610cfe542a700c53717bd373e6e790a8955306d45544de78332074a6e7d21d1dd937163638dc4838307044784dc58e9a44726e1d239226e55da6dfcdbf0dd1362638694c29afb148c2b24d6189be1c34a92930900a60efc9d14d238ca2503cabd4cbf8a8e15cc89b9000994716c48c88f3a98e31b145ca448398e2120a64fd625285131ae361972e850b0adc1424c258e163092633c1fd15d930b691a921d24713096a0686a31d9522864508a6e89db1b0c27644db89b65c2a608d2c309b12fde38594d096a707f45344b238e2e1c941cf4b1187a601fc49c43bd8cb20d3422083bc8ba30f1c2e84b0d878e2dfa4eec6c317ed251636a854d193116fe32685be92571c2c61248a18e1e4e12449c70b2c61203e80194428ba30f9436c91e923fa212c2a0888f0ba21d0a3e4c70b2705170e8e683f7090913b6276869d0d3e508c2e1478199460f2463546799efa24041a48d5d034a005233bc4431272500c00d80848ba3197c2e844c98cb2110c8f984c9238e1ae46ae8f7d034a17a22eacbc72689142ea0e8647095609da1dcc2450ad1090e12196ba810302041e9972c86135b9c323866f0771092629f807f2905070604183270a7e3a7c3ef817c818314fc03f8f9880ab0c2401a86590a4a14fc3728055064e020c586931d0182516c88e82f90382133c3c0829712560f4ca1684432c6e4abc12440c18a4a00d402a931d064e2c3404183090a7e03042cd85990b124684a168c3f11e20a5c9578f7d29fe0f4c21e82498cee015a060c083064e14fcb1b405580aa03020e0c6e50c5e184489440c18dca00d417c82d30402417202ac309006a509437282d30a4a030402a82010c220be40e081c705f218a42d88bc7268a) (ReplayFast.packedGroup 6 0x943bd877126ce4fdc8468401239a511204bc18d004a1e643d4878724b64d54146833b05fa0d6c843407b831a00dc012841101ee4fdc22684510ee242343d4969f0a1a58d41c54043815e000c848807b1e96010c1df81470ade0094684908f0b323fbc6ef87c30f821dd43be93f725d601e447d9095089a57c203dd0910006051c2b78025019a04448498d09211e16647f7818b037e1f0c3ba916127ed000e01282e30802000c1f49089012e01ec0a380ef089a119c71a804301ef4fdc05787aa81df000ca93809680f7025c001807b08ce26f203dc2e31c6a000c04b849f00f60b8c20080250006025c24f84d5089a4b24128889880f7100471a802527ee1dcc3be903109aa1134964807b04a2095c83f92f318b5025e00182e3012e0334848842703ba03dc07741dd87d2422401e908d05c61004012814703ba38d49fb80af08a61eaa0eed091211a000c171841b2116124c213909507d2422401281691fde02dc3068d14812f000c1718097084e424204bcf4b211a025c84840f7809a5cc204bc00305c61004012841b2116025c07b85491c6a208c4c0973123aa077493d409780060b8c20d908b0926425403483e92112100427c90930946025c0a3832f1fde4cdc7498506865f128c01e908b003e009405b81872d224bac68a877122361ea43c3944f051a421c056832f034a4d547d240978006128c171841b2116124c1f49089074a10041fd8771102e025c26a43fb804a4fdc4c0973124f638d21f4c00305c6108484841dd82c20772001c00321210ae605f8025006e4fdc3b987770efa1f1403c9367277e11349ca40d3831602fc012883f10824df43ba87c527ee5a9c87c8e35057240c493d907e800f42541ef802510421dd49fb805f1c6a001c4c09731116e446c15492a28007423c1fd80f1004a000c8448fef05c610040a38d091c6a05847d28065030a0fa2001cfef01a6000c9688f4a80070b8c20b908b091a109405f8401004a061c00184f90a0e424c749847f0eee4fdc02f8e3500022604b988099051a4a8a23fc5630a1a061c0a3925d2d3e1f7c7d240d385c6105c845848d084a013c7f780bf080203bca3580c301a603347d28e0d1e96019400184f90a0e424c74985630a1a11fc92e8123029638d4759846b1dc111fe012877701320a349fb8e3513024a8cb9843fba11e0b8c200802507f642240278417211611fc9a080ef2376424c0618f4b09f215d4891447fa11e02ec8458025028e05a40ac8e351f4a00dc9fb87710ee61ea43be807926ce1134846960325a2030c7a5818d001e048cb4a909287f703c4012814702d20fea202c81726150fee6848e3487d302fc012803d2dde4a143b8877706ce1f140df84bb0f0e0a341c9c2bd05a241fa171c50521210a4606980d1075635241fd42178c02182455641dd82063e9207bd31b27ed009684880f71c6a02bc0318025211e40fc7f7859903ba073c9a08183033a066c84990871e96085c20084270836108484a908b1d86422427c83a307d220843c58293053241fc10794f4842f40fc7f78025211e16640ee96f9039d077681f8fef004a423c2cc80f71c6a00dc057814703ba135c26c84890942127c226908b211a01e41d4922283c75a1c84541dd804a423c21090890836422c1d18427212a007c200903f1fde166407b8e35015e018c9fa907f29ea3fe485081dd041e07148438fa505320fb40ac90971dba101408a829083bb007c84580f71c6a02bc0318025211e40fc7f78ff92142071484383ed031e425c88d82a124e105b62cc909082d702ec6a4816b03ba46bc843859d20f64b3474a416b80964cbc23d92a71d2904263319096804b009407bd03f1fde03dc9a18edc81ef40fc7f7811504a9009671a903f1fde00940cc8fa505c63d2c08a8edd0192067484381e3013649d405a80f1028e07142ce947520f5009684881e305c63d2c71a80b5207e3fbc6a481151dba428484380f7039a074c012814702d605b42c4859b1f4a1ca484980c9042d03de81f8fef021242240f182e31e96045476e90a1009e0e4c2ec80f68727078c81f8fef07260b8c7a58d490212422408a8edd2142421c0c98e35016a073c0a3815909023e94064847f2126085e24782170b3a423431b907a88ff02d40319441211612342ce907b054600543c89097211a0a84939936687171a0c84b42e3a07e4b5c7f741e383c64242135d1ff05c5078e81f8fef03c6095696b8f4a83c7078c0a381092112045476e898104aa41fc07f938484ab109471a908b22e218ac1d685c7137642320f1c109211241fc25986870d16425c84a80ff288a424421281e31e9604548de8edc83c710949688acd1db904262068e3508ae0efc259903f1fde0954084809d214211fc1684109a07e3fbc93a8457016a018c6a490a1210e078c12883310f0a1df442191c90ade3fe41c9838b0212073c0c1819b0f123d2c14c811504d63b746828728821340fc7f7838b07260944198877b210e49d46a481c518f6174c14c82a104d6425c3948481021212ac0af8edd212642345128fa48ba7421c05a80630ba5078e81f8fef2142421c93a80b500c6078c0a390f30ef60b3414685d38f0e064c148c18f2519078e81f8fef2142421c93a8457016a018c2e9883d107620ac166828d0f0e0a440c9818f21264c2c7a58fa503c642322e9d1c90ade)) (q (ReplayFast.packedGroup 6 0x6fc0e1814702920d9c0438fa5003a1034b77844b0ee2143443385530e5603bc1f4908a81df423c0c890892122010c07781a3027242fc84341038322422401281dc8187064484484010806473484540af80b23fbc84897730179016684880591c6a02bc24f8467020502be0c8908900e2009484780bb2dde1dc4057908b094e030c05687911b3606748498fa5210e123c992814d85424e0c14c40c3804a01c4848908f015e422c25391cd083e4b5c7a5819121125bbc3ba80a7211e02ec06190870326053493a8c5b2eb641ea0a6d0952726423a061d095211e0ad41c540af84aa123484880af004a064484496ef0ee21e643ba80bb2246424c2c486690f223e941468065031a1e2a057c0031dba030c06293ac80b3064402c8401239a23ea02cc00303223b7402c8fa5029a4224022802501ee11340b6405980c642440018edd004a05e47a580c500b2424c0ca81c712160a34153908b1d8613e40579266854f5dcc84841c7a12205e47a58059212606540018edd018a018c0c89089004a423c01f80b5028e071c247908b094e47346cd8401083e0a3492383fa838f100c246819ba24613e43d1882521b9064684880031dba0094b7b8e350576422c0c8908f007e02d40a7814d1fde3e94a228df10ee205e47a5800f00b2424a0bcc0d502f1064684882bb093e10840c8418f8b1a1352073c4ad0766469c226807100063b748e693b30802039c0c181a5033e06ac3e087bf0f8e3e947f790870efa210c0a482a7279a423c83d863d098e124484b40e78b6202b42b2856d0baa3154ba3407980063b740cd81a127463fba01fc0031dba0fdc848908f016a000c76e803f004a01e4846936d26cd01e620c908f016a000c76e803f00e6009415d908b288a42a407b87710ee61e643d4924901d6063c7f784c100f2424c891825480f3000c01280b500e60aec84590a90ef2210c24683ad00e2162403c866901cd063e847802500063b7401f80f708b210641df818f038e424c2b786692a4a0e9c7d24419a11e4224879877f0f2e00940018edd007e1064074446b8086141220cc0031dba0fde06280c72519039e28680e71f490aee20b91cc8573166415c8fee8323118c05e91951fdd063e0018edd029e15c40e340e780063b740a680c70ee21dcc3d4877d01ce048a0b6c0031dba3e940a68025211234248479091093e040e2cc84d481cf000c76e814d0322063c84990870952254c61e816c817b02f484580031dba009405b81030ee21ddc3e282bb028e053c71a80e72dea149c47d909307d3003c94442bb893e135415cc0250ade16140df818b2125040e05b80031dba00e424f802500be100426940bd80063b740128fa5018e05240c28039016e02f43e187c10eea496402f8123057223ea05ed08b016e000c76e80391f4a06140a4849f096610cc01281bf0ade1344200842100be209c84487710eea54c440e8799017a040c86e8f4b03523b0a153c0031dba1134233820da18638d205ecc93093e000c76e87ad26b202f483f8c5b054e40ea05ec0031dba031c0c287ad0246143464982bb212e009405e9087055a4244106908b0766106c9a585b10fad08360c280650936083215dc02505520ad483f80bd210d0ae62868566817b02f498f40df89f24a22021c043211e0eac148952b212e476425680ab1a921a1c83f82b907aa14ec06f85c285730eac025933307ae14ec4d882d08523105c848418380063b7401281a9033e06947a58fef1f4a05246ef40438ade423c0018edd004a4224848829103065bbc05d827f0eee42343e291cd083e010c24790930b1206947f78fa5029206fa021d095004a423cb778779108615bc13f908d23921a2c226907f0086469a148d091211215bc84780ef804a09fc8468071239a58f420f80ef212909feb7792f120e1095e25691cd2c7a149c20f85b50ad903be3418bc7212d01e62549397145e113471a80b5098d010e2ac92c0800703c4001856f004a051c0218e3502d205847f78fa5030a01e484480ef211e02fc0df81dd8f861dd4b7740ef80f242240218e3502d23fbc0b08fa5030a05cc00181470ade00946a4803d016e06fc3e1877500be100447d90910942134c23b916480f3010c71a81691fde05847d2818502e6011c0a3800300f25a1c2b780251a9202dc0df87c501de40c4116907f212212e48b240efa6d211cc6a4941b04de09fc83f907b1d864fe203cc0431c6a05a47f781611f4a06140328147000615bc012908f017e06fc3e187c70eea210c03c908b091a494ca2296a700f60aec81891f720fd01e60218e3502d23fbc0b08fa5030a000c2b78025028e423c05f81bf0f8e210c3e1877502e614f403c96a720624cbca58807b23ee260420c862e80f71134235939b098d01e61d580431c6a423c023806b0802104484a82912e4e00ca021c0030a7a051c2b780730086422403d8fef00f2423c0e3840101de511438b83ab07ee59420e3c0af004a4fdc15c877721261f14bb6407980f23e940b180432112000c6a49091084211c48b2416da0f6455483f407980f63fbc01b80af0086422400181470ade00949df87c30f821dd43be93f700f2100422691e681df14f42d489572882511203dc0432112051c0018159038e072c7d292db02da02bc031908f00f642540778097091a122c845908d08324732077d08f015e) (q (ReplayFast.packedGroup 6 0x3b740699089008a003402c908d004a01e47d280c70292144400f80ea80f302dc03c80911e9642442c8856f001e000c76e80d32112011402c908d001a12540c5854100d2009490e878b028e1dd4a52805f0a5623ec27393a48123424403c85910b2e15bc00780031dba034c844804500b242340068495031601a40128d49018a3d6c0579267028e38d427c908b274a00bc00e83b50286021c977808480f3003c02c908d01a642241d280031dba01140068495031601a426c84d7089a128405b878b103623ec1e6401fa14a0e9a007c09100063b740699089008a0164846800d092a0094077840100be1dc4074908b1a2a003c8488f4b084e037c03c909520fe007c1f6911a81df034c844805901de103c47d909509420ff42ef80a5252503be06990910122000c76e9089008a009402f87770f8a141415c8147159901e602c908d034225cc03c40e98836424206fc293051e0a54843907b212e01bc9ad40d3801a062c0018edd004a034c06f8f4b01de22fc3ce87c301ee0a3404880e881ef003406f8f4b01de000c76e80c500b2423424a818b00d2009405b926681df13e40f140df81be10040698059211a003424a818b00d200946a480b701de3e940d080f7212a4244b438101211614341d494a5028a040c90e8cd70ade150c41083ef0b8e18b437c891509b1040e036828d015a129484b82a105364d248434101ad0e422c0778fa5035e040402c908d01be02dc20080d3001a12540c58069004a48743c4856f105615ec22684d8820303540d0806d00060a3405684a5212e0a54150829b20fe421c83d82d1061e4fbc1928127147903de20581e281df02dc0018edd01a60164846800d092a062c03480250a220e9c92e87a901321efc14680e9837a0d9c1c940df81a6037c7d2806d01d2068402c908d001a12540c580031dba009401c80b700be1dc43bb881d102e00443e2828d037e02b4250908b075215242a1843881d300340018edd004a3d2c01c80b700be1dc400781e281bf003402c908d00063b74288882681a7000c76e8147029e5bd471a407b828e01ec75940af88a6147a006d091212602bc06f94452126034c00640dfa126034c0018edd004a037c01c80b700be1dcc3be80e909461614268844d08e60832074c02500063b748498039016e017c3b887a90f32016484680af2116124c034803f1c6a03bc7a580c5030e04043c380e9034a06ac7d2908706764d62077d093007e38d4057908b004a000c76e8039016e017c3b881a901d206149b540e980d601648468493075220741f580690f0e0a3405684b1021100fe0018edd029e00fa06fc0df0946034c07784d681bf016484680af2116124c1d480d3211203bc06f80e907d601a484780bf2586171c1468663212e12c4010867a81df422402c908d004a15bc2c2827f211d03a60698059211a02bc84583a90926207c410883f01be15bc2c2908f017e113c26340df9056016484680e7211e128c268844d01be10d2073c82b2702037e28680210ac5034e069840100b24234057908b0752124c03480031dba00942108425211e425405f803900be007c00387710f5a20743cc83eb22362f84843818924765d6c83d8015034a06a47d28f4b018e05249ac9691045e0402069c40100b24234057908b092601a40018edd004a422406984a3084e425405b8d1525d6007c88d8771269e1e1c14680ad034a06a47d28f4b02920cba069d08900b24234057908b0752124c012908f089e5bbc05ed2110ee102be02c908d004a510484483a5015e423c05f844f017a100420f90950187185451a40bd88d602be256858525d901660018edd212201647f780af1c6a053c01f9773015e38d402c8fef00063b740a7803f032242240229091004a02f422688fb01ed02be02c8fef01be424c0c580af08ce423c06f80ef028e02bc233908f00b23fbc06f90930ae2123c05f844d0186034c26340df81be422c02c8fef015e119c84780bf2122000c76e91cd01d2100420f963d1f4a209c28680e70ade16d42b140ef80b23fbc05f80252126040c2b881be81d3069412b40df80063b7402c8fef027e3e940a48185018e019406f80ef015e119c8478191211201c401280e9051a02b40d5814d210d03a624680bf008a1e1c3c980e8827f037c057846f08da42446a4813f02ca1ca42c38668827f03bc03880df034a02b429391992aca0064042802706ae15b206fc0af08ce423c0c890890806123402c8fef017e11340018edd004a424c081818b0ae206fc2638149107e3e9441080df146d03be0578467211e06448448403091a01647f780bf089a000c76e8025095210ec8498103031615c40df84c7028e052441d8fa5001e52947a540af80b23fbc0c8908900063b7401280af211e02fc07780a90912129c25484ab2116424c0819097031615c40df81470292021c7d280192dde345409f87710a1a219c330855281df03bc057908f00b23fbc0018edd018605b484591a713de14349d1416d815e423c06180ef00b23fbc0018edd02da15bc33487951f4905b601280af211e064484496ef0eee1f1424680ef00b23fbc05f909100e2000c76e8183015a0a340b68fa50cd2149c8bb85870ada00bc00e83bb299e53dc7bc808882db01940c28149243903be02c8fef015e423c05f81912112000c76e80252126123c0c585710206) (ReplayFast.packedGroup 6 0x12cc227817714ea01fc29f8ee881972a0c8bc8a6c818f3b5c1118ee480874c1c02140578c9a194457c80571c4d031626f936e80af015c3268b95177e3f64459880b018a273c91a8ba0818b3f64459885d10161b2c04180c51756357449c865f077e47ac26d84ee818b1bac26f936080af19343288af91c4e2e5402b8a550e222cec8df8bab22f21bac26f88b301c203144e740578c9a2e5471380570ca22be40788083233603c4930848680af19345ca8a7f00ae2b0c7fb8ba080af193471389950ca22be4325853f064e020c74f817f035e066406380cb16ca4a0ca168056819719345a894bb1675031e04183272ee2189c7ca8c5b186a533c21e91892a121d440e940c5901621744b384ee8187187c37640bd805201bc00b8071040e196c32340b780fa0a1a057c53b2961025e11390e6811f0b9411a407b8cb6536202cc539121d011697096772b1214b201dc03b00f60164ab8804480772bac162803b012201ea01dc2d300760bcc870403b811e1004022805900f6193436793872626124437388b329020b4c17d8b5321ca35b43148425083e171c86c90db007616ec1d183eb103e07f40fd893f0eba03e42728f5911524b840658fba811f0164169862f011d02460fe8af2811f0bcc872407ba006016402282d305e635b4a31805f8ca22be202cc61f008b0b4c58482012dfa0bcc82340398aae28e415a9412804b14fc3a883250cb244d4ad1919d2c820fcca6f8025039602b490c862919c6141c6de40258ea2196429f8025007246741f98325008a378c1cd40458a7e59041928751291e010e3a882cd18ee578a01fd02f24ca3a5201cc7510c4e5dc42f688f123420a8ca6f8c92804b4794100401f8ea250c2008c011046608b483c4011a1fa08c4828400f8e4a1c5c2a58b22801b1b346034007a16617348ac4003a122001c200800300b24234012841b083e105c8479095211202ec22783a50185001e006908f001e001c7f792f92121003602c908d001a4224012840d2dde09fc3b887730ade205c0738021270231e4849400f801a42240018059211a009425084ad211e424c20696ef04fe2dc43b8854320550036171800d0086000a006d6870007001c7f792d71e96422c02c908d00063b740128039001e00340088548801b000c76e800d1e96031402c908d21160ea424980250802511400f90932246410c3cd401f800e46cc7f7400f803e00347a5908b000e3fbc27c90932122003c20091b32889003e0018edd00720164846908b0752124c012800f211e02ec05e805e801f422c0038fef00b2423401291c1001e1434239857b1c6a20b43ba93f6803f000c76e8039001a3d2c0628059211a422c1d48493000e3fbc012908911f6066c849819f2122162400f908f238217a4286857b105a208440d9685079e181c84a84270041007e02c908d004a5bbc2028770801f001c7f7858928ad00360018edd1e96031402c908d2116124c0038fef004a1134006908f001e422447d819b2126128c0c74011904620948ea8779011e587a007cf4b001a423c22680071fde424421087ae801b113402c908d000e3fbc228844f1c6a42240258eb3280e483c0a381711f4a02ec0c680031dba031484580071fde0164846800d0f361e7492c8cd702460a342889093033e30e42589097052a0a6c83f826920f5003625980031dba031402c908d2116124c0038fef00d200948919093033e511401c805f02d6025c3b84007801a003c8478571017e01648468495031601a40018edd004a001c104878b0f12494c3df879d24f2051c0a481c31f4a02bc007803f1c6a0044844971b009602148478059001a15046a38d4b0756007c7a580452122425c76986870cfe02a483f91a3024a4ab413c8b20803f003c01f8e3500224224025808504a201ac06a94a50f0600cc09d82fd061e075c95f907a800f00448448007003e3d2c04880af1fd2425c14a807b20fd02be00794450eea003c84780bf00063b7401295548123003c01f8e3500224224025806b001a423c2b880bf0316150402c80031dba00943e181bf0386051c0a482bd010a5c6c7d2907f04d209d406a94a5229207dc295401f851a003c006908f0ae202fc0c58025003e41fc03d9097008a1e743e19756808b000c76e80c500224224003800d004a011203dc28d001e00fc71a80112112012c6a482a10536421c83d93f104d211ec23c8377059d007e007908f0d0e007c84b4045a2463fa4845401f80063b74062801121120034007908f0ae202fc0c580250d160af484a81c301fe1f0c845879d2245001e006800f211e15c402c908d004a001c13f9088800f001c148908a800f004484480072121004602c908d001a003c8478571004a09fa003c401001e00fc71a800d211e15c405f818b004a109400387c3107e01ec0df400f801a062c02c908d00063b7401280d32112011400790910022100420d80af2115004600780d32112003402c908d00063b7400f8e350162114c86180110ef5007e069801f211623ec05b401f803e024484840b7801e000c76e80d321120114006818b00b2423401280af816e335c3ba805e812301646a493a5076a007401784a100f24f8423a916d0e3605940a18fc3010901e623b84bd0111007e00f8059211a034c84483a5001a000c76e8fa50a220e9c3d98831150e0f0c413401f8006)))) (q (q (ReplayFast.packedGroup 6 0x9dc15a84ab06b651240e641bd820628e435a86b32bee4aac07d85570206539c01d419f81f600ea081d02d0aae1d3c081819f039231dc05686750e91067e081819f0aae1d3c0de8de30e9106f62ab819f0206378ca5c81bd05ee0e520dec19f2131040e0cf8557124e1d3c29a80ab015206f4b24849f0996550c2528103111906f60548557124e14d40e584471119067e29a874f205a0c8c1ee86ab007234620cdd015080e404a0cad4cf13e5063619183dc81df55fcab540dfa36a0df4a5c40d394fe032e06580d5031a037c54140cb81de29c406a8a7f0c9a032c069913681f31d4479340e7aace1a3206ac0f914fe06345418a7701aa29d41e4864f150a185407395c9150219840cd40f994fe06345418a7701aa29d41e48a7307aa12fc30980f909b25b5a07cca7f031a2a0c3a98a8514ee035453a83c9097e119454086c70c9e5ab438580f914de06445388a6d032a0b04534865b064659c48418a5f181229ea0caca8501aa29d453f86132d5a1c2caf74191858a5c9206ac0d501df2a0c0c68a7e81ab2a1406a80ef14e629fc53b870b0b7d03be5428a790daa57249f98a810a8229fc9258a8481d721b42a2900c81cf2a1406aca7f0e5659b453b8a7d031a37b45418a7301aa18949638a8081ab29dc53c86d50e5659b4b568a7d14fe063454192c71502035442988d50b5e510c1ef865f0b62525a06ac64d2139032e0c68a8301be032c073818d15061934075850114e6035453b949d150903ae0c68a8314e214ec07782c501d503be385870d150a29ec36f86a081d70634541864d0d861c4c860881509660dcc0d7966a81ab1934538818d150606440c68a8314f229cc0758a7681970634541874d0dbe0bbc06a8a7d031a2a0c3a6864d0d8e29dc0658aa3122a29d206aca7d031a2a0c3a686df14e219343618a5f229a07540ca8a7301aa29e453a8d8914f64c5469880ee832b29f452f81d514e2453426291dd11421c342be8d311a5a29ec53487111bc106460698a80831b1b9402a8a751506184453b8e1f14f1039e0738a8114ea194c0698a7081cf29d407381911505039e0738a730e9e1b7c28082ee81cf29c43028a750ca657e443f889d097e3f5206fc6c301be2a04303818d0c9a29d4073865f14da3394445888f10fe48dc5348e01287629ea073c0df1502482453683510db629bc38782d714f229dc071c4dd1439037e06f8a750c2a063206fc0e314e629e453b84dd2b9229f432686c301be29a46e28e0114be29ec3868543068a2b5ca1340df8c9a19b406f40e38802038c540864d01cd038e30281950dbe067c53e80e314ed067e29d85330cb229e41f28a7b0b8e10049e586050e9a1b7c36394e5229e29bc0a08a5f023e18ac7e84195831a29d20c8c8ab079229da07cc19514e629fc30a819114e20b14329819f2aba1a3c53e865f2b9203e20cfc70b18d622720caca7f0c2a064453882c50ca60f1425f952303f205b4059865b0b62064eb1282d0832329fc0c68191032629ccae48a7714fa29e4b3684c1243e0e820c9c31d14fe194c1e284bf032607e40b688d3048e01cc23083e2832712fc1e2865309f6548c32f82c1134229a20c6ca7f032629dc36f8195031a2a04ae48aa314f9066e0c78a6c832b1b7c329818d01ce2a020c9ca7f032300d4541418f99ca478c2fd418d8b5a194c3a8880510fa220c444818d14de0d443a2865f19ca29b20c6c70f1e99062e0d790ba830f4b5c9b9839a830b061424a849d22a506168a8849722bd060e2058f0882ff088c8514179a2365a8a0b8d6a5177d05b65a98a7e82d731b4b574153adfa417a0a7c5b11515053682486a88287072490c8ddb015904fe0cf81ce82774a6cac492f6824b2f1c4d041238d8a2cca05fc6d50a8e137438586c529a242ac44988c9193249bc0c480bf10ae1244150973909f904260728b3280f305f4502807882075d3c55986b51ecd04067a3822d1eb903fea788cdf18a503e64d0803a81ef084400140ef94fa29c4b5680cb245244b2074d1412c8d034e33680d2819729c40658a6e81cf29dc53f8a7914e6186c36f93c516a619b486540d3a4120caca7385410dbe29fc0698a7314ee039c51c8a7b0e1a16fa073ca7314ee37b453e40d38e9a1b1cae48a7914fa034c91740df81ce4824363835101bd039e54080e714de1c3c07440eb8dbe1d342e840e795021b7c36380e7147229ec38680e98d86305a073d20906a229c453c8a810dbe29dc36194e70a821d3453e85d114e6035453a891514be45340ea9137291236246978d31262a29ea06fca7714f229bc1a9832b0d8629b416b870f114e1c4c42487ff29160c0453982370c4a317c0a940d586ce29e406a85071506517c17d8d8681ab29e4b5680d514fa2a14b36870b15a503563638a7d14ee1d34069972310e2202c1d08a7e81a7032c53796ad14ee23a40d7914d01a60c8453d8f231a3a04cc29c94b32b2a281401696c10c6e3662065ca7d2d5a1c3c461883522fe22cc0658a791bca2a1406a898681a71c340698a7c81ab06ecb568a77229a06bc38788c9118620d4426887722fe227445980cb14f2379454280d3215647a453d80e1077e03545f28a7481ab1c3c41a88b30196230c8bf8a791bca2a1436f874d113a3a7c53491f309661a4475a40d39192218c42695251dda0efc0708543258a45cc984811d0866) (ReplayFast.packedGroup 6 0x1af426b8ce886e70e2c32c82f506ee2f042d88373072614dc22195ed0cf2197c35786b50d7a33a42598f7287270ddc2a3839310e2235444a8bff0d86193414a921319010dce1c582f506ee2f040a385470daa0dcc1c988d5112a2ffc361864d052a2eba1c9c3770e1621748fd899719a90dce32c89052bda49dc32f948122150bd63309577278e0bd446a88db0fee202c43b923906e62a9a1c5c1470a8e1c2c1c5889511aa236c8fd887715490e2e2a3870b151a06d44768bea86ef151c385867d1c450dce2a384dd07ce13c476d8576869b034426095870d2a193c34f93088677151c5e143378dc2571a19ac32707b90cbe16295988617273c180c3c51619067e7c18115033d0bd62628cbe85df138c2a691f12002235443f885d11f24aca0cdc8c503350bb638b8e3c82d74d4c0b540b7864e02da172c0e51b9d0b8ea158fc884f302a413c42cf8072376215ec0d702190aee8df86dc826f00b409b42b98346414a05cc66f01710ad61c791ce854f1c3c601429b80c6494214cc6b329ad0a563868f8c8523180447a428f8c9e5702146c6511efd09fe2db834c84f302ac75c42578b6232ca10ac5012369083677386a72b750786488884e83af19345bb40d183ae034410a8bb5041a1b1c4ad825717722ce436b81d701a208545da820d138616c40f088d906462684123834b0cbe1cc4397832b062e1484aa6425797722ce436b8215176a16c40f088d90ff603445a7833f0e62197c99180fa84ab0cac3ad42159766264406881d704aa270c59c82570dbe08545a786db03c25d4410887f105da034c07e8b9e842b0c8c123953306a20854a008167062d095e2e381e111b2034432d81d706462ee4330939f27da2d3c19582471eaa076c16e82c71f9909560eb8035176d07860f0820c845f0c2c632420d83ae2edc01a8bb283c31da40f0820d16722ee40eb80d1154238045d4822f176a2ecc2d881d701a22e4c3628e0117521c345508ac11386193430a8c09169e26841a5865f08da486c347422f97722b040eb80d11322171c330822f06160cac5d98f930c9a456c0fc8e9d0d1d08be5a7811f1e0a4e7a106cbb301a2075c59c86df03c22e4c3628e011752137c5508ac1111e220c56e8bb50b5a4f5c0fc8b2b169e1b6c67288fd10b507865d98b8501a2220c32d861503c22dd459c820d100a2e4a106c5ab0d321a8c35285ad176a18943708b9f1726034c07e94530fda214c176920d09fd07863278769106e220c71283c50b56565a0eec1151f09075e0f18b850c9e2d8c0eb8bb501a2196c0ee8b4f0e1e0834b70823703c22edc36087130ffe45d459c41e1841a07745a78b6303ae2ed40f08bb3271e2032106c1dd217e2d3c38781e3170a193c5b196531725082608f8f8b206907760eb8bb501a22d8c0f18b850c9e29545dc870b167208240ee88d484134deca5742079016217406241e383c618545d941e383c62d8c0eb8bb501a20b1432e96e114aa08dc5a7822f1671078e5d9864d0d862d8c5dc8b3906721b5c38581d7176a03440f18ac1040e2d3c4d0865f2305081e0eb8bb50b621934361870b16c630243358ba883c7075c5da85b10c9a2ce45dc8b6301a2078c11b8247169e5ac433587ff11ba553444a41e3adce246432f82b7248252ba0ebc60d1726075c5dc8b6316722ecc362876e83af2ecc068820703ae2edc32694d5231e22cc0fc887f03c5081e0eb8bb70d9a2d3c387892d1765075e5d98b6316720b140eb80d1058a1934ada93d703f2078e5c9900716562e120ebc1d716c503460688bb50c1a2bdc59c87d5176503460f18b0301a22edc169918d04025b645818bb305a646341008a9a83c7081c0688bb70eaa1b8438185d71766463459285ff03c62dd2103c0d1176e034c3aa86e1040e1c04312805d16e9081e59c80d3173e03f457b80d1176e0b0437f8bb3231a080430a8f47209e07ee979810e81a303442928bb281a307ec5da86cd15ee182437388b3117a20545d980351eea2d8c5a787672a0e4aec190832b0e1a06bc5d48d1d0a7204ccb3280d12b2907ee57b8bb3167200d43688b6303f62ee419c876683f71cac5d9803516c601545c28b390da22bdc32a85c7131e2c0c3088767270e4c4c19a8337096e130cb2b41f7888657b4731829683c72e7c9e28b9283c319b4ab741ddaa0a2e4a0ebc7f5169d07263268ca0838f1c3438987ff0d3658b481a854f03c246920dec791248a1e320d6cf5d022a3bc20cfcefb0dfe3c62081c6610c1254b201cc5570e9e248c01c810305e100e601c81bd114a140460a413d8c1659bc57140398072577c09e4039837a59244528039084e18b201cc10305ea000c09e81bd2c9200e445285570a6a067c2848421083601144d981ad0e7a068c0e481bf1002071a0e4cf011dfe3bd477b8ebb042e2c7a0d6c1ad025a06fc1158f00833f04f40de9649205a0fb408182f51301058e4048e90807300e4078413d8aae040c65d874f29ce28e43a486b52bee4aac0cf403980721ad435586df2bee058c081874f0a6a0f7401d40398aae1d3c3a381030072068c0998c0a807300e40de96490a6a155c2978c930e9e1d1c09e8327038f28e408181bd2c92129481685570a6a32342698a4f007502d605a92b0837b40b42ab874f037a504c3a486b52bee0664a6741bfa9c614944e741bd833a040c8168557037a)) (q (ReplayFast.packedGroup 6 0x61c1ba8ae915ce4d7c57f437587d208040c380d306ea412cb54817103fa03f49ab8b5086eb0fa4091838d24c6296c7f8825281bf5cec0fe89ce808b037c29b804501a21d543638aa101e24dc40c3812301a60dd41c494b9080a151c9de941f1591037e1f4818701a6100c100853f064a04ec3aa80df20965aa407e805d1d363e1c1d2954d066e008206fc123071a037caa695408817412c99696a9036a3ce2202cf1b1f0e044c812440387d210549b9810d021e52e40168ef9014e553492f87a487d3061c700840301a22f7c29f80f1080a102c20a937325c24b5ca5c94652a9a0fa48128fe3098a1e5220ac0f101a63b1c06f954d2289102e5ef853f01e2197419180d30d8e59dc2c18ec6880b2f7c29f80f10806380406984052cee47047634405896603c406981870eaa0fa436f94e901be3b1a1f4c0f101a60344aa68f1b02120fa4ac344038cba0c8c05743fda5ae59dc2d143fb9daa41d49de43f785825cea1fad589057a1afa1f9c9cf277a47c46c943efaa923d421f5cff1285e0a0a1f4c4e307ea2b6a0acc4ad27661894465403d954203c2002d06502464a6c7a2814706ce00f4b488feb06fa0e340b4815920c6296c8268e311f423fc4002904487cf0c9429e813b03963b1a0d4c1a91fe50f961008ea11daa03f4b5443a785822bb20c3c1870eaa1b843808625074d07ee02e80d2831f0e3477741879746063c0c380d3157a2e045d093bb171d061e0c781fb118e50b408683a9024607eca16810d031e231c0c383e9071a0f9a0fdc123030e0fa40c781fb06461974145838d07d64b8494d8c0d157907ee0c383e907de07ec1f243ef830e0fa452d43eb830e0f941f4c21f285650bc171825315e5061e0c78187043e086ca15942f0036021c9a88084830f063c0c388c7285a49ec08683e79dde034a1e7c6f50d7d061e1d3818f079e061c1f2c18f02460f7e07880d307a70f4c76341878eaa1b1c086810f003200bc054808507fe0c8c32e8bdf030e286c23a8428879f063c1e68123031e0f3c1e9c38d14b50f3e4de83a8879b043400c808680ef02c403b8ee32d121dea1e2ceef25910f0e10f945125aa5aba1dec355161d0eee19f84e0821329b40848ab087572b9c574833f15fd0ea676380d2831f063c3aa83a7066e2e8a048c09117410e9e069805d16e10e9696a94a68747551c4a0439d987e51644b0418f831e3a645d387550e021adc59a82110b8e183433084e106560cfc5a596af2cc6599410f812b217a4c1497a954d2171063e5d085ff166a1f5457987550d8e44745c0818f0cc22e9c40180d115462e3a0c7c64d0bfe2cd40c783c9171d07b61e883bc824707b4091438ba85a4aba0f6c1ed071651545cb438ba8aa2e8c3aa94550e0a1ad41c591b517862cf41ce8ac5167a034c07880fd28323a842a085470a9a4b840688edf17590e7626e838b17ce03442a39235108a21448fc80d2871751548da812307160e745e183a317ce03440698547069a2a845c443a3871651546c9439da8aa0e2c5d143958422489a1c9d2d5285e0e5a1c5c12303db1d548db94550422000c6ee821f25aa086ca17801b005a1e3ca0e4123a8aa1d543828b3d0716198459a870b236e17fc364812316662cec4408d23271a510c5738b3103da03421c5d1b516810dde3088609299a03f46624373add632d210bc217155609863088bc0842b09841b9821520660e24178437384c2338c31483730e421c94193914f0075098613094c886e70bdc9058f0084c309846718629199d0bd63a7855d29f236c2130c6c7299106de1548f8083631304ac341a982323b8a0a5caab14ca4f9c54941379e66045475f40eb8a8e1c2c0758ad301d6113432784c1026e199c332856f0e56052c2b194570a1a09840da81b703620bd41ce856b1b2a06940d4833f1a42224468b42f5895212b46d68da100d24b2a130c72b0ade052c075844d28ae13040a392b51a55052e075844d0c9e130409b86670cca19842b785471b6a1364200814b0af2135443884a1093e21746d38daf132e0ea49fd9684829715bc26c8401036e06c426a84a1093e369c6d783a900d249c209bc5470daa1cac2b794431932236c43b8579026e371c6da84a509a904de0a394571b7212c42b581a51a4205240a58d0b137a33ca075c2f50716051c2a3837301d609848bd8137072621c446a9239112a0e545fe41378cb21cac385856f0a6e110c264880f077e0f4c35c82571efa04dc9888e01189a311c326955884c345ec1b980eb0c4a1b841c58659120a16c40a382fd0e160ddc22192772bda0d248c886770cbe08dc2fc8417082a510c380910511aa1d5403987e323f65304582900304c10dde1b980eb0c4a1b842d88377023e265c9ba885f0cbe21542f983df25c50dde2a386d506ee2fe419f8aa922710dde2a3870b0d8619344768765036a2a42075c3730716196417e85470daa0ddc07585b101721b841d286c30c9a0e8c64c43a586e60ddc07586e1071602e42d8865905fa2ddc2628f730747197c99893450c824f648ec8a512196328a075c2f50a8e0e4c43888d5247222541ca8cd316ee32c426280ea872b2664361864d052a02fc656439385ea1c2c42e91fb132e334a1bbc3730d8e0e2c32c81470e5615bc29b844306ee203c35c86bb0d663df48d88ce886ef110c29b86c70cb216c405c86e10cf2) (q (ReplayFast.packedGroup 6 0x2ddc1fa8ec7033e0df41c6838905563c1c876804f0792006c0188c7d17b9013e1ea92a124be43b405380ab18de221c2b585a70a8e43da023c1e51e4100fe069803f285a04340028086807f1d5400883370dc21c04363803f008e562415e810f1866432c9794047824600fc1c683a9000b1d54012972b01e20e2c002816902ea0b2c0239135005a4a9c7a88a5a800b001403b80d2800b1d54008838b066e00dc078802509b20f5437087010d8e3fc402785db180a57f45bb800501e6319c00d8281058e497a03bc12307164a6c01f838d1d35004609180110dea00dc01281870d8e021406880d3018e01dc59d8bbb01622e1a063c0d316662e5c0588b7e80ef061c012807716624e3459e407781a6061c0128037002217fc068807717122a8c19d834c80ef061c09180d301fa00dc0128e27002217fc068862b0eaa16b41088a0b018e21f442292b30b8248d41df81f901c201dc52d838d0351031e108917f0fd62224abb82e719ca56045c640b181fa08442608f8301b242ba042c085285a4abc0128037142a043c88f821d01a6021e091818f1d8d02160918025006e2854087911f043a296c1c68e9b01a5004601b8025030e1d543808e990d6a02c4063839d205e021404382c701ce515c26a8ecb093e1284008842d1226580c83987a5027e1d8cafa8ea881cf1d540918187004a00dc05880c7073a40bc042837b070e0e8c38086b3085e10c4b1e80a90cb63562063c3d509b237fc5bb86152296221c63793c70f0102c6a1795df043a447c87a4085a60e0212043c037004a043c054808589aa10c203bc04f1e220872027c0450dc2179c38040438852322a01bc0430a7a1d540e58037004a3b02021c037004a010c08792d72cee02a426985a0808700dc012818707aa034c0218acd02120c2c6ce4043830e00dc06980f100ba4bec597403d98da0c5201bc03d2b9200943aa80370dbe010c0588c3f23fe5164a5c946d230a0ef421440438eaa00dc09186df29d2572479b803d0a7a0f7a01bc123007a14f407885350e4e1c8cae48025030e1d543638043010a00dcb3b85811d8e325437a83ef009e3c7c214891300ee0694b5a4077981a052c5308a67271a298a027c27f276500de0428043007a14d429e87272b9215bc09185a1099a00dc1bd92d514b500de07880250eaa0d9c1cd942f235200dcaf883ff1fda0044017801d1d5204340438ed1018e3b1c00482a10312127414d40378eaa0e6c8d4942f01e200940c380370022013c2168ea9027e244c08640378eaa0e6c8d48123285e12cc07885ff0dea00dc4e781091b264ef4754864d01ce0daa01bc755073600940c386c71da2031c0cb813f25c20af408783cd181a27f497980091daa383c12880371d6e01dc24c8184827f3b540bf84f91d410216021803d0a6a14f4ae481230d8e1654042821b28a201140f884eb079e10ba042c12325ae0f7a021c123007a14f429a95c9004a010c1c68595073a50ac0fc80f108021b1c37a9023187e0804a1691ff28b200cc128810d152a012404289cf0212364c1ca93bc810b002478583c480871d54012803d01621c9c0218085073502c62c08c3f28b2056421440858a6a1c8cae485a1099a083c8d494f0809f03c44d68d931e3a3b92021c03d0a7a03c49b983a8807b1d54363803d031a080201ec755007a168c52e812307fa572402786f5010a04fc52d838706f60e8c02180b1038631ec0d2969d01e1070e0e1904b01a5070e74d816c827f1d5479b813f016102163aa803d2b92009404283a52e6a086a042c1230eaa00f42d483fd0d8e296c80484b9008e0ea2027c04f007a57240428960827f0e946e9821a810b3a643aa85a30a8216a425983fd004a0f6c4ed804b01090046435942f0021013e3aa803d0b52048c00e95c90062086c2d1854109660ff43638c3f14b6402425c804f1f363a64a598084809f00743aa803d0b52048c02795c90062086c61f8a5b0d8e402425c802b085a1bd402194b301631d542d185410b5212cc1fe80859d8e347c04240438eaa00f42d181230aba0ad402140858eaa1b1c12983f31da9013e3aa803d0b52297409183fd2b9210042b780250d8e0d9c02780452be200bc00e8e9901e63b1c61f902f1fda0dec80491a9097221ac68f8ea900123b44058818903861f0c3ba8df0807b072c091838d06fa572401286c7027e00f404282151fe250ac79b821b2bbe006c0f8808705c605b41ba86f511be1924ba683fa86eb57241ed896084a706340b6421582460e3452d89c3040102160188c3f0109013eae48755009d04fe0e58123071a57246e988c7010b086c52d404f82b20ffc266901a808b0874055875e807b270c0e58755030e0ff4100803d1daa042407e8f44807b037c1f24025807a048c0698755030e009429d83fd1d8e0df4783838d07d208041e98ff107ce0114ae482150786086c1d5801b010a094a022c045009e0174597404f81fa01741d38f3e808b01746fa8aec804b048c022967701a61d5436380251d8e0e249b887230a7e160a012d73d030e048c06980d1008a0fa43aa86c7004a472c2b18201009e24544a0804314b63cdc19b805d0041013e1009677027e102a012c7550d8e03c448a812301a20114b3b83750dbe25041f4820101a61d5436395a3004a5814027914308d214c46cc83e10ed63a6a1bac3e901a6) (ReplayFast.packedGroup 6 0x23400088d3026302c473e408d80b202340008131025a1974034806300ce110c6ae904118fe3912098c4431c1d023619386c7011a04963a681c2811b14e4000832700ca018c0338975024a0234701963b1c1209c4707806500c6130422384d51c21049603280670295028e5e68a52812b0c9c14492af1bcd024e4f18a3b06662732046c131025a14e4000832703a60604957865b1c79000619386c700021d340e18083132625f44c4806500d21c3478986c310c6547c4bc404fa032091c16f831706b20652000c08304a20234049809500ca01a4033804f0146000406d89e9140628fc5a7864f206a071c3fe86951edd036e032806900c6019c0e4883308ba07ac4f040a394a6036c5074001864e000403e80d100c2019403390190cb6028c12386bb05be266ca0e8fb3062e142c5f08f8f0ae23eda027c001010614e4027812501060194033805912ea095c15d8fb31f9609bc13482ad2c560ee215dc06500ce130450789c5206a1ffc46e8de513f5095e0418257098209c650783331389095e19386c700ca01a40338fd31f6609c4134863d1e463efc7f086851f8a1bec7ef412593362854b14404f800201f40418a030c9e0164529870b13d201940338b4f206a1ffc46e804f1482150444a89b4809f019403382451a361c4a000c2e70e2e1d340278001025a04c403e82570c82191c12280150ad1000602782e70e9a056c0b0808304a2051c032806900c6019c092814500020724419845d13c2283c0f5c9c513fe481c81a41c980ca019c940815913ca291c81a89d082b34a04902806500d2019c28b8519060e277a000c08d0002024c04a806500d227a45018a53147e2d3c32781c70d8a34a46898f5b1a0d049602782e70e9a1c5c03e812f04ae0d2a06dc06500d2018c5238a3b08ba2184962404f809e09bc173874d267a266c38b815b00fa1b1c06d8125254a04cc09685290ad21124a0e81eb23fa1bbc37986f1133254dc813860b085e0562092c0db05ce1d3402781f9010601a4031943d024a07245078a59041f1174361820e839301940e489eb13ae290c51883332b6507268d3826f0e9a4cf44cd87170d8e019c0e489990dc216c41848c0f0606189421541c983f21b4c0328067057607242a389e12c1e2712092c08300c204ac092899905de27ac4f081c913d90bbe638943d05de206452c42ef98e2206403289b7143e53cc52141c980d2018c2d689310792284c1778a1681b70b9c3a6804f04de4cf438b807d01060944363808d01260254030806513d2280c52981c9149a1b0c06d8a3f038e2d3c095812513320bbc51640db93d2019403392a5026614a42b4941d169e07ac32f86c928cd013e173874d0e2e020c030806500ce036c02789e90297294c0e48a4d169e1c2c361913081b701f40418059025604bc12380b3024a02c412b8c9e809f0184173874d267a1c5c03e808301b6013c3a6899b0e2e09fc1d6842b0df210a206dc2e70e9a4cf44cd871702b60c9c06d8031005e16dc22483b30fe60514185863d029644fc31588588297525c37d86f902950c2e96089d481b70184173874d267a1c5c03e8083009f036c4ea804f0ad23ff4225404f8106013cb8c812d088e47f48d440db82b6059c03e83270d8e0914134863f0066461c06d86bf0dde1b84379821f04490c0e282900f18e64352173c1670d8e0cd215ec25f0e51094eb388252857728c44e689fb14260f2446042b59c763a3c2e78e7684a703bc12942ab8e5a259416189ec8543018c033828c8537250c36b960e851727044d2956313bd094e129832112fa25d449f896f0e1e1b140318067051a19448c542818ff61f9c1464157851a56dc95d40ef81de26744be86c702ae097c8a7891684a7097caff415782ae1edc42480d30d52260a0abc06500c6055c07280d282a3540478940ef81a205440778988842b141400240ef81a601a44c180ef12d105464ce80d30eaa1b1c4be825f2b46034448b806500c606d407281510f6e212491a898282c72664031806702c6094c7198e370c7a172471f41639332085403180671c9618f40b1425380c6172c2e68e7b0c7a390a10ac06900c643c471c420f90723e420f8c5e12c29070e12f8f2281db091c32d80ed0146387432241a98c322a220cfc6e50075061e3088525006a061c0cf865322320f24a31870d03522bc402c8b908353194c88c83c92a9e4ddc5a4419f80aa1bb44598c9d033e01540c38aef00aa149401a86e500b2295415d8e272201067e37688b300aa4ba45c6418fae320c9c29c83b922ba15a20c4c6171ed5061e308865528c61c3434b8187031201545c14189a76a2e420c3c65528c61a5c88c83bf0dda22cc7ba852511721da401a818703122d6c9da8b5c8313034437688bd102a4aec0dd80d2830f08fc8f983031685061677581151eb105fe29b8c5c81432e845ca80a1170d05d629d926882d301bc038809d013e3ac20acc35d152d052e21b80d2827f02c4102412389b2197460840e79cc23b12043c017010d036617b896c818f4b6414540b18062013a043c02900ed0216b8286e8809f196c2dc8245009d01de39182052675013e32195350c8d00fe2d6860712f500de0e28238804b34043944011ab964b94666400580221d543708701007e176c2f381231bba3fc40028025006e0cdc26c83d5030e1b1c60291ef01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x48c889071cae1a1474684d700c6037420e82b51331001e31f8637000218f48c880530046001c030808d0146241c06d40a38002008c026812d2df250f406e89990cc2291c0518a5881bb1b84a4240db893e18fc31e919101b61b842fa862509ad036e31f94b70c7a036c4808145024658f40e140db93324d1c31f94b723221b1c031911f049e0c44016810b2c7a19840b189ed12ca26fc6f086f505863744875408d80c2001c31b800100a60b4c0008023009a52dc3638063011a036c2b886870d06388472c815f02ba405a06dc063011a1a1c72a408d80c6394c1558e6c80c3001c31f8637000218f402980230d8e05940b3816102b6266c394804d120e01840ad808d0df2399a046d01f0d0e3fea030c6370c7e18f448391910ae24b840468ffb28ca3e0c0898060811b1be437e86f1215a2664b1e817880c3238c16188f2800f014c03180010046013431b863d000e33f467c8061096602342a389551d7a278a046c9ed1d7a2592030c63d0d8e018c74485711d1638b40af815d03321ca49a386f90de25014aa28e5a800f0004011804d0c7e18dc31e91910d8e05940b3815b13361ca448380610ae2458c37c86f122ce42b44cc963d000d018673386f92051014e029863d00a6000403280630c6e18fc0308e151fca266c7ee89070d0e3f02030c0530002018404680c185460b22046c08d133601940318e191c2e1a14702408d80ca018c4cd8e1300ca018c37f8e0680c3014c31f8637000201940308fe1120e3efc3428fdf00ca3f6c37f8fc480c3014c31f8001004601342b884c1011a01844f689e10a8a24044f2408d929a2594480854512b10186031806702ad014e032806727d63edc4cd8fb300c2014c7da406180460004363804d27d6019403385711f1e097c0b7405380ca019c37e8faa809b0194031806713d2294c5a7895d050240d2011c00100c2019403380232aa2013402994b929ce18e431e8fb704ee3e3c9f5806500ce18cc4cd89071f663ea42b889e905862572029c04d004600043a686c700a60234904806700ca3eb49f586330c7205bc4838f8f1f520da44ba408d8046000402680530e82019c0328fb9011a097c321408d80ca019c2d885b9133258f47d785cf2c363e8a029d5510dbe1b1c31e9209035635f4b47404d804619a4a5c946d03460d6a011c74d00021b1c011804d00a60004032806900ce3ec4156808d04be0baa046c06900ca019c7d8800100a647d40f38f9f03ea46447d38635120e0232029c00100ca01a4033920900a63ec48c882af0c6a18ec7d381e7120e3e7c046c2211f79014e00080230e9a1b1c026c16502ce0af2011c6df0d8e01a403180671c8a383c01194b92412283431a863b2ea9008e3a686df00c601a40338e451c1e1b1c8fa968f03e623ac74096c9076e4b7473a82d31bee13e45808e5080031b1c034806300ce00040468023018201347228e0f00a652e4a73962105720374926405380a600040268e0f00c601a40338e4501b60e0c73540db80d20134031800101b63a1404680230182048c74040db8002018c034804d0046383c85b8e6b00a602340a28df701823a0404984f91cea39fc7698e710252036c500412980c601a403391ad1c89036e031806900ce39142f885df1c723a0c2de8e2f27be08a472840a382b244ca029c08d0046000402680c11826018c03480ab1c1e05146fb8e81296a39ac02984af025239d2029c06900c63a040918e84809b0304011808d00021b1c031804d015602a4aa884ab094e0d840518053028a4cd49a3863f0d7e1b840e18999043e071c15a404d8182008c04680010d8e01349f580a301b61b7c6e294b9057227f206dc32727d6036c0318067216e39040a582d11231052e033806327d605146f78e49234e390c094c4f90125036e15493628147030401194e706ba018c00080671c9a0304a738e49004602340918e40809b0304011808d0002018c31e94e7009a1b841ae89992c7a087c02982b5028a028a026c0c10046023431e94e70d8e01347eb8053266a4d1c14e40538182539c011808d000201940318e151c32048c704404d8182008c31e94e700020c9c032806300a614fcb1d804d1c2a3864704872d1345013619393312e3200040308199025248fc019804d2639028e0e381c280a70304a738023011a000403191a71456112c017814b028a58840e18093038e33dc6fd8e771ce613dc02980a313d1014e03481c910de15cc06d8a0f148e115402941c78126018c0918e7b09f237f20e1c0631cde39a46f984f9145a28ec2a28a2882970304a738023011a000403280631c2a3864091835d1c11048e396809314a6150c52340c1811a0004032806300ce03040d281ab1c1e380c31e92090ac5030604680230002567c8e586c71c1e1fcc99a8a0d005a1afc2b2806300d202ac25884ad0b62070c4cc40238002008c032806300ce04ac88140238002019403180672206052c9148023061e576448c40238486052c011824b12320aa46294023825e00040a583270d8e245432c8023261a0924176402380c204bc06080230a7e118c09140238cb2018401190408297023400086c7038e052c36f955113fa091c0f5830d27d5052e0a5800104ae084caec970084af000404681c703d7234c62986392199071e000806300d2019c1238e4483871f7410c8e388297) (ReplayFast.packedGroup 6 0x459413e937e825b50ac1f5412986023732092c6ff1445048e1f68c84822707ec06d40ff800a54f2033c35100ce295411740db976202be0578b73175e187c07f8b8301b62eba07fc0ef175e03fc55f8113024645f45ce4123975e2e4401d88b310fe187c32e8083064e3f3c5d586a30c9a48ca089cbaf01de2d845f99215117a20540c580ef03c62ebc07f8abf099e070401d40ff96c20b145f99215117a205454f80d281df2ebc01a8baa81b72e445448baa815f00845d580af16c2001407f850101a2034c59b8b9d01fa2e4426e874d0dbe53a4326861515462e0c06d95ab01de0b0457a8dc50f622afa07fcb370c4a1bfc06e8bac81df03444c5874d0dbe143c7ae837b1b061d1cad0947b034a4bcc0da8f41157d036e3a686df29d21b1c17e891501de03c43cf8ea2815f2e44362874d0dbe0d9c1628bab0c9a1854afd8b370c4a2eb406d85ad015e0344b6e8b4d01fe2e0c80388ef065d03fe3268b2b03f25dba057c65b0c2a19341628b910d8a0a9cada8b4d100a0c7c0578b8281df001436f86250dfe3cdc6cb800318562f2a06ecf3701ed036e41795b516c1030e19095fe818319440dc94ec8147565407840938c422b3a046c08d0d5605fc01a86e30d921adc7aa80859c4e02143878b50811b02343a886ab14222aba046c0390dbe1d4437186ab17822844209948104025bf467186291a7e20644568cdb165232943b4828e80eb1d44371839307321b7c96b8ce30c525b8c59f8035167501a61a8874907da03e2033c351064a1d44123943918a60c5c0d294ce80cb0b0412e406397162b1c03a8afc80a70df40ea40078e4a11ecb5e87df0301000600080071166014a030cb2b23bd001e00380c30001013632c843d07e21902003c00712f2000402a8992800f264c22688b122fe22d441487f70fc6001c000806300ce194c0268525030e26ac0309175295e1cac4e4865f00ca098c4a84065800e0d9c32d824718a60164046406180021b0451380392d96285a029d21500021b4436789ae809b01a4031865320f9001e4ba8001006a264a000c053000e000449f40238f76204c95d4001800207f44c9400180020afc031806704b61fa43dd8f250fce20443f0920500ca01a4068896907f2268c01c804d131100060008916800f001c011800101de01940348063131225d448b80d112fa137c0dc8154800f008c029898900ca01a4003804d9e2614642718a12800f25f443287ff240a1c34003825f133a1b1c03386c512d245d44b7831f264e582c4bc40079346013406880ef12ea001c011943d0182028c50980c10146019403480670d8a3c4c26f920504120184b0580928183008c4c440a380ca01a428d886311b6153427180670412512cad993750656197c62989a48127196c4ce80af12f1018618f89cc800f0184431800680c3008c00080611265001e000891b0cb6013449a80ef1242008c4ce87fd11b6001ca57831f048e197c05780fe811b337ca78406180ca01a428d892e809b008c00080ef00c2248449e8933009a246a030c0ef00460194034806300c2291c4f681b902aa138c51d40618046019403480531e4a1ed490285171311008e01189a3133a00040778039122e25d40688f2503721eec4098f7b1e4a1ef443d94b90a82591a011c02300a703bc4ba402380ca019c01180531e4a1ed4940903522fe1ee441b87bd0e1601a4031845d00c2281c38893d113490186361910c80a7008c385800100d2018c02987111252083c49b40538002008c48e8007125e1ffc2e2402381de25d432d870b133a008c18f871100a6280c52686530d8601a403188ad106e117c1e48b9280a714d4a58402392de019403390350fee44f2003c00101de0194033891d206a2482000c99d01de094c0118989000e014c91480010e1a0194034893f12f225f432b815080a703444ba8023131225a44d1804d867201940348517252a5912011c00706421b1c0928007000208fc4ba80231726294c4ae89b50d8a2c641619220804724fc034806300ce0a343f4883908ba25e2003c00700460004034806706ba0134029894713be269419c90c70586030487440538002008c026806500c6019c0298965137e0cb4140967a80a70004011804d00ca019c81a87ff11ba014c4da8de5135d014e0328067206a1ffc46e87fb0fce0a844ae951b12a9013603289c113da27a44d488a30ffe237439989e2800f01940038541009a014c4e089a911464adc44a40538002001c2a0804d00a6008c030828a80a70194033829b128d013601189a2800f008c4d18067000e0134011805313820d744d283392191014e026806700ca014c36a960f12e9014e4f1802300020134029806186660232029c06500ce252c4a3829b12c90136011800100c2014c026895d0a8e2552026c00100460184029804d169e151c4e6404d80460004026800100460184029854500ca019c18287fb106e02344f284431e6a2782046c06500ce0c143fd87e700c60a32029c06500c6019c4f6896500a6277a030c0230002024c4d185470099014e1408304800f008c02980010c7a464431f800700c2023405180dd133258f44d640a3aa1e266486789ac811b059431b86c702ce1ca431f890702b652dc37c913b12e90186000863d000e01840318e8f1d0e1a1c1698e5680c3001c31f86370c7a127c4cd80631d1e)) (q (ReplayFast.packedGroup 6 0x1d2c7a9835b03460674502407f8cb600a4afa86b900fe191a062c01500e6061c04685390a823a9c90a88b3117620a443b80d10aee06bc050832702c604940628735011a14e406c934c824b196c05040d980e6061c014807e818b01cc0c3802901a201fc0398187011a3a9c90a88bb10ee22cc4148541002a14e42bb81af01420c9c32d81630c8901fe11b8124802b01cc04680130cb2110c93080c50abe005432086450d721aec356806f162a01fc58884d7220900562af85610cea02b400a806d1bd1031629c95a52ebe3234a67408d814201cc0c386c1185202342ff8057118623245049205109a1b4412c8bef17f203144e5408d814201cc0c38c2928c61bb445980d91c4e081c5d54073802601cc04681450e9e14f419a802924da1b9417c834e828b1d3c29e8335005249b437282f9042e53a41bb8d0e811b00e40148013028a2fcc0a686e70e9e00e4046414d80721cac30e80da828b1c34057d16f02c90286014819e80e7149401c872b1d4e05bc2928ea717c6187402b811b00e61d3c01c802900261cac5f980db0c3a1b9c046c90916c101ce01486e524da338c292825900721b9436086e7116a2eac7b68145170d004e35586df2902028401c874f002601cc01480af011a04c471395ab118620d494088b322fa2cd45af8b4b2b163ffa057c073014200e400986e30d925c1458d86e90dce1c3434e88b3170602bc5d5887f1c4904965b28b3b24062d42039c6df177a1b7c0508039175e1c340098b8b0dc62f040928ce313b9004e09280a100721b7ca408153195e1b7c3718bc1177a16b401c8baf0e1a2e9459f86ab0cb21b24671864d10d22dec267814d16d247ec4569193297a22743f382db05ae0b641df83cb07824e440098b5523724b7c0468073047a0a3457e414d80722ebc3868659229e1f645638b5501a60b5c0a64153814200e437186df0d920516a408ce300ae01543738bab116a5b2a092c6df024a2e62098c53d066904965ca812501421d3c3558525026214f419a8021162e185c180911882630494050874f0a4a14f43558335162e00e4364872b080204c408d80da82631b8c36f8372824b01545ca40d9830e2e52050c0d9030e00a437186c90e56049490a88b911761da443b970501a22eec5d08b65170e233cacc943f2e46028432f82b7058615042a181af17a2036c0c78af8824b036409281870dbe520437186c9242a22d402b96cb19a6182406c86df0d921cac06d84010a0646ac6df40f9806e03e2092c6b30d6a240439d8f7c820b1c342a183451fce42aa06cc6df0dc62f045cc8ba501a21acc30680d915fa521c16081051716049442f889f0d1e197c32c89010c825d4c5d74125978221e491b8bbc820b4e345de40d98dbe1b8c5e08b99174a2cfc364808d01b22ef2071c7ef0eb503665aa82d70e1e038a046c6b30d6e3d5439e8f7880eb3aac08a87610359017e1ea805b824a238201bc0370dc61d44336874506fa0de41a88a33124616c490c81bd0c0500de01b805b00be338c03a92d500522f0407b8b3e80eb02340148751072e362c03d8075031a021c6c1408d80520c8c03dc20102a5017e01b862880b70bdc01bc7510dbe408401b83512e2e533c3a24037806e408414f4037800a1b1c3a8920929ce3cdc9ee837d0b123a4c3159677080200dc8ed81471d2a000c100942d04a24a7495782271c9e06144664037a412080c1a99021015900a63a8805f064a00a40e2835525a60e62014c02900be0c943728751006e14fc9b88a5700b500de5578029806e196c014835300f61acc39e8c930c8101ee32d803700520d4413c86e5282a036203ac38d00e900de01b802880d31d1c25887448053017c04687510cb601a40148239020a31ec3398cd90e8a0a643a440698dca0bdc02f865b064a1d441cb82c702fe010499d853f00f602b201bc0370dca0d4403493dd06fa3e74a6785072bb901a602f8751005201a4098807b866a533c35586ad00f504c602f813100fa020c0148069011a1c8c0a2817c80f71d0c254807a82fb02c40c0413180be0d4404680770a7e05f40bb81310081060666c803282fb017c046835100ee14fcb108145a85a010203bc32519ce5a72014c32500da00a400b806b00ee05f2034cc7b0f9a017a01bc05f064a1b943a88985039600dc0c080692602156c63d8dbb073501a6372805f006e060440181cb130a1d442c28069028a1d1c13c8c86828b017c4c28037100616143728181011a1d440e5806913b201f4041853d064a1aac0a2804083030d546d2403780be2614557803703020d4c6349197260106063728da500bd00de3a8835525e600da02fc08d0e56017c20080db0e1a00d40b2cea702c905be20080db0e1a059202fc75100be0c8cac7808d006a30a40b7825902c905fe1918381071a47fc03a8d8280bf02340b7803504b21b0490a88b51756017cb65416782ce31ea0b7d68d02de196c3e5416f811a077c1a8968d06c6272a0b3c55d190d023604680351d4e2d44387816580ae28220b1c4330cd205f403980d108ba2e1a046c35106360c7437282f7011a34420b0d303100d057e19094b082bb15148f8415b864209320acc6bd21a5055e2a1958682ab4c645964151966a08445d1405f8c9a017a05fcb7d067e2d12000c001017d0266000809880270004009414b85820b1458541458b2e) (q (ReplayFast.packedGroup 6 0xce41808b7f21fe337c26980cc828b036402a80150016185caf0412b8016036406d8b5d030e04ac01c8c490c2e01549da8189188504be17c976a8257002c06c861701b6032c00a8b5d207a213445d929727722f6a06cc015177e2cec06d8b65002a04a419c80d882533f64b9f4113998e04469458c2681df0094af240db801600d45ca802500522efc31192971166202c45a870b0d824b9c57c832301b603443ab865b07ba420c29d80cb25fe2e1a06dc623252e22eca498ba0818f031c01940cd897e443a065c0d30196017602e800a819703bc0658501000a0442065c0251756100406d872b01de03340888755173a0344aa680cb1722569c59b935f01fa13745a684fd122a214c7fa8b8282232d840888baa8207182c00540ef82060b140774103975e2eac3088bab022603bc0128baf0c9a196c0668187064e589c5d8810317e64c4c32f812913422eb2094cbaf17e61b9c45e88152572015460e93b5184503be0778b60822703bc01d40f5a52e22cc3fb835f01ea5ac2066cbab019a04461628b3702221b0c9108112819b03345b041118c9a2eaa083c3c70015036638586c1116622c445e883522fe205434091d6819b033406c8bae81eb197c0a740d98a4a2eaa066c0cd0016044c3858b910b7e2eaa066c40101b62afc002850101a62e4406880211739031638595e8811b14945b28015011a14945df408d8c3e1b4437388bd102a3b32012c12b018a033404680d902521c74012872104023f3400d8287187e50b42e386c72dfe08cc1138d551abe000c6a1862f01ea0e2c17d8cff023204546ab8d251a1a109420f837d0222353c6a88d4d1ab61234083819720b103d62008d5f0b8e03d46a796ef0ee220740838d510bbe1a1c6b140f5a6f25bdca2c8d511aa6020c97e80f5104a33fc3bc95548257033404680250d8e04ac10081e7259a09441028051025e35cc6a28ced1ade08ac198840d1aee2f640058d71083e35d2097c12b03ce0814028820104a24b3406280cd011a1b1c11982271aaa33ac6a78d5f066218bc5ec8d510d0e177c20f8dc08257033406cc0d9045a04aa06cc025025e34d2062c0cd004a1b1c3148ce30189033601286c7028a18a4671821f1aee036401287210e3a07940664145828a057c0ae8129011a08040a985e101b1054e100815282bf04a40a2808d0bce17c46db86871b9105760948145011a05746d18da90bc21a1c6d5415d82520514046815d0bc25c1c005842b265203620aec2510252171c046815d02be058c6cf8107103e1df4198822d19f6011c6a041638d0e04a20afc6c705ee36020aed32902a7054c1168d3a82a71a1c1168d40825300940948d6a828b0094119808d1ae6104400585ff0d0635e42f8842b004a4ca40a2414d8c0209820a2c2311a6904be1118d448257089c69940d9845a34f2066cfcd040103166bb82271abd0236094808c817f128405acc3f23b10236363808d1b1618bc2138d84811b00941198d6a804b009436396fb1b66009436393aa804b009405a8d39071a023205ac025018a02fc0a386c725820bec0e993211b1e02d467890a71a6e088c9548002816b1b1c17d8d850ade100420f8427084a16247b18d81016a35ea05fc6c7071a04aa012c6c705ee034c01280d881470bdc4d940259a4e1c7c39087150e3a02fc08c81a1004a0334051412b83965cda062c0c5258204ac1c681c5011904ae06292c101a61c8438a81290732069c05f41298d8e0bda062c6c701a60314168812905ee036606c8d2682531b1c1c692571b1504961e484ec817f02fc68740d98e3e1c8438a871d0232045c012924f1a1d023638f87210e2a1b1c38e80f101190316356871d2c4902fe08b8d2681431984600408d837e009203fc2412c4a4d8a03ec5390cba020c21f83d1090900860728c2c80173d7c5b88b6f165e002c01085350a7a2dcc55b854d2832034a010c02109ba1b1459786d70e56002c03f8737238e2d6403e815f168a034c9c587ed0eda1fdc6f588dd0e7d01f65ac8b2f156e034c0d981e10d510086597872b0e6e002c3a9807f0d8e539405f8b4501a60b5c99c89490fda2dcc40595a30119002e39b821500fa002c0108c3b16ee31045b885470d862f4c36b87370dc201fc3268c990cbe0ec4b72400b9ebe2cbc19c800b252220348fd8b7680fb01f45bc408d8d522ada042c1f9103101f60108b7d03ae01fc39b86c700fa3cf43aa8085011a2d1455b80eb16e1021679e807d0cc2008403f81690da602142e380a1045e4894195868881431cdc3aa807f0d8e0236ad18aa116e62ddcaa9815c80fb171c9438b770e6e021419185ad0c0203440ba807c810b002c5bb803f15d901fe03f8b590016196c5768021244a471c75a407f8cb601fa03ec07d16e101fe39b80050e4a1c8c57692691bea2ddc100861507aa04a4ae8905480fb2db45058b6e80e71bfc83b8f96802b01cc014801500fa01fc5e88b6515be2eea03fc0150a4901f601480150a4a01cc0688bd116762d943688f031c525442037c06f00e24f22027c2dd2cb9005600a80a10642051c01486e504a2196c1238a55009e5c0414493ff0c52187c17990c51cca0d1c001404f864201ac03e804f025e04ac0ca401581420c9c03981871d4e196c04680c5002a01cc0c38029002601fc06c96e1030e021206cc65b254a14e431e8241048a) (ReplayFast.packedGroup 6 0x6a45ae806d179102feb30951c80fb01f41229261006502d6267853b08823dc203cc1e3019501de01a819e80e714ac0654031806a14943728031006a1b4430c86e500761b9c32d88b3117a21fc40a807700e607e49eb932b16ce03d45b540738dca00d416b86d10c321b9c45e881511621fac45c888f11661fdc32d82f306ba53745b595eb06be0dac174865f16ce082c03996e680ef00d45a1806da2f222d4292803500aa187c372803b00ee0c9c03640778dca0d9c179835d24562d5a036c6e5113e196c2ff862900da389c03b8ff107c501de1b382f306ba2d5c713833907c601ce358957480db1b4437388b310fe1b941b382f306ba235c44f81f916a22d5c7138b470fca170419c82c50d26115c4dc92cd1cb901ae2928b6480d31404002405f819a0db202dc53f064a071a02cc0e50f4e1aa2025c1330a72091c02c93171afe31b2018c327007500ae32e853b02f9005e2ed85e502bd001e07f85010016017c003805b005603fc0348501002e4ea4018801d076a012c36f81ff205e3d3c0c59208809703fc03485012752007401893af0056005c37f85e72c5d00ae003806900be03fc280800b00b6012c01593a8809706dc039400781fe001c28083d4800f03fc03485890ab6017c280801711ee01dc0db80070096510493f806d23861c94a8c800b05e201aa036c04b000e01dc07f805f0a0223dc00b86df0ea605d44fa901106a60ca2025c0ff00be1404034857f00161964025847c800f03fc02f850111ee01a42bf8007041d012e8e6805a800f1b7c07f80690a0215fc2c48007018601b4025818f07b101b607f80690b1215fc00380c300be140401c806c80ef03fc02f850111ee01ce034855b0aba02b2036d041075a45c4102406b840203c482b80df1f2d01a607f94e70dbe017c280800b002e1d4c034928f1bae0f5429d85a500d649ac17890fb20ee01cc82b81a701bd01ae02f875300d203fc28083d50a76169447b86df2826050c1be8c1480d303fca73805f0a02002c03486ff20ee288a034c0ff29ce1b7c02f8501001649aca99805b095e07ba02fc0690072017c07f94b3238a03c42c294e7094a1b7ca0985910b32140419080c300f20ae4318815e80d300e402f80ff29664714280858529ce1b7c3a980690d76066407884a50b0a16442cc806b019e18e4036872500f101b62c8817f02e61214269406b81e2504c01c82cf05965af431c8077090a391a034c18502be03cc00d82e080bf017c07f858529ce1294a3686df28261664280800b002e01b4034806b26d211dc9ad80c303de034c4d986ff1d5e066c2078119030501b610a80fe80d305dc109806d18d1017e36f80ff0b0a504c2cc85010016017c9b980d30c423aba02fc0ff0b0a539c28080170dfe41dc02f800b03564f8c1fb8f4280bf03fc2c286ff0a02005c034928f07b203fc37f858529ce140400d805e80d3539c018959100bf06ac0f88e94802f005c07f4051980a10a4005401780a214042c294e7094a134c0288585002e16642c8875302de01a436f8501007207cc05a80bf00bd02d62c883d51f3207ac0d182e080d30c9cb1b405f8346050409e4051802e140402893cb1bb602d2028c0170a02002c3a9805102de14ec02f4051802e00e436f81f30a02002c02d83d500a23e6429d865d0905005e0d081b7002e001416840178342005c2bf8c130e461c9c99d81b70dbe321c96080ac802f005c36f8753013e02a42ad8069024607342d29117064e386a00bc501001606dc10380170056476410483d709a6016a104c1ad05a1081e0db86df015a059c960413d81e251f4280800b14965b2409e82070dfe26cc069413d827a002a0e6d46d29ce1b7ca09875302c614040e680ad04ee12f46d841cda9ce1b7ca0987530152428488941a181fe073429d85910342140400586df0ea63c3c02f41a1839a1644280853d0a7600e43a98ddb0341081e0788eaf01a5073607f86df0ea607340d181ad24d61bfc5108e94839b03fcb38850100721b7c3a9821505ea07342d2855b03430f5400586df00b6068410381ee8343002c02d93cb0dbe068410481c10dfe179c74a42098dbe08242ef944d205d073601b81cc842b14042c28f0d09a5083e280800b0dbe1d4c17a82091bb62634056920924320d5c17881ef14450826005862b1e1e2382103c31f24a908160bb8f990bdd080e3439498826300e40654025804a04c20fdc0252b590636012818c83eb009473c41f3804a408a0f7c0250b1507ae01293d283cf009413541e3804a568a0f0c0252aad077e012851c83af009491641d3804a178a0e4c0251e45071e012937083870094b1341c1804a317a0dec02506fd06ce012914e835b009462e41ab804a07ba0d3c0251229068e01292ee834300946ea419d804a33420ccc0251b95065e01294ea832b0094b50418f804a58120c5c0252d990626012911c830b0094afe4181804a566a0bfc02522c905f60128962824300940904175804a4fa20b7c02504f905ae01291ae82cb00941d74163804a1ca20afc0250d7d05765a78bfb112a33720a9c0d1158e2d544cb8ba4829f092c0b54145811a28045658bfb17ea2f5c0dc91ec825f128426b412b802a4a5c5f886e681b714dc06540cd81b2002c06d86e500aa0f5406683c7025d033659986e5001603640a2805507aa036c17c80150256)))) (q (q (ReplayFast.packedGroup 6 0x197c03640b3898202c203fc0eb016d007e33686e3003d01b6a2180b680d752bc0464067ac4600d403180af0372022c0e8958d1c5501860318cf280630c7c32d824700ce4cec025803100c22b54a67835720c202b2030c35900d500c603388d30cb60c7c99d80b3048e0184796806d0061018605882b7019e0054123865b0d7616c47aa80ed029a0cac64784470c8a197c347889d1136514c8bf947f00c1019e32d806702d2012c03f406783f2033c00a8a5501da05349eb888310fe227408d80bd1ef2019c32f80b1119e1a3c16280b48237295400a86c3048e1aecb6188ad05e618a46c6407f8236196c123831f216a47dc03f411b83f2005435d85b11eaa03b41958f93009101fe32d8169048e0c7c796807f00da0b42089c613001504467f68eaf023208c474b40ff89ba02da07dc0df23a5005600a8bbc81eb00540a9407b802a01ea031c01500c5004600a801081db00545e040df802a5bf206cc0152e05033e00a91e0819b0054a4340c7802a5aaa062c0151955030e00a8cc2817f00544cf40b7802a2e9205ac015189502c600a8b8a815f00545b440a1802a2d52046c015167d020e00a8b9881030054666407d802a3382030c015196d012600a8bc48083005457e4035802a2b1a014d2a50195009629d81c6802b00540148025197202ba014c0150052012437280350c52015403082d3040200a402081a7071e5cc2030c049005201543728629006a080417b822480ab3fc410d92d52d7500d6123865b0052051c02486e519c618a40b4804b2a2a22e43e980352c0e015448c80b7027d01560fc824704a20adc1638275046a076c1bd8d91218900d6372804919c60094314865b00520c8409682f3177623940508bd7225e4c8481c4029804a00d459d8bbf0052023201ac035026a07e402a8049004a2eec59d806124fa0adc5a894e12e0100d602a8049004a005401a8bbb16762efc388927d16a100d602a80cb004a2b0c59d808d002a2e540158bbf006a034203bc0ab029d01be16082c5160d01863078211257a25aa02bc53b033901260248055804a005457c8f61177d0126012801500aa268432f80490e22015c4bb8a0123d62efa02bc5b1233e005402a89a10ce201241a584410e220c7c01280d900c20c4ca1686bd0d6e0b746318a1903ce020462b8144809301544d086710b620c7c1238057248600947538015233e30fcaf3804b0092023460080c517d501268cf85b1187e579c12389a106963cb418f865b00da5c047e6804903d2013c63e806f0a4206f42ee898080db0c7c63d8c6d00d704e418b4057808200c202ac025002a036402a806b005604a445d887700da22c48bf815d0ae612cc45c87691166217430f805700ee032c6548433014a0a5c32f923d1862331c4cb8ae480ef467c0fb927680db009400a80d900aa01ac015812911721da48cf8a0124ee187c02b81f680d7005402a83230cb601ac0f0806d004a2efc32d832303c201dc2a380d080ef00945d0406d804a3a9c036807711a2187c37388bb10ee01f419f943f17d501f6012943f183d01de012861f185e3b3a036c025194e558466e406b802a009465c806b0c3e53bc81b406b804a3a9c065865b0b6201ac03680770a9a187c373923d1166197c42e80be80ef00943608c2715c25bb44d3406d819601ac0128055002a03bc500811100aa03bc065806b004a3a9c00a865b0b62138c036861f169e2494373406d8cb60cfc036406b804a3a9c02a865b0b621b045e78beb17ea193c90a84e3052a249456580ef17f5015600a805500d600940588077153a03340128ea70196196c2d880fb0c8208dc21991a70bee17fc37388b30fee2174654807d0a9a030c5fa407d917a20540128c31189e4cac60040778b623fc492f867101f501b601280cb00ee2804089812909c601b202ac06b002a009406c86e500fa06243ac83270106015405c919f0cb6020461b80b51d3e3d0416880cf018d01f60658025153a02345e78c0115965d2c5fa406ba33e009406c85b100d60d249cc807d24ed01ae00a8025153a01ac066c65f23020094627861f29de1f6a061cb5f22ea309a03bc0251e2a3002035c01501861ad401286c100ee02340358bcf18022fac327819080ef16c432d8641088e03ec03b8241002a467c37281c9129e1d62061c5b10cb6190422380fb1fe201dc1209719002a0d740128a9d233e03642fa85fd06ca17fc20e8ea70dce22f440a80c30a6a033461b85a10a46074c52482e0819b4a4403540c380ee1b943ac81c92136099c09a407784da0c9c09a406f863e0d2c123819680db22ec43b88b122fe22cc42e80250196280428984331ace197c4f38cdd287e329a02ac5b100de029c12085d480a3141c02840359fb222ec43b88b310ba202c9b240318cb6064c14140258c22030c036852500ee061c01280150cb605a401a8055019a311494b88b310ba00c402580ed019610cc25a854d188500c60368055006a03345ea801500610336326806d0a4a01dc00a865b02d2015460c8bed0da21b9c45e8815019a4cac61040cd97da1b44025811b0195030e0368077006a005402a8b5d17d2326c3089297112e198445e865f192e20544d0932b183501b62928077002a196c0b486c10ca601b402580cb0e1a06a430880c280db06a403686110e1e194c36080c3a53e04aa036c035002a) (q (ReplayFast.packedGroup 6 0x10c0188321005200cc01e8a05127602e4076800d009a0c540de8043224a01f42839126809b02e4076870d0062010c0b486bd05aa1aec631804d00fe0efc4af8015019a16b406287ce807b010c0b4832102c600f405483670146013c014814705fa0e140b58391062a2ad435d86410cde12c410c807d1ed2438c8848fc722d6032414992ce807b00c4190843d088a127c253893b070a056cab680508067010c051832102d202240bd8a05008605a4b5f803c8053010c096802900e2026c04e809f22d201ec0d98c8880530c840968163005202b402780e301861af409a8315063200cc15693b081870c840968031019605342c78145127502b60d98321025a010c054813f02b2032a014c321025a058c02180a30052050c03d814d09623322051c32104960c6418b86bb2e1900a609680e30642013c0518a0518ea318c019831921ae00a2051c7590113071405640438642070c05180c3026604b4027816301c603bc0a281432c7a01c4044956d09aa141c02140ef825a04cc190807b029a1ce4b3440e3827a05040a640c3806203343868031014603b400a85ad19c603ea060c0310075028e018801f007502260ad80330e7200a203dc133025a053a02fc05f19c618a417b807a80bf03bca4080bc801f003c02d8069037d016e02e80d2803709cc069400f81c2017c0778757039614f41928d1f0b4a4bd40d9800f08ee0224b59801b00b601a437f833d1ea240ba02dc7570a7a072c02f85a501c2347c07781b308ee5acc192936902f6016cab492e101a63abc051801480b71d5c29e81cb0b4a03bc0d984772d66016a051c0e10232045409b85bd1e55017e07081cb0a7a0c940bd80c301824b8405180d280b703bc3ab805b0c5e4eac06f940700bd030619281cb1a3e14f43ab800f00d214f406081cb130a2f84077875706f61bfc37b8201205e4b540c582b103821ae40fa94968187038406081cb0a7a0c940bd80ef0eae17641cd92e1059a0a941548da50dfe1bdc03485b3275e080408880930dfe16140b6906f02de41a202fc05f20cd030668f92010a7a072c192817b034a03bc06084cf0112006408583a88183347c90087570a7a072c52e84d308ee06ca007c39f02c609ec00740bf8a8e0ce410640818c1a18545fe407d818601f42a180808047036400a4013817a010401180a51d6a008c195801300920ce404640138026504a052c70b0e1a04c402440738092197c33080ed028a0292033c80d25760102011c0d1006a019c05e80e30142008c03980c1008101ce05f870b0e1a012406d811f028a196409c80730d72533c3204023806a03440dc80bd008202c40118f1680cf03441b380bd0082047407a870d0586047c05880630982019c0458cee823f036c0a2814e81eb02f4020803501a206e405a94ec81c700d406881b9017a010405a870f1d5a1c4c40687bd01c6585c02440e38e1e0bf406881b9016a00fc058836f058650cc17f8f16817b00d405a80310096028406780b101c602bc756880d01ea1c3cb0592810262047c05e40f595a20342071c0cf016200c4050870f016a038c80e8ead0fde21c4058804b0026059c025808d0ea2248c07a416782625c7406840f581da012c3a88031014209543a340e380961d440678031014200d408f80f502e61c8c009817501da27dc05f804b011a00c4050803700260c8c3a8816707360cacb3d80e30ff105d66ed955b03f615420b9c04b0ea2063207ac03101421c3c05a88c3240a03d2067c03101421c3c0258035016a230c90280cf0ea206b406d80830026047c9ea85410e8e02341958038819f00c405080b5019e00d4756880d01a22b4405740cf809600c4050870f006a02d4098802b023e02bc06787128017101c005416f8812002a0aec40d0015054e262800a819714b4065414f8a5e032a0a6c5310195051622180ca8287111c06541398272032a0a0c449019504fe2aa80ca826704cc065413d89ce032a09ac4e9019504b629c80ca825714d4065403d863a00f2043c323010d04a632695a88237185444240858c9a309203fc5b703d901ae0ef8adc80731c3c9ce4031809601ac01880cb14aa03b401c801480d7012c01880cb0e1a29540768b2b002a5204042403981b20a42018c0390e2200c2025c12b009600d432d9481009202d408d812900d602840c880af0646078403f412b816a01243859481106a2274445801501da053436985ad0cc21f2440c82030d1d04a605a80492902046c09a871101425ba4046404b816a012438594810236012c09a8443052e12cc92b9416809702c408d80bf0096028432d948100921c2c05a88ad106e20d440680150252197c33080ed1ace10cc06c891f08b6034434380ef257202ba094c11b017e012c0508049290204b405a8128823704f4065804929021c2c05a88c3240a196c08d866101da04ac6b3413d8cbe046e0658049290202d408d41358092197c33095ed01d904b607780d1098201247b980b680d74dec18f804929021c2c05a865b006220d40f088d500d602ba095c433298a02da094c191015d046e4a280b680ff01fc06840cf8ffe02f67ff808c816b193400a403f816a03b400a80a10e1e00fa05ac251019a028438785b106c617fca4080df00c901b6050870f118648148bf865900da032c2a2886d1ac200d2036c06d01da4f1c05b406dabda) (ReplayFast.packedGroup 6 0x321a015c00100b601a4012806b01a200ec59940258002016c01287550dbe53a401b80d300d2034400284c1005617fc21380308057000402d802500d2034400f802b0402130426e80d30012001474980350836447cb67821d0076561c2a093a106f640ba01ac001004a016c03480d1098200d201dc001167602045514035800200d436f875529d200dc06988e701ce52ccb9593a7230a3d442da40358002016c3aa86df29d2002401b80d3000a1084489960301cd00ae012801180222e52012c001003e016c03480d1004a2bc45cd8547287e21d43b4828f0c2a2e52012c001003e137402d806900122c6c06980d10982003c1d0880b10e250fc2a381710249003e5df8b3b0a8e561a006c001003e137402d806901a60344012800f001a2b22014c001003e016c03480d117361c2c2a38c7115a50096000801f00b6034c03480d11666003c5584011800225fc00f805b01a601a40688009000a1d5436f8037002253a459986ff098203f430a8f85142a048c757838b0201007e5c780091702007c1e48ba0803f000402d806901a200245c084c10c9e2e3c06980050052007c2108a15021e2e8430a90811eee21c408b9722803f0004002805b01a601a4068800917021304014801f0bae1b8401584171982059448981d7174251640868e610c2a0774012402b8002001402d806901a200245c084c10052451c30a8ba08053000421284272be5007e0008ba30c1a016c03480d100122e042608005166a054400f83c31e6e2d2c1dd8ba6803f42c4210909e801300045508009003e0004069806901a22e845ca8ac300762cea00fc035001200a46388ba1172a2be45df80930ca21c2c16090ab003e4302014c00917422efc01580d102a600a43d095d71ee500d60008005000e1412014cba1158603ac5a8400f836a008402c8b408013000400780d301e201a406880050c9a00d40148615007a06d40728d031d763c0408d915723b6107c21284271dee3bd477d859315e6397c5ef800901b630e41729021174d00f600085d700d2034455e8ac5278e2b2479b80f7156100ee0da80588053000400286ff00d2034407880d30c2a00a455e8ab109ba00ec2a0967723f221544398e0b0aed00ee00080d3000a1bfc078803b035e3abc0008abd000a1bfc37b806901a20434087947d2b1250b40538ac90242151c648403b8002001437f86f700760434087958925ae50b405381211fd900ee00080d3157a2ac407e80050dfe01a4068947b1f12014c2a393a1159100a60728028806b1854000800f01a62e3c55d8035166603f400286f700d203440da875500762e6ca74947b2042073a01dc00101a62e3c55d806901a206d432686c317ed00d60008b8f01a601a406885d7172e00446e18b9a802300042eb8b9701ba2cca007c11300020014282853b006a001c007810700222e6a01acbdf00010046385864d0d86574c57891d30b560042007c001000a1414000853b001e001c32c89c300ae00d449595d323a100d632684f5010a212cb5295d48067364c1088108806300049ae8f650dfe045c7c24029800215bc07880050dfe185401480d3036a3b241c6915725ae490c03a4029804a06d406940258002001437f8ec9071a3b62011c0d1000217fc30a8e93177e2d945d080bf1675005613f97328017444400591148027029c91840118e160192006c5470361000600680490e16020c05a80b7000200d42c980d28003004c1928083016e13740068049290202d487788490002003c3ab8025004613ca000d481002a003402480b521de215405b86d50106137405080d10022151c00095af0061007e007803c802b02dc00680490e16020c00980b5003e003c855400d8082020ca408013016a00a43a8801501420c7400680b7006a01340688105007500560198014803f012405b86d50e16020ca4080b501a2003441a8547112600d446a872f003e041403940418096004c01481ad290214fc067403b81b6071a018d0ab0e160122009c083006200d405786c5006202d405e8013008215041618043009e02dc26e803b00a2541405280e901a1014601886c5017a019a027c6c50026150405a80490e16541446a944b0119010e36280310026150405a80b7008627e40684043814a42aa01dc1b901a205244b881308073051432c811f029a1ae42114031806200340504031815e023419694810e1e02d44618039250204748ba82370062012c0148f41123206bc1424031815e0234a40870f065a3ad402040018eca0002014c0310e1e02c404180ff005100c601880a1016200ec07c93070082013c00684d5003e022c01a806319ea01840638264806300c4050403f9f9a07944ea403d82a60342019c03300760bf402486c3016a00f4068806d010500f6387805f0b621b0c02080b501be495c032403380820bf401f40298106540c00a401f81660342008c04901a22fdc05b400d818200340198015016e036404180b123d2202c43880d1271a1304076801f2a420122006c033006200f429f81a70cb21d44014800d023a01f4062851510be1f4400880b7011a012492b80df2b663164160808e806700c401d80330cb2014429e81cb00620c846d2830d140a010a028c0310066072c03b82cd05ee2c8a027c03b009b007c02f40438a7a072c836403d80620102019c1b3018100a60998028801b))) (q (ReplayFast.packedGroup 6 0x1c64006800713025cc403f82752c6d001e38d87171fe200fc1529299000d003601e8201231a0254823400580120004282800100060144021803b001a004403f8013000a034a009cccb01a5004638d871713023fc401f801b03760014805808900210036006804080232604872822d2486417a006c0030002034c002805d00863a940084003801e0004068800300220104069804b004603dc9af80550061000e000801d01a200340098003172d004e9c48a8e801b00345d18b350007000406880150422007c001802100260872006c001003a034400680d309ba359499f400d8002003c00e80d101a606ec99f887110f6202c40a91e9246a4aec1df80e115ce26cc47f8069001a23c42608b30803b00040688541003a007e00f8023811e01240108002803f003c01180d30376007c5e18ba701ee27c402a8b56803f0084031806500060cac32f82c5003e0092011c0d303762d04031806516760cac32f82c5003f0dc4094401d8a8e00445d18b35002b084419c80150005006e100816d010a411a00ad2d5285e50ac2f5400f8002013400d400b80021414004400180020354004805b00b90026022800900c2003c6388015099e2c6c2ff84b300161c2ca0b801d0072003c259801500161c2c330806f1ad243043288b26803b005401e400f8072002c004801f001e007200fc015040200f4048808b208d003e02b85410a9a003a00ec015040200f4005801d003e411cb548f5700e1007600a803d00164b1c037904703fa2bea00ac023003a0054054807d0216009ea168e94802b009c00e92e1004600e4033810d021e00bc06b80a700f60ffc522867b00064c3c00a8074804f4dcc00ec023003a00a47a4401d8012007403680230006015c03580370d6e3d540138efd118e3a52013c06700e64c3a00ec0390046019c019803507fe00bc00e800900ae00dc35b8c3f01e63bf4aa580732e923a540938026806b00cc00584ad197900ce01980231e9100ce0118039008e01ec03e8c5b2e921adc01a402780fa01ec01180030072002c0338c5b004e5d2435e86b7006e1c5c38c8057010215ac0ca8ef3011a00ca023c067220e240c03a402380463fc4027805900a200dc02389d480b3086caef9718809f01ec03e908480473fc41718051006e1c5c38d81d9007d002e02280670046002c036803d00f6020c883804f18a601d2027c023008a002ca17806d00fa016448140458012015c030803700a218aa011c0230073014401ac03700ae0022011c067004600d416290e08047008c870803904360acc0339719010d00e610e802380ce000c1088b40802b000c04b85cf1bf1002e021805e8013002402f8043002a008cba1800d025e002c7a4932920b9008e004805f008601f403c800d02de3cec011401580da002402f85e11e9100260338009224e004c04c804f2bba019c009912528ae2c4c06d8038801300245d1806706760342004c015225200246ee806d1e91002689580451206198403380090cb6019c10f809b006e1acc321409b8e36087c00483eb27fe00fa022c04500b201f425095dc80b30ffc61f9612802b026c00a912b0b92172c88a875f000500562ff80590e2e040c03395df002a599a04dc5ff00b21c5c0818067015601f410e90e100061a142e6912b002a445204cc01321a1008e0ae9110800b00140114095800a2c0a003c00513a50006003800080df00140374093800a0582047c00502a902360028094811700145804089800a5232043c005029502160028a6a81070014aec4081800a2c7203fc0051ff101f60028ffc80f700149604079800a5ca203bd47d000101d60028a9880e7001411d4071800a2baa036c005264101aeb38800080d300149ed4067a36a0002032d4e70001018ea5c800080c31c24000405f8e0e000202dc501000101668db800080af1d4c00040538de20002028c6e10001013e00282d0809b00140ea404b800a2d9a024c00516d5010e312800080830014596403d800a0b4a01dc703000100de3828000806b00146284031800a2d0a015c00505e100a600293c2804b41ac59d40219e6e000200fc005200500460028b5e801f04ac2cf400d81a600140089005001a52347fc800f21bd004608c8f6525363bea007d517045a490c82d400d80024484280805c80130014100817102960b4c826400580220004006800900b6034c03480d116fe007c0078b8d00422ae419285a70a8e137400286ff166203f49af958723f2211c5a3849110a621541a083431016217443980bb0132497490b812d246a15dc9ac8683026604ec7944011800200240068b7f003e016c069806901a2003c5c685a70bae2b62007c001003e00240068b7f09ba016c069806901a22cc400791f910a621544058873246a04642bb400f8002003c02d80d3003e00240068b3101fa1d5436f94e9006e01a406880050a8215c49d08f3128f60dec3458f2e801f0004004800d00b61b7c03480d116621d5400f8b7f09ba1b1406980052b0e15042a193a12a660cac5a393390e1e1fb43f7880b0d522ae4b2c8078801b004400080250cb6007c02d80d300d203443aa84c100521374007800d1682055c03c400f8002007c01484dd00b601a406884c101a6151ca1f887110160e8400740118022000402d80d300d20344260802b0dbe00944e18087003e1374ac385411826) (q (ReplayFast.packedGroup 2 0x35c0018005002e0862002c001021e043403d80268007000408680d700125624001805302be16c4000810d005e0064016810f014e002403b80030e36024c02993730152035c10c867b030205e403a8c6080070004087810d00760144053802d043201ec4c040018002003c0018051000a002c021803b0e36) (ReplayFast.packedGroup 0 0x1580012b12043c08680a7005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36589 : (runProg 6 (evenMask 217) (s36589,get4 s36589 0) p36589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,(R Z7446 u28 28),(R u1 Z4 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4524,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1818,(R (R Z5498 u91 91) u114 114),Z1818,Z1818⟩,⟨(R u56 Z2667 56),Z6919,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z292,Z3778,Z7582,Z292⟩,⟨Z1123,(R (R (R Z4794 u26 26) u76 76) u90 90),Z1123,Z1123⟩,⟨Z1973,Z5685,Z1973,Z1973⟩,⟨(R u56 Z2882 56),Z7024,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4020 u76 76),(R Z7734 u28 28),(R Z514 u3 3)⟩,⟨(R Z1469 u30 30),(R Z5238 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,(R Z6130 u28 28),Z2285,Z2285⟩,⟨Z3118,(R Z7135 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z704,(R (R (R Z4278 u26 26) u90 90) u107 107),Z704,Z704⟩,⟨Z1640,(R (R (R Z5364 u26 26) u90 90) u107 107),Z1640,Z1640⟩,⟨Z2482,(R Z6550 u28 28),Z2482,Z2482⟩,⟨Z3376,Z7282,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7481,(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R (R Z4568 u106 106) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1855,Z5541,Z1855,Z1855⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6935,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3829,Z7612,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z4843 u76 76) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5732 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2944 57),(R Z7049 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z620,Z4071,(R (R Z7759 u28 28) u44 44),Z620⟩,⟨(R u126 Z1536 126),(R Z5280 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2330,Z6273,Z2330,Z2330⟩,⟨(R u126 Z3206 126),Z7175,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4310 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z1659,Z1659⟩,⟨Z2502,Z6633,Z2502,Z2502⟩,⟨Z3428,(R Z7316 u44 44),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,Z7503,(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),Z4624,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z5597,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6973,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R Z7646 u28 28),(R u7 Z344 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4945 u26 26) u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2044 56),(R Z5797 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7075,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,(R (R Z4192 u26 26) u90 90),Z7801,Z649⟩,⟨Z1571,(R (R (R Z5326 u26 26) u90 90) u91 91),Z1571,Z1571⟩,⟨Z2401,Z6398,Z2401,Z2401⟩,⟨Z3257,(R Z7205 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z782,Z4371,Z782,Z782⟩,⟨Z1720,(R (R Z5410 u26 26) u90 90),Z1720,Z1720⟩,⟨Z2582,(R Z6698 u44 44),Z2582,Z2582⟩,⟨Z3470,Z7350,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z194,Z3738,Z7533,Z194⟩,⟨(R Z1100 u30 30),(R Z4740 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1950 u46 46),Z5662,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2830 56),(R Z6996 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z440,(R Z3976 u76 76),(R (R Z7693 u28 28) u44 44),Z440⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5023 u107 107) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2091 57),Z5852,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7101,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R Z4232 u114 114),(R Z7844 u44 44),Z683⟩,⟨Z1603,(R (R Z5344 u26 26) u90 90),Z1603,Z1603⟩,⟨Z2443,Z6443,Z2443,Z2443⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z828 1),Z4427,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1766,(R (R Z5445 u91 91) u107 107),Z1766,Z1766⟩,⟨Z2646,Z6895,Z2646,Z2646⟩,⟨Z3527,Z7391,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7450 u28 28),(R u1 Z12 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4532 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1825 4),Z5509,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 Z2671 56),Z6923,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3784,(R Z7589 u28 28),(R Z296 u72 72)⟩,⟨Z1127,(R (R Z4800 u76 76) u91 91),Z1127,Z1127⟩,⟨Z1977,Z5691,Z1977,Z1977⟩,⟨(R u56 Z2890 56),Z7030,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4028 u76 76) u114 114),(R Z7738 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1475,Z5245,Z1475,Z1475⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6146,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3123,Z7145,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4283 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R (R Z5368 u26 26) u90 90),Z1644,Z1644⟩,⟨Z2487,(R Z6559 u28 28),Z2487,Z2487⟩,⟨Z3384,Z7290,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7485 u44 44),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R Z4591 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1866 u68 68),(R Z5560 u114 114),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6940,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R Z7619 u44 44),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z4877 u76 76) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z626,Z4079,(R (R Z7764 u28 28) u44 44),Z626⟩,⟨(R Z1547 u90 90),(R Z5301 u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2339,Z6325,Z2339,Z2339⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7186,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4319 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z5390 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2506,Z6646,Z2506,Z2506⟩,⟨Z3441,Z7332,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z7513,(R u65 Z67 65)⟩,⟨(R u117 Z1062 117),Z4648,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R Z5624 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6979,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,Z7657,(R u1 Z398 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z4951 u26 26) u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2057,(R Z5809 u107 107),Z2057,Z2057⟩,⟨Z3018,Z7080,Z3018,Z3018⟩⟩,⟨⟨Z653,Z4200,(R Z7812 u44 44),Z653⟩,⟨Z1578,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1578,Z1578⟩,⟨Z2408,(R Z6410 u28 28),Z2408,Z2408⟩,⟨(R Z3261 u125 125),Z7216,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z794,(R Z4383 u106 106),Z794,Z794⟩,⟨Z1729,(R (R Z5421 u91 91) u106 106),Z1729,Z1729⟩,⟨Z2619,Z6710,Z2619,Z2619⟩,⟨Z3500,Z7364,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,Z7550,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R (R Z4768 u26 26) u76 76) u90 90),Z1105,Z1105⟩,⟨Z1956,(R (R Z5666 u106 106) u114 114),Z1956,Z1956⟩,⟨Z2842,Z7002,Z2842,Z2842⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z3988 u26 26) u76 76) u90 90),Z7699,(R Z461 u26 26)⟩,⟨(R Z1363 u28 28),(R (R Z5194 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7112,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z689,(R (R (R Z4255 u26 26) u90 90) u91 91),(R Z7849 u44 44),Z689⟩,⟨Z1614,(R (R Z5350 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2451,(R Z6493 u28 28),Z2451,Z2451⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4443,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u3 3),(R (R Z5454 u91 91) u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2651,Z6899,Z2651,Z2651⟩,⟨Z3533,Z7405,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,(R Z7464 u44 44),(R u1 Z17 1)⟩,⟨(R u20 Z926 20),(R (R Z4554 u106 106) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u4 Z1837 4),(R Z5522 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2677 56),Z6927,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3820,(R (R Z7593 u28 28) u44 44),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z4805 u76 76) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z5697 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7036,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4048 u76 76),(R (R Z7744 u28 28) u44 44),(R (R Z545 u91 91) u107 107)⟩,⟨Z1490,Z5251,Z1490,Z1490⟩,⟨Z2310,(R Z6195 u28 28),Z2310,Z2310⟩,⟨(R u62 Z3181 62),Z7158,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4288 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1651,Z1651⟩,⟨Z2491,(R Z6567 u28 28),Z2491,Z2491⟩,⟨Z3390,(R Z7297 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4599 u107 107) u114 114),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1870 u68 68),(R Z5576 u114 114),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u117 Z2746 117),(R Z6955 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z336 7),Z3858,Z7625,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4937 u26 26) u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R (R Z5774 u106 106) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z7061,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z632,(R Z4088 u107 107),Z7770,Z632⟩,⟨Z1556,(R (R (R Z5316 u26 26) u90 90) u91 91),Z1556,Z1556⟩,⟨(R Z2346 u125 125),Z6343,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3233 u64 64),(R Z7192 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z762,(R (R Z4336 u91 91) u107 107),Z762,Z762⟩,⟨(R u65 Z1695 65),(R (R Z5396 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3447,Z7337,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z7521,(R u65 Z71 65)⟩,⟨Z1076,Z4668,Z1076,Z1076⟩,⟨Z1928,Z5646,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6986,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R Z7674 u44 44),(R u65 Z421 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z4993 u107 107),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2078 u72 72),Z5818,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3022 57),Z7086,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4215 u106 106),Z7820,(R Z674 u46 46)⟩,⟨Z1583,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1583,Z1583⟩,⟨Z2423,Z6422,Z2423,Z2423⟩,⟨(R u126 Z3294 126),Z7224,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z808 u72 72),Z4391,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1739,(R Z5426 u91 91),Z1739,Z1739⟩,⟨Z2634,Z6887,Z2634,Z2634⟩,⟨Z3510,Z7381,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R Z7561 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R (R Z4786 u26 26) u76 76) u90 90),Z1112,Z1112⟩,⟨Z1962,(R Z5672 u107 107),Z1962,Z1962⟩,⟨(R u117 Z2864 117),Z7010,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z3998 u76 76),(R Z7719 u44 44),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5198 u26 26) u90 90) u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6062 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3103,Z7126,Z3103,Z3103⟩⟩,⟨⟨Z693,(R (R Z4260 u26 26) u90 90),Z693,Z693⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6506,Z2463,Z2463⟩,⟨Z3351,(R Z7261 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z853 65),(R Z4474 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,(R (R Z5472 u91 91) u106 106),Z1792,Z1792⟩,⟨Z2658,(R Z6907 u28 28),Z2658,Z2658⟩,⟨Z3577,Z7417,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7475 u44 44),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z4560 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1847,Z5531,Z1847,Z1847⟩,⟨(R u20 Z2681 20),Z6931,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3825,Z7599,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1143 7),(R Z4825 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z5715 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7040,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4060 u26 26) u90 90),(R Z7752 u28 28),(R u4 Z557 4)⟩,⟨(R Z1498 u125 125),Z5261,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2320 u46 46),(R Z6219 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3202 126),(R Z7163 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4295 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1655,Z1655⟩,⟨Z2498,Z6611,Z2498,Z2498⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3677,(R Z7497 u44 44),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1044,(R Z4614 u107 107),Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R Z5589 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z6965,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3862,Z7630,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u20 Z1187 20),(R (R Z4941 u26 26) u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2035,(R (R Z5790 u107 107) u114 114),Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z7070,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4100 u114 114),Z7786,Z641⟩,⟨Z1560,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1560,Z1560⟩,⟨(R u126 Z2384 126),Z6378,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3247,(R Z7198 u44 44),Z3247,Z3247⟩⟩,⟨⟨Z774,(R (R Z4348 u91 91) u114 114),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5402 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6685,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3455,Z7342,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3724,(R Z7525 u28 28),(R u20 (R u4 Z155 4) 20)⟩,⟨Z1088,(R Z4691 u114 114),Z1088,Z1088⟩,⟨Z1940,Z5656,Z1940,Z1940⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6990,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z3884,(R Z7689 u28 28),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z5006 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5831,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u57 Z3032 57),Z7093,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,Z4223,Z7826,Z679⟩,⟨Z1595,(R (R Z5340 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2431,(R Z6435 u44 44),Z2431,Z2431⟩,⟨(R Z3315 u120 120),(R Z7238 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4400 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5438 u91 91),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2642,(R Z6891 u28 28),Z2642,Z2642⟩,⟨Z3519,Z7386,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z269,Z3763,Z7566,Z269⟩,⟨Z1116,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z1116,Z1116⟩,⟨Z1968,(R Z5679 u107 107),Z1968,Z1968⟩,⟨Z2869,Z7020,Z2869,Z2869⟩⟩,⟨⟨Z497,(R (R Z4010 u76 76) u106 106),(R Z7728 u44 44),Z497⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5202 u26 26) u90 90) u114 114),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2207,Z6097,Z2207,Z2207⟩,⟨Z3114,(R Z7131 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z700,(R (R Z4271 u26 26) u90 90),Z700,Z700⟩,⟨Z1635,(R (R Z5358 u26 26) u90 90),Z1635,Z1635⟩,⟨(R (R Z2478 u46 46) u64 64),Z6530,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z4518 u107 107),Z864,Z864⟩,⟨Z1814,(R (R Z5482 u91 91) u114 114),Z1814,Z1814⟩,⟨Z2663,Z6912,Z2663,Z2663⟩,⟨Z3593,Z7439,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R Z7447 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4527,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1819,(R Z5501 u91 91),Z1819,Z1819⟩,⟨Z2668,Z6920,Z2668,Z2668⟩⟩,⟨⟨Z293,Z3780,(R Z7584 u44 44),Z293⟩,⟨Z1124,(R (R (R Z4797 u26 26) u76 76) u90 90),Z1124,Z1124⟩,⟨Z1974,Z5686,Z1974,Z1974⟩,⟨(R u56 Z2884 56),Z7025,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4022 u76 76),(R Z7735 u28 28),(R Z515 u3 3)⟩,⟨(R Z1470 u30 30),Z5240,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6131 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3119,(R Z7136 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z705,(R (R (R Z4279 u26 26) u90 90) u107 107),Z705,Z705⟩,⟨Z1641,(R (R Z5365 u26 26) u90 90),Z1641,Z1641⟩,⟨Z2484,(R Z6551 u28 28),Z2484,Z2484⟩,⟨Z3378,(R Z7283 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7482,(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4570 u106 106),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1856,(R Z5543 u106 106),Z1856,Z1856⟩,⟨(R u20 Z2686 20),Z6937,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z328 71),Z3830,(R Z7614 u44 44),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4847 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z5738 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7051,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4074,(R Z7760 u28 28),Z621⟩,⟨(R u126 Z1541 126),Z5291,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6286,Z2332,Z2332⟩,⟨(R u126 Z3207 126),Z7180,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4311 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,Z6634,Z2503,Z2503⟩,⟨Z3430,Z7320,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z7506,(R u1 Z42 1)⟩,⟨Z1054,(R Z4627 u114 114),Z1054,Z1054⟩,⟨(R u117 Z1905 117),(R Z5599 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6975,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z387,Z3873,(R Z7647 u28 28),Z387⟩,⟨(R u56 Z1197 56),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2046 56),(R Z5800 u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7076,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,(R Z4195 u91 91),Z7806,Z650⟩,⟨Z1572,(R (R Z5327 u26 26) u90 90),Z1572,Z1572⟩,⟨Z2402,Z6402,Z2402,Z2402⟩,⟨(R Z3258 u125 125),Z7209,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z783,Z4376,Z783,Z783⟩,⟨Z1723,(R (R Z5411 u26 26) u90 90),Z1723,Z1723⟩,⟨Z2585,(R Z6699 u44 44),Z2585,Z2585⟩,⟨Z3471,(R Z7356 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,(R Z7535 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4741 u76 76) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1951,(R (R Z5663 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u56 Z2832 56),(R Z6998 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z444,(R Z3983 u76 76),(R Z7694 u28 28),Z444⟩,⟨Z1355,(R Z5042 u114 114),Z1355,Z1355⟩,⟨(R u57 Z2095 57),(R Z5855 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),(R Z7103 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z684,Z4248,(R Z7845 u44 44),Z684⟩,⟨(R Z1604 u91 91),(R (R Z5345 u26 26) u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2448 u107 107),Z6446,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3326,(R Z7251 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z830 1),(R Z4435 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1770,(R Z5446 u91 91),Z1770,Z1770⟩,⟨Z2647,Z6896,Z2647,Z2647⟩,⟨Z3528,(R Z7392 u44 44),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R Z7451 u28 28),(R u1 Z13 1)⟩,⟨Z917,Z4546,Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z5515 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2672 56),Z6924,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3786,(R Z7590 u28 28),(R Z297 u72 72)⟩,⟨Z1128,(R (R Z4801 u76 76) u91 91),Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z5692,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2897 56),(R Z7033 u44 44),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4030 u76 76),(R Z7739 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1479,Z5246,Z1479,Z1479⟩,⟨(R (R Z2294 u76 76) u106 106),Z6149,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7146,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4284 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R (R Z5371 u26 26) u90 90),Z1646,Z1646⟩,⟨Z2488,(R Z6562 u28 28),Z2488,Z2488⟩,⟨Z3385,Z7293,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7488,(R u65 Z30 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z4592 u107 107),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R Z1867 u68 68),Z5561,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6941,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3837,Z7620,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z4889 u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z628,(R Z4084 u106 106),(R (R Z7765 u28 28) u44 44),Z628⟩,⟨Z1553,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6329,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3211,Z7188,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4331 u91 91) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6650,Z2507,Z2507⟩,⟨Z3443,(R Z7333 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z7517,(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),(R Z4650 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z5636,Z1919,Z1919⟩,⟨Z2772,Z6980,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z404 1),Z3877,(R Z7663 u44 44),(R u1 Z404 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4960 u91 91) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2058,(R Z5810 u107 107),Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z7082,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z654,Z4203,(R Z7813 u44 44),Z654⟩,⟨Z1579,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1579,Z1579⟩,⟨Z2412,(R Z6411 u28 28),Z2412,Z2412⟩,⟨(R Z3263 u125 125),(R Z7217 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z800,(R Z4384 u106 106),Z800,Z800⟩,⟨Z1732,(R Z5423 u91 91),Z1732,Z1732⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,⟨Z3501,Z7365,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,Z7552,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z4771 u76 76),Z1106,Z1106⟩,⟨Z1957,(R Z5667 u106 106),Z1957,Z1957⟩,⟨(R Z2851 u53 53),Z7003,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z462,(R (R Z3990 u76 76) u91 91),(R Z7701 u44 44),Z462⟩,⟨(R Z1364 u28 28),(R (R Z5195 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6050,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7118 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z690,(R (R (R Z4256 u26 26) u90 90) u91 91),(R Z7851 u44 44),Z690⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5351 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z6494 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3337,(R Z7255 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z847 65),(R Z4447 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u3 3),(R (R Z5458 u91 91) u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2652,Z6900,Z2652,Z2652⟩,⟨Z3572,(R Z7407 u44 44),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3618,Z7466,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R (R Z4555 u106 106) u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1839 u44 44),(R Z5523 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2678 56),(R Z6928 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3821,(R Z7594 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4807 u76 76) u91 91) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7037,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z547,Z4056,(R Z7749 u28 28),Z547⟩,⟨(R Z1495 u125 125),(R Z5252 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2316 u46 46),Z6209,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7159 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1652,Z1652⟩,⟨Z2493,Z6578,Z2493,Z2493⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7492,(R u65 Z34 65)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z4600 u107 107) u114 114),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6959,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,Z7626,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z4938 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R (R Z5777 u106 106) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7062,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z635,Z4091,Z7782,Z635⟩,⟨Z1557,(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106),Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z6350,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z3234 u64 64),Z7194,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z770,(R Z4342 u91 91),Z770,Z770⟩,⟨(R u65 Z1698 65),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6675 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3449,Z7338,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R Z7522 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z4671,Z1077,Z1077⟩,⟨Z1931,(R Z5653 u106 106),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z6987,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,Z7676,(R u65 Z422 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z4995,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5823 u114 114),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3029 57),Z7089,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4216 u106 106),Z7822,(R (R Z675 u30 30) u46 46)⟩,⟨Z1588,(R (R Z5335 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2425,Z6426,Z2425,Z2425⟩,⟨(R u126 Z3302 126),Z7225,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4392,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1751,(R Z5431 u91 91),Z1751,Z1751⟩,⟨Z2635,Z6888,Z2635,Z2635⟩,⟨Z3512,Z7383,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3760,(R Z7562 u44 44),Z247⟩,⟨Z1113,(R (R (R Z4787 u26 26) u76 76) u90 90),Z1113,Z1113⟩,⟨Z1963,(R Z5673 u107 107),Z1963,Z1963⟩,⟨(R u117 Z2865 117),Z7013,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z3999 u76 76),Z7721,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2161 u46 46),Z6081,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3104,(R Z7128 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z695,(R (R Z4262 u26 26) u90 90),Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5355 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6514,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R Z4478 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,(R (R Z5473 u91 91) u107 107),Z1794,Z1794⟩,⟨Z2660,Z6908,Z2660,Z2660⟩,⟨Z3579,(R Z7419 u44 44),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7476,(R u65 Z22 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4562 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1849,(R Z5532 u106 106),Z1849,Z1849⟩,⟨(R u20 Z2682 20),Z6932,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z324 71),Z3826,(R Z7601 u44 44),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z4826 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5716 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4063 u91 91),(R Z7753 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1499 u125 125),(R Z5262 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2321,Z6245,Z2321,Z2321⟩,⟨(R u126 Z3203 126),(R Z7167 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4306 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1656,Z1656⟩,⟨Z2499,(R Z6615 u44 44),Z2499,Z2499⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3689,Z7498,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1046 u53 53),(R Z4619 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,Z5591,Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z6968,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3863,Z7631,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2038 56),(R Z5791 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,Z4116,(R Z7791 u44 44),Z644⟩,⟨Z1564,(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z6382,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3254,Z7200,Z3254,Z3254⟩⟩,⟨⟨Z777,(R Z4350 u91 91),Z777,Z777⟩,⟨(R u65 Z1704 65),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,(R Z6691 u44 44),Z2570,Z2570⟩,⟨Z3456,(R Z7343 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3733,(R Z7526 u28 28),(R u20 (R u4 Z158 4) 20)⟩,⟨(R Z1097 u30 30),Z4704,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5657 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6991,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R Z7690 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R (R Z5012 u106 106) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,(R Z5841 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7096,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4224,(R Z7827 u44 44),Z680⟩,⟨(R Z1600 u91 91),(R (R Z5341 u26 26) u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2435,Z6438,Z2435,Z2435⟩,⟨Z3317,(R Z7244 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),Z4404,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5442 u91 91),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2643,Z6892,Z2643,Z2643⟩,⟨Z3521,(R Z7388 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z270,Z3764,(R Z7568 u28 28),Z270⟩,⟨Z1118,(R (R (R Z4791 u26 26) u76 76) u90 90),Z1118,Z1118⟩,⟨Z1969,Z5680,Z1969,Z1969⟩,⟨(R Z2876 u120 120),Z7021,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z499,(R (R Z4012 u76 76) u106 106),(R Z7729 u44 44),Z499⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5203 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2210 u44 44),Z6098,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3115,(R Z7132 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z701,(R (R (R Z4274 u26 26) u90 90) u106 106),Z701,Z701⟩,⟨Z1637,(R (R Z5361 u26 26) u90 90),Z1637,Z1637⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6538 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z868 20),(R Z4519 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1815 u107 107),(R (R Z5488 u91 91) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2664,Z6914,Z2664,Z2664⟩,⟨Z3594,(R Z7440 u44 44),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7448 u28 28),(R u1 Z6 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4528,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1821,(R Z5502 u91 91),Z1821,Z1821⟩,⟨Z2669,Z6921,Z2669,Z2669⟩⟩,⟨⟨(R Z294 u72 72),Z3782,Z7586,(R Z294 u72 72)⟩,⟨Z1125,(R (R (R Z4798 u26 26) u76 76) u90 90),Z1125,Z1125⟩,⟨Z1975,(R Z5687 u114 114),Z1975,Z1975⟩,⟨(R u56 Z2885 56),Z7026,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4024 u76 76),(R Z7736 u28 28),(R Z518 u3 3)⟩,⟨(R Z1471 u30 30),(R Z5241 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6139,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3120,Z7139,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R (R Z5366 u26 26) u90 90),Z1642,Z1642⟩,⟨Z2485,(R (R Z6554 u28 28) u44 44),Z2485,Z2485⟩,⟨Z3380,Z7285,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7483 u44 44),(R u65 Z27 65)⟩,⟨(R u20 Z974 20),(R Z4584 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1858,(R Z5550 u106 106),Z1858,Z1858⟩,⟨Z2700,Z6938,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z329 71),Z3831,Z7615,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z4853 u76 76) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z5741 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z623,Z4076,(R Z7761 u28 28),Z623⟩,⟨(R u126 Z1542 126),(R Z5292 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,Z6298,Z2334,Z2334⟩,⟨(R u126 Z3208 126),Z7182,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4315 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,(R Z6639 u44 44),Z2504,Z2504⟩,⟨Z3437,(R Z7322 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7508 u44 44),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),Z4644,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z5607,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6976,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R Z7650 u28 28),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4947 u26 26) u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2047 56),(R (R Z5802 u107 107) u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7077,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,(R Z4196 u91 91),(R Z7808 u44 44),Z651⟩,⟨Z1574,(R (R Z5328 u26 26) u90 90),Z1574,Z1574⟩,⟨Z2404,Z6406,Z2404,Z2404⟩,⟨(R Z3259 u125 125),(R Z7211 u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z787,Z4379,Z787,Z787⟩,⟨Z1724,(R (R Z5417 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2586,Z6702,Z2586,Z2586⟩,⟨Z3472,(R Z7357 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3741,(R Z7542 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4745 u76 76) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1953,(R Z5664 u106 106),Z1953,Z1953⟩,⟨(R u56 Z2833 56),(R Z6999 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z453,(R Z3984 u76 76),(R Z7695 u28 28),Z453⟩,⟨Z1358,(R Z5046 u114 114),Z1358,Z1358⟩,⟨(R u57 Z2099 57),(R Z5915 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z7104,Z3071,Z3071⟩⟩,⟨⟨Z686,Z4251,Z7847,Z686⟩,⟨(R Z1605 u91 91),(R (R (R Z5346 u26 26) u90 90) u114 114),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2449 u107 107),(R Z6455 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z840 65),Z4439,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5452 u91 91),Z1773,Z1773⟩,⟨Z2648,(R Z6897 u44 44),Z2648,Z2648⟩,⟨Z3530,Z7396,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7455,(R u1 Z15 1)⟩,⟨(R u20 Z919 20),Z4548,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u4 Z1831 4),Z5516,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6925,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z302 7),Z3787,(R Z7591 u28 28),(R u7 Z302 7)⟩,⟨Z1129,(R (R Z4802 u76 76) u91 91),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z5693 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7034,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4042 u76 76),(R Z7741 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7147,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4286 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R (R Z5372 u26 26) u90 90),Z1649,Z1649⟩,⟨Z2489,(R Z6563 u28 28),Z2489,Z2489⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7489,(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z4595 u107 107),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z1868 u68 68),Z5565,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6945,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3840,Z7621,(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1169 71),(R (R Z4892 u76 76) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5763 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z629,(R Z4086 u107 107),(R Z7766 u28 28),Z629⟩,⟨Z1554,(R (R (R Z5314 u26 26) u90 90) u91 91),Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z6331,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3231,Z7189,Z3231,Z3231⟩⟩,⟨⟨Z754,(R (R Z4334 u91 91) u107 107),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5392 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6653,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,Z7334,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7518 u44 44),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R Z4651 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5638 u114 114),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6981,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R Z7669 u44 44),(R u65 Z415 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z4979,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2061,(R Z5816 u107 107),Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,Z4211,(R Z7814 u44 44),Z657⟩,⟨Z1581,(R (R Z5332 u26 26) u90 90),Z1581,Z1581⟩,⟨Z2413,Z6414,Z2413,Z2413⟩,⟨(R u126 Z3291 126),Z7221,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4387 u107 107),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1734,(R Z5424 u91 91),Z1734,Z1734⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3503,Z7375,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R Z7557 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91),Z1107,Z1107⟩,⟨Z1959,(R Z5670 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2862 117),Z7004,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z3994 u76 76),(R Z7708 u44 44),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z5196 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7119,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z691,(R (R Z4258 u26 26) u90 90),Z7852,Z691⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5352 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6495 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3339,Z7258,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z4467,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u3 3),(R Z5463 u91 91),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2656,Z6901,Z2656,Z2656⟩,⟨Z3574,Z7409,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7472,(R u65 Z19 65)⟩,⟨Z956,(R (R Z4556 u106 106) u107 107),Z956,Z956⟩,⟨Z1845,Z5527,Z1845,Z1845⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6929,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R Z7595 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R Z4812 u76 76) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R (R Z5711 u106 106) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),Z7038,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4058 u26 26) u90 90),(R (R Z7750 u28 28) u44 44),(R u4 Z548 4)⟩,⟨(R Z1496 u125 125),Z5256,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2318 u46 46),Z6210,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3200 126),Z7160,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1653,Z1653⟩,⟨Z2495,Z6581,Z2495,Z2495⟩,⟨Z3413,Z7299,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7495,Z35⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4602 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1893,Z5587,Z1893,Z1893⟩,⟨(R u117 Z2749 117),(R Z6961 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z338 7),Z3860,(R Z7627 u44 44),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z4939 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2031,(R Z5781 u106 106),Z2031,Z2031⟩,⟨(R u121 Z2956 121),Z7068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z637,Z4095,(R Z7783 u44 44),Z637⟩,⟨Z1558,(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z6358,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3245,Z7196,Z3245,Z3245⟩⟩,⟨⟨Z771,(R Z4343 u91 91),Z771,Z771⟩,⟨(R u65 Z1700 65),(R (R Z5398 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6677,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3451,(R Z7339 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R Z7523 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4672,Z1079,Z1079⟩,⟨Z1936,(R Z5654 u107 107),Z1936,Z1936⟩,⟨(R u62 Z2790 62),(R Z6988 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R Z7682 u44 44),(R u65 Z424 65)⟩,⟨Z1235,(R Z4996 u114 114),Z1235,Z1235⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5826 u114 114),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3030 57),(R Z7091 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4219 u107 107),(R Z7823 u44 44),(R (R Z676 u30 30) u46 46)⟩,⟨Z1589,(R (R Z5338 u26 26) u90 90),Z1589,Z1589⟩,⟨Z2429,Z6430,Z2429,Z2429⟩,⟨(R u126 Z3303 126),Z7232,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4396,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5432 u91 91),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2638,Z6889,Z2638,Z2638⟩,⟨Z3515,(R Z7384 u44 44),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z267,Z3761,(R Z7563 u44 44),Z267⟩,⟨Z1114,(R (R (R Z4788 u26 26) u76 76) u90 90),Z1114,Z1114⟩,⟨Z1965,(R (R Z5674 u107 107) u114 114),Z1965,Z1965⟩,⟨(R u117 Z2866 117),Z7016,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4002 u76 76),(R Z7723 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5200 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6083,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3106,(R Z7129 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z696,(R (R Z4263 u26 26) u90 90),Z696,Z696⟩,⟨Z1633,(R (R Z5356 u26 26) u90 90),Z1633,Z1633⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6518 u44 44),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3353,(R Z7268 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z856 65),Z4506,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1797,Z1797⟩,⟨Z2661,Z6909,Z2661,Z2661⟩,⟨Z3589,Z7421,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7478,(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4564 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1850,Z5534,Z1850,Z1850⟩,⟨(R u56 Z2683 56),Z6933,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z325 71),Z3827,Z7606,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z4837 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R (R Z5719 u107 107) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z7047,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,Z4067,(R Z7754 u28 28),Z599⟩,⟨(R u126 Z1530 126),Z5266,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,(R Z6255 u28 28),Z2323,Z2323⟩,⟨(R u126 Z3204 126),Z7170,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4307 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1657,Z1657⟩,⟨Z2500,Z6622,Z2500,Z2500⟩,⟨Z3425,Z7309,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3690,Z7499,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1049 u53 53),(R Z4620 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z5592 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),Z6969,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),Z3864,Z7632,(R u7 Z342 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2041,(R Z5794 u107 107),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7073,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,Z4119,Z7798,Z646⟩,⟨Z1565,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1565,Z1565⟩,⟨(R u126 Z2390 126),Z6394,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3255,Z7203,Z3255,Z3255⟩⟩,⟨⟨Z779,(R Z4366 u91 91),Z779,Z779⟩,⟨Z1706,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1706,Z1706⟩,⟨Z2576,(R Z6694 u44 44),Z2576,Z2576⟩,⟨Z3458,Z7347,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3735,(R (R Z7527 u28 28) u44 44),(R u20 (R u4 Z161 4) 20)⟩,⟨(R Z1098 u30 30),Z4732,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),Z5658,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z2818 126),(R Z6992 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),Z3886,(R Z7691 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5013 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z5842 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z681,Z4227,Z7830,Z681⟩,⟨(R Z1601 u91 91),(R (R (R Z5342 u26 26) u90 90) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2437,Z6439,Z2437,Z2437⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z825 1),Z4416,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5443 u91 91),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2644,Z6893,Z2644,Z2644⟩,⟨Z3522,Z7389,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z290,Z3775,Z7572,Z290⟩,⟨Z1119,(R (R (R Z4792 u26 26) u76 76) u90 90),Z1119,Z1119⟩,⟨Z1971,(R Z5681 u114 114),Z1971,Z1971⟩,⟨(R u56 Z2879 56),Z7022,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z503,(R (R Z4014 u76 76) u107 107),Z7732,Z503⟩,⟨Z1447,(R (R Z5206 u26 26) u90 90),Z1447,Z1447⟩,⟨(R Z2212 u44 44),Z6099,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3116,(R (R Z7133 u28 28) u44 44),Z3116,Z3116⟩⟩,⟨⟨Z702,(R (R (R Z4275 u26 26) u90 90) u106 106),Z702,Z702⟩,⟨Z1638,(R (R Z5362 u26 26) u90 90),Z1638,Z1638⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6542 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3373,(R Z7279 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z877 20),(R Z4520 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),(R (R Z5494 u91 91) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6916,Z2665,Z2665⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R (R Z7449 u28 28) u44 44),(R u1 Z7 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4531 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1822 4),(R Z5508 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u20 Z2670 20),(R Z6922 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z295 u72 72),Z3783,(R Z7588 u28 28),(R Z295 u72 72)⟩,⟨Z1126,(R (R Z4799 u76 76) u91 91),Z1126,Z1126⟩,⟨Z1976,Z5688,Z1976,Z1976⟩,⟨(R u56 Z2888 56),Z7028,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4026 u76 76) u114 114),(R (R Z7737 u28 28) u44 44),(R Z519 u3 3)⟩,⟨(R Z1472 u30 30),Z5242,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6145,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3121,(R Z7141 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4282 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R (R (R Z5367 u26 26) u90 90) u114 114),Z1643,Z1643⟩,⟨Z2486,(R (R Z6555 u28 28) u44 44),Z2486,Z2486⟩,⟨Z3382,(R Z7287 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R Z7484 u44 44),(R u65 Z28 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4587 u106 106),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1861,(R (R Z5553 u107 107) u114 114),Z1861,Z1861⟩,⟨(R (R Z2713 u114 114) u120 120),Z6939,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z3833,Z7618,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5742 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4078,(R (R Z7763 u28 28) u44 44),Z625⟩,⟨(R u126 Z1546 126),(R Z5298 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,(R Z6310 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3209 126),Z7183,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4316 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1669 1),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2505,Z6641,Z2505,Z2505⟩,⟨Z3439,Z7326,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R Z7512 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),Z4647,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z5612 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6978 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,Z7654,(R u1 Z392 1)⟩,⟨Z1210,(R (R Z4950 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2052,(R (R Z5806 u107 107) u114 114),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7078 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,Z4199,Z7810,Z652⟩,⟨Z1577,(R (R Z5329 u26 26) u90 90),Z1577,Z1577⟩,⟨Z2407,(R Z6409 u28 28),Z2407,Z2407⟩,⟨(R Z3260 u125 125),Z7213,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z788,Z4380,Z788,Z788⟩,⟨Z1726,(R Z5419 u91 91),Z1726,Z1726⟩,⟨Z2613,Z6705,Z2613,Z2613⟩,⟨Z3475,(R Z7359 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3750,Z7544,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z4746 u76 76),Z1103,Z1103⟩,⟨Z1954,(R Z5665 u106 106),Z1954,Z1954⟩,⟨(R u56 Z2834 56),Z7001,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z455,(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7696 u28 28),Z455⟩,⟨(R Z1362 u28 28),(R (R (R Z5193 u26 26) u90 90) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2126 121),Z5947,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7105,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z687,(R (R (R Z4254 u26 26) u90 90) u91 91),Z7848,Z687⟩,⟨Z1606,(R (R Z5347 u26 26) u90 90),Z1606,Z1606⟩,⟨(R Z2450 u107 107),Z6470,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3333,(R (R Z7253 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),Z4442,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R Z5453 u91 91),Z1779,Z1779⟩,⟨Z2649,Z6898,Z2649,Z2649⟩,⟨Z3531,Z7398,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7461,(R u1 Z16 1)⟩,⟨(R u20 Z921 20),Z4551,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u4 Z1834 4),Z5521,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u20 Z2675 20),Z6926,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z304 7),Z3789,(R Z7592 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4803 u76 76) u91 91) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z5696 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7035,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4046 u76 76),(R Z7743 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1487,(R Z5249 u107 107),Z1487,Z1487⟩,⟨Z2306,(R Z6194 u28 28),Z2306,Z2306⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7152,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4287 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z1650,Z1650⟩,⟨Z2490,(R Z6566 u28 28),Z2490,Z2490⟩,⟨Z3388,Z7295,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7490,(R u65 Z32 65)⟩,⟨(R u20 Z983 20),(R Z4596 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1869 u68 68),(R Z5566 u114 114),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6953,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3854,(R Z7623 u44 44),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4921 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5766 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),Z7060,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z631,(R Z4087 u107 107),(R Z7768 u28 28),Z631⟩,⟨Z1555,(R (R (R Z5315 u26 26) u90 90) u91 91),Z1555,Z1555⟩,⟨(R Z2345 u125 125),(R Z6335 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3232 u64 64),Z7191,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4335 u91 91) u107 107),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z5395 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z6661,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3446,Z7336,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7520,(R u65 Z70 65)⟩,⟨Z1070,(R Z4652 u114 114),Z1070,Z1070⟩,⟨Z1925,(R Z5642 u114 114),Z1925,Z1925⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6982 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z3879,Z7673,(R u65 Z418 65)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z4992 u106 106),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2067,(R Z5817 u114 114),Z2067,Z2067⟩,⟨(R u57 Z3021 57),(R Z7085 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,Z4212,Z7815,Z663⟩,⟨Z1582,(R (R Z5333 u26 26) u90 90),Z1582,Z1582⟩,⟨Z2415,Z6418,Z2415,Z2415⟩,⟨(R u126 Z3293 126),(R Z7223 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4388 u107 107),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1735,(R (R Z5425 u91 91) u114 114),Z1735,Z1735⟩,⟨Z2632,Z6886,Z2632,Z2632⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,Z7559,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z4785 u26 26) u76 76) u90 90),Z1108,Z1108⟩,⟨Z1960,(R Z5671 u106 106),Z1960,Z1960⟩,⟨(R u117 Z2863 117),Z7006,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z3996 u76 76),Z7710,(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1366 u28 28),(R (R Z5197 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6059,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3102,(R Z7124 u44 44),Z3102,Z3102⟩⟩,⟨⟨Z692,(R (R Z4259 u26 26) u90 90),Z692,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5353 u26 26) u90 90) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,Z6502,Z2454,Z2454⟩,⟨Z3341,Z7259,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4472,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u3 3),(R (R (R Z5467 u91 91) u106 106) u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2657,Z6905,Z2657,Z2657⟩,⟨Z3575,(R Z7413 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7474,(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4559 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1846,Z5530,Z1846,Z1846⟩,⟨Z2680,Z6930,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),Z3824,(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z4813 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5712 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z7039,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4059 u26 26) u90 90),(R Z7751 u28 28),(R u4 Z551 4)⟩,⟨(R Z1497 u125 125),(R Z5258 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2319 u46 46),Z6213,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3201 126),Z7162,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4294 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1654,Z1654⟩,⟨Z2497,(R Z6587 u44 44),Z2497,Z2497⟩,⟨Z3415,Z7300,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,Z7496,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4604 u107 107),Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R Z5588 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2755 117),Z6964,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3861,(R Z7628 u44 44),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1182,(R (R Z4940 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u56 Z2033 56),(R Z5788 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2957 121),Z7069,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,(R Z4099 u114 114),Z7784,Z638⟩,⟨Z1559,(R (R (R Z5319 u26 26) u90 90) u91 91),Z1559,Z1559⟩,⟨(R u126 Z2382 126),(R Z6362 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3246,Z7197,Z3246,Z3246⟩⟩,⟨⟨Z773,(R (R Z4347 u91 91) u114 114),Z773,Z773⟩,⟨(R u65 Z1701 65),(R (R Z5401 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3454,Z7340,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R Z7524 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z4688 u114 114),Z1082,Z1082⟩,⟨Z1937,Z5655,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6989,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R Z7688 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z4997,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5827 u114 114),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u57 Z3031 57),Z7092,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4220 u107 107),Z7825,(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,(R (R Z5339 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2430,(R Z6434 u44 44),Z2430,Z2430⟩,⟨(R u126 Z3306 126),Z7235,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,(R Z4399 u114 114),Z811,Z811⟩,⟨(R Z1760 u106 106),(R (R Z5437 u91 91) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2640,Z6890,Z2640,Z2640⟩,⟨Z3517,Z7385,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z268,Z3762,Z7564,Z268⟩,⟨Z1115,(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),Z1115,Z1115⟩,⟨Z1966,(R Z5678 u107 107),Z1966,Z1966⟩,⟨Z2868,Z7019,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4008 u76 76),(R Z7727 u44 44),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5201 u26 26) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2204,Z6089,Z2204,Z2204⟩,⟨Z3107,(R Z7130 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z699,(R (R Z4266 u26 26) u90 90),Z699,Z699⟩,⟨Z1634,(R (R (R Z5357 u26 26) u90 90) u114 114),Z1634,Z1634⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6526,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3355,Z7270,Z3355,Z3355⟩⟩,⟨⟨Z859,(R Z4514 u106 106),Z859,Z859⟩,⟨(R Z1813 u107 107),(R (R Z5479 u91 91) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2662,Z6911,Z2662,Z2662⟩,⟨Z3591,Z7428,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7479 u44 44),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R (R Z4567 u106 106) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1852,(R Z5536 u114 114),Z1852,Z1852⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6934,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z326 71),Z3828,Z7610,(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z4840 u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5720 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),Z7048,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z609,Z4068,(R Z7756 u28 28),Z609⟩,⟨(R u126 Z1535 126),(R (R Z5271 u106 106) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,Z6270,Z2325,Z2325⟩,⟨(R u126 Z3205 126),Z7173,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4308 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1658,Z1658⟩,⟨Z2501,Z6626,Z2501,Z2501⟩,⟨Z3427,Z7314,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,Z7500,(R u1 Z40 1)⟩,⟨Z1051,Z4623,Z1051,Z1051⟩,⟨Z1902,Z5596,Z1902,Z1902⟩,⟨(R u117 Z2764 117),Z6970,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R Z7639 u44 44),(R u7 Z343 7)⟩,⟨(R u20 Z1193 20),(R (R Z4944 u26 26) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2042 56),(R (R Z5796 u107 107) u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7074,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z647,(R (R Z4191 u26 26) u90 90),(R Z7799 u44 44),Z647⟩,⟨Z1566,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1566,Z1566⟩,⟨(R u126 Z2394 126),Z6395,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3256,Z7204,Z3256,Z3256⟩⟩,⟨⟨Z780,(R Z4367 u91 91),Z780,Z780⟩,⟨Z1712,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1712,Z1712⟩,⟨Z2581,(R Z6695 u44 44),Z2581,Z2581⟩,⟨Z3469,Z7348,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3737,(R Z7529 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1099,(R (R (R Z4735 u26 26) u76 76) u90 90),Z1099,Z1099⟩,⟨(R Z1949 u46 46),Z5661,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2825,(R Z6995 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z436,(R (R Z3911 u26 26) u90 90),(R Z7692 u28 28),Z436⟩,⟨(R u121 Z1280 121),(R Z5021 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z7098,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z682,Z4228,Z7831,Z682⟩,⟨(R Z1602 u91 91),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2441,Z6442,Z2441,Z2441⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z827 1),Z4419,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,(R (R Z5444 u91 91) u106 106),Z1765,Z1765⟩,⟨Z2645,Z6894,Z2645,Z2645⟩,⟨Z3524,Z7390,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z291,Z3776,(R Z7578 u28 28),Z291⟩,⟨Z1121,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),Z1121,Z1121⟩,⟨Z1972,Z5682,Z1972,Z1972⟩,⟨(R u56 Z2881 56),(R Z7023 u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z509,(R Z4018 u76 76),(R Z7733 u28 28),Z509⟩,⟨Z1461,(R (R Z5207 u26 26) u90 90),Z1461,Z1461⟩,⟨(R Z2213 u44 44),Z6118,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3117,(R Z7134 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z703,(R (R (R Z4276 u26 26) u90 90) u106 106),Z703,Z703⟩,⟨Z1639,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1639,Z1639⟩,⟨Z2481,(R Z6543 u28 28),Z2481,Z2481⟩,⟨Z3375,Z7280,Z3375,Z3375⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4523,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5497 u91 91) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2666,Z6918,Z2666,Z2666⟩,⟨Z3596,Z7443,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36589 ok36589)
