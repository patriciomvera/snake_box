import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s33982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 675614713043927048) (lf 57349)) (node (lf 6644097059) (lf 123154362876000) (lf 7453376409769309945894) (lf 6644097059)) (node (lf 128106595147913) (lf 126458870415456) (lf 128106595147913) (lf 128106595147913)) (node (lf 909417) (lf 1035947768177016922) (lf 909417) (lf 909417))) (node (node (lf 79174032212100) (lf 105557411430411) (lf 8191264170624869285896) (lf 79174032212100)) (node (lf 95119232770189) (lf 1008908577555300376) (lf 95119232770189) (lf 95119232770189)) (node (lf 794701) (lf 900825483422728244) (lf 794701) (lf 794701)) (node (lf 9445854497302812360920) (lf 1130493675819008012) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288473609) (lf 868363) (lf 7231817312605183361044) (lf 3288473609)) (node (lf 12416508055) (lf 85769020932124) (lf 12416508055) (lf 12416508055)) (node (lf 105785658223678075989245982) (lf 1116994970223018042) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326217) (lf 909811795379175450) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 1116994971498381370) (lf 1071957876451164182) (lf 50031738707987)) (node (lf 5570650179) (lf 13690830900) (lf 5570650179) (lf 5570650179)) (node (lf 135805726957799) (lf 1144026463994544204) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 1103489672657010736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335429) (lf 3408241) (lf 7453178234893030866952) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1144050653250650119) (lf 1044936280431722544) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 1008900880973856812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 1144039658134257764) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 10470121500) (lf 972858892767887372) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 5772050456) (lf 3288719399) (lf 3288719399)) (node (lf 1531287650685190164) (lf 1026932871938015284) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056381) (lf 1130488178797658132) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 94567328825388) (lf 7305649324896429572116) (lf 10403094675)) (node (lf 12685107371) (lf 8265060165114212745244) (lf 12685107371) (lf 12685107371)) (node (lf 123710025212121) (lf 1116994970223198266) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 134705744511008) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 109960223162440) (lf 7305658335394219212826) (lf 18143888236557)) (node (lf 55531042086981) (lf 12483117114) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 1144026463994724428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 130854232694894) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 828753600028393480) (lf 2483101701)) (node (lf 15503515811) (lf 1144000075715018776) (lf 118760544862278) (lf 15503515811)) (node (lf 112713566560397) (lf 981879282807242796) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 137997836353544) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 85769020735499) (lf 891789696731185164) (lf 139275)) (node (lf 35737416622125) (lf 1117015860944044056) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909905947) (lf 7114244148) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720444884832141406) (lf 1103509461987557396) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 46732801187861) (lf 105562444922932) (lf 972886381095862292) (lf 46732801187861)) (node (lf 12953542815) (lf 1116978477548617756) (lf 12953542815) (lf 12953542815)) (node (lf 15369789603) (lf 8265123235300205346880) (lf 15369789603) (lf 15369789603)) (node (lf 3473693) (lf 1130534359360454692) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873420) (lf 5772050443) (lf 1071964470836232224) (lf 990895282651873420)) (node (lf 1630279) (lf 125357748158536) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 1035953265466703956) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211601) (lf 134705074339934) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 1105931) (lf 882806691161735176) (lf 13221666949)) (node (lf 783720904639398026) (lf 94561490010136) (lf 1071975471858434118) (lf 783720904639398026)) (node (lf 5302214727) (lf 9150566939844758159404) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 134704671031304) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 13422362635) (lf 909828289194442764) (lf 1302667)) (node (lf 3557187603) (lf 136349911810076) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956382669815962) (lf 1117018059967332404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 1103490770423824406) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 136347495333899) (lf 1044917583901622294) (lf 10671546515)) (node (lf 175926222913568) (lf 102266124582956) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041039229124) (lf 109956934828104) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162411) (lf 1103509463195516966) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732825) (lf 136347495612423) (lf 972885282657959972) (lf 35736342732825)) (node (lf 1646665) (lf 15435874388) (lf 1646665) (lf 1646665)) (node (lf 8523735147) (lf 123152416637014) (lf 8523735147) (lf 8523735147)) (node (lf 3473755) (lf 8559919828922833928200) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548869) (lf 3539301) (lf 6493929528659879837704) (lf 548869)) (node (lf 15235063971) (lf 1117015862219309152) (lf 1044953871946678310) (lf 15235063971)) (node (lf 128107668906121) (lf 126459138850916) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317522337840) (lf 9372063002007264231514) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 109960827576452) (lf 112155286503435) (lf 8781650052977196253192) (lf 109960827576452)) (node (lf 130304007577765) (lf 981890277923356696) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1026926274868150324) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 1130500272888872972) (lf 2056315) (lf 2056315))) (node (node (lf 401425) (lf 16644137080) (lf 747678904554356756) (lf 401425)) (node (lf 12013854871) (lf 8043618171436002656284) (lf 12013854871) (lf 12013854871)) (node (lf 140202833862863) (lf 1116994970223034426) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 134701180551200) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 105558753935371) (lf 972886381230080022) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 15033172020) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 8265123241897275113548) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 134704671359024) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3391859) (lf 101164196823048) (lf 1335431)) (node (lf 125355869642914) (lf 10469212184) (lf 972886382974910512) (lf 125355869642914)) (node (lf 120410282221763) (lf 1144008871808237612) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 1144050653250650218) (lf 2056437) (lf 2056437))) (node (node (lf 86321394720901) (lf 85765396856843) (lf 675616912067182604) (lf 86321394720901)) (node (lf 7449468967) (lf 7114227736) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 5772050484) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 1103472078591655956) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 1008900883859898412) (lf 7305676346494193844244) (lf 12013723795)) (node (lf 12550758555) (lf 9150503880653881835548) (lf 12550758555) (lf 12550758555)) (node (lf 1153045214564942040) (lf 900825484362317888) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293463) (lf 1103478676735262756) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635348) (lf 1026930672914726923) (lf 1044936278955327514) (lf 1279039888305635348)) (node (lf 125907571876035) (lf 12885590080) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 126450683002964) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 1103509465208782916) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 8191102041038283653128) (lf 4630618117)) (node (lf 58827026571307) (lf 12885426200) (lf 999910180299456586) (lf 58827026571307)) (node (lf 130305886822541) (lf 1116987273641623596) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 1130494775062216712) (lf 958565) (lf 958565))) (node (node (lf 385035) (lf 11543085063) (lf 8560027917512914272268) (lf 385035)) (node (lf 11215908654132681342992) (lf 139646433312792) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765696389844703002650) (lf 1026940568519524404) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783983) (lf 1130488178931875862) (lf 17114783983) (lf 17114783983))) (node (node (lf 83418980840614172431630340) (lf 9060384820) (lf 1044953870738718740) (lf 83418980840614172431630340)) (node (lf 2089153) (lf 981870487788011548) (lf 2089153) (lf 2089153)) (node (lf 1876069) (lf 8412724209487914467392) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 1130500274633703462) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 7114227723) (lf 127557845188640) (lf 2214846491)) (node (lf 56630687883331) (lf 13690896460) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 1144040757645852756) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375445) (lf 138004682965102) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 85771235328024) (lf 999900281473581064) (lf 188423)) (node (lf 1417261) (lf 1026915279751708696) (lf 1044957173837004894) (lf 1417261)) (node (lf 7449731143) (lf 9150593961442522431532) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 1044909888595886088) (lf 2089207) (lf 2089207))) (node (node (lf 1433735) (lf 1106006) (lf 8560172032700990390284) (lf 1433735)) (node (lf 12550824099) (lf 774704903452196892) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 1144050653250650164) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 1130525562327777302) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 864793392096739386) (lf 828753600967917590) (lf 18143619768329)) (node (lf 12953559217) (lf 11543412780) (lf 12953559217) (lf 12953559217)) (node (lf 9003074085041038983332) (lf 109958277021768) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391789) (lf 1130500274902138922) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 139646433148939) (lf 828755801064947750) (lf 53330676293657)) (node (lf 7047028807) (lf 14630469718) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 1117018059967332438) (lf 7449927727) (lf 7449927727)) (node (lf 3211615) (lf 6051198663690790535176) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 7453160220494521352200) (lf 548875)) (node (lf 12013887651) (lf 1117018060974129252) (lf 8560081977201117233194) (lf 12013887651)) (node (lf 1044953874296258696) (lf 136354877866086) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007735) (lf 9371972933313251541088) (lf 1007735) (lf 1007735))) (node (node (lf 352267) (lf 9060401176) (lf 6051198665889813790732) (lf 352267)) (node (lf 6936768500368374268044) (lf 1144019866924613656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 109956800512052) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 1130514566540247052) (lf 1007675) (lf 1007675))) (node (node (lf 96766755176584) (lf 94567328546860) (lf 891794094777696276) (lf 96766755176584)) (node (lf 16711688377) (lf 864776896133988380) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 8486484160886587736122) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 138000520839200) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 105562445103168) (lf 8560289131788860375062) (lf 120409073885339)) (node (lf 15235342531) (lf 16643981364) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 9371927886321861476428) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408193) (lf 1130534360165761072) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3375481) (lf 999873890375434248) (lf 1597579)) (node (lf 125355869642884) (lf 918820090991050776) (lf 1071975470382039088) (lf 125355869642884)) (node (lf 981896882577490058) (lf 9371810775139363586092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 1103458883646619656) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 864776894657298443) (lf 828747003226963980) (lf 95118293049477)) (node (lf 16040468655) (lf 123151745466392) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 126450682986548) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 1103478675661520916) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 94567328989228) (lf 891813891221798932) (lf 1220629)) (node (lf 12685107373) (lf 1035913683047972892) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 1035933474257272896) (lf 6913040483) (lf 6913040483)) (node (lf 3522841) (lf 1130511269615927332) (lf 3522841) (lf 3522841))) (node (node (lf 86322065875085) (lf 112155958018059) (lf 101166881308704) (lf 86322065875085)) (node (lf 125907571875973) (lf 125357211287616) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258185) (lf 1008926169741606996) (lf 7047258185) (lf 7047258185)) (node (lf 3342663) (lf 1130525565549002822) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 828755799051681800) (lf 9463472261)) (node (lf 58827831861283) (lf 704536) (lf 130856380727406) (lf 58827831861283)) (node (lf 1062970472097464460) (lf 1026915279752052780) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007269) (lf 134702523547656) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 1105972) (lf 828755799320117260) (lf 647199)) (node (lf 105564995961004) (lf 105563585773596) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610379350171) (lf 1144034160575987764) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067233) (lf 1103472078725873686) (lf 17249067233) (lf 17249067233))) (node (node (lf 10000416900) (lf 5771788299) (lf 738672804677025814) (lf 10000416900)) (node (lf 1532063) (lf 9150593952646429409308) (lf 1532063) (lf 1532063)) (node (lf 107598678058756990325784612) (lf 9371954901322555981888) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195173) (lf 138001058676774) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 139646433132555) (lf 8560054952304818077732) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 125358016593996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992207350703931434) (lf 1008926169741606998) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3490133) (lf 5460866824533992112136) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 94560952975371) (lf 972885280778911752) (lf 1237127)) (node (lf 26941055082509) (lf 5771788312) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1116987273641803820) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 666609718516678668) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 15301640199) (lf 6272568606372032331796) (lf 1695919)) (node (lf 1387172460461703188) (lf 9150359765465805717532) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 8486367067296275890234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 137999044313114) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527668744) (lf 102260219002891) (lf 7305703369191469744150) (lf 1261025489527668744)) (node (lf 141300197695665) (lf 125355869110316) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 1035937872572366920) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 1130514568553513002) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919787536) (lf 1026940568519524363) (lf 7305703377987562766374) (lf 87046201075363972919787536)) (node (lf 4899512329) (lf 16643981398) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324271) (lf 139646433312854) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342687) (lf 7231790284410349322248) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 6125012661583527231496) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 136348770959466) (lf 891813893100847152) (lf 55528894275619)) (node (lf 58829979623499) (lf 139654620758136) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 1144037459111002208) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 136348502523928) (lf 828743704692031500) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1008916274136809496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 46734814781461) (lf 112155823800372) (lf 46734814781461) (lf 46734814781461)) (node (lf 25502367860) (lf 1130534357749841932) (lf 25502367860) (lf 25502367860))) (node (node (lf 3422724115) (lf 918828891312324652) (lf 1071938082556870676) (lf 3422724115)) (node (lf 1414197357163462698) (lf 9371810766343270563868) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1144036915530023070) (lf 9371954898024021098554) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178773) (lf 138001997414432) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539944263818) (lf 1026926274868150283) (lf 882790193923620890) (lf 8043618172539944263818)) (node (lf 55530505150531) (lf 12482953274) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394310) (lf 9150611993433217990732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 14497022075) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 6493992579054663139336) (lf 7158066364012550996100)) (node (lf 1324114368157466630) (lf 1026906483658555416) (lf 999906881764573252) (lf 1324114368157466630)) (node (lf 5167996941) (lf 9371846803936382615596) (lf 5167996941) (lf 5167996941)) (node (lf 2056419) (lf 666607519896076296) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 85771235786780) (lf 972862191302819852) (lf 6346382602072256233604)) (node (lf 1433767) (lf 119853881704472) (lf 1433767) (lf 1433767)) (node (lf 16644776136) (lf 119852807929908) (lf 16644776136) (lf 16644776136)) (node (lf 2089087) (lf 1103490770289606676) (lf 2089087) (lf 2089087))) (node (node (lf 29139004497941) (lf 102258474123275) (lf 1071957876316946452) (lf 29139004497941)) (node (lf 12684992669) (lf 981870486714236956) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 1008911876090413120) (lf 6913024035) (lf 6913024035)) (node (lf 3277083) (lf 134704671260708) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 112157300195339) (lf 122058139484192) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 139650862661696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 1144034160575987796) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293515) (lf 1130525565817438282) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 8560054936911655288840) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 15435874328) (lf 972886384317087812) (lf 90068884532267569981440010)) (node (lf 647243) (lf 8265123224305089069100) (lf 647243) (lf 647243)) (node (lf 8121147479) (lf 1103490769484300296) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 12483387450) (lf 828759097855049740) (lf 1187975)) (node (lf 105564995944592) (lf 10469687324) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224371956933029675210) (lf 1117015860944044084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 134702523662358) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256524826167014998022) (lf 123154362794036) (lf 882787994900365334) (lf 10256524826167014998022)) (node (lf 2089135) (lf 9371981903129110954012) (lf 2089135) (lf 2089135)) (node (lf 125909316706469) (lf 1144019866924957760) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227943) (lf 1130512369261789222) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 123151745466379) (lf 891813892295540772) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 704596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 1117012562409111638) (lf 15906480301) (lf 15906480301)) (node (lf 3490135) (lf 6493884492663606050824) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 102263641554968) (lf 972886380290555912) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 7113965592) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 647241) (lf 1026922976333217844) (lf 647241) (lf 647241)) (node (lf 141303956185305) (lf 1130485979237498892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214731789) (lf 15436144742) (lf 8559964871516177481748) (lf 2214731789)) (node (lf 12416606375) (lf 85767678754844) (lf 12416606375) (lf 12416606375)) (node (lf 69825364451359) (lf 918836585679126586) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 138001058578458) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 981886979388424203) (lf 909828289865531414) (lf 50029725442067)) (node (lf 5033730115) (lf 139649520484396) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 1026932871938080844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 101166881873968) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 1144034161180262490) (lf 118759605190694) (lf 2885984291)) (node (lf 128106595147973) (lf 14630600794) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407076245678) (lf 9371954915616207143002) (lf 131407076245678) (lf 131407076245678)) (node (lf 3490145) (lf 8191020976244990836744) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 6051207670890045292552) (lf 90117)) (node (lf 11208532131) (lf 123152416636939) (lf 8781541983078813581350) (lf 11208532131)) (node (lf 128107668906181) (lf 15033253984) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944113) (lf 9371981937213971415130) (lf 7449944113) (lf 7449944113))) (node (node (lf 900799099506311300) (lf 105562444922904) (lf 999917873659625480) (lf 900799099506311300)) (node (lf 130303739125901) (lf 918839882200645656) (lf 130303739125901) (lf 130303739125901)) (node (lf 794697) (lf 918839882200645684) (lf 794697) (lf 794697)) (node (lf 9445854497302812360888) (lf 1130494775330652172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 139273) (lf 1138794) (lf 7305604288900155785236) (lf 139273)) (node (lf 16577405095) (lf 1116978477548339228) (lf 16577405095) (lf 16577405095)) (node (lf 123710025195727) (lf 981886979388653626) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178765) (lf 1130514567479771162) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 1144016568389681163) (lf 7305793441184017317910) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 688180) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777095) (lf 1008918473160179788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 1130511270421233712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 3457393) (lf 8781343808202534502408) (lf 1597573)) (node (lf 125905692565667) (lf 1144050653854679160) (lf 1071957878195994672) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1035922479140732972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 9372063007504822370404) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 8191020978444014092300) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 123151745450008) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 1035940071326974004) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105589) (lf 134700106776596) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 981879282806915083) (lf 828753600833699860) (lf 12013707411)) (node (lf 103916399583387) (lf 8412634117704157593628) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490649) (lf 1144016568390074426) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211543) (lf 138004682096672) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 109956800512011) (lf 7453250302382673575962) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 136351925076026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 9372062994310682837068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293509) (lf 138004682702958) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7231871349203642138632) (lf 4630585349)) (node (lf 15503581351) (lf 11543085080) (lf 999907981276201030) (lf 15503581351)) (node (lf 121509793849485) (lf 1008900880974118956) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 1103472077786349576) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1116978477548142603) (lf 118756651302924) (lf 253969)) (node (lf 4362477615) (lf 1144037459110920216) (lf 4362477615) (lf 4362477615)) (node (lf 52232909840411) (lf 136347495612468) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884832075870) (lf 1130531059751780372) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 46732801122309) (lf 109960223064116) (lf 8191246162823429537812) (lf 46732801122309)) (node (lf 17114341563) (lf 1144000075715493916) (lf 17114341563) (lf 17114341563)) (node (lf 15504007363) (lf 981890278997311552) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 1103475378334548006) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 119852807913483) (lf 118760543928352) (lf 8117414155484147122316)) (node (lf 47833655337027) (lf 13422641224) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108541542600) (lf 125351439925332) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244369) (lf 134705745428584) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 9060401163) (lf 891813890416492552) (lf 13221798021)) (node (lf 837765199746654346) (lf 837764092583575576) (lf 8560289158177139441734) (lf 837765199746654346)) (node (lf 6375989323) (lf 9371927868729675431980) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1130525561388253192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 13690830859) (lf 118759604977676) (lf 1433739)) (node (lf 1532083) (lf 139648446742556) (lf 1532083) (lf 1532083)) (node (lf 15101305051) (lf 1144039658134208564) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 1130512368188047382) (lf 3219847) (lf 3219847))) (node (node (lf 86871553228934) (lf 136348770959412) (lf 1071939182068498454) (lf 86871553228934)) (node (lf 21475369008) (lf 105564659515436) (lf 21475369008) (lf 21475369008)) (node (lf 9003074085041039229092) (lf 981894675970031688) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195179) (lf 1103512761730449446) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 136348502523990) (lf 8560172045895129923620) (lf 53328528777241)) (node (lf 4899528773) (lf 868436) (lf 4899528773) (lf 4899528773)) (node (lf 7449960527) (lf 1117015860944044118) (lf 7449960527) (lf 7449960527)) (node (lf 3490139) (lf 5534689829625983565832) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3408231) (lf 828744803935240200) (lf 548871)) (node (lf 11476983971) (lf 1144037459715145824) (lf 828759099868315690) (lf 11476983971)) (node (lf 1044953874296258756) (lf 136354743648356) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974965) (lf 8486529217773582450784) (lf 974965) (lf 974965))) (node (node (lf 1138699) (lf 9060384792) (lf 5534689831825006821388) (lf 1138699)) (node (lf 130304007577741) (lf 1026926274868150296) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1116998268757737524) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 138001058463756) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 17046757502) (lf 765693303332274196) (lf 9731940489)) (node (lf 1368215) (lf 8412553052910864777244) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 1144016568389910586) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326221) (lf 137999715434528) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 105562445086784) (lf 8560181045397803286550) (lf 120407194837147)) (node (lf 15235326147) (lf 15301640244) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 8486484170782192386124) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522875) (lf 118759067967536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3424627) (lf 882780298318970888) (lf 1597575)) (node (lf 1026915284114751620) (lf 774704900767711256) (lf 8560181059691454447664) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 864785692227010604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 137998776573974) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 85771235524636) (lf 828744804203675660) (lf 95118293082253)) (node (lf 11879702699) (lf 136347495596056) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 119852807913524) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007277) (lf 1103473178103300116) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 972870987932844052) (lf 14161207443)) (node (lf 102816351084699) (lf 85767679016988) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668572) (lf 9371846814931498893376) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326231) (lf 1130500274499485732) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635340) (lf 109960223342664) (lf 101166075904032) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 12885606464) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 7114244180) (lf 8121032807) (lf 8121032807)) (node (lf 3227975) (lf 1103512763743715396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 8560036922513145774088) (lf 2483200005)) (node (lf 58827831877675) (lf 13422362648) (lf 1044946176573243466) (lf 58827831877675)) (node (lf 1062970472097464516) (lf 1144008871808499756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958549) (lf 1130496974085505032) (lf 958549) (lf 958549))) (node (node (lf 253959) (lf 11543830572) (lf 828753600296828940) (lf 253959)) (node (lf 106114751783085) (lf 94568469331996) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844702937114) (lf 1035947767908483124) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17114718431) (lf 134700240994326) (lf 17114718431) (lf 17114718431))) (node (node (lf 85771907383428) (lf 5637570571) (lf 6125012669280108625942) (lf 85771907383428)) (node (lf 17114341551) (lf 9371927859933582409756) (lf 17114341551) (lf 17114341551)) (node (lf 57731139018789) (lf 8486511185782886891584) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 101166210785318) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 136348502523988) (lf 828753601907441700) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 13690912844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992209000575549514) (lf 136347495776340) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3391829) (lf 1130534363252768862) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 1105944) (lf 1044936277747367944) (lf 319495)) (node (lf 26941055131685) (lf 1116987273641295896) (lf 1071978771601277022) (lf 26941055131685)) (node (lf 7449862223) (lf 9371954890327439704108) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 1130531058946473992) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 1138774) (lf 7453376395475658784780) (lf 1695879)) (node (lf 12550824083) (lf 8043555121041219354652) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 7527136375461634375738) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 1103509462121775126) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 864793387331960843) (lf 7305658333195195957270) (lf 18143619751945)) (node (lf 12953526449) (lf 11543429164) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 981894677043822664) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 138001058709546) (lf 3440941) (lf 3440941))) (node (node (lf 87045020344130017658339344) (lf 1008926172358901850) (lf 7305676356389798494246) (lf 87045020344130017658339344)) (node (lf 4899528713) (lf 15301640278) (lf 4899528713) (lf 4899528713)) (node (lf 8523735087) (lf 1144039658134208598) (lf 8523735087) (lf 8523735087)) (node (lf 3244383) (lf 6124985639985762959368) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 972859992011096072) (lf 286739)) (node (lf 15235113123) (lf 1117018061242564708) (lf 1044936280029069354) (lf 15235113123)) (node (lf 1044953874296242312) (lf 139653412798566) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 1035951066711900256) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 119852807421963) (lf 6124985642184786214924) (lf 614411)) (node (lf 8707709976289488486564) (lf 918844280247222296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 981894675969933364) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 1130525561656688652) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 837764092583575563) (lf 909808493555613716) (lf 1204243)) (node (lf 16644571321) (lf 8412580074508629049372) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621479582) (lf 981886980462428218) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260687) (lf 16443179040) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 981890277923356683) (lf 747682203089240090) (lf 120409073868947)) (node (lf 14161633475) (lf 17046683700) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 8412724216084984234060) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440961) (lf 138001998348358) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3408249) (lf 1044909887320227848) (lf 1335443)) (node (lf 1368103) (lf 85767544340504) (lf 891820490707484740) (lf 1368103)) (node (lf 981897982089117834) (lf 7527172396562072010796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 1130480481410842632) (lf 2023651) (lf 2023651))) (node (node (lf 112710479093893) (lf 918820090991050763) (lf 7231817308207136849932) (lf 112710479093893)) (node (lf 11745452199) (lf 125351037157400) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007624) (lf 7114227764) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 134702523645972) (lf 1941693) (lf 1941693))) (node (node (lf 29138736029715) (lf 1116987274916986924) (lf 118759605043220) (lf 29138736029715)) (node (lf 12685107357) (lf 85769021194268) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 105560230494272) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 1103490771363348516) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 981896874993221643) (lf 107764488110112) (lf 103914386186381)) (node (lf 125907840311429) (lf 126456722931776) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 1035947767908483156) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 1103509465343000646) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 7305676339897124077576) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 14630469656) (lf 1044957171689521246) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 94565114232876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 101164197568520) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 425995) (lf 7453250294686092181516) (lf 647215)) (node (lf 97318457409680) (lf 109961632350236) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 1026943867054456884) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067201) (lf 1130494776001740822) (lf 17249067201) (lf 17249067201))) (node (node (lf 85771907383428) (lf 9328836660) (lf 747680004065984534) (lf 85771907383428)) (node (lf 2089147) (lf 9371954881531346681884) (lf 2089147) (lf 2089147)) (node (lf 13134604253569890156580) (lf 8486529200181396406336) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309861) (lf 1103489671985922086) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 119855827861590) (lf 828759099465662500) (lf 6375596055)) (node (lf 127007083520195) (lf 126457528238156) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176132714901618730) (lf 1026940568519524438) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539285) (lf 5534653800828964536328) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 94567328481304) (lf 8560172030501967134728) (lf 1368199)) (node (lf 1351106279510458404) (lf 123151745187864) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 1144008871808679980) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161204) (lf 1103463281961631756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 15301927012) (lf 828744804740546580) (lf 7600842271574581133446)) (node (lf 11363716796102272647188) (lf 864776894657495068) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 9150449853951027707962) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 1130494776270176282) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 102263910203450) (lf 8560081966206000955414) (lf 1269787)) (node (lf 1153027620096901296) (lf 126455380754476) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808365639) (lf 9371981927318366765128) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309873) (lf 1130525563669954602) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972785569808) (lf 119853881704459) (lf 882806693175001126) (lf 87046201075363972785569808)) (node (lf 57729259970569) (lf 123159932829786) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 1144050653250650198) (lf 140203773452495) (lf 140203773452495)) (node (lf 3375457) (lf 7305577260705321746440) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 6272586614173472079880) (lf 1106053)) (node (lf 55528894341157) (lf 139647037456490) (lf 909828291610361904) (lf 55528894341157)) (node (lf 58829979639883) (lf 900814488306352172) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007699) (lf 9372063005305799114848) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 136347495104523) (lf 7231790286609372577804) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1026930672914726936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531287650685304900) (lf 112155958018100) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105595) (lf 1103464382010146836) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 94567328809004) (lf 6272631656766815633428) (lf 5570207763)) (node (lf 1414197357163462682) (lf 8043681221830785957916) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1843297) (lf 9150611983537613340730) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 138002265882656) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 105560230330379) (lf 891797393312579610) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 119859250413626) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 9371972922318135263308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 138003608961118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3506553) (lf 828752500516749320) (lf 1089541)) (node (lf 1324114368627269638) (lf 1035913683047514136) (lf 1044942878038360132) (lf 1324114368627269638)) (node (lf 42336231399437) (lf 8486421102795223040044) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1130484879457419272) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 85767678558219) (lf 765688905285763084) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 1144034160575987736) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007624) (lf 123151745466420) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975227999) (lf 1130514567077117972) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 46731190542357) (lf 102263909990452) (lf 7305793440084505690132) (lf 46731190542357)) (node (lf 864795044787617948) (lf 1008892084881113116) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106993846205060452603936802) (lf 105560230510656) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326235) (lf 1130525563267301412) (lf 3326235) (lf 3326235))) (node (node (lf 846763051944411276) (lf 1117004867103031372) (lf 127555697704992) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 112163608428616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 123152416637012) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342667) (lf 1103509465611436106) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 828759097586614280) (lf 11074117765)) (node (lf 102815948431523) (lf 868376) (lf 8560181070686570725444) (lf 102815948431523)) (node (lf 647239) (lf 8412697176895033917484) (lf 647239) (lf 647239)) (node (lf 8523800679) (lf 1130512367248523272) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 12886007872) (lf 972874285930905612) (lf 1302673)) (node (lf 1466419) (lf 119857237147676) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1144037459110920244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1157564758855778496) (lf 101165137092630) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 84023517438318590189256710) (lf 123154631229492) (lf 891795194289324054) (lf 84023517438318590189256710)) (node (lf 2089119) (lf 1144000075715657756) (lf 2089119) (lf 2089119)) (node (lf 130307766132933) (lf 9372062987713613070400) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 1103492970520854566) (lf 3260711) (lf 3260711))) (node (node (lf 1302679) (lf 125353386082390) (lf 118759605174308) (lf 1302679)) (node (lf 1035937878814244998) (lf 14630469716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307430383788) (lf 1144034160575987798) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359067) (lf 828739306377019400) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 102258473893899) (lf 8191246156226359771144) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 136347495333912) (lf 97318390292645) (lf 97318390292645)) (node (lf 794703) (lf 1035930175722176564) (lf 794703) (lf 794703)) (node (lf 141303956185273) (lf 1130488178260787212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 15435874315) (lf 693635708623208468) (lf 3288473613)) (node (lf 1515687) (lf 1008892084880834588) (lf 1515687) (lf 1515687)) (node (lf 105784551419033653416149022) (lf 9371864826031473524794) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227913) (lf 1130511268944838682) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 118759605059606) (lf 50031738724379)) (node (lf 6644342851) (lf 12482723892) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777123) (lf 1035940071327039564) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473717) (lf 134702523875376) (lf 3473717) (lf 3473717))) (node (node (lf 6644080675) (lf 1144034160575987723) (lf 999900283486847014) (lf 6644080675)) (node (lf 110514274869385) (lf 136354072559706) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017433774) (lf 1026940568922259546) (lf 139654017433774) (lf 139654017433774)) (node (lf 3514795) (lf 8559955857719852957704) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 6124994647185017716744) (lf 155653)) (node (lf 11476967587) (lf 1117015860944044039) (lf 8781559997477323096102) (lf 11476967587)) (node (lf 119310502109321) (lf 136354475212896) (lf 119310502109321) (lf 119310502109321)) (node (lf 909361) (lf 1117012562409242714) (lf 909361) (lf 909361))) (node (node (lf 109960357789828) (lf 109960223064088) (lf 1044953869933412360) (lf 109960357789828)) (node (lf 103915728511141) (lf 105558753935384) (lf 103915728511141) (lf 103915728511141)) (node (lf 598033) (lf 981890277923356724) (lf 598033) (lf 598033)) (node (lf 9445854497302812229816) (lf 1130496974353940492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288604689) (lf 16644104312) (lf 972862191839690772) (lf 3288604689)) (node (lf 1466535) (lf 1144000075715215388) (lf 1466535) (lf 1466535)) (node (lf 140202833862875) (lf 1008908577555529786) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195149) (lf 1130525562596212762) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 918839882200645643) (lf 8560172038198548529174) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 704564) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 1117004865827684428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 1130512369932877872) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3482023) (lf 738665108095631368) (lf 1138823)) (node (lf 125905692565637) (lf 1144050653250650123) (lf 7305793455477668479024) (lf 125905692565637)) (node (lf 113813212455107) (lf 94565113954348) (lf 113813212455107) (lf 113813212455107)) (node (lf 111830139851395718072385586) (lf 1117019159479009382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017446539126980612) (lf 774704907143184412) (lf 8559955859918876213260) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 125351037141016) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 1117004865827602484) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105581) (lf 81372115107860) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 7305658332095684329492) (lf 14161191059)) (node (lf 12550824107) (lf 8486421093999130017820) (lf 12550824107) (lf 12550824107)) (node (lf 1153045214564942040) (lf 9372062984415078187066) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227927) (lf 1103473179177041956) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 109960223178824) (lf 891813891624452122) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 139650460008506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 123151745466452) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 1103490773510832196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 7453232278088559411208) (lf 1409392645)) (node (lf 1035923583015338118) (lf 426008) (lf 1044943977549987910) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 1026915279752036396) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 1130493675550572552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385041) (lf 1116978478823964700) (lf 828752500785184780) (lf 385041)) (node (lf 4362477613) (lf 1035953265466703896) (lf 4362477613) (lf 4362477613)) (node (lf 50033349713947) (lf 139646433148980) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249067247) (lf 1103512760522489876) (lf 17249067247) (lf 17249067247))) (node (node (lf 83417800140907063963435012) (lf 109955995041803) (lf 8560181044298291658772) (lf 83417800140907063963435012)) (node (lf 1581231) (lf 8265123215508996046876) (lf 1581231) (lf 1581231)) (node (lf 15504007331) (lf 9150566950839874437184) (lf 15504007331) (lf 15504007331)) (node (lf 3522845) (lf 1130496976098770982) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651824268) (lf 123154362794068) (lf 1044943972181000224) (lf 990895282651824268)) (node (lf 47834058006599) (lf 136352864600136) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093896) (lf 1117018059967332436) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260753) (lf 138004280311912) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1105927) (lf 85770966892568) (lf 909828288926007304) (lf 1105927)) (node (lf 837764100167843978) (lf 94563637493784) (lf 8781695123058330501190) (lf 837764100167843978)) (node (lf 7449731147) (lf 8486511174787770613804) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 1044909888193232904) (lf 2040055) (lf 2040055))) (node (node (lf 1695883) (lf 1106004) (lf 1044936278015803404) (lf 1695883)) (node (lf 1466531) (lf 774704901304713244) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 136347495776308) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 1130514567211335702) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 139647037456436) (lf 828752501456273430) (lf 18143619768341)) (node (lf 21475368992) (lf 109962706092076) (lf 21475368992) (lf 21475368992)) (node (lf 9003056068993060733092) (lf 1117002666804412488) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309867) (lf 1130534359494672422) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 136348770959446) (lf 972886382169604132) (lf 53330676293661)) (node (lf 57729259987013) (lf 16643981396) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960495) (lf 1144037459110920278) (lf 7449960495) (lf 7449960495)) (node (lf 3539291) (lf 5682263782215928414216) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 7231799291609604079624) (lf 155659)) (node (lf 12013854883) (lf 1144037459110920203) (lf 7453277332776530870314) (lf 12013854883)) (node (lf 972888033719779464) (lf 139653278580836) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958563) (lf 1026943867457142880) (lf 958563) (lf 958563))) (node (node (lf 106507) (lf 5637341195) (lf 5682263784414951669772) (lf 106507)) (node (lf 103915460010125) (lf 1035933474257109016) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1144019866924613684) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 1103490769752735756) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 17046790270) (lf 101165002129428) (lf 11879456909)) (node (lf 2023575) (lf 837755299711893532) (lf 2023575) (lf 2023575)) (node (lf 140202699612367) (lf 8265123232001670463546) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162383) (lf 137999849668640) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 105562176667712) (lf 8560199059796312801302) (lf 102814874558611)) (node (lf 13624729795) (lf 15435874356) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 981896876067078220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 1130525564072607792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3506547) (lf 891787497707929608) (lf 1204363)) (node (lf 125355399856260) (lf 85765396856856) (lf 972888581998198832) (lf 125355399856260)) (node (lf 927853687049044106) (lf 8043645201829859950636) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 16845283360) (lf 2007251) (lf 2007251))) (node (node (lf 112710479126669) (lf 837755296490422283) (lf 8559964867118130970636) (lf 112710479126669)) (node (lf 11879702695) (lf 139646433132568) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 123151745450036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 1130494775867523092) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 1026915282369413164) (lf 828759098391920660) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 981870486714220572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589668568) (lf 981890277923520576) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424537) (lf 138001058660388) (lf 3424537) (lf 3424537))) (node (node (lf 1279038238836817932) (lf 1117002667811340360) (lf 101166210138144) (lf 1279038238836817932)) (node (lf 125907840344261) (lf 119859653066816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 136347495612500) (lf 7047274569) (lf 7047274569)) (node (lf 3260743) (lf 1130514570432561222) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 8781397851398063046664) (lf 4630683653)) (node (lf 32438747488291) (lf 13690830872) (lf 122060287705182) (lf 32438747488291)) (node (lf 990904631520952460) (lf 981879282807259180) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958517) (lf 1103478674856214536) (lf 958517) (lf 958517))) (node (node (lf 385031) (lf 11543085067) (lf 7305658327697637818380) (lf 385031)) (node (lf 106114751766673) (lf 10469408796) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696388194831515674) (lf 119853881704500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106334) (lf 82471626735638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85771907383428) (lf 9328820276) (lf 828747003898052630) (lf 85771907383428)) (node (lf 17114341535) (lf 8412724189696705167388) (lf 17114341535) (lf 17114341535)) (node (lf 13134604255219359170628) (lf 1008911876761583680) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277089) (lf 134702523793446) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 136347495596043) (lf 828755800930730020) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 119860458373196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992209000575549482) (lf 139646433312852) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3424597) (lf 1103512766159634536) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 196619) (lf 1071957875511640072) (lf 581639)) (node (lf 26941055131661) (lf 1144008871808172056) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9371972904725949218860) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 1103512759717183496) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 15033491552) (lf 8560181039900245147660) (lf 1433759)) (node (lf 29140480991253) (lf 8486276978811053899804) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832738461) (lf 8043645209526441345082) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1130531059885998102) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685140) (lf 864793392365174842) (lf 8560054944608236683286) (lf 1261025489527685140)) (node (lf 17248559281) (lf 119858310889516) (lf 17248559281) (lf 17248559281)) (node (lf 61029942616135) (lf 9371954905720602493000) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457325) (lf 1130511270018580522) (lf 3457325) (lf 3457325))) (node (node (lf 87046200935750735069642768) (lf 1008926169741606923) (lf 8781415882289246978086) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 15435874390) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1117019159478976598) (lf 69826438324327) (lf 69826438324327)) (node (lf 3277151) (lf 6493920521460625080328) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 8191029983444245594120) (lf 548883)) (node (lf 8338730055520019054755) (lf 1144039658134208523) (lf 8781541985277836836906) (lf 8338730055520019054755)) (node (lf 1663051) (lf 16643981418) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 9371981940512506298464) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 119856096296984) (lf 6272559594774731063308) (lf 1155211)) (node (lf 8707655931444491223180) (lf 109956800512024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 109958276907060) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 1103509461450686476) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 864785695783780396) (lf 118757188173844) (lf 1543675923)) (node (lf 1531963) (lf 8486367050803601473564) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 9150566947541339553850) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293455) (lf 12349038624) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 981890281211904064) (lf 765696601867157530) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 109963645616186) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 9150593979034708475980) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473729) (lf 138002266783818) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3424633) (lf 6125057697579801018376) (lf 1597587)) (node (lf 1324083581831888902) (lf 85767678558232) (lf 909834889216999492) (lf 1324083581831888902)) (node (lf 1679437) (lf 900814489246040108) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 666607519493423112) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 85770967351324) (lf 7305604284502109274124) (lf 112711552835717)) (node (lf 1433771) (lf 139646433148952) (lf 1433771) (lf 1433771)) (node (lf 15034163400) (lf 136347495596084) (lf 15034163400) (lf 15034163400)) (node (lf 1810621) (lf 101165002874900) (lf 1810621) (lf 1810621))) (node (node (lf 29139004465171) (lf 1144008871808172043) (lf 999900282278887444) (lf 29139004465171)) (node (lf 12953559213) (lf 1116978477548601372) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 1144019866924777536) (lf 6778806339) (lf 6778806339)) (node (lf 3195163) (lf 1130512369127571492) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 1008918473160097803) (lf 108863999754272) (lf 121506572230797)) (node (lf 1026932878649893058) (lf 12885770304) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121032777) (lf 119853881704532) (lf 8121032777) (lf 8121032777)) (node (lf 3195211) (lf 1103512763877933126) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 7453250292487068925960) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 15033171992) (lf 1071978769453793374) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 1116987273641639980) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523817079) (lf 138001058430984) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1138740) (lf 972870987395973132) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 112160655638556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 1035951066443415604) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 1130496975025029142) (lf 17249018081) (lf 17249018081))) (node (node (lf 10470203524) (lf 119852807651339) (lf 792716001010778134) (lf 10470203524)) (node (lf 17114292399) (lf 1026906484061798428) (lf 17114292399) (lf 17114292399)) (node (lf 13134604255219358924836) (lf 9371972915721065496640) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162407) (lf 1130511269750145062) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 119852807929867) (lf 972874287541518372) (lf 10671579287)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676941) (lf 1035947767908483158) (lf 15906676941) (lf 15906676941)) (node (lf 3359063) (lf 6051162634893771505672) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 9060122648) (lf 8781532959386884407304) (lf 1630343)) (node (lf 1351106279510458380) (lf 125351036878872) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 9372062976718496792620) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144808) (lf 666609718919331852) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1187857) (lf 15301640203) (lf 7305586274501646270484) (lf 1187857)) (node (lf 1387172460461588500) (lf 900805692213329948) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701911) (lf 8043681238323460374586) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 1130496975293464602) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 102260353220619) (lf 882806692101259286) (lf 32437673631771)) (node (lf 1597507) (lf 11543593004) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 1144024264971468872) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375413) (lf 1103509463463952426) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 1117012562409111563) (lf 891813892429758502) (lf 1335331)) (node (lf 7047028745) (lf 125358956118106) (lf 7047028745) (lf 7047028745)) (node (lf 139654017630414) (lf 1008926170412744794) (lf 139654017630414) (lf 139654017630414)) (node (lf 3408225) (lf 7453151213295266594824) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 828747002958528520) (lf 1138821)) (node (lf 55528357404677) (lf 139646433312779) (lf 118759605272624) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 94563637559340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007667) (lf 9371981942711529554020) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 139647037456408) (lf 7305577262904345001996) (lf 1155085)) (node (lf 1433647) (lf 112155823800344) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 981896874993221684) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056429) (lf 1130485979774369812) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 94567060389932) (lf 6493992585651732906004) (lf 1812127763)) (node (lf 1414197357163397146) (lf 918820091528314908) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6510338081) (lf 1035930175990972474) (lf 6510338081) (lf 6510338081)) (node (lf 3227925) (lf 16443441184) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1116998268757737483) (lf 118757590827034) (lf 1286173)) (node (lf 55530505183301) (lf 123157785346106) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 9150621000632472748108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178821) (lf 134705745166440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3539321) (lf 7305649318299359805448) (lf 872488965)) (node (lf 10847144907794593103878) (lf 85769020735512) (lf 1071964475802632260) (lf 10847144907794593103878)) (node (lf 5167947789) (lf 9150503889449974857772) (lf 5167947789) (lf 5167947789)) (node (lf 2056371) (lf 1130485978969063432) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 981870486713761803) (lf 101164465258508) (lf 7527046280383705464964)) (node (lf 1958063) (lf 1026943867054456856) (lf 1958063) (lf 1958063)) (node (lf 136354476007624) (lf 125351037157428) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529118) (lf 134704671129620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29138736029701) (lf 105562176487476) (lf 7453367392674450538516) (lf 29138736029701)) (node (lf 1581243) (lf 1026906483659030556) (lf 1581243) (lf 1581243)) (node (lf 15504023779) (lf 1116998268757917760) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 1103509463061299236) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 1144026463994478603) (lf 130854232637472) (lf 990878240020267148)) (node (lf 1026932878448541828) (lf 13422461000) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 1117015860944044116) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 1103512764146368586) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 972874285662470152) (lf 13221601413)) (node (lf 102816082649251) (lf 16643981336) (lf 8781560015069509140550) (lf 102816082649251)) (node (lf 778319) (lf 8486484153190006341676) (lf 778319) (lf 778319)) (node (lf 8523800663) (lf 1103492968507588616) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 12886040640) (lf 8560081960708442816524) (lf 1433745)) (node (lf 3959857203) (lf 123155772080156) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029609626) (lf 1035953265466703924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 138001058545686) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044749778950) (lf 125351036878859) (lf 118757322391574) (lf 10256777031044749778950)) (node (lf 1144019870952046750) (lf 9372062967922403770396) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 128108474179749) (lf 918844280784126024) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 1130514568285077542) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 9060565078) (lf 1044936279626416164) (lf 14966579351)) (node (lf 1035941177416278150) (lf 15033172052) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 1026943867054456918) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 7305541231908302716936) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 102263909990424) (lf 8560181037701221892104) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 139646432870424) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510190665) (lf 102261695397940) (lf 6510190665) (lf 6510190665)) (node (lf 141303956054201) (lf 137998104789004) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 139277) (lf 15436177510) (lf 6272586620770541846548) (lf 139277)) (node (lf 1515671) (lf 1026906483658752028) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664121374) (lf 1026922976333430842) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260681) (lf 1130512368456482842) (lf 3260681) (lf 3260681))) (node (node (lf 50029859659795) (lf 102261695397899) (lf 999900282413105174) (lf 50029859659795)) (node (lf 5033746499) (lf 12885426228) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 112157300260940) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506485) (lf 101166881923120) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 1026943867054456843) (lf 1044936279760633894) (lf 2886000675)) (node (lf 128107668906183) (lf 139652607492186) (lf 128107668906183) (lf 128107668906183)) (node (lf 1144045712428351662) (lf 9150612001129799385178) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3309923) (lf 8781316786604770230280) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 6272568599774962565128) (lf 286725)) (node (lf 12013838499) (lf 1117015860944044043) (lf 999917875672891430) (lf 12013838499)) (node (lf 128106595131529) (lf 139653010145376) (lf 128106595131529) (lf 128106595131529)) (node (lf 860209) (lf 1144034160576118874) (lf 860209) (lf 860209))) (node (node (lf 109960827576454) (lf 112159246352408) (lf 8560289124092278980616) (lf 109960827576454)) (node (lf 97318390243469) (lf 105558888153112) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644405983100600336) (lf 1008911876090232884) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 9187586568371679461560) (lf 1103478675124649996) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270353) (lf 16643981323) (lf 8781343814799604269076) (lf 270353)) (node (lf 1466519) (lf 837755298369716252) (lf 1466519) (lf 1466519)) (node (lf 123710025195679) (lf 102261695627322) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 1130534358689366042) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897477251082) (lf 105562176651328) (lf 8781532967083465801750) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 14630469684) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 1144026463994560588) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 1130514568956166192) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3359091) (lf 747672307484590088) (lf 1204359)) (node (lf 94569074278532) (lf 1144050654123114616) (lf 8560172052492199690288) (lf 94569074278532)) (node (lf 120410416455883) (lf 1116987273641361452) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 9372063008604333998182) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017453136398098442) (lf 85770967089180) (lf 8781316788803793485836) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 126450682986520) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907527) (lf 1144026463994478644) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105565) (lf 137998641659924) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 6494019607249497178132) (lf 10403111059)) (node (lf 12550824091) (lf 918820093004709916) (lf 12550824091) (lf 12550824091)) (node (lf 123709958095064) (lf 7527172407557188288576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 1130494776941264932) (lf 3277079) (lf 3277079))) (node (node (lf 10477894764999764770828) (lf 1026930675263766600) (lf 999900282681540634) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 125351037157460) (lf 7047274597) (lf 7047274597)) (node (lf 3162439) (lf 134704671522884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 972868788104249352) (lf 2483134469)) (node (lf 1400875) (lf 12482723864) (lf 1071965575314260038) (lf 1400875)) (node (lf 121509793800333) (lf 94565114216492) (lf 121509793800333) (lf 121509793800333)) (node (lf 991349) (lf 1103473177297993736) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 1144000075715018763) (lf 972867688861040652) (lf 647185)) (node (lf 4362477585) (lf 1144039658134208536) (lf 4362477585) (lf 4362477585)) (node (lf 12765696389844703002698) (lf 1008926169741606964) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310388959) (lf 1130534358286712852) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83418980732527781374738436) (lf 112155286732811) (lf 999917874464931860) (lf 83418980732527781374738436)) (node (lf 1581215) (lf 8486484144393913319452) (lf 1581215) (lf 1581215)) (node (lf 1035953273856082082) (lf 9371927879724791709760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178785) (lf 1103478676869480486) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 125351037141003) (lf 122060286967840) (lf 1302559)) (node (lf 56630687899719) (lf 139651399532616) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 126450951569492) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342673) (lf 134706148081774) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 85763786211339) (lf 118759604944904) (lf 73735)) (node (lf 837765199679471754) (lf 981879282806915096) (lf 1044953874362597450) (lf 837765199679471754)) (node (lf 6375989319) (lf 1008900881645305900) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 1103509461182251016) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302663) (lf 688139) (lf 7305793435686459179020) (lf 1302663)) (node (lf 1466515) (lf 7527046286976412385308) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 139646433312820) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 134704671146006) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 139646432870411) (lf 7305649325995941199894) (lf 13745439023113)) (node (lf 175926222913568) (lf 112161729380396) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 1144024264971288648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 1103478677137915946) (lf 3375405) (lf 3375405))) (node (node (lf 35736342700049) (lf 139647037456470) (lf 8560181053094384680996) (lf 35736342700049)) (node (lf 40136939708425) (lf 17046683732) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 125351439925334) (lf 8523735143) (lf 8523735143)) (node (lf 3162463) (lf 666607513789169672) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 7305586267904576503816) (lf 286731)) (node (lf 15235080355) (lf 125351439925259) (lf 972874287944171562) (lf 15235080355)) (node (lf 1044945627757707400) (lf 15435907174) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958547) (lf 9150612004428334268512) (lf 958547) (lf 958547))) (node (node (lf 221195) (lf 9328820248) (lf 666609712812425228) (lf 221195)) (node (lf 130303739076749) (lf 1116998268757737496) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 918844280247222324) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 1130512367516958732) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 94561490010123) (lf 882786895388737556) (lf 11879456905)) (node (lf 1107986675349635222) (lf 9150422815860589019164) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1144037465621479630) (lf 8412697184591615311930) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211535) (lf 138000118136864) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 105558888153099) (lf 999917874599149590) (lf 120407060603027)) (node (lf 14161600707) (lf 868404) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 9150566957436944203852) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375425) (lf 1103509463866605616) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3252619) (lf 118756382867464) (lf 1335435)) (node (lf 1026915284114751620) (lf 900805692213133336) (lf 999917876343980080) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 9150449846254446313516) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 138004682154094) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 837755301926486044) (lf 6272586616372495335436) (lf 112711552868493)) (node (lf 1450159) (lf 119852807929880) (lf 1450159) (lf 1450159)) (node (lf 12618104422856248672278) (lf 125351037141044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 1130496974890811412) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 882806691967041556) (lf 14161240211)) (node (lf 12953559227) (lf 1026906483659014172) (lf 12953559227) (lf 12953559227)) (node (lf 140752589652184) (lf 1008911876090396736) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490073) (lf 1103489671851704356) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305586188) (lf 1117002668079775816) (lf 891803990382395424) (lf 1279039888305586188)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032805) (lf 139646433149012) (lf 8121032805) (lf 8121032805)) (node (lf 3293511) (lf 134704671539270) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 6494019600652427411464) (lf 4630814725)) (node (lf 58827831894059) (lf 688152) (lf 127557845844072) (lf 58827831894059)) (node (lf 1062962225558880396) (lf 1008900880974135340) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 1130500272620437512) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 11543863340) (lf 7453232280287582666764) (lf 385055)) (node (lf 864788446912544912) (lf 102265050841116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 1117012562409111604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067257) (lf 137998775877654) (lf 17249067257) (lf 17249067257))) (node (node (lf 10470203538) (lf 9060401204) (lf 8559982887014198624278) (lf 10470203538)) (node (lf 1532079) (lf 8486511165991677591580) (lf 1532079) (lf 1532079)) (node (lf 13134604255219359170596) (lf 9150593972437638709312) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326241) (lf 101166210834470) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 136348770959444) (lf 972870989006585892) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 123158993305676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355992209000575352874) (lf 1144050653250650196) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3473749) (lf 1130534363923857512) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 1138712) (lf 7305793433487435923464) (lf 1122439)) (node (lf 24741897609229) (lf 109955995041816) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1035922479409578028) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 1130534357481406472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 15033171979) (lf 8781559983183671934988) (lf 1695903)) (node (lf 1387172460461703204) (lf 774704904928591900) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 8412580091001303466042) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 1130534358420930582) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685128) (lf 918836583665713163) (lf 828759098526138390) (lf 1261025489527685128)) (node (lf 106115557171377) (lf 123156845821996) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616103) (lf 9150611991234194735176) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522861) (lf 1130512369530224682) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 1008926172627337306) (lf 828759099599880230) (lf 87046201075363972919820304)) (node (lf 7047028805) (lf 868438) (lf 7047028805) (lf 7047028805)) (node (lf 61030076833839) (lf 136347495776342) (lf 61030076833839) (lf 61030076833839)) (node (lf 3318163) (lf 828743704423596040) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 8559964864919107715080) (lf 548899)) (node (lf 1351717) (lf 136347495776267) (lf 882806693846089776) (lf 1351717)) (node (lf 50032947060803) (lf 17046683754) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 1117015860944126048) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 123154362794008) (lf 6493920523659648335884) (lf 1269899)) (node (lf 8707709976289488486540) (lf 981894675969933336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119860928987282) (lf 1144024264971190324) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056379) (lf 1103512759985618956) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 918828887084204043) (lf 1044916484389994516) (lf 1812111379)) (node (lf 32439015923739) (lf 9150449837458353291292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621381278) (lf 9371927876426256826426) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326223) (lf 16845832224) (lf 3326223) (lf 3326223))) (node (node (lf 8043492070650799079562) (lf 1008911876090232843) (lf 101165404782618) (lf 8043492070650799079562)) (node (lf 1613893) (lf 12482936890) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 9371954907919625748556) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506497) (lf 14497022069) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3449251) (lf 6272631650169745866760) (lf 1597603)) (node (lf 10847144907794593103878) (lf 1008892084880637976) (lf 118760410644548) (lf 10847144907794593103878)) (node (lf 5167996997) (lf 8486403088396713525292) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 1103463281693196296) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 85767544340491) (lf 7453178237092054122508) (lf 112711552966797)) (node (lf 16040452267) (lf 1008926169741606936) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 139646433132596) (lf 16644833497) (lf 16644833497)) (node (lf 9445858999802391134396) (lf 138001058529300) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 46732801122323) (lf 1144008872681259052) (lf 1044936278552674324) (lf 46732801122323)) (node (lf 12953559197) (lf 1144000075715477532) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 981890277923536960) (lf 7181492323) (lf 7181492323)) (node (lf 3244315) (lf 1130514568150859812) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 1026932871938015243) (lf 14497021984) (lf 103914386137229)) (node (lf 918844288368394372) (lf 136352327729216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282196222757368004680) (lf 1117012562409111636) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244363) (lf 1130534361642156102) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 8191120055436793167880) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 15301640216) (lf 1071984267011932264) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1144008871808516140) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1103489669972656136) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 12482723851) (lf 8560054939110678544396) (lf 1187979)) (node (lf 105564995960976) (lf 10469670940) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 123152416636980) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 1130500273559961622) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 119856096297012) (lf 101165136347158) (lf 1237015)) (node (lf 17114292383) (lf 1035913683316555804) (lf 17114292383) (lf 17114292383)) (node (lf 128108474425541) (lf 1116998268758081600) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211559) (lf 1103490771497566246) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 123154362794070) (lf 8560081973902582349860) (lf 1302683)) (node (lf 927851487757353094) (lf 139651667968076) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676909) (lf 119853881704534) (lf 15906676909) (lf 15906676909)) (node (lf 3424599) (lf 6272523563778688778248) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 9328558104) (lf 7453376393276635529224) (lf 1122313)) (node (lf 1351104630041640972) (lf 126450682724376) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 102260353220660) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456473) (lf 1130484879725854732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140957193) (lf 15301959780) (lf 972859992816402452) (lf 1140957193)) (node (lf 1515699) (lf 85767544537116) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 8486421110491804434490) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 1130500273828397082) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 102263910219834) (lf 891813891356016662) (lf 32437539397651)) (node (lf 4765294659) (lf 136350985551916) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1008918473160163404) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 1130534359763107882) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 1117012563684425818) (lf 909828290939273254) (lf 2617548835)) (node (lf 119310502125765) (lf 126458467762266) (lf 119310502125765) (lf 119310502125765)) (node (lf 139654017630382) (lf 9150593986731289870426) (lf 139654017630382) (lf 139654017630382)) (node (lf 3440993) (lf 972858892499451912) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7305604282303086018568) (lf 1204357)) (node (lf 10773132750418740527108) (lf 139647305891946) (lf 999900284157935664) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 94563771777068) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1117018059967381604) (lf 811091) (lf 811091))) (node (node (lf 42334217805837) (lf 10469212171) (lf 7453151215494289850380) (lf 42334217805837)) (node (lf 3288719403) (lf 1008918473160097816) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 1008918473160097844) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056413) (lf 693635714730115092) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 94563771711499) (lf 828752501322055700) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 918820091662532636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556818464) (lf 9371981919621785370682) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326229) (lf 138003608223776) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236565) (lf 1144019866924613643) (lf 828753601236353050) (lf 18143888236565)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 1117004865827848268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 138004280049768) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 8560027915313891016712) (lf 1409359877)) (node (lf 11745419427) (lf 1116978477548142616) (lf 909835988728627270) (lf 11745419427)) (node (lf 1495237412451287052) (lf 94563772039212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 1130488177992351752) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 981870490002604060) (lf 882782497342226444) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1035951066443415576) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 126450683002932) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 1130525562193559572) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 46732801155093) (lf 105557411659787) (lf 8560172037099036901396) (lf 46732801155093)) (node (lf 12953542831) (lf 1035913683047989276) (lf 12953542831) (lf 12953542831)) (node (lf 15369789635) (lf 1144019866924793920) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 1103512761596231716) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873428) (lf 9060401236) (lf 1044942872669356064) (lf 990895282651873428)) (node (lf 1026932878649892996) (lf 13422477384) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899593) (lf 1144037459110920276) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178833) (lf 1130534361910591562) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 9059893259) (lf 8560081958509419560968) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 17046683672) (lf 1044953874094161990) (lf 6862972516324592599178)) (node (lf 909391) (lf 981879283881033772) (lf 909391) (lf 909391)) (node (lf 7986798679) (lf 1130514566271811592) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 13422878792) (lf 882806691430170636) (lf 1695889)) (node (lf 3557187619) (lf 125354795368476) (lf 3557187619) (lf 3557187619)) (node (lf 9224362949183415074970) (lf 125351439925300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 1130511268676403222) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 136348502523956) (lf 999881586956828694) (lf 10256777031044682629126)) (node (lf 1581121) (lf 11543150636) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 9150503904843137646664) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326247) (lf 1130525563401519142) (lf 3326247) (lf 3326247))) (node (node (lf 1826975) (lf 7114244107) (lf 7305793448880598712356) (lf 1826975)) (node (lf 1035941177349128326) (lf 15301640276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 1035951066443415638) (lf 7449960551) (lf 7449960551)) (node (lf 3440987) (lf 7453115184498247565320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277830) (lf 105562176487448) (lf 8781541966586139164680) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 918836583665713176) (lf 97318390292621) (lf 97318390292621)) (node (lf 630857) (lf 1116994970222805044) (lf 630857) (lf 630857)) (node (lf 136904835801273) (lf 1103472078054785036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731785) (lf 1106026) (lf 828747003763834900) (lf 2214731785)) (node (lf 2023609) (lf 1035913683047710748) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424395685918) (lf 102261695610938) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293449) (lf 909811794976522266) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 1116994970222805003) (lf 1044936278686892054) (lf 50031738740763)) (node (lf 6644359235) (lf 13422362676) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643239) (lf 1117004865827668044) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522869) (lf 138001058758704) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 1035951068658057312) (lf 1071957877524906022) (lf 3422871587)) (node (lf 119310502125705) (lf 125359358771296) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144045712428351662) (lf 9371972930014716657754) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375461) (lf 5682272789415183171592) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p33982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d56012869701b61a4c06e835d059a3e441af80df01ae09a4350869b0d2a02bc085842f1e460dcc7378fbf26560bec03380931eca0a84972535388de14629a7c83f0f4d3e8e420870e804b00947d1534d8e8e07b29a2c11d00d24d3a314c6290e294d0e34b869306ba03cc1af845703d603549908746a4ef1a5c34a8199812e0662128c63d0c6201c4039830e804b23247bb86970d260944012802700de036407380e918da39bc1ae8f0706d63c8c93b84791f21094634b8693268a09447c8836b06ba036c167425191923ddc128826b1e8209b474c805b012a0a7c9a286970d2a3c8c995934d1cde11e40ce80b901b6066417e82fb1e0e3bbc7b2811d03fa4d0a23cc067020a4cac14f809108f2077c0ed81d71f963bbc7838fb702d24d4608e80d5269f1c3438787110dbe1b8c37387470e6a1c940f6818509e2056a23cc29f01221a5c349835d05fa0bec1af8eef1eca05a423c534d80b64d2e0858080a693075c6364479820a4cac03581eb0e8e1d2c36f86e70e1a1bec06a847900fd4d1606e88c91eee09441578f9104d63d041368e9905723d940fe829d01da0bf49a28eeea68f01ac11a87550dbe1bdc080932b268605a40028078a68b016c113803318da3c1c0e7811d1e464d0c0408e6ea68701ac0b48159046a4d06393933f903a1d6a99ec15900f24ce63909331907e1bda95bc8410e3524be429882691970dac7d148c98d2e08c604c82308ddf026c95b4629846a106e375875c84a31a543498b7916da09440ef892f1f9509465ba869716c2233c9988f77049e094431486ef0a66232446588cd0d2a2db43498b79265e4ce41ae80dd05720abc7b28f91046a1d6437387110836035407d81011d3239bc028808088371a247db841b0d86172c99dc8551027211c40953399f460d7c5ba869716c2233c9988f77049e2324466932f06d64b947c85337855e4cd608682d2a6671d7406a86eb0e294c9634b869526494cc634b8231856a098a114c229004208c2997d32b1e454cb62028084a657071c34b86950392072c7838eef2653025c99240cb819e032c993c1fd046929a65348eeea64b049c0cd5323859203543b89321907e1c32972c69502120b243b886df0e1a035422c845b18dd49de0ce819f03423b1c74c8fc980b202e27dbc69508ce118c637cfb725ae3efa497c4f716d5021603780848c531a7431c86291f9224bc737806f18de021420484050ac124be497869d0d3618e4318862924ee158c2b0868300c60bf477782270066290c0b381511d8d49de4978fc90cfe3e8a7e7c0730572080c1224c5d90b2208e30486f18de2208a497c92f18ba2dda637c69d0c7218a402a80570acd31762d2868918761a4c5bc4c3b8caa1afc61bd2750cdd24be7e48b7726423f3c314869d0c72158431885ab125e16641fb92e4925f1a5461b892f18de31741d683a924ee30ea990c5b51f9d4c7e03a838507b54c760118037044d4c6e32d92fd8d7e1bd642886f51087210c34c5277886210647df4e2f821e0b4a636c6970d2a316e04b819a98a3195493b4c4585f63e8a534c2fd1f451bbe34a8c5b0d2631b4717868925fa1b0c42888570dea1bbc3e487d718a229a46228f230cba123c257816509394bf634a8c5b0d2631b427b8c50841f4bf43c0420d841a083c3225319866e4bb2379c6f310754c5e0f1851e835305ec0d453158caa4bfa989c8330eef211c3bb53118c96122c24e530f8cbe0f1c256530d81e2145a985c6650c9e1b5c18886848f2f1e5c1b25309a602147a983c20900714c160f4851e8fef147c325848b0fee1f3424e530383d20d92980c7cb108e1fd297fc68b0d814bf64298774a57b0bc43bcc699257a1de2339c6470ce549861e39260a5f71cfc3e6c8370f991f6e3ed88530e791cbe379872ea5f31f2497bc8530fb520ae31287df106e20aa3eac8530fa94bd62a38644a5e71cfc978c8370ef1151e01980350a8d4bb627692eca5df084c15b8260a5db02b40e052938c7218ac94952eb866e1ada974c2b304c14b9e3678682a5cb16d45b252e38c96122c24d52e1803e00d41db52df840e081496952dda5a6026410282b504c14b6e037810f01014b66037840901094a661c69298a5af026c236838d08654b563aa883f0ee10cb634b833106594b4e34b832ca5a3036c06f8510a59f1a4c36992cd866a1ada965c07507ad4b263d692c7903a1c9a962c3d90afb15f42c38644a58703940758038a58319242aa92bf8d32200c95ec8371091082610382090c894aee03a846d07ad4ae604d8e63256f11bc21952b58cc2143a959c0750d02198c1ef44bd8cfe12f2958c47701e54abe0928496a55b13a422852ab8cc61a1a954c03502a54a9e03780808fcf20fc3f352a589d21152951c64f0cc21a12950c06f021e020a94fc06f080e020a94ec4870f4e20fc3df529b856217f294cc09b08da10aa289ce5f0986398a287c51301de143a94bc69906c621144238790a52b13b419c86b6a5270cdc948c4ed0d6d4a3e3478419098e4a3634c87db2517214c4215289856e098a943c20b04bd4a1634784190b9d4a0e32386710a9e20cc400c84710014a0634c876d104a212a93fc4e90d6d49f63478419099949ee0929279825e06fa93bc6710d7e49d6418927390a62142938c6470cb219ca937c68f09e2123c263526d858a09ca337c6470cdd) (ReplayFast.packedGroup 6 0x2aa40a08a3ca7e3146c28746718ce24fbe34c8833108e21129f6c5fb1ddd1bce37987d0a7d7195433853e9a5ca3d229f3c8550fbb211c3ee4835906e20d29f2c71501a94c569928ef897df1f643fd885a8d831a5c5d0869517f21a4c60b868917de197427b86c110aa211c3c193148f97211c3e553e38c9a0b7417853e186d63be29efd38b0beb15ac2fa53dd8cba13d436053db85ba0bba9dfc0970d2e0994131803301da31b2992c1d526493a9e0b481671d4d4c5618d82dd171d2146429885126291c6e38d88410df111e63498479277e31129ebcef50b923c0a289c5131c7d13e60bf84f91e0911e615e847927ae1a4c23b85faa7af1a545b6869316f24f5c5b553d9895204749b653d789ee3e6a9bcc29f05423d1296ac0691ee63dbc9bc81d325a94ede2338463276d4d8e085936288f311e497293d70d2a2db43498b790d3e1a6c23b852b05f62dbc2798f5ea7af4b949eac2bd279b1a4c2fd4fc982424d22785c203044d3a8606d80e11f9129a65348ea11cee067c73d4ea1834a06847504a699d4e3bc40d18e7c88f34f5423c93cd057a232415f86a10d3e4f4c00f805100a63c2c9a481c1020a290c9ae88c914d22b2c5b4813b1d5d4f4e03786930102037c2fd4a69857a1a4c0fe93d314d14f569e682bd0d264f5407785faa7ab4f3415e93b308f20a8403586930d2e0d741af88cd26464f4e22b85fa88f34f3415e82a111921a4c34b81c701864f3c1ae835f08f2032a9e8cf1b03963b929e6d3cd16e94ec69d88ec903923b3a9e7c1c71e1e07240e58ef5264a3b529e6cc450d2617845bc53cb84aa03547d187628ec320fc3b052d980aa4b629e4c6951ee24b5c7b753c783fa29a29e2c099056a1a5c13381f514d14f0e0fe857704794f064178758a77f2de42f08b749e171a8434f801f00a20154029934926b639f40e08f0b1d4e3bc40d1827115954ef63a586fb905e1bea9ddc6951cbe4b5c72d53af80d64eba9c2c6970116023c0488ef31e8a075c9c253b980d205629dbcf5d25ae3d629b6c06901aa4db40af53b5822604749da478190a61e029dad3491de54ece08281011c814ec60e581cf1de14ebe01f8078a75b3d742bb8faca757210438253a98d2a3bcc781857725ae3bf2945c6250d324a2c41353a78dea1b029d2c6470dea4c52497c54f0c4a24bc3ff53a380b602e29d0c8410ec54dae9b58758a73f01ac9c5539d88e64e1a9cdc1c90342035405193998e1a20fc3815363812a014405c46ed8d2e1a4c68f85e11a391bae3d880d50dda1c5a36fc7550eba1b7c37586f70f5e4d8a373c6e7272f1c4406a539581aa1c3438886df0dce1bdc3d59363a6c601f29c9c0d5079a1c449c8c82f0f554e3e0fa8266a71b0bf47cd538b83fa08da9c4c37d09520f429c3c6950d2614629c2cc6d056a4e0e0198266a70301ac34b8235264e07d47b4937f856a099a9bec69508ca11a47c392d71f094c9604b9324a6f74b5c7d85379822604749a48ef49eff4b947bf537780f200140ac4f7f85f63dfa9bac05301014dce9b480d4a6e320bc392536f89523b729b6c72526d720bc38853698e264b1c0ac47738dd61dca9b3d3651e0a074c7645365839e0744774536380120f329b0c5c917f14d7604780911de94d5641f8720a6a301a49a8532f80d2010407f8169264301e406a93210ded4b963028c44a5ab12a40af4f3185f63daa39cc81d0e713b1e7988e4507ce3cd2622cc45004b4cbc01246e386be232a23cd2d50591009623c8f411eca07dc03586e3012a4d5401286970d263b1c7c882af04fe3ddc04882a525ca4d741ae836b046a1d6441782510e2203cc22b80d4a6bb0094371827f1eee0a94048806b03be3f2c7db934781aa4d1638893318dce1d6499352e58dc63c8c9aa80ff1cde01449534ec788f23d047b281f70dc6025401286a10d3a1a5c15f8293056a099c01993491e0e023c7638a69020a3c8a763c697056a1b8c04a826700524d5422b8fb701e6077c7e54a69854201ac314c62901a911e6371802505020a1c7bb8f9101220a7c23c81c703be076c7e58eef1e463edc034810501aa1c443738759188a4c9c7b244798dc600941438f9105023ddc14f809104d21a5c3498479033a49dc7838a6905720d74185835f1dde01a40e792e494d33c8c7638a691cdd4cae99887549d8f1b8c02d9355254d3a660e7815888f33c8c23c80e91d8e3a647374ec788f20ae4534cf650dc600941438f9105023ddc0fe829f268e29a274cc6e300b64d5404048cb85924b5411a4723907e1d5223cc6e3004a0a1c7c882811eee016c9aa86a10d361a5c349835d06e611e49538e6e8dc71b8c07088ca8dc73a64012935b1e4603e404686a10d3e1a749ae8f770532232c0ef81db03ae3f2c7778f0703820684371816902ca3b1a371c11d00d23edc9958693268a03540ac87210e461b7c37187470e6a07b40c2818309e6093c5ad48cb804a4d6c15786970d26232a763cec71cde017c96d48cb91960d729afc8410e694d7674c802526b63c8c07c932b055e023413486970d2a1a4c13d82671e8200cc01b804726923c1c0d080a10e061b7c399935d06ba03bc0ef81db08663f2c7778fbf023a130c0c2535d804a232c9adc6a10d3a1a5c14b829b01320ad49ab5355804a1a8434e86970d26035c06d80dd06ba0b349aa829726b30a6c9abc20504cd)) (q (ReplayFast.packedGroup 6 0x75c1c0941326ba071c033943308b605dc7838ef528720a9c06a41778d2a05dc34b87351a261a4c68b94330bc2311239ac1df03b6116ca1981d70702504c9ae81c700ce311476380d5054e3db408e8ed482ef05dc0ed845b2866075c1c0941326ba071c0338edf0e6a03540ef86950d2650ec622473583b6075c1c0941326ba071c38788410e6a061408e937c9dbf076c22d943303ae0e04a09935d038e019c0c08edf01aa077c7b6c3812826071c07780e100ce1a5462282a71e1e3b547b984a9098650a47b88727086620741ba83870f5a0f2c1f38f6c9dbf077c763c711105e1c941c081c700ce0bec78b8f2303b6116c1c080ef01da039c07086951dd2130c772843326ee0e1c76f417782f605dc0ef9433188a076c1c094130d2a1a4c763943b854e3b547b984a91bae17c46ed4ec783b60e0417d845b03ae504c9ae81c700ce0354388882f0e4a3c5c76e942909523e6a129c1d70702504c9ae825304ae07e47a08f3b0b923b1aa1cc45b28660e040eb80ef01da039c0708695272a10cc9bb83871df550c621a8486a853019c0b4815aa7db129c94553d781b603b416953b78d2a1a4c34b8d171a16130c9dac4a91dc94e561c0941303ae4e3e36093d71e0d108e2e48422a6ef1c4441787ab06ea00dc03383e726ee0f329c2c2fb1f354df617d8edca6f71bec3e1533f8d264eda7dbc0ef01da1a4c2fd8fb6a667019c9ca4fb79efe0e027b2d2d71f713cb6254936c9d4f05a47534f2382d25022777c70d01a93a269ae8ef503fa0e0a1c0c1db070139e613381f5046938ae9bd8fb88e431bdc79146bb80ce4f0a1c0c1df0e42075c0e380ed01c2019c34b8ec91da63ba40478e8928520e0476a8267006e50cc77782a90d760e0c08080f71cf23b5a35dc0ef01ce15ac2bb83df1dc50e0e999823687031c8407780ed0d264fb43908ed3054a077c774942903ae3b240478e2b038e019c34a86890d261a5c7968ee5098617247038d130d760c5c76780ff01aa1c3c42087b508460e041c1928a9e5b075c764808f038e03bc07080670d2a4b5c2198ee306ea0e1c2bb8edf07ce0f343d5882f0e22035407f8ece9d1303b4070869703ea07f41338ed48e431c840ef8f1f03ae3a247784f2387b20f8403e4829908e20a43124e899d121c8407780ed0d263cb41548f229e5b019c08e8f2d1e36118c04781c71f6e1d743f7871502060352796c1c701de03b407086950d2e4b5c2198f19006e12a4133815f1e1e1c9c152933f264d3a2678687219d1250c439081df1ebe4e3c9da938503ae3bcc0b480ff038e03bc07680670d2650247538727034220747418713283e03547a282a71ec93a26a18872101de03b43498f490bf64b923adc05f02951c860eb81c7286e1c8477b8ef906d63a22390c1c7286e05a407f8067011e0474a048ea70e421c9c0ce81a1107e207474486f70e261d6ca1a937d06d63cb2a1ac06728713cb67458b331e5950ce07780ed279950c61af816901fe075c0e3806728663a24779808f28121c84393883f103a1bdc389943101aa50d47939439808201e2a1ac0ff01b603840338079007600f47418b3301723d241409378a8634e3ca184e8983ae071c06d80ed286e3a2416b8ef69d13071ca1b943502d203fc03394090e4220fc37b94011d1200f403c543782d203fc15080128bff15ac2ff537d838e03bc07686931e5607f415280d5047a4df42b585ff1f2150cea1986a10d3e075c0e0943580ce05a40e3943528121c8441f86f70e4e20743ad816901fe071c07780ed00ce1a4c009807905420a94154800700823cac11c941f0ad617fc7bb543582d203fc0eb81c701da004c15082a51dee507c77a54338d421a7c0eb81c1033a05a407f81c701de038403386951de6023c08e94090e421c9441f882f0dee1cdc0c294331eba4b5c21784411eb23d541f5804300f550ce261943183be3d7aa17c69f0d3602440498f0f279212a4295851d13b150b628e84a91a0950ae07780ed0d2611842328fb11f964ede2ca85fe9ecb17ec7b2538f8d2a4eda763c0ef01c2019c03b86951e6e4b5c2198f3506ea0e1c2548ec707954dde2b58244a67b0d7c16b4fb781da038434b9327046a4e3c787401380ce3edc3f7875d046a004c003933c9f6f019c37f872926ed11ae2358fb6a6d74dac11d4e79a83e39e2a14c69508c6119c77292d71dc53e8e00c80d51f461b823b2c7ef0ec94d5e03881db02c53cae34b8f2b1ed202649ab5427823e5092a08c2052821509603881dd02c51e8641787a0a847081414b47b18f1a1ec2a10c36b05ad507e04a869704fe098aa0ec11f02a1506e15885faa7334e6406a541980b60a04a0bc205044d505638780d48e3700fc03380ff033e01ec38d8144a82702645544b0196020d9aa08c697013209ec132540f80be3c2aa06c06701ee028403d940b8df61c1aa04c11d02b1501e24784f10991501634986972807075c157835ca80303b49fc53ff8122094a9f5c64727d54ff61578292a7f70aac1334aa98d2e2aa2791c5fb1e451e0e42387829d4f019c07f81cb03d605649b8874a9d3b31b409093251d4e3a740b58ecea7f3036c16b53f78f8e1e3438553f580be05429f9c10d050e0b3a9d1c2ad05ad2cce04a810d050e4e8a580c8350f252aa610582b304cd29e65548a79196604ec5804aa9955204e409f8b329553) (q (ReplayFast.packedGroup 6 0x17c47c68c17278e13e45d045f182ee1a4c34b82af1e760d72260c08f00ce1a5c04c8aa9056a3d7c13382a903ea08d43ae87ef0e2a3d9406a4417a68e028420b817982f20062235c10302fa1aec7bf817d08d6023c0e885f10e421aec62282a700ce0354388882f0f561c3441f87bf055a130434a92d70d3e1a4c34d86970dce348c68c85df07d6026c03386951d8d130604781d1054e13040bd8317055a019c06a870d107e1d1c34a92d702ee2d6403380d50e1a20fc3df8711105e1eac15686e71a3e15d42b986898d121a4c2ef928b0c96373268fc3eb00ce0354386883f0e8e1c4441787ab0d12347c7df83cf06be13c40f78e2c9d8f34141e7837509e250c42184d1f80ce0354388882f0f56026c34a8d0506ea3a8421946bb820605f439085f10d76311404d869501e210cc1c38375053a4b5c23581d1011e0abc68f8ec70aee4fa235dc1030be205f434a872125ae11ac0e8808f0d76347c235808f03a23114153806701aa1c44417875927864fa268fcf59278e3e1235dc17d08d6023c0e885f1188a0a9c03380d50e2220bc3d5870d107e1efc31886950e424b5c31c85a30d261a5c37386bb1a3d346678c852b1a311aee04781d1054e019c06a817b0d76342a373c69525ae05dc34986970dce3dde1ae836b1f251aee386883f0e8e05dc35d8b5996b2147478c4d0b82ee1a4c34b8d079eee0d7235dc711105e1d6415386ba96b31a4c34b835d06be07bc78c47359f6e10ca373c06707d6026c34a84f709e60f2c2438375086a10c22f8c17d08d6074404781770d261a5c62286e728261cd415c835d02060c2c1af8ed51e1e04742548ea726da05ec68385f11a151b9e37382b50dce05f4622872102ee1a4c34b810316b20a8c154835d1e923dde1b58f5096b31a5404d869704ce00dc218843504c609a431892d70c72168c23581d1011e019c06a870d107e1c0c9a39333088202dc5ac8b578bc2179c376817b16ad1b9e34a872125ae05f423581d1011e019c7bb8f450552040c373872525aa3b5417e8f6aa6d715dc7914b598d3e1a4c34e869708aa02dc9b5869316b14dde3028f68a6d705ec68fcd230bbe347a9a3c03d01492d665ad85df16b14cce7418e8f07d615dc9994fbf80ce0fac68283cf06fe4fb2791d36b01a93a8606f82d68e4305f4261846b03a2023c08187211d423dc415c82af1eba4f1c7c34ea19f7e0aac9be47218986040c0be8fbf08d607440478067268e1c847b882a701aa1c4441787250eb24ddc1858ea11e463c6a9bec6051f0d346628e8d18a6ef0a9c9a8d3511eb91c86033869701322aa41338f5d005200dc0fa820505523cdc06a80410e1a0e0c41f856b0e424eb29a3c4c3020605f47df846b03a2023c03393471ee20a9c06a8711105e1d649a88f5d26bb0bec7ca535180ce4c9a9a3c0e502fa130c7df846b03a2023c03386971552099c7ae81f5055218a20bec17d1edb11c49ea417d857a1a4c0be85fa8e4f1164033837d0e4d3416033872787d60f320becd051f72039423a8fb106fa0fac0be8f730e4e3d969c693649eab4c9c77186de8e4f1a4c1f58d051f720df422c80670e4e3d5279dc36b1f351c9e7dc84590206023c03387ab0f5a20bc40e87110e4e03541528f5f06163c7c7918ea082fb1a5c081808f00ce2aa41338f5f03ea081479d804100fa1bdc41f86dd003205f40bc8f6c9eab0f34771c56b0bed3b1e03384670dce019c3d58759079a0f9c9c58f549a0b0af4682425384a60352682c6930bf63b8c261869f0d361a5c23a84711f5a3b1c75093b7095213cc2958d049dc705ec0c08f651dc60af477481770d261a5c1ae835f1d4e3c7a7dbc02b01e53b8e15e8ee309863d940c0817b02ee1a4c34b8ea1057a0d741af8ea71e353d967b2938c9edb023c22c8f6d1ee60a949a34f6d88b2105404781730d421a7c34e93c51f1a507c7498451038210e456a4f65857a130c7638ee388e24f3276fc2bd0bf53b1e17e8f949d7f1a5c04c82b704ce00dc34a847108650f5e3498381856e17ea129c7110df601f20bbc1030702075c07780ed0d2a05dc1298efd25ae4cfc9ca425383be0e04a098253286631141538f3084a750cc1c081771d8e0bec0ed8c451dbe3afc78b869525ae075c1c0941326ba071c03380d50e1e21043da870d107e1bdc1298edd02d20f5c2118f9487af03bc073806706ea00241eb83e100f53b7e0bb8f929d7f0e04a098f6a9d771c5c06a4ea19dd2130c772425383be05dc0eb838128264d740e380670e6a3b1c0ed8edf188a0a9c06a8711105e1c941298ee91e463c7a129c2530702504c0bb873503ae076c76f8c45054e3b1c9ae81c70d2a130c75d92d71e363a847724ebb82ee075c1c0941326ba071c78c8ee31d4305a49a8425383ae0e04a09935d02ee3b1c0e380670e6a3b7c62282a701aa1c3c42087630d2a06740bd82531d7e3ec2129c17b033a075c1c0941326ba3edc0bb8ec7038e019c39a81db1dbe311415380d50e2220bc39287ab0e1e21043b1869509863d9496b8f1b1dca067c0d08ebb1d222ccc750826904a53d960bc817b038e1a7c349869b0d2e3c64771942909e213dc2958d189dbf0e0417d817701de03b499f8f929d8f03bc0768695279a11ac7d8942b1ec93afe78f92d7033e06847dc8ebf1d261724750826904ad31be34a8c6e8e6b4f242618f7282ef) (ReplayFast.packedGroup 6 0x1e9e9bc82a51e911d8e21180f108e2023c03380d50e2220bc3ac93510d13023c03380d50e2220bc3d586930d11108e34b80f10d2611c407283eb047a023c033842304ce00cc102870f0ec60a847ae8f27008201f437b883f0f4e1a223b1c0f101d608f40bb80671f0e3cac1be804100fa1bdc41f87a7079612a40b18ed68e1f03c4072869707d605dc349835d06be108c131826900ce0354388882f0eb24c8c35dc0e527023d22211c6931ed23d141508ee3155108f60bb823d0846115c34a869308b6117c22c8cf918de145468f8e2d1f5915d606a8d070e1d108e11e8575047a1a4c156830b05f6108ca0986bb0ec5108e11e941305f615d4185842309f2311435dc08f00ce3dac15380d50e2220bc3928edd281205a478b44f988ea3e4a211c23d02ee1a4c156869706160d741af857505f6504c0bc808f00ce1a546868c451a3a1aec23784f9054e0354386870f107e21043a387b50a1e146c2118f1b1dca05a40f8442386fa108a6edc3cb002a0df40af8ee489f313e411e46bb8d763dca68ec3eb02f2023c03384ef1bb60a9c06a8711105e1eac9b786950d263472686c23d05f611dc7cd823d0d260c2c23b869b0d3e14ac2ba941302f2023c03386951bb638ac06a8d0d049e381c6fa84f51bad343634a86930d2e345c68684f51a0538ae238823d061615d40338711105e1c947158f1b1dca05a408e84a902b538ae388882f0f5608f434982ad0d11376e34d869f0a561a547878ed50a3a12a46e84d1d9bae0f3c2f68dda8be301840a6423d82ee08f422b845b270e33e211ec23d02ee4e1c15786930be21d8e2fd8c44847b347411e8c450d2e0abc0bb869306ba0dac2f8939d1f2517c6715869f0d3614ac3b185f09c5705dc34982af0d2e0d741b58f168ec705e434a86930a3a1d8a68ec1770d260abc34b835d06d634740e48f169a3b08f46228697055e05dc349835d06d63d44047806705524daa11ec4771a1611d434b82af02ee1a4c1ae836b047a3e4a685c1d11ec908f634b82af02ee1a4c1ae836b047a3d42373c2a5264d08f62388697055e05dc349835d06d6023c11e82a51a163e541be87270d2e0abc0bb869306ba0dac0bc808f0f5221043da841d08723dac3738e8a847b019c06a8711105e1eac3ac8d1d1a0a005c11e4d1d855e342e3498ee29a0f21043da4cfb81320aac079442f813610ba67cc69508ba11647154cf7821a03ca554c06701aa1c3441f86f700fa001c1c147639bf217846fa46ed8aee380c2f08e008d133b8c3934179820605e20bed3d5188905e60be86950d2605dc0bc85188aeb05cc18593b0898b1a540c0c09b086505e60be847308ee31140bc8181082f18147c2418182ee1a4c078869702fa11cc7bb817982fa11dc0c08f7f02fa11dc0c08c4502f20a9c237847308ae023c03386390c621a4c34b85a326fa172420b80d502fe1bb42f38d22882f1c4441787ab15521c9a0c0c17d08de105c9ae818102fa11dc6228179054e037c078808f0d261a5c2e48d23098a179c68e44c58ad61c9c3d482d3108209a43b182568303105c0be846f01e205dc349869702f60604262835d06160d7c78d8ea71dc9131622b808f02fa11dc6228179054e019c0bf80d50e2220bc3d58317098a1c9c2b985750bce1a2220bc17d02f211bc07881770d261a5c20b8cf706ba0dac7ca4cf782fa11dc31884730c72168c62280f102ee1a4c34b85c91a3a15dc683441782fa11dc6228179054e115c078808f00ce05fc06a8711105e1d649e18d0a82f305f423b81791efe05f423b8179188a11bc23984570c7218c42d19377082e05fc3768aa98aee18147a444178e0a105c9be470585460aa47a4417982f213e6a098f3082f305f423b8c4508de11cc22b808f00ce18e431885a30e0a2aa467b81790dce3d1415484f9279e1baa0bcc179039239f267bc69f0d3a027421c84510d261a5c38accf919f617b467b470582fa115c078808f02ee1a4c34b817f02f61c5438281790dce0d741b58f6a82f305f423b8c4508de115c74281791d051c560be8477188a11bc22b8f711eba05e615481788e0b00f421c80a30e0a21043e087149d1f01cc15680f29d030fc42434e2d81361a542198387005610bc34e82ad01e604349524d1f85764cfa68cc69328351c86349872096b3037c07882d295534eb43764721857617ea38ac6950d260fac9f88486882f023c03380d502ee1a54349837d082e1c5407885188e2b026438788410dc2023c033869704ce008401981f5040a3c9c0208019022e054475644178132019c0bb86950d261a5c2bb851901e2099c0fa838282f30264047806701aa05f40bb869705565044373826304ce09a40fa8179273a3eb438788410dc21c3441f8703011e019c79a8e8f0082105a0bcc08f00ce035438788410dc21c3441f87030e2a01043908f5d1d060df40bc472180ce1c8238ac70f10821b84386883f0e06023c0338f371d020df401e817982f2028227cc5770e4d130634a869302ee11ae23b851882fb1a540be846b09f24b5c7d884c10e2a3d9435dcfcb0d760a9c234808f00ce07f4390c577070513060be846b1f961a5427c92d71f6211a47b98103098113e623584f90e2b03fc78f46e78556507a27cc17d08d63f2c7dc846509823dcc2e484f90d774e147af44f982fa11ac7e584c11ee6023c0b986930d2e)))) (q (q (ReplayFast.packedGroup 6 0x3c6406a843906fa1c5c20e87bb8f1a1eea040ca630c6218f4465830f03b6094404088cb04a2298c08786a10d3e070434a869d0d2e3dac9ba8a691612092c575870d05310206157810f01e6115c04984c308323d7c7b98e9300d60a9407c939b00760202531c75911971a5c157869306d64fe41ae4733907e1cca3dac08d01f609c402380a082b304540b281588f570a643d3c10d05ad1bae3758f728ec700d41de475d8d2e4fea3acc0c31ca91d56034806b1da51c9615686930b0a17da389c203045908ae101822a8e23036c06f85188e1f041c07e8e7c8e1b015496d46ed81324a22375c5c91f951b8e9ba8a6884c70264350869d0d2e4d6413146898e260352235c05100de4d2a219c4010105105e014824f8042020211ed3990149066e06181071c81022602b808882fb03cc016816282f301449a5417789863e6a065c2b105ad030e349869702ee05f406182b906ba0d7c18580cb02f24ec4127846f0d1105e606584170185032e06181770d261a5c15c82fb06ba1a8434d83730196030c0bb86930d2e0ae4185835d06be504c34486e3049e11dc62240cb81860c2ca09817d26ce232c37640c382ee1a5434986970196026c061819b006a10cc078846f06ba0d7c12740c38196026c637817d0186033c0bc81770d2a1a4c34b8ef31dee11ac77a82b506ba099c1af8037047a10ca235c1791de61a5406592d71dfa10540be80d10186033c0338f6d188a4ea49c583eb0dbd032e0bb86950d2e032c04b819b00664dfc065932508d63114371c17d02f21b049e785c927a111ae0bb86950d261a5c15e835d06be11ac127c6950d2e025c0bb819b022649dc0ce932502fa093c75381d31e3d093e76781cd1dd1032e637817d0186033c0bc817700ce1a4c34b8ef31dee032c04c88c9056a099c134835d03ea1b8a065c1791e0605f434986ed1dea0af4065875d0bf617dc3f784750ad61ebc3938efc849311dc68c417d82fa040c124824f082f1ed47bf424f82fa040c12481770d261a5c15c830b06ba0d7ca09809b0d2a093c93b819b0e1e1a240ce811308e21bac1538c44849f040c20b824982fa026c0bb86950d2e31bc124819b006a10cc078845708e21c14388424982fa31bc34a92d702f2019c31c86311de63bf477b82a10eaa31142d184690aee3a2447d93c482fb040c0be81770d261a5c15c830b05f60d74a0986a10d361c341b986950d2e1c9404b81770336044c93b819d1f921a4c1ae835f02f21b04350869f0d361a2474e86eb038a0a9c1278249188a298c23b80b70a5629fc2408a808e4b1a4c0bc86c10dda3bd412785fb1de23b2434f869b0d2e11dc23a8f050a5650b477e470d82fa05dc349869705720bec1ae86a10d361c341b9870f8d2a1a5c04b81770336044c93b819d0d260ae4185835d06be504c03980670d123a7437580df08ae02449a180d50f563b3a386c17d082f0bec0bc8ef882fb18f4318817d082e4c943ac85e3a80a0dac187441781fe05e4778417d82ee1a5431e86310d261a5c0be829d06ba0d7c20b8097264a49dc0cd830f033a00cc089836b04ce1e9c37544178d2e05dc349829d06ba05e477982a127c23bda0bec17d02f21b0420b85e31889105e20b817d82fa1c4415a870d0122024c7b8470d82f21b04637817d0e220ad415e8763188a019c06a870d107e1bdc38785c9278e3d72388c6950d2e025c0bb819b022600cc93b819d264a019c349835d04ce0d7c74e86eb012203543868711107e20bc3a3872503d60564767417d98de05e477b8f031de633e422b846502f933e60bc8f030126019c06a93c50e224cc477a4c6f82f205dc31e86310d261a5c157835d06d64c5418748cb88ee1c823dac4710e411d5634a92d702f205dc033869308e23afc2628035070e31b477d8ef71dfa3bcc77a804307ce040403e86f7107e1d549ef47ab80ce4da23b1cf871ed217247c8475981fe0404788470f8d2a1a5c04b8177033604849928eaf1daa3d140b393ae8d131a8434f86950d2e1a22376c179271d1bae76a8ea71e1d1a2604b92770336009c090868901e51aee0898f2c8d1304340e244f9a69e1bda260c0972706066a211c06701261bac3934179820605e220bc45727a90f5e22b83d6847b019c387417982f2116c22f845919f213046374179847a13e47bf80250c0a108c11e84f91efe009420b8705011e05dc0338f4902f203540e8939d1f1905e603386970e2220bc3ac81791ed2026415a8e7882f31a5496b8f8702f24d82314c0670c5113e621186890e420bec27c4689847a1a249ea808f00ce11dc23a8f591f620a840e893c501aa4d147b746899f0a11d49ea4423847a05e434a86390c621a4c1e084231efe00942d186050dda3d22211d3d5047a108c7bf842308ee1a2418593648d1311c423b8423282603c41f5823d02f2019c34a869705f60c2c35d8689053e1d8c6eb824f1a051a261f5808f00ce0354388882f0f561c946ed8f9b0d124ed23b1cf8d09523b5a35dc3c11ee63dc476a837d25aa12a439587b10795108e1f5823d08461c14622860500ce3d2435d85770dbd1c163828024884703c41f5823d02ee019c349869708ee108c06781d11ebe3e341ae835f0e1e3d547b9470f81e2039434b826704c607d413488ca884711dc11e808f00ce108c7af8f8d054203549a2870e884708f421182470ec6) (ReplayFast.packedGroup 6 0xe441c786449eab4cac11b4f4587160eda737c1f71cde50d279dc3ff01053cde1fc83d89e6b11743d94f3180e2076c079436f86de1ada796c03d07e210f403d8f2ba816028a793c01f254d3c8e1ae8f1f86663c6e17192d29df7077c77d4f1986ee0f2a78bc163006a4b2a787c1ed01464eac3a44f0d88ee3b92782c47301a93bee15e92b09df311cc1ee4ef183b638ca777d3bd03d93ba623992ca9dcb1b2c7454ee38066054276ec2dd06313b4e0f6874b26e20562767c43d01453b261dd85d525593b1e01b822c9d5f160c06a4e5f8aba397a756c28f051a1ada753c78110853a761c292ca9d3319fc25c4e938f664d32745c2bd0bf93a2696f82269d071b2c28c4e8180fa4cac3734e7d8df601f273dc4751cf30e141ec4e6f8dee1c8c11a4e6b80aa4a9a731c37707990a5623a80f285230a5435982908d8b0af4362835c9cbf0e141fc83ba9cb71efc2434e55875a175494985609c9f15741dd4e4b86be3a9a312c7d90c4939261c283ba9c8b1a643cc836487170e2c1c486449c8307443d94d0d80f24ce46864e3f8d9e4a8a71ec6f50d7938ee02992a69c67047c0b14e2d82d23432715c67f0b89376e02c941c9a3f008c954423d811a08f268ec06b070534660358f229a0b1a2c9d34c5180ea4b12211c46108451b7e03686de9877072c997485382063a02427c4ef285d213623193888e37045c38d484b8d164e92424c08d2819211e3458c509083193c959415983960562219c075086520fe0e59428906f072ca1b482f88b63412416c08d268d144e0618512904b017c113481d8d1630ea40bc695257101f6033807c80f3019c03c407b80ce01ea03fc06700fd174e34685d28b9f1a342e745d18d1a17422e6c68d0b99172e34685ca899f1a3c26744cb8d1e132a263c68f098d154632485508aa719242a94183811e060a11ac06b0469029604680a484ab024412a4185811e06120c4c08f03110f3603683cc81430234050441f8126107a1e5c06d07950f4603683d0879f01b41e74187811e061a11cc06b047108de0358236847701ac11d415f80d2057a0adc06902b50576034815c883b024c20e442181261082051c08d0145029e04680a685e7193417942f18c9a0bc217ac64d05e9128632584a0893f192c24f449d8c961272177c64d05dd096604882588d7b1a2c35e43198d220c62266c68f0999132634784c8863f1a4418f431d8d220c7218dc691063519d632386748937192c24d46bf8d161afa361c68b0d85095e04882568aab19242aa454d8c9215322a7c6490a9d204603893748faf20dc3eb472d906e1cb2401c83710051fee423882c8ed3211c3b446e5905e1b9238ec82f0e391ece41f8eee8dbb20fc36e479b907e1eca3ccc79b0f311e2e3cd878a8eff1e6c3bf476f8f361dba3a2c79b0e891cc63cd87308ff31fec3fc47e38ff61f8a3ecc7fb0fb11f463fd87d08f7b1fec3de47438ff61d0a407c825102d2036412880c900b209440246e990a61ba23f8c85310211e363c6880e8fdf1e343f847c78f1a1f1a3d2c78d0f4914ee3f7853a8ea71fbc3a947ed903a1fb23a6c81d0e991b8642086e08f3f21043cf475190821d4234cc84f0d3121164268698905b211434c482790961a623fec8490d31189641686248dd3209c312453b8ffa14ea00cc6e900311b9637280188dc31b8400c46dd8dba0062373c06b0dcd343608e80691d31093e0e4824e9a1719349ed4d038d1e501a67cc68b27b931be04c92ee96af02649744b478c9e4b9a592c64f255510ae04d842a817f025405f40bd812a02f22b1c6510ac510b604d842c8863026c218424580e60912133c09904cd097e04c825e84c302641304b2181324a1a132c09904c91b3634986cc8d03193c34044db8d2a136a26ec69509b9137e34a84de89b31a5426c43d980ea0f62043c06f010d02ee04a80ba8173025405c416380e2058a2b0c6510ac115a632885688acb19442b245678ca2159a041c06f01051a0e32786828d0f193c34346858c9e1a120cbc097032d065604b819489c31a5427043db80ea0f6a1eec07507b9009620a80249613030c9dd4aeb871a4aea540c055254129fe0618e6e94d3030c7314a638186397a465c0c31cb522fe0618e4e8edb030c725475d8186392238bc0c31c891c3e0618e408dd7030c71e46e3818638ea360c0c31c651a6e0618e3e8bc7030c73543df8da21ada128c5d50d6d093e0478117033e060a124c8250ed906f608093ae837706f435a81ba82f3176414941778bb2112a06ac07507bd009631e8631004a4c942f1408189ea3132012c8cb04a2298c08780250132093c3ae402594c618c431e88cb061e076c12886390102009406a939d0492168c62286c10d421a7c0e0810f0d2a1a4c9ba8a6916922d5c5ad40d58d821a8434f81c1021e094434a937514d205dc5a4408184a205e2012c6310c7a232c18781db0d421a7c34a86390d3a0704012939d0492168c622938f0b923d147878e851ede06842bb8b470832114459240258d421a7c0e08a63021e232c128869b0d3a00947788f051cf61144295851d08721b8c590402594c60abc4658251004a1a8434f81c1021e1a5404084c30dc622fa040c0e50d2617ec37540259a16298c08786310c7a232c18781db04a20abc04980f308ae02047868f1f1e1e39f403582a50986172401284750e1e)) (q (ReplayFast.packedGroup 6 0x4fca6494d3a89a4f8aa68c5d70ad1533e03a8073299b14f42cf54cb803600a411654c9827e4c42a22c6af2889531e2048086a98b1bf43d683eb0796002403d54c385423472a60c6df046d52fe31f8643042952f60ea8162a977139c0e24e7d890e39f43e154a780a2529a996c057265952e63d087b687b311d41ec54b7888252d61c3842aa967135462d529186664a420c4c4c3031152c61ca8644a95f036406b838700c200e2a56c4d7253152ae1528236a95301841de54a78216020aa52c471072a10b2a51c827101e172aa50c80f0fc12cbea5094a3147204fc59754a38272050455254a194ea2bf409d8cae916b2194445814110e9229ea5088a7027e22d2a50c13b027225220bec07102f9527e0398245005e03ca3edc7db03550cbe34b832f0d6d527633386cca937195c33752cd8db24b32a4cc0530109525e1cf94958a661532a49c6150c2e5142a48c4eb0a55522e279948b0c3e1854a47c5cb26761af2a46c693188a17de15e85f6a91713cc9d39486a9131acc35881c1037e016405e54798a7a51e29bac5e10a664dd42e5548789e6131aa42c5df0a6e172aa41c3390bb202dc14b548187520ec401c4763803e1d8aa2cc64d28b151fe331947d8dae1a0a7aacf5500f93b2604d809500620074764844ca8f704ec98854798b761582a3bc27121a151d604d809709ce1372a39c2a50f6551c693986bea8df1f4424d546d812a00b400e809728d705440e154698436342aa33c4ed08a143fe88690ff03424262a32c77727c5518e17894618efe20f4339532f82624cbaa2fc8050ef5515619b8095012e5152a2ec1310385516e9788d0aa6ef4ddc34c54598ef2342aa2bc8d5043623da87ec5330a9d42ee04c90fd217606840d1910aa17743f404a8099212a067c85d545589d60702997c647108a1ff43e8932e91731064263488f891a127243bc8b928aa21dc0a0888ea8ab04ec09c894c917321a4455813f1171514e20c85d0a8a31274a27c2f1289b1dfc3e9544b812a00b400e809702a206eaa24c01d005e089aa23c57b0c8951167d88298a887203c3c348239046209a8cac827100a153287ec0950132025c8579195034a43f2a20c80f0b9950fe07180d705ad43ae23090eaa87b0074017822ca8774b9c2e6453b8d221fea18cc6910631006629d8018a8730b7495e543789e61322379c6f3093950ce07180d705a550c63788826a67f4cfc3fe542fa6d2126aa16c6470cde20cc40087fb0c32153a861c1a3218550ae159820b048950a61569406a83f017405e541b97be2f241ce8bbca6371a2c2f6931a8633092c42187810631084610882130c895046322821325a550363ee87f50a3d5026048829f27c9501e10182449e6f0e1479b54058126118c3d953fb821a09fc05e53f983ae0ca40ca53f18cb61afa9f6c3f1225d4fa623a83dca7cf0aac16953e1855609ec102825e90a3214441853df8a664a0a9eec48d0991154e2998552a7b710e421b909aa7ab0b1494b53d18c121bc441c4f939f260f2a9e7d3e709913efe22d83eb1f7e0f3a950c03d04b310e40514183898610720bfc1cf023a060a005c4650b920a9c07e843901461c0c3b0879b083e10840058017254205fc12c53cda81602829e4c099056a03ca9e3c115023a42329e2c12d18b54f0e37086f8a777018c01c53b78da21b329dac66b0c894ec606f80dd0d9617ea9d7c5670baa175c05f53ad88d215b41e653a981e2037c122802101054e9e3f1885b0fc2203c2f085cb0c261af29d2c35d064e3c8a16cc28b021a02f2168c2d901ba0b429ced2f10f254e6e27680b703894e665c885af17154e563e4938fa4e61af29c6c5310a9d4e1e2459386925f14c4497538b89ea33e428f93898ff2216a9c3ccf9093a1f3442b41558dae1ada0a7c155003e053a9c2c5e10d7d4e0e3328680a703203c9ac537f8c96209a9bec4770bf94dde3a281aca6eb15344018814877f193441343b5876a008c1df536f8ede49b29b5c05d08820e1c1db53698fa221129b3c7cb1002153430f849a899f13dc267536590861fc42e75361904e203c2e8535d8c7e158c2b0806307120eda3c2c78525e24f8a9acc5e10b9d4d46273934d8322136a9a5c54100714d1e27984caa68b023c04992a3091a4d0e3ef933f8f9a1272999c6550ce54cc615a835ca65f20d424e86150ce54c9e2a0853f00714c5619886b6a5df0b1413a52e9828206b2973c80f104d4b6e3c0873ca5ab1a643088672a593210c16e8781063d4b1616e831ea577081413052b98126024495452b388ee17e2958d3ef0ce54aae047808d03ca06aa954c5330ba14a8e24684cc8f5f01ac3d7939108364e5c0078236a543024c23287b2a53f007c113529389ca137a945c38507ee4b2a944c05d01754a1e2178181070e4a9293bc05f045943be9d587a8a1d70df41f68fcb879a3efe27c807c909b01a4254884d2592057a7dcc04500d203e47db815926aa1c0a7dbc1a501413ec6328822c9f5b010c08083f300f93e6e27581c49f2b010c1f383cd1f2713e403d4f91a1de15dc8754f8d80a202ea7c3c1d5024e06527bbc5d908a514b606f80dd0bf5149e29686a70a4d3dbe15782d29edb043c7b5c057253d3da607e8049087a02927b2c195033204bc26c4f5f80aa10240414f5d80b205427acc04100f9164625f85108723162c2c88644871f) (q (ReplayFast.packedGroup 6 0x1b7c81681650a3a225a0f3cfe9070601d4037884707063fa40f3891d80ea01bc431906f07de41f2431c3e9090b0f8c83941e7a0b212147f4838300ea01bc0f3902d00de0f8c81541e79fd20e0c03a806f03ce211e831820187c641820f3cfe900ea01bc0f394e91fe5079e10084ef0706218c42381e690c7009c00d84eb029644ea0f3c20107063fa414284a903cd0a16038806f07c640320f3c3831fd2416448e82010a263fac14286b70da21b6433e8467039a279c4f185b5131a218c032889103ce53d440e451389de03ac073807100de00ac01386950dd6131463684a90a26274a48ec06f004e006c0a88e36908f1a94358852a850b01c40378847050a3f8c80b8fe50cfe4e3a423c06f07ca53a47f84285895203a40378029123a253c4ed8ffb1fc23f9414288470666417c12f89be93b71ad435786a10d66006c014867f044e4b34189494f803600a41468226923b12a435983e11ffa1acc0378ffb207e15a4423891d129e086c4ed4feb9fd201cc03794e91fd53fa61f88fe8a46705a4890ceef00f13ff633f94e49feb09c40524fe987d60e0c82c83e107ea01d49198e9924b5154629e856087070f84015801b076e009c00d815107050dc6a658370890b0f8425e4371916a0dbe1b8836e87070804a108467224241641f0807100de0fac1f48fe31ff612a41c184850a3612f2242c06f1fea15747f484850aa13fd604680931fa211047fa455180de01cc7f581f70aa201c47f181d300ca4e5c75d93c10fde13fc11b86b901d603a4037856b0bce17f47fe4383a8420fac89083e900de3fec82c867f07055086890905929d201d40378ff307ea45149cfc67f26270f8425c514386d622d2894c77f05e944967f783eb22614486890801b00de009c1f581511fdd448603a94e9226143d6337931305e14166a74807520b20fac8a0505980de3fda7fcc1fd1a39211e013801b108d155610d82f528be15527f6c1f704693f9e152939e850b0a144124fe5804e006c0a94e39a81601e271ac02b003613a41db4a11a03e0cc40ca49bfa0b209b448e48478672054a3ffc6610d011b8e015801b0ca20eea012c02514c50806a748200895751849f144a58056006c1dd85d5076d0e0e1f085c68647185c1784201890623b4100807500de3fcc1fa91452282040c89d8eb9228601c487a8073224a1b8c24183e101b200ac00d85210a4644440e581691c9e53e41dd91210d6e152402081f7286a1be437e87510e9a08840f681f104d206741af833b017242740d0826f22060c8c894420187d601bc7fc806f00e63fac0388fe31fde03ac0328fe703963fdc89d89bf08b60fa41f181070cfe211c1e384a5095608042a88383011a024c0478fd11fea3f9426b94b68aa301bc0398feb01d2036415094211fd90e0e0e58382840301bc7fb8fef0cfe38e40398feb1c6a07dc10081ff1fd21ffc418855d0aa219bc50841ff840207fc374484780de01cc7f580711fc6019443189e329ea01bc7fe8e35108d53d62bb82a9272e4e441e8801526d9211e42386cb13cd53be29e8562a9cb171c2e2853d0acd532e07480d90b8e175c169538f866e0c4a2d0c77705e916762d086330b39464e0e59192a33745d40b491b29c9f00ac00d8e4ea1831574a6550b5a16a466c0d190c0a16b06940cf90b4a61301d4038915b02ce44428e1c6550d79458e2ec80b708a9457e1be841ca10f20cc818c77705dd409ea7d90628dbf21ac8e186df0cfe275e013801b02a253aa4dfc07500de3fec1f48ff28dbf1b7c43589bf204e059c0b491c300ea01bc25a840f072e23b4472848b2612127a4dfd02710d61b7c0b38169210e01d403789a513ae103c4df83970a3e4c042504fcb802e001c7e546dfa04e040c84380e729ca21ac075807500e601c49c7915f22c2456c8a9851708b615c436f823b05521b2c8b1502781ce03ac03794f5206253bc28b806f206601d48168073204e15c4a8488f8a9eb5394a7a508781ce539443580eb00ea01cc84394ef0a2e540ca84c6cb0b41541e03a807100de405c1f4900eaa0701d447488f9271e0f1ca81950580ea01bc81983e92059540e1fa91c4968f19845a354db8666536aa80c04300f653fe1d2879f0df153f6245930ea9cb5394435513b80ea53f41f583f1227553f603a806f1fe60f8c7f854eb80e201bca7554e5a386498c33f834901d6039c28b80270036054403890f329c953ee1f583f1246553e6015801b0ab60eeaa3ec5d7259d498e332831128f9421e03a806f210e498c1fa907aa10f0fac1f49086a9ef0fac92154f38bae1ada8e1d30b238553c609f84a0a38753c403a807110d64e3c8ae94f3238553d69c7886aa9e34c2ca7b94f129e953dea7a807500e20fac8c48169238553d62418896a9e701d403788e911be1294208840d0b7e16f42d2839711e623e4298854d100e51bc4724f9586ee3e52a78c06f271e40baa77c0eb01ce53ba841c06f210553be3308516a9d743cca758fef00e201bca76c165201553ae03890f300de40a2879d4eb02d205ac87954eba21a4d060b3915682bf08dc9a0815ea9d3009c00d8150a9cf05a48dc54e580de41a29c7c8ed03d2236a3f9d38f0fe5538e2fd85a0a9c3179c35e54df86c653763cc885ca7370ce49cd54db89ce06440df54d989da0eda45ac0e901b20b5a453c8a71169535e27386b6a9ab) (ReplayFast.packedGroup 6 0x85c17a4a37827e050451b53618d1a4d829a6c68b0ff620cc9f5494381b2250a9a0c6110ff54b9e9739358a627078c5455309a21a147489a52c982824a062509261a89a0bd24d0c0d91341496e3249166945b07a451642b384160acc13352338b4617028cec12102a5460e2ef9260a2cf1a348b35171893a188c178516b8d224b228b3c53326c1458e325814126ed450e345913b8caa4ac2890d3ef0ce9430e2f384f50e5d430632c92b098fb1a443468c7c9f833c7428e8fc0a1731a2c3468ce69cfb040c73e484781f2211a82fc6ab2889417608194c49f7f040c7df484d83a62132211c10308453fd60238ff49fd305ac9a04fb78bc2522a764c4e91d9106260e881889d9f03f47674f2d808a3eda267c48f099d3c1e07e8f2c8e3705ac38d4849807a2122781c4e71fd11b8e22c86e29dfb07644c64383808a0e0a77ac4ed22c53bce09394bc9d7f169c9c6415980d20562219c10f086520b607b882c902f030c40b4935811e1a540498f0325ae3bf40488ef528263bcc75f8f070c7218c449a50598d2a1a5c825c1d70331144e073806f00ea232c34a80eb0d26144c28c8a68923b076448e47ff8d9e1ffa590c2b31641268e4d1903f0179411e217842d006e0e4c9a68264a07f0084011900984c203c421650038d621a9436686350652136a7fec5771cd13fae30f84cc9fd3064426e4fe38d661ac44fec19109b6190c96949b7811e024496249a381ba037c1308037085924d62bb85a311f5249e239928a924706b40a089c891c71a2c34789fa863f0c7c46945cf8c9a1a44413431f92020c7c471864d0d4a024c04889a32572173c9ac94850ba2177447d861f126a527449184ef251e27c4240850513f9248e352949d09de175c94789230902141449349a98b721a0c17d859a926b24d42eb8a1493471a3432692e6922f12c44d483a11345238e346864d012602449b2808d01224a043028274863f1934049808d01220c7c2eb85d51372245c34692e726b2174431088e312574a0413a48e3858a261418c8fe2863f238c326808d012226dc2ec892b141e1a347f48275058a2664973868d011e024c04893590ba2285431088430f020c7c1a1897a9fd31a3494048e39fd223342ec88e29fd30244046821b04ee3f963b592f10ede1934177861d0d313f8e4b7834313793f8640d876f04e93f2e019801f04593e36320859e9e1f04047344f0b8c860c3a770c0551e153b4e23882b70bf139a67e594c09ccb11dc0ef86cb0a29393e92592570b92484a725c3a10aa5229e45390c32339279e2d889e69c6b1f7c3f1880310b6153c30992fe9ae70fac0de4d719ae235cc2ef8d749ae3179c2f08d70986f19ac29e859897774b4c13d92dc96af05049c34a119782279e2da8c0a937f0e841cf8bba878700f41e1491d825e52ca44bc10b1f19219607e845f0479218e322838b0a8a00e2397c655186e1af2371c379086e107225ec58307b10f161058b56878703dc9e6807886e32b2c56f821b15990dbe08794c6850b021c04280df02df008c96540d981b20dbc0b783eb00e201bc809416f86de219406c83e102de0fac25e950683cf13b40e2416f86de0f14038806f2a0e0364142816f2182400a0b7c07106de01bc1e283e110ca1bac06c82850dc638d4a83867f03ce0dc4804810907d2116c039900500ca012c0fb886b120a218447482a1078e0f0c32c94c3046e19bc3ab883110761b843ea872f023605bc0e684ae878b0fac06c428587d60a121b7c0d907d60dbc1e2886501b24c4c037867f10c5217e246849a89771af493a867286df079c4df816509760f840f389bf02ca120c44b8e3510be041c0e580d907d20fac371807300de10d442389e71fc2412c224836f02ca0a8448e436f81b201bc1f583e91cd239940f381650bc6219482f836f252e21fa423c045108d279e1e2939f10c9276e3ab8234937f03641e2886507c23a641f59504923b041c0e5845b022a24724c6c4d7032d253e9ff8765281122d624b8644878b0f140f3816710d5229e0d2819f21710f1606c88a7116a0f1444848b5914e01bc0f3902f10ca217c0e5811500ca22d40839372916b01cc03790470542450c82e48a780de079c0b2902e90cb079c09894eb10d512960e984a902b507ce1628366837b0fc41fa925a81b3079c06c81bd02624c2443541bd83ce036401f83e100ea01cc03880ff02d6129443288a7039645ac8b883f107ea120c0de918323161be437e87510e9a07cc038807500e645ac015801b1c9e0eec8b3854903ee0b1411048a781b2079c0b580ff007e120c8904865894a036407f81e7007e01d4038848310ca229c8bb486587c2079c06c84a507e20fd443288b500ea01bc46580710056006c77091832312462c33f94d906e122d608a8e4b1169219625280d903ce05ac432491d80ca4dca453c1cb2465221e9d580a0894b079c0ce88a68707069407c80a281b301bc03a907900de01d40f38071201e03640b2902c81b301bc03a83830a36418c0f3902d020e036425244bb88fe221a252c06f00ea396446583e1097212ec33f86d509d2247425286b681b301bc03a8071201e072c0328ed300ea01bc0d28fdd01ce036403a806f004e006c0ce819f142202e2423c1a51e1d12ee44583e100ea01bc015801b110e0edc1cd906e8707079c037807500e2403c1f090790976))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c3468df4ac17581496e8562a76b194429e93b4a8bb1a34a2e52d5a5aa1dfc177861d0c2e4ac2a1bc48d286d57962a0853f2bc94b7e19996050baa15842b183ab25be5792648c48319215826347868d1b69581e2b085690a82089a9bbc4ed0baa02cc9bb5463a8c63732b02c6410a825662b01c1512bd155962ea95651e05580604a809b08a15746245942e910b036444245a390c6579401384970b45218e01984972ba10976014821504ba03ca2d1c6512ba2218c961807300ea03a42fd85a2abff025c0179598abfb0d4cadc95fb867a1b6a015c02b089557e64ad89592bc9323e2408483191d57de21795f588de11c49f555f38a6e177c2e64ccd8d1e1a3466655f18906324aaf7c4f1198557b62378516abd757ac66884f1198957ae27a84f3197157a619981beabcf16d45bf51218c8e4482af2c33305d200e4af1c18d2b310ba617482eb00714af632692bcabc31a349ea55df858a31c2aeec68f0d1a381296ac83d25a9576e6338d4d2bb30b141b142ab85560982aebc84325ee49f2aeac3870859574e20c9486aba3194434b82e90a821912ae7c4191f6d573627a95cb8cba57262f086bcab8f17b49f846878b721a1aae2c4f51a6d537ea6f86beab871064ad655638ac2558c2b455c18d1656fe20c88271086203c93995aca6cb04c49b255bd8b3e166caddc475259554662ea9518ab7319442ea9290ab6f169430454878d1a210c97b84f3290e56d630a8d04ab67082411355b182e61332a9dc48f2a7556be2f0865d0d7d56b62f085cb0c261afaa2ec68b0d1e381a179c64d0ffa209c978824905e6517413b55ab84921e541b1545d813a5172ad4c131037d421e10d9087285955d63479574ab4356840d755a78b4a1592ad2c4e713fa40242ea9564a8c736d4a318dc690c71a5c01c82e910c54c5e27a9316ab4709c417a5557870e10c2a31c4f329c14fae3679556a71f1964aa55283a71e184430e9462a0634fac94188330c4240c2ad0c64d0e7e1d1497886990c3a0bc2acfc48f098d54de2799536ab3b086c5b7559b84362ddaac9c63f0c6a564aaccd2d3056a09829c7c647271d565e32392b0ab2b086c5b655938482168a338c6470ce1564603083b8a71f552c3fe8617271d421e30b90868f2f1d0c3cb558f8c9e1a5c17186650c8952dea5b8260ab1b086c5ef558ba4de36b2ac4c8450fc649bc6d75587891e36b2a37d49528de201aac2c48b1bb12d8e10d8b62ab070e8497c5581a57e5252abfc13f093952de2a094b6aadf1dfcab7557d874250baabdc39f09354a4634b9290aaf305cc12392d2aaef17b432d86bcaaeb1234a17557387424d9aab8c4f71bb955be30b82eeaadb04fca8a556b8436550a53ec13b14f9411e313862b0b31400e25490a29fc71ac47f1904708e2400aab4c2472551446688c8806aacf13d435e534b8ad2158c1d9934aa8bf517c17a44ad8fb21f4432e848b09ea12b2ab2c33309ca064426d863f0c864b742b384410381558e32092dcaac30b8caafc66b061d557610b8562aab712d4340542f8c9650baa4bc64b292e2112aacccd9198633e46744a2f827e28ba316c69706660644316546b815a51aaa4bc7d12991513ea2794c88b6716cca4b4a7383ca07845394cd599b617b466a55578cc21b32aaac6cd0bba172aaa9c6550d16552aaa8c3a10c9621143fe91670f7a200c21f826f1c9527f6273833313f952c61c994b0a25344a434c503f84360bd2804d009207e268c199819128d518b626d862d0d6d402601980352011553e0a09514aa9b016c05d549b83ca39122d4c5a929355456a499514a2331f442505107a20e44640d090a68efb1df43bf87d10d32186c24f554b8c9a4ac23fbc4f50fed55261c6846d0859551e205805708213c6e0cb8f1aaa8b197468255438d1a14ccaa0d2bf0a9d528e3468533294554fe0a09344a62b1a5c98a553d83ca078455e45a18b4219caa9dc4f7098d54e632e84f71a094c4e9898b12aa6f13d46e95535866a0552a99c81510065252a98c6470c92338250dc0d9135926ae06c89aa93bb277427a8a1aaa5f0aac133552d806600d413380f10301546e07680ef2a3554ae15a81d706b94b160b992c4aa4b00d40118150805700aca9255298c9e1b5435b4b01960219caa93c6591bd554960758180aa471b44a4e420f841e3b72a1cc6910c9a50e2a90c7d1100d547e23882b72a353fae7f5860d0c1e1744a5084cc9fd7210c9b092f71fd554761ca83870ac1546e13380370301540e6559503196554661d69478aa2f07540938196aa2b19cca89c8330eee1f2c8b855118c461272843d0870ce9532e7148e050d16532aa81d503196d543e41a8674aa1b16bc890550b906619d2191c7fb0ffa20cc97883230cdd542627b8de0aa0f14c42d391948aa316e42a85505a6d2127aa65d28d2995538632d94e0aa073edc65654f98c0a44e29f6d3ed1fdd53d62f38dc6a9d746c428e921ea9b3050409f8a408b43168441954cb891a521a256c49b07c612b297cc48d25464be424d54c5804608b20aac64f02a953062ef8dc8a97b214433945d38a6e17b42e954b7840a159aa59c1412621522e2418d74a8c312c42925445875a159aa10c5e110390ebe1d78454a7df203c42c86bea79b0ecc1128566a73f188417852e78d164b9a9c7d2f105e14e36323864b19694dde1d98454a6cb) (ReplayFast.packedGroup 6 0x91c2b38ef9072e3394a178daf1b92460c6b34ce58d1a50bc2f086c310aa204c2e6853717c1274e36f84f513a52ee6425867b0b7216fc2d287d706663534346864d19ca21143f18bb916f250dc5b64bb98d1a19343fd88211a622ee4699c2c50c12120c6b84d318d1a21143f1931b286e2fda672c64d16d2319e34687fb1042319c6e48d350bbe3192633c68d0ff6208498d85e11a62319616286088cf719ec63283330322581442585bf05c6563c6df9599092a156c01081512c39319642585bf0b721f5c326945d0ff62154a318c6702e60cccb028d33109519ee42582d10b720ccc2ea95b90cf219ec6328ce5032235b43458d5918e60b147c54d6dac0a0b8cac792dd0912159c1cb942e99cb1f5c42585b92b7219ec63285bf066633946a6c1732c0a34ce19982e32b32563c697c033006e125a672c64d18cf517442287e3291650dc5fc4c658bee0b446998c471b9a371c16285e724451f5e1a987d698870ec42b24b6f827e513a500c64313d71254acc80212c051f5e19e833313d6212c3eb8a011b2e2dbc17188632c1652246724b6f8b7e11fc6b64a0193d61934425868b14021fec42a8a0b2aaa3392505c33310c70b8c3329599006e218a500c68b066627acb02864d10961fec42a95a519ca13bca708e130cc60b8cacc91c30d851f5e4f5864d1096280434687fb10421f5c6a88a0b18d62adc16285a50b7218244e2c5df1c291f5e425864d13d6280419985d52b722714ab284ef0fad271619985d513d62714171960a938b4ddc42589eb0c9a2804346833309da17543fd8821138a1ff43e686990ede2154adc96050b723a242f085671c360e5c246849f0262070c9f884411a9648c463249c5938a310c6978ab70bc20b14adb4a0198ce280470c8d4d058a2adc34585a50b721fec70988210bce182255bc4ed0baa0cccab183b32c024b7a42bcb6f058a2eba3ebd60505c61994ac792d32c16122412383c50b7219ec18785e102ae1b0c42a885710261f5c2e686130a6e12bc6ef49eb867a0644b0681730c9a27ac42287e32a1235dc6d28db11ba2525c55b555d8aa20ea424b4db1891a49f426484f71b0536966cb96111bf135de6d88d7724fa123c6d255098c9a583442287e31b7637d470c848d2a1127ae0c8960d0c9a212c5ee95dd0ff61a6442288210ede1f8c4f5955ca4630b14918555d83224ddc27685d502e6025c6a88a0b18d637e416295e52546105491885df0b92385493685b92ab927ae0c895dd2c1a193442287e30ffa1f340b985e113d6123495184152bc127fe2f084ed26360b14918853d13fe5792af0c4ed0baa112c1cb849f027e2952aeec1912b4b58343268c6727aa3532918c5d50c1216942288563013a085c13c51c38bba179c70985b90482166a70dcc591a820b1470d49eb812e06449bb89eb2bca31646a082c52b72386c0c885d5031a563c2b083ab092d386e2dc867905a217dc918484babfa212c70d8ca50902336270dc353066632ec0c8884b271a139c67284ef2172386c8e1548983be5224997c0df0a2d470e85c8cb3238632da425c33d1095386e99781be909719344258e1b06a657f465d95a519c9570e345868d1c51569627784811b3e368c34685e12b171fec42a86c29c37212c3268e170d1a1fec42a83531976385c6728e1b2aab13bc2f086c2a96f11bc2164dbfa5a60ad4a5b484b86a60ccc65d819109ce33942778dbf0c9a212c6258dcd2bc234d26dfd5a92a2933960c884e72b4a137265dcdbf271a32ec6728cce901b20e4406857899cb33348608cb8997736fc65d8cb52bfa329466c938d091a3394af7928e99770d4c65d54cb89de555265dcdbf271a32eca6582e32b15470e2f0884324e6470aac5d5fd1b7e4e34ac58ccd108a1f443f1961eab4f05cc9469618ab173264ae98cb6a997450c6734cbb999a430465d536199ae327c66695be9c0704fc4474dbfabfa36fc5fd83531c061934aee88450fa2123424e81312aea0e5c42187f124e61f8c9b094cb2c2605cc171961ca9973654ae18e1aa6c355d470b8d9f086e532a701d5dd0c9a21143f18dbd1b9635fc20c958a9b7f36fc5ed83530c9a517470186152561362e98d8d8a9c071934a2e87fd106a4bc4a1783972aa64d8430b86571c0614f4ad35361a8ba552a155c205055536feafe8dbf26c20d4cb0d55a78cea569c17756238a7a1592b0dd61b1be30b8c246868f0c9a2114aba87d10fc60e5c24e81312c3a05cca1b8d0324fa37c2b0dc2e3091a1a3c32688452aea1f443f18397093a04c4b0e81732c355876199961cac3750dc6818d86a6c30d4c171868f0c9a21143f19623091a0cccb13841924fa05cc969824726c2184c31083330c9a1ff441a866f257a1694098961b2c15589eaa98d96ac47554c70c5509aa1213226dfc3531b7d562627786cc9b7f588c6df868f0c9a589c20c95890c9a521ab13c64d1b9a19542798d04ac4736fc326962306a63602b12c1e906cd588e347884324e635f432a84f32b9136fe347864d1aee210c93987f12c460d4c6df5623ab8636eab10c4ef098d569e10b95a6ac3f0ccc24696192aea12740b9839702625876b0292dd0ace586e35881beac3350dc9518ca70832339ab0bcc991956540e65984192a055856244942eac2750dc9518da3083238a2b08c48d24f952dea5b82612c1f008401b83b6ac1b)) (q (ReplayFast.packedGroup 6 0x313c3468649108649cc69995392b82360a627c68d0c9237e46f28d97091e210c20c92f718b11da6040835310961da2533c3330066578a3b4c33309da0b8c324876914ce31aca9c8c4f0d1a331e32493d498d71924346884325ee31ac6f28cdb091e3166266957922cd299e6638c591bf234cc10d82c50bc2154a3b4cd511a8254e469c45538a66215440087691026154c13c8a670b95336e3468cdb04362aba699cdd12b5e37e239ac09b0e69340e4018ebe938b17844e24b7984362de2040c33d0101337e98c82d29993364499d86c298bf1fec42a8cf8985b1064aa84ab989e64b4c0b98ab89577192c55d4c2b827e1ff495e87cd2a212aee279958a956b04fc8944aaf882a0b1432486990ede09e404e8827100a154c1cb844c94db1fec3c881f281030204015884b06a651746dc817314da2abc015953706a6517455a8de7197a1784326958a956b197468187e310b6211435e864d0bc2337a557c02b2a6e0d4ca2e8dfb1ba633242f0865d0c9a38f2536cdeb1bfe340c3f188450c9a338a533c09d072e105422640819b7205cc4258a6d155e2aec0408a67156a314c2f086c310aa1f74a1b8c3e94cf02045338c4d18be07a43f9c65d0bc21fcc28f4abb98562ad46164aaf94da19246dc817306a6212ca2e8abb28ba210c97b87fb0f2234cc5578ab9ab6a1322557c2c50ff621543c89625155e572c55c4d33858a58946d94abb9b6219243fd884310aa4bdc55d8ab5099234ec30a95c8957734dcae58d42956b340c3f1885b19f129b66dc864902e60d4c425945d14da34cca2e8ab494db315c6318c3114da340c27881e928192ad63fd88430f224bdc0f981e91576340c55a4d339a8e34cc69f4db990960ccc3278db8810313cc04042f384360bca6dcc2e30cca327a6d9c4f309ea2aba6d8c4f32b8936962f093ef1b2314cc2e64d8d8bc2173213bc21b04ee202640490fc9b171a5ca08959890970d4c4258d7a9b0f139c0c8900909b935ee273819126a2137c6bbc1df2bd935b6346958090131dbc404492b858a24aa6aec8270a6651026a6d303273a0bc2699d28d1a0534c63f18c329a4f143421384dc99cb00847714cd788de144266ad2a319a352842e5429580ea0a52666c49f2a42525265dc39f2ae932e620c83a110be4be43e78173101e55a49694cad8742574264fc6972b324b4c0198c9e99570e3c06a4c9f806e125c1084c9d8c92550a64ac68d0c964afc72549eb804200cc4f54c91837e3d740e04c87827e4a0233cc56100c6089a015c679005532062df84b498cf16fc3ff4c338d1a21122d1c67324ea1afa015c02b0b4656e43678cba98431bc43ca45a38056168c6668c33195a192c1a18c2127aa321a4d4c53d135130ce2408b809837177427793ea956f0b145d44a0182ca147a4ffc647228500ae2d189ff198e00ac2d18a0113fe168c2408c9c94170b145d649ff8056168c4ff8a0b26ee32ec2ea83ad0b7e15842a0853f2bf1282e4ff85a3195a336c325936093ff00ac2d189ff14030eb49bb85d519760ccc2df95630ac2025caf295eb0dbd27fe65d85a32c2e192ca2e95a7141511f6237842e805732ec19e802b0b721694a2e85a308fa335c6438cad184233543258959858a208a23ecc9128ba120c3258c1b190250c4699402ba8ba168c931847d09da4ddc2ea96010056336c66b8c87195a30844ac8cc70c962adc42187fb0d3205cc97b88210ede4a8c20a89fe8057168c648847d0baa13b4b00802b072e168caba95f088fb11f42d18a01193d2ee697b84c8940311f42d18c9908fa168c64e864b28ba168c421884525ee1f44171961e88fb168ca2e847d19b6335c6568cc70c9656fa23ed45d1772540c23e8a0119292ee66688cab1926192c42284ad1971280620c864b290e11f464b49eb82a206fa4e9c4831ab9218e27a94e08b470cf42d1484b8322139c1998a008b470d4c2d1467b80ba070a2d1c5a30cf30644199884b09ce581417189eb2b1d168e33c85a30cf51f5e1cd942e8cf719ec3eb864d1096274c43149f9a9021582431d45d108a1f8c3fd88550666218c0b989f9177212046c84bb98902362a4fccc33290e13cca1b84192aee35ea4e9d3770baa19ec33c87d71096274c1d6960693a70ccc17195ff00560e5c9bb85d528ba19344e98bb91b7227e4af28d26977355d45dc402ba6ee13b42ea802b2bca15825dccdc91ace16b45dc49d386661754171960b02e657fc9bb945d0c9a319c6728d2713a65792693c5612b1e0e5cb0a4ce5a63636ca633c33305c657fc27988450dbe1f8caf284c90912563a619cd031b0e58446d7467b8cf21f5c42585a30cf52776ad4849c8b47212c331853d0666194434b82e32b1e168c431818d13ba55743528683092e0bec1c7859e93bb14f4ac7866326ba1a94aad45a386660b8caff853d0baa4ddc2b083ab0b4519eea2e864d066619ec43187fb108a05cc42a87e328c627746d08df11c0d2776a1b84811b1919ee19982e32bfe17549bb867b075a1584af289dd0dbd19ee19982e30baa582c0b9945d0ff6211441088550fc6518c33d9437291519ee7008d431ad6317c2d68d328cf3212c33c867b0b7216fc2d287d70d1a19343fd88210902120c6938d3318652ee66338c4a8cf319ec4258bb92aca0ccc0c884ef2c0a56e433c85d50d1a16e42fb85bf05c6563c96992dd0912) (q (ReplayFast.packedGroup 6 0x4a9a39ac21b20610bce12382f28b4309c41e1433fa43a181492842f3882a174213ac5330b9509762388734843b0cf4171821d06a609d4a2e8c6a843b0ccc01584eb04ea064412e92d3048e0cfc04e85a1033a146c10e42778cd6166a10ec64904ee0874179868b2aa624ac61242f38c920bca10ec5af0d1a508410e8c5713d7196433842778b5e192413b934d1ab109de2d79421191a09dc61845a193d632cc6238dcd043619542d049eb8b5e508465b827718952776345868d1b991af61d08c2c84eb0b8c13a465384362da219fca67005613ac1999599038600840a8427586a609d44ee95c306660cfc2f68ab90c5a570c324865319722fba329cda32a7236122f6c3330322566401584eb13d50cfe3248dad1b9e0cfca9c8db6867f372c6e78dad0cba0ccc0c892d3048e369213ac3530ca609d401586d92b86299c32484eb06660cfc316949109de32440b985539772210a19fc33f17f5127632e876f0d7909d6324849d1bde355c71495391c0a577c638802b09d60ccc0c892d3048e070404e95ab04e9127624e95c3005613ac1998be51576154c31685e1155e19742f64aaf98aa2abc69e4553805613ac6a28c611bb20b1432e85e1199e086c2a986be955f3164a17854b1a6512766f98dcf091631d46ad95c30c9200ac27582c5187e382461987d10fc6127409895e902e61334557821b19d130fe01584eb066606449698247056a317c2838f030382105404e8fe1255130e6a6e86be986b198c61f4abb869e0d4462f4653867a310432986650666192401584eb157612fc3278c9f02e630d461c8649197654e46b44c39805613ac61a848d0daa12c4a30868109de16942648c4f1c6a314c10d8cc0986b123434786d50c92210caba92f7073e13246398d74957736aca9c8dcc8ca731043328653091a3254299868f097e193c01584eb0666327c0b98c631576178466a8c4d1a5230d45578d330a9655d255dc48d192a2aec61c4c6389d60d0255dc48d192a1b543248c6328c213bc55d4c95873e16c4a374c63891a1a3c3248d2b18661f8c2668aaf0436325a61fc6d5096216f434046538d1e0ccc63186530cc632542f085ed187e16cc6d445ed89ee313435e817310aa17b49694c95989616cc6e44c638d1e12fc01586d50c9e0ccc64f817317ce17846268c3f1a6616942d8868109623582626c65d09ee123c9e786bc98830cf462043418daa12c4297433f867e0d0462f4c41805613ac36a864918820d3c1a88c5f28ba2eb46268dd71c0e19742458d05285e13bc1cf94611ad531363248cc718c631342f0865d25f931ce2779460988319241a7835118be517462093d51a59317e19995ff00560644acc92ed005203cc21385031e0530b61cf8d5e97df372cabe8d9e957734c42644ab99bb232b46c749dd866600ac27586970bb654a2316c48d2b0d16ce2d385df1a65097601586d1066657fc27581910a0a56641ab8f030c5a0d540148fe325da349c0794213a94249f2015c25d0056084c706868d010216cc70742138056020412e82131c3e0d4c71086551bce13d4a5e421386a6084c346825d00562774aa595532a4d2776323913b19c5202632390c084bb0b8c12e48038d1a575a3b7cbef095d17b612388131b2109761098649228609722d0d5a90b41097619e82130c8e0d4c12e945d2a190976109864706a60974179cc731a72339a12ec21306a60974199819125a6091c27386470d1a1ff48b387cd082a137c24489dc84bb0ccc0c892d3048e34d46258dcd196e086c40442138426020401583532b86388c7078dc50c96317c6f4421385c60cf4040821318d2336410d8e1706a6200c32495c30666353c12e8df7185a1a6442184ed0ede4bdc6a3824719924b4a12ec081042631a466c821b1c2e200c12e8c951b29084e19e80810c920d4cae18d3f05c6020460a864901020d4cae1880310864bdc3fd88550bda0ccc60c95c71a860bcc6c78ca51b3a2aeca1b8ab92ad619ac2ee8173078a16942cd82132b310bce040880306a617b460c86492b86210c3fd885525ee0bcc0b9943719f237626a3c21b24d90bce04083530bda3064ae182f29a871924ae98c950436333a179c64906664b4c12387fb10aa33e42768dd909e6341430b82f32ab133260b98aaf254517b604083530c92570c66485ed1a7f31d43fd885519f23152664c3530c8635ea2f6c081182a064419992d3048e020432483532b86200c3fe87cd09ce34fc12e8d87037e13bc09893871b0a0e846828615093d097604083532b860cccaff8a6703224b4c1239599004200a469f8213078a4b74273864928d60d4412e842725263c0c2778efb08e63324ac985ed2a8a37b269fc64919d2356c10d936f0d31200e0408dbd06a6373c32495c318be36b22d9c6472182377210ed25b0a66192442187f10b9a11943fe88030b6616bc404892b1ada087407e8ecf074234ee9fb8486901316bc404926c9a73086c96a4d338c921fec421954310421fc4304826b1b21336ea998d90929f0a7c4a74c6b8c925432616ce171bee31a46168d949097513424f476997721dd2040c08100561da45ff481fa8e2207a3b4c33d01021da442583531c3237d46f0865d09ee4bfc42e87992bb530b63468c2c98b31a343248aaf29451da619e8768989f197424784f7279e4bfa3b4c84b01020ccc1a9876905c6) (ReplayFast.packedGroup 6 0x15c42b7925c9dc73b8c0d1819f217d3b8e85981a52331392e725909c9d9f425c849908d211e427484f806b0dce0724082846108365022766d0a1220a068488a4e89a20206848874e4ba22206848814e35a17a067c8584e198346465a605ce191816169c6084e1b9816566c5c84e198b5e16ac6044e1780aa56ca707c04100f537e612283030419357608e81849aa30cdc0e0425f8422097a5a7c46f09ae52d258cc4c320d12c5683d84c320ed2c461f591449523082c2c28244950f08441324a41a0b21a6a4e5c37d08c20f324c3c03d00f525a6048808f215d25960b290988e171e94385495f80aa08b411389498bae158249ecb4f147607a458a48ed8daa14ba474c53d0b72158a43fc10f274521e60298150906f11b41c680d48f731ebc1e687938022005c68e47658eca07a40f28a348ecb2a1c0f18b108ec31d846a88a9103c62c623b0c76116a60784561476183d20794520472d89c6141426d41a9a5e606a2374c063045d1b7e3528550894f090411344a38cca1a0a232c649285a184c3089540884318fc26d84df072a52da1bfc46f08550bb636a84b10d01095e3c8836484ab19246ae425385423c3a005c5c90546119421c800b04da0024003841f04aa1d943dc400b887209b42e482a30212119400580a50e061d843cd825702f610820ffc06704a504f604c80950522233a099c03f022e067c07f81851b0e01ea073c46106fa0f2a060c1170392061200dc01b11d10196080807c8037039c00d84ef0dbe12dc4b2835310ea226443f88788037039c1a480e7106e21ac4b288ed127a006c0f48064803723b4073883710d6259449e801b00cb0d4c4b494d5130d006e41b886b00ea01bc013801b139620dc03a807122b6128c253806f20023b34476886b12ca24f44af864d01b2019498187930f1e1cb40ff816d027a04cc060807d0dee1c8c11a823901920f246ff40c18c9a01c476681ff00de400403a915b01d2019406280c1020203dc11a915521521d5c9f986e122a20dfc17686e8927b01c449e81e91bf2455c4a483649bf307a403a806f004e006c4e5c4a9205a059c0a8911092bf01d4039807122a612a48d74949928601d403787910f261f2c41a927112be19fc4a48df925c52596038806f004e006c0a88cc692171964255487f8d224e3a41bc0e70dbe242c44c9271069220f443f8799096e01cc0389083240e463c8e3883706c5242e038890b2106463c0b491c692171b7c25b40e781ce242c33684b6921723a4476890b12be259427a86de9217272c47686df09ea242a44ec45b1351039e476889d01ce4ccc418927319f253a4038806f1c2d039e44e94e901d6039c28b807100de383c70bccc71121383e476807109ea1b7c841918f228e059c44c489da9d201c40378cc71139124608a8491095d288e8be94e720d1278e07f81eb277a01ea4e5c8ed13c603ac07385171396009c00d889902a212dc09f914693c7288c27a89e29c13059c0b290329c0f01cc0388e018c8218cc1874dffa78601f2379c6f30cdd37e61cb840e9bef16546234cc982ca33225dcc0b717710d0627483409beb1b64a484df18bb24f3207dc0fb1fe937b607c8f2c9ba71b3c6e94aaf89ce2aba6afc5d71abd345e3458d169a471a2c6914de58c9a54c24d4c06926e5113e33189a8889b113c358844c9993072c6644ddf87e2010c03d483f82d241741f592c7107e00540028f929bbb01549834dd98ff61ff43c892f12b460d9a6ebc2cd059603ca6dcc6d109c636e26e9c661057a1b326e8d2e11859372602980829b8f05049f14dbf80c20eda1a6c50b0a550d2e1a6834b01e536e6282852a9b6f44cc833816722f536ce02b808488a7025404d84529b63025c04d84de9b3b025c04c80e101c63c8a6cbc10b0179363e2b485630a7e0eda6c3d35f0df1360e2c986449af70cdc7cd4d75891a127a294c4ef0a5135ae0ef835c9ad319ac2cf4d61a662075c0e04d5f8a82088c2b14d59838a070409093f484e7092c1394d57a3ba439413792129a8f43cc81494ed1fdd11e645f84790d81350e16e831a9a7f2e0c5bf839b1701348e348868d1a45345e34786911a2d34f61238edc9a73025c04c92d29a6b1aa40e24d33a41651dc8e64cd981363362698cd31241e436c13791d49a6334c4135827121a934c6863826d239d2abe0c78aae9a5b145c26e4d2b80c6158223cc8c908f209b43b64d2980923b3a33cc20504c9081e32082070cf1349e0eb8c5a99d300cc94f4ce783823f240e24cd9870e00e266ac6472699331e66391151fee05a487b4cc9822a056a663ccc7202605ac8ae4cc782ca059c8174cc1856a099a65dc033269132e61c9842a99674d5c1874cad8c9a4e3264fc2b904892aee2738495031e2aeca5b84de9577139c55d84db085a063c9614c978c5a56146db418b8316136a64ad17b20ce48748fc8837236d32363358c530c8931ce01f807a98e30b7418c4c63861e317e095864498b3037406d835c98af0fa41fa906298a70b946294ab981d22ae2629c2e70071312e06c88de988f0aec12245a38caa168a25dc655097531060ed835c987f02dca334c338c9a45aa618c16b20b530b60308150984b13aca944bef8246049432247f7827e1fda5dcc4ed1eed2aee27384d89573039c1ae4aaf892a136a377c493085910969569287084a1bba533c4112a8e)))) (q (q (ReplayFast.packedGroup 6 0x9b488e42cf801603940188909259630d406a41bd8c92528a0bac5d92529030e2d283ed0379002e00580c3121104f604c90bb221643c40b48868818719941f2864f0186038c06b809b012a00b400e80970b4a237426482fb05ee2354437864d10e604f40ba88d906660d4c47b88a10296243416788cf03c204e485d868b1bb23b3a0bac0c30c9e0f9433285a509920bec17b8873027a21bc46a88dd01360254045802d003a025c18a833b067222840a581e1027223ac85d90fb211e444c884846102ea03dc2b882a51a310ceea25833a827b039407180d7003a026401785a51a7223641b082d71206233c1138921299a04f447e85f91259248646a88d905ba515c17787750f0204f476e4903812a007404c802f0bae08b4148436191aa0b7446e886f012a026435b890305323e2c10b82bf05de512c3bb88a10f2207841b0490391aa0b7432688cf0632240a439c0e301c21aa43678d3906b9132633280e301c22d1c341835d0d5224da1f2c5a524c50ee624784c880170ee443983e501ca038c2fc802f01c6091447e800b1242413249bc2e31a712496498893712522494ae78b6680170264496809b1e06025404b856f0ada002c8d0492d925a15bc2b691ea925b48542b891ec924315c483f48f78132025c171832c90e7038c06b85a511ed0ee61dc80e301ae169429e8c371ad221cc47bc2d724c62422439c3e501ca038c2d285fb11ee00740178227118a24c448888731242246c346949691ef0d4c04a80990522085c47b82fb168d23de50c898112c61a34a2c48eba16a392a462c09501322c544628fd504d63f62462c26d04de40e23f4c6371f19145e04a8099212a424413590968a0342442a5909a87730ee41f2c0d7003a4a9a1dcc3e50a2e23dc47e89090ada15c4071802f0b4a2d1c122904d0d720bf43659005077241221f2c3e50b4a242407180e124c60d721f2c51711ee038c00e8099005e025c171832d045e23f42b883e5125a515c122903487cb23dc2b8801d005e08bc28b80e3005e091446a88cf043640d21dcc0972032073c04d904506fa1184018801d0952130c28087eb0fd24e4468383cb083a0f841f284350772410a28bc8c51a3a145c2b588f7013626bc48189bb210212a447549bb812e273c2e490891376408a4e7c099012e3f5c80d49af935e40f2462c9af0136025c2d28a1313ee137427094750d4e18d431f859f05f61a0c51389e51412273c4628b5712c527de4d789f71427026c04b85a509c6137c31a863f207a166228bc9af01ca038404d80970b4a284c68e851709c6137c31a863f0a6a166268ec9af23312c660d081ec9427284c4d780e501c61694335830b29c5284e2b588f7013600c400e80971ffe405480884c308ce0df4509841d0f6e4e441e683e107ca0eec8064a138136404404a84391fa527de07280e10a2d26ee08e884c935f169468e8b471432026c04c905120ca26bc2e4906c935f347404d9065012e40742d28b4714261b2c2d889af13762c644fb4d1d91ee242418885a5013234746d88097203615ac17d82fd0b3a401c3658fd7823a213482b4db181c6035c00e802f05ae0d4c116813d920604f412588d89a3b36c417d80990136415404b90210ad6022c2d290450b3a0a940fe86cb210207442338d1c9b63026c04a80fd1fbd26ee04d80971376137258acfd7206e09c482749bb8062007427283bd081d23de04d8099012e169483b9053203e23dc7ee8a1320c636c450c85c9232241fc3658b1513ee13944dd89ce9b6345ac6d886cb22f536c68b591831b62466607280e10a31460e31a863f05f6167a8b5c097203e026c8b5517b8132414c04d907720fe172450c49bb9376460c8bd51918132414c04d90770b9241fc81ec0e501c617ea7eec09501c6035c00e8099005e1694931822d207a3f748c7c2d705213f7604a8fdd0132414c13788ce91ef23f42d388f6a30700c400e83bca2f70e84837516b89ba2c544fb51678baa4d2a8aec5d50ac10f7e34983dea2b711542288397082a4dd28aac68d2b2d30e661c8364a2a30b8409a82f0a22319448885143a286399a87bc3eb07e243dc7d9514387d63eca89dc1031f293a3e747859a847307dc11c4ec780c63b1c1dd5133ab3a2ffa888c2870451441631082eea2032da4328958ca1fb194432785c6a1ef3ea40318aa0a1e707dc11bc2a1046d436e9a7879ca19b11041de50c1a756028a724c5312329377e0818dde954319447244a71966a04fc5814a3594e228d40a08aa0a17f547421650b38d224a5a858c35b02c542a61c984d30301420e18781db18c6058a83dc25b065941769789468a0631a3c3fe502f8bae158a227c6cf089d002e90191f100164332809c1cf03a24642800c0672001402616f82f0a00301a4036900e83df14740f74ffd80ce040414f86889feb1ac435981c08e6b195439a476f8cba1dbc97f4fe38916197467c84f50edd3f8627184eb032d3e2e35886b5052d38d61bc841f29720e926cbc0511b2d386624788b88a6b11dc76f43999f16386471a401784e2005c004875727561d4407d82210a6a0e648ca4fc98baa15a27c9c121024a136a7c5c1a51c693dde2348ffc8877010c1bc843b29fe3cb607b807c90b30adc13346f58d1a216440785cb2b5a183437a485990b2209c30586be9e1f16bc6b64f039e0648042b692049e07) (ReplayFast.packedGroup 6 0x428a1e7d08f020e116c014909300d6071c06d883f1fa2075c846808f175e13fc9cb9391079e0f8404344ff975e423c0ef90a30a3a116c0149093038e03bc15482a50542429c84a909719a20f841e787ad0fda13fc35c838099a3423c22d8107107e162c7e84bafa11e116c083883f1fa24284014909301b615c4a6390a4935f4ce403f498ba516426a108c21104cd2606082908e88170404a1a415b83b6075c84789af211500a64c0802901b62ebc852815b131505762c4824482b7422c076815b048a05742c2840b082f2ba47e8440ba14a102c49d415b81b600849538029a11e422c7e880ff02d2105c853815d0406424402080790dee4d540e381d700524f1c0ad44179fa205a407f81c708be33440018005008226a484882a3054e425c20b909499a32d8c07f8d0d18bf075c8464c3b81de036c0b7c3ff02de020a5d7c08708124282280c2d3212d057607682450b0a42946fb909d0ad6071c06d90a10a023f441f681df2146119c4c0908b0952057456e4501a14a4a9c99680552c46140452b4b63a11e05a4582c1db21152ba60b4908e95bb12a41e749af9c5a423220bc35127c100a61059095040642440178029082e165457489af2139105e10590950406424401b802f005222bc84e84a921463bec56e81108817043c1568245254e422c8478b05214a008c01d805500ae140484d90a507de423c087808708160ffc84e845b06ee105c3d487ad0f3e1fb41d28435120652dc21890a3097e147425484fa88174294205859513152d5e1f5899086130c24322838b0256125a598c45906f2107a0afc37d0799003e006800f02bd2c160e589e495d3161485280df01b6037406b8ae91fa22ab449d4ae98b2a42742c290a501ea01041f6807d0dee2ba422d845f213a16548534ae9a11e4d549a7856b01222ba484e882f002a2c14067830b211605a49dc4b158252317a582cc3b13c92ba60208589214a0fd44c8856b0dee1c8c57490930b2a16248538aff8c024292574c1f929552b96995807c95bb2b9407a810f1fa2423c56e909301ba2bfc84e8ae904892bfe847810f1fa205a40e5809100ce03d41f5883f0952383c85186f70f660a9c78690a695d300dc06f80d495cb116422d909f106e427256ec169054a39ba568c2fd213105763d692c702b92ab6037810f01e52a8684a827b05a12a461c593ba882f0f349d6856b0ae2429c8498417188d29f61b790a094cb4cf40f84a61a1163bcc8464a2b8b221b8a513c29d053e0a84151909521262a448534a1f87c6426c02b83e10109284e0fb82a108b601b408480df08ee11c4851909f0126423c0e6851d29861ecc2b887bf214a284c1f18f6b2135284e22d84871ed64f6a504c3cd0ae242924fbc2a11fd927be25489e58616422a4e7c605212d21fe1058203052221fc4ddc36b213121fe105820310fe0a424d7cefb2005265630290a69323040c03e498b8c02429a4c0c301213125de23790a892e70bec84c496d87f602224b1c0911ff1256e08482a907d63dda4abc4d725ad254e2b582a1129a002c03b82bf1552116c22f845d213a429c851807502223bea4a6c003001e3d524a0c607214924ee3039096926f1e146a149318b02511a496c3f9097924a619c80ab038924961f183eb20e12436346890c87330e6487f49219e5e10f473f491b90ee2ab248ac91512362ba409f8ae4923704e409d8c1c922b2994515814114c1062e273818a9223123c117490d8d1e1a446894909a3364182481c43d086e427a47ec4371c69237672b88d51cb92366328871282a701640a948d580ba19441c390cc919f193c1898eb2918b29145278141145122be23a80d4915750aca148298914f193c1898e50914b017455048a1870e0eea44ac0150795220e51d8b31027e2bfa268c1d909a2066243bd4d914fa2c1228ac8770a2921f62469343098d21de43b81e903c62b4243bcbaf03c22b7228aca551492079451440818a2a02040794873825a0652437cb7d16c62ec2434c337029d12161f584848dd3043c044458b821e021a28bc3bb006e1ba2270c06128391326345868d143d0f960a092bc8017002c46a4361914e3b32005c00b003a00b40a88095012e06ec43b9282862f04e494142cf89d60f7a005c00b121108be20c8cd1098d020607280e10136025c696400b8016039401880d501ca00c400592cb0b4a498c04082cf06c200740168151012a025c0dd887707ca08bc26482dd12b622ac0f290bb062e43ea264c93b12ee25cca4b887c87cb025404b81bb0d223a7c73a8ea5034222ba1b0c9411322220c4c594d512d908be04a8097003a00b40a881bb10ee4af44a9894d027b4c443259368810304f404084bf001600c4016822f0b16125cac7422f81c203941678081097e144404d8095005a02649f58d9d1e361acc35a833108a22492040c2cf027a08bc47b809b012a00b400e80971222245449480811262054c452891b03ca050485d91130b92441a117c13d00160b3c072809b012a00b400e80970b4a08bc9458151089a06ec43b8361125212045b3436181ca038c04d8099012e0cb42fd86cb0c860b6c2708957132a27bc6a68894845f039407187ff0bf504f613482cf0016038c06b85a501020b5449b826901ca0384018802d003a00bc35986a910820ffc945815302c621dca3c822f118a145c09e833b84de)) (q (ReplayFast.packedGroup 6 0x116c4c083eb1cd215ac4ad90a70782034c15e81fd0416422c7988097211a074477290a28417074c39441fd82ba424c0fe809108b60f3c7e8875305422604314415d8ea6057415d899482bb1d4c15f815d127642920aec75302ba16144ca415d82ba42743a982bf0052273c122820b293d05762c4815c8ea7425c4dd82af05ad08860fb8041132208843a986fe8dcf177c60b45ff92e6424a14ac2b10529140611c804115c910ce3d88701132108361068244879f0f3c2b587b90f2617fc84b43cf879e42943d78433213a0f3c8528501212615c449d85ff8866427437390a7079e4294005908f00de00a415885ff01e6427c4d7845b07d211dc1be90a3079a14749c887c3090e4f6c43fc057254d140637390a7079e429415d8c470f7221fc30385008f730f3c85287af821e24ea219c6e7214e10cc84b8793879e2502373caff079f1b9c85383cf213a100425e8417804602121e7ca7d212e289c4d7908f15a2422c0e5806908b64284204879312ca36cc84d83e311c24e5c9c884170b2e0f3c8494793a142102452590a108120f8c6d9909a8dcf29f44e746bb880216249d483dc8bff11c41588aac8b2f116c1f18e62882f116c043932d010a037484d802107c60ddc122856b0799034e84e909301a642442cb899481a70a8403689af08ae037c30290a708e211dc84f90a30126034c53087b927ca1ecc2b8841b0dee429485084171ebe3f422cbc2a108e2427c23b90a301a6024c4d7845714263f440208a6103fd082e8538471213e11dc85180d306fa024c03689af08ae082c84a829f13ca4e5c9c889ef07950576457815c87a30a8437d93c1046908ee150898100ce15ac4a687b312a6117c8528583214d064e1c2892c818b17641694027839a5012007c035004e4274373908d001e115c23384610b2e428a007c9af15a2422c00781cb211d003e00790a304760f44853819308ee1b2c2ff80c512e6346484943d192e6424c013909d018a15dc68c800f21461b9c84680350126427c23783d08477003c85186e7211a00d4078823b0126165e84f83d189ae060211dc97321262b448458069018a4e5c9e0823b0b2e429a11dc027213a03142bb823a801f003c8498ad12116074c013909d09521b9c84680c5022626bc9b68091212a0ca4159400f804e42741e890a70aee2b4484581d30952031408989af001e4db21e8c3d1212e2b4484581d3004e427425480c502260ac44d7936d03271b9c84680350066024404990950326427a1e8c98115a2422c0e98027213a12a4373908d018a00d401983d10aee429c35d80910126425484f82b7032711c4133819303011aee568908b018a074c01386bb21390f463d7879307a11b9e013909d08b6023c4b9909315a2422c0e786e7212e2604498856b018a3462373c6e7214e2b4484581cf011e009c84e80c5022600b401482b1135e26a45568fd1211e05a444e49a98dce429c568908b039e023c013909d00d2031422b847108ee3aec84f90a30f620df425480d3079524c6013909d08b6425c4c086e7214e2b4484581cf011e009c84e80c502264db425487299e1a428a373c027213a11a44b990930aee2b4484581cf011e03144d78d188dcb1b2c38840d5825a04bc0c440c781be4b2a013c035004e11d485390a1018e0f6c1fe8afe818f009c8508475214e0f5484c86011d324292013c0352596035496386fd160a3f440639093004e425c85083f707fa1b9484d40278066009c15686e6818f2c147e880d5258e1bf4394841b07c2031411a8931212e031c013493187c2031420bc00700f908d60328007800e08d206acad12116105c06881cf211a04b40978027212e00d473b8e7301aa0e444ca441795a2422c08993b9160a105a013c2af15a2422c0628113006a009c01680291cee39cc0798aad01ea3f44847816903964ee44d492c7011e000c37e908d00f604b409783e107ea314485246e788be429c2ca82448dcb3eb48524597856e1b9c84a4321a13e15ac41b41898b1e165c32240d387d6287c7e840c592e60312064c58d1b050316062829d022600d400f8027005a00a484982a905420a948539097212a03240798aad211e3f44372831505d20ca4190908d177642449d885fb0bf2010485186c90a3a034c0958495211606040b4909f286a361c0c440d38ad6034c0628e771ce619141c88931213a42941f590eb1cfa427c21a94a48dcb424c14e82a5212a033601982668193424c1529095053a00cc13382a9214e11c484f8475213a0df423b90a3004e0a9484a82a1212e034c06680c9022600d400f802d062a0ba41948321211a130c0c487370e764e443dd86e321362eec84881f70dca01047e88f6d143e2822530c1d303a22982457c037115e0f6c5b190a693cb074c4f24b6395fe0ff4850498b85620d2416b44ff8b0620da219c47500520ac4556801d001610cc85243cf8ad615c485284091c55056e15885f88053056c01483cf213a03bc1f8898b214100a6014845d09fd2aa61ff8aea805300a40adcfd1079e427461d90a0805300a40478c5e8053423c4d7815b0052424c0e38e711cea077c55490a3054214745b1807f0dfa1d3494b81f0935f041c847415b8ad60f3c84e815b1fa226bc582c3ff214126be1e7909d01de0f720adcb63135e056a1e7c3cf16092ebe1f18f18879f0f3c25484ff83be) (q (ReplayFast.packedGroup 6 0x499a796c055040601bc06b8f1ba90208b258ccb191e153c6602a822c9e1701543894b19986e0feca3c475ba9de14f458c422f8a6e177c11745f18eb617c42b34f03888e4a22772c05b04593b3e34586911a493b3676681c9039e454a766d19322953afe326814122513aee0398039048a12549da4e9f88e2311ca5a849501913a662dd8c369cff11c42164e77975e43bc7b44e41811e390272dc459020e009c72d4873864e21ca129c3eb04a539d6ab88e1096f32de45c9433b8676001a738ce71037539ce0dd81c509ce349a03cc03f01fe05ac03c4e71a97633da170c091053e4e5a10fc2e1043d39be1d091190f7513160ec846f18da00d42624e698c6e19042cd4e6386722b8272fc65d25fd35b63248d6c8f271ad435987929cbb07640cc43238c8e0c8a725c5bb29dd38d63c893029c5b14f41904e2b812a0a4259bc2bd06b9246e122942b055a0a4243bc87712362cdc09c8cb69c4f51943c84b1997de2c623b4c17b0ed24f8a15cc2b90c6938960318e5e9c1f0f8403e41a9a7c607840d44a7ba9a6223a538ca7b14e204ec09c8cb494f72aac51f814114f537de34588431a0a1e0430b831a9bbb1a448904dd5a2fe45942a591749b6304e431486232579364688b8e0922c1361e3208a08937717844dd4d838c9619345c149f98c820b9c4fc4d4d833e0d92317c6370c5e18f432182109a73190431b83050b3524960e48924826707240994add88ce2b7269ac65d2acd12161f484849a5b02447fe4d1d820201fa55dc033157508762a4821c9a3311848af4b31886e2cc2457c62b115d0f4634983d0975f116c5d74479a6b611e24c3c0f7130d344e01e8f2c9a1b11c41c040c1833e03024cac6d1132925a6046896899ef0754994451398da048435090590d3e144c04b81c5055e33da673c06f1bb933463478fea98c70b9c6314ccd8c9a4b523bec64b0ef92aee00f8aba98bf1a8467345b38d1a16ca62ecaeb08a13146323864d199d17fe26b85fe9633017c983492581f22c621b6c1d727910da61b4836d0d6d18d631a8f0a899724942659258915f18cc3208639115d310e2748c3f8baa0eb42254c3b858617a43044c2b8a620adc2d395210f752f0601585d925212eee3a5937102b12d8e2a485c0960b02ac0884aff8b7a51fa574c24104292b46237952503012ad627483de8aa705ec2a94aa7a7a219ba550c4eb0a5d2a4619c80b71ab20a6a314c64b0c511bce09d86f294fb176498a47b58ca253ca3a8c5b924c50b862f085e71c49087e71385df1c5104d68de918102d241b200bc1f700d609c4023808d0eae005c9d587510dc21ed410f82e1026a4af253bc66921620c3a530c54504cd289e04893ca943f01841dd4a13a8be3afa504c30f057208324f7d1ad22d205a4820455b8ab6170a109c4190426172a4f2c64b267d1c2e02483a30e16028a2a7c64d104e1a64402877f220a153a4e7c64d156926fe3268c2a9377317436149af8d16525a29ac6cb0a6920fe22d883e9353072c0f6413382d604ca4cac6670a1217cc3664963875a3f224adc95b12c62f424c8c0612a4a0eea4c0c09d04da34ca4b9c38f2595259601980372c1e459c1dd4963a836256c1cd8bc092b726fca0d48839106256c09d814114ed256e55381391961254e36c832e929b17846c8418388c6060a4a0c1c100b206fa49dc24b2be524c63fe86190a9924b61d08ccc91c304840cb48af871e0f6a0c5c5070315227602a8084872b0e5421848618c9a4a5a3ddc3a10a991ee629e85bb18851ebe19c81be8f271154228838703011d4e30891208e77196432b8dd48e5319645f4462982764cfa0fec1fd21ba432413590d68bff076466b44cb924a0fc483c43d988324e9c26543d18a6a31121e7c07301a10f060a094d309410c862eb8566856f122c1d0849a854b176461f427d829e351a11dc4412aad082e8a681a1215507fe0298f3a8013117407e84390986061439d87390f761c2420e8009014507f60fe921104de475a0fec27104da47420aec6a71a6900a60838f348027043413f93e6801f1104a0f40078bfe4264568908b079e3f448478169000e03d40ae90910082004c150909706d60a9484a800f00520b4413e8d0d211a0ca49fc94bb18b5057600982a1212e0dac1528aa0802717fc1e78fd115a2422c5748ad12116001c07a83cf1fa2423c0e5801281a3080c548400781a2001c84e80750ea62b4484581cf03a6423485180971df62652068c0d1000e42743a9815d21260a841e78fd1130207f484d804307e207fc4a68093064107f6105909501320344003909d00ea1d4c0ae909305420f3c7e8898100ce00a41c281fd272e024c84f846d01e60adc853823b0ad625341f08aea8477001c84e8093213e11b40ae90931e6e23ec2b790a483fb001c84e81fd2596001c84e875308ea2652105c0d1000e42743a9815d21260a841e78fd11302019c0488963272e15ac37d80d321360e140fe83d9132907f61e78fd10ea6057484983e107a1034e02183f11321034685080d108ba428a068c007213a249c84d83cf1fa2010c0688007213a1d4c0ae909308b20fc44c8909f0dee08ec41b400787821d4c0ae909305420f3c7e889810052256c06983eb08b6429c734856b03fa425404c82b701e601c4845820b10c2019c9cb81ff2782001a0fec15d21260f3c7e887530542) (ReplayFast.packedGroup 6 0x312e32491948fb71f6c26642d980ba0b62623cc47087210dc86f4c47a46a10f48704c2198b6354260dc7fb1c69236e19c88da8f571eac1494bbb9de606fa5a2c1d7037d28be4d58a2e9343122c314415f89d6268200dc01b02bd034600d80d081ab006c06a49f9803627e21b6c01b06d9259600d89649653006c6464b1f80364c9a040c01b01012c5600d8dd68697006c1a54b018036336255cc01b18a50ba600d82e894df006ca404a1b803633ea4fec01b2791275e00d8efa81e7006c0794039803600e24d6d261299126ae0a0813b14dd237e1a988de934f0e8454949a5883206f24d0c6d10a5d1cb653e821c8ddf141439686ef09b9237e5de88df1729250e7b284dc920b176496748ff86c6091c15f948291f350bc30a959691e71764a9a48e5867202dc5dc81c3082a56c246fcb7f177e535452548db8bb202dc14c427588320e84246885f0f9e1f2440792f704ea306c26348d1aae6542a44cc33506e51af66b286bd1add22463018362911714149db42b78f76548415b41f383e6308463248858d1a2f0a43ac01b13fa4d4412d80d490d71754952419986520662333c4a91ced09de120827689572c540b1401b8956006c188866709564c2c00d4667963e12aa31ac377074512ae48288d110d655b447244118db20cdc1b943cb827e12aa075c4b1261503a61258cda81b354842a640758e461bdc032407388b60f2a038c5ab0c6901be25f842a8037036446f801b00e201bc258890480df01bc06c887511f201c448285bd11bd01be43a80d900ea01cc03788850b3a17740748667299e03ac20889a51356269c32c85af27be48248428aa702021402075c88501d21ffc037807501b210444d640e981d201d4039859d01d617ea442c8f910eb21d4625888511e6169447f864900ea01bc346840d072e3922442c07101b221d446f85bf120921d6625807500de1042038c0710cda0c4a31ac6570bbe2a9a0a1c339016e176414d41058672175c612407193ae222c03889d710e901c64eb88850c6a236c4a1801b028605041f0851b1132224432c9271091620f43cc810500e2268407f81011601268603d86fd0e9a0d94257c1cd03d901c603a807100de402c2549062820b49c441e879910621f5432c851b095e0d941b181cb020a2eec0f64943aa2a18d44eb8898910b221409886351436250ca8a89a0910b01c40378d47110918d603980710c6a381cac78ab91c7e2c7e58f89d711092c7e258801a901b14c4406467b80c219ea317c6492a0d0cae19e8f8684bf1914195825e856b0ad431744859ae6121483e4a11878e49923bec77d05e21874311950492bf15041018562910f10e4416484d83ce13b435984548eb744cc5c4472b968a2cec27b8b528e43225c9b184e902ed1c4e35481be8deb138c24b46e7a1ca06948dd46e58dca16bc50846e593ce2f1235dc26b2189164e1dd83b70baa53ba063c38507f6031a2c7d1bb0c0e46c22c6c0091139082e1f1820a809310f402483e306ee165c86d83a48a87023404990b689a7134c2378cb888d3147472d43098bc21bd2181c4192b0509662f08da2814b116421c848727ee0292105c377041508ae2f386e6841701b4234939282bf1a5432280d5892a124c01c40d187a6035401c400980aa4a9c06e94070012080c06885850b1a257a068c15f0d7603420afc055254e0374a0382031d3208b2068c055254e0374a0380090406163c4af402d8bb24a92004c25900aa4a9c06e94070cd6101c016800b11b201bc101822b07f60c0c0688113071611ac18582fb0e26156461b815f1d761c843729157229a45e4855917d04160724004425980aa4a9c06e9407040609642038055254e0374a0383fb005a01bc101800b045619ac18188d901a2044c2cc86450e4212542028055254e1b942b5870d07f6181c914922d109a48ba181d2a701ba18e49e9859884b314f4116422b85ce3c6a0d1cb2910122c7a0afc5430d3e317c82c415996ee0b145db402d80aa080c116822b0576080c623858d0ad6164c386875b07c20fec01681590e56116c02a88d900de0ea42af83ad06060264a0989f91d76150c18490f9231a45cc8a7815f02121ea49d581a3215a0a046cb41a3808a068c12c4303840608ac623856b0e1a1d6c1f083fb005a0564395845b0606025c04a830b21f246348b9916d229e42b40af8109008a09b40d188870f510c0e2af822b04061c343ad83fb02b21cac02a88d900de27e418583a9188e16342b582bb08b601b41f08eed231a45cc8b68ebb0a86024c0af8109053e453c9c89397038e404c23b8e8284570154101822b06052c6630292568eb71c841c3820300aa08ac12280f1045a0eb42164721870e0154037820319b2026c46c84710e42314c74f83ad1e151cae8c5830124890c0e181824482b3056420291c88a870ea404b9481025e32320acc02d080a0fec1f0805511b201bc2a19413285608ac2c6914902b21cac3d8925f0ad6026458c8add070e32344bb92688a871c3477084050eb6501c335802d00aa3c2c2af8543254d2c6622d8f348a8709a408582970d520cd4340831321ca3ee489b422b8cd60fec02a8c371632166411585d90a860ef23adc05506070374953402d880a3cb40168035024a015446c820300de4a9c9278fc501ba49dc41294070606175c3ad4f2d80aa3cb49534f3582be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6e1ce8f6a947f2b0451f4a959b2238247fd49a7952a269c54d4dcd9b9a1784a7a4fdf8d2a535a7eec0dd01be17f27ecc023006e026c00d842e9b9b53046e64e3d8d1638f27ebc5e11b9d3f567ea8dc507360e7c6cc4fd5873a0e7c6bf4fd383c607846a74ac1958207945474fd18daa1a12703c6951c0d3f2674c8a8c9a1f1a3c3488d0e83a7074c8d34fc5843e52327d6c21105213e362e38f8c8d3707240e5869b264a1baa7c6c6e50bc53e2e1f591c49b2336440b5816921f1240e48193db22790eee01a83ba9eef120c23f8bce9ed746fc839816923092a6629e8a989c13382480b4a9f890611fc54f45719ed641022b7cf770ade15c49234f77a3ea15b48ff4f6b87d647d2737c3eb23b1145e2ae85169c47472c865826f23d1161e2c38972855733545f3427b84f60aaa242c03f007a001a061c0c30909350e6f48dfd09ee388a62bcc571a85353683683f12479080610090269a8741ac1f5924492873be49f493ea926316e4a3f4201a9f60802445c09501361132377c64b104e20141cf854d0c3e50ba298c5a70a6239ba282c69509ce1ed20cac35b0cd2138c1a985051116250c238842d0dde00d40ca48359a8635349f148018cde20cc41a8801126123961cd888490bf223c42f813111c93d96a5390409d07008c0c042db85b63a0a7afd4a71eda0a6a7aac419087d3cee34687fa9e6f135c0ec93529e6b1754a728fc89e5b10241fe840320b6486489d92169e372aec0c88c909a930a64a97829a95eb2cbc8864a73a94e52640e24a2f8d1a44824d5c9ab145e2bd2516ca7314592bee57d953d26263522787c6491e1d3b862718ee090eb51d443a472d89da1cb24b2c02f12c92a1e1f08a8683df041c0f7483f81fe20fa77bc6d9154109de2a282768333075c0cc4c5f8d1a2e3a55dc0351575150e34f8c5e855b14fc1564325811e150a15ac32505693b5e0e48ef703964c9476b40518d421a7c0288053038937663268dd89e171a34a1d49318c9224c26ffc06726412ee60338dfe84ab1a3412a4981857e26024b2c02112c908d61508234805307340144a8787ea43da464c8c9150d07be0e681ee96271a44a2c42f391b60bcc5dc4afb962628e40f48b4c945b28b457d4b5b8baa158a05ac0b500c21152564c90d22412a761cf839d15391bce30d868d13ba2d6c3798ac89a47348c89041e7815a079a77dc4b7249d3bb62758d7b02423542772c6b10d3a19145f7927891cb0e5c4724e83848e0cb22cec53d085e0024238859c9b870ccc0e24bc38d4a1aa41494553891e13dc2a94ab7956e2da210ac25b04291dbe345876e8ccf46e485e91b3236a199c8ab4ba18d221a345d04b559b86553c5aa48b9891a22e25d2c05f00712b8e74182928187030c1f483ef20dd257e20c824b013e434a47cc95f044d180e47c85ab8c36126a1e0d3d516bd0c5e19c87b4855b0eac8ae40d5a8560ab200cc0d5042e180c2d28019062e357c2eb83c106a6035410b8693001614f42b0839715c6579c63e89f9276a12242d54ae381aa1bb610b8ccc862f03541e0835306920c5a301cccd15c50c5e10b8647199a31f45be83170c064a5a2d5cccd2b2e50bc32c8ca88acb016c02f81c4862f191c6668b8f18fa565c3098659287631dc1258c1e81ab15942d28019078219a43498651001614f4a779623205e1ac435983970b561ee41d48b2915720d4c3768a6f01aa2fbc09781bf121a2e94486831711f22e0a18bc8f9062e565c32c8b2a974b202452845ab80321694b1194ef0baa14f481783c12bce583c1ac85aa8b6b14f4a6683852b7916ae13085a5003214f481783c129de0d4c2d585d52c4619b425c8dd122563b9409f85b517792e5627586d925d52d9606a84d893ff175c96645ab8b6a2d945e1824b17290f061e0856593fe1a342d5880917d90f062b283c08bf7049461643c180321694b11839729de1acc358869d0a7a40bc335865100162e943dc83a916522ae42fd801b14de4abc09781bf2b320f02772c5b514952f1e35886a50a5d17ee1208277057a17ea5d2d5e70b6a554c5e34ae38b562e3254cc6330c8218e431f86511de228224ffc5ab181d1dbe3468c16855b091415682928acb085c66689ff0edd0026004856495272a4c2408a98878327fc5c98be715c60f045d24ee18a0e14aa75dc00b0b4a29bc58f85609d3f0fec2c694cc8edf42e43b74e99927a07840f28abe966f075c59b4e83aa9a0a5a72dc6411cb5081e32082069cef22746d985689cb718cc72d4207840e158a70ac4f11c29396e187895f193d38860a089e4922314cc4884e0789c61ada6ebd595170d35ce06d932e8ddb090413b86ed042911e60128478801300242074cc586b203ca5cfd4a9081d242e1a7835101e523d61c295ba91e30a4c77282968edf202466240198b5e00621bdc4f7091e0c3c0ab876e83f70f2c19e8b9e826f140c6fa404b848235a200ccd730cda4e645f58b9f05ba1a4447a88f10b5649c448588330eee342c5ef804b24e220cc3e586590c8e122c09b92e322aa20a41bd81fb003135ce19e8bb106a63034999883d0f3222442d14d6f8d164bf26b2c68b0d1a388267dc11f061d17ee335859b1ad20f542fd4cdb868e03ca25dc4f5097522861528ef500c62282425c48d10964f8a294c5291a093366274852e991b0ce4629c0b709da0702472c4ed11c9) (ReplayFast.packedGroup 6 0x3a827e7cef90a4d0eee00f83ba9e3752c42154b018c922c026fec46b1bfa021a787c5d524fd3bee3328fd09dc33a749204239847203dc860875699f7347c0a58ab919f53a7e77c93e90d993a6681d854b20c13a260b591b89cb753dc8344e4985ce4bd2715d1f508ce47ea70fd12f07c644c2700c8770bce220a6f5c64d18e1286604c8e4f14311a0e2dc86829bbb0b145b84dcf94860b145244dbd84b62b226ddce8927d523ae6c883e311d5126e279849a9b5316fc9314da18bae150411185669b0f1a5427288f285730ae41ae4d818c9e36021d7c3af1de9360634986cf02e935f698b938910c526ee60c89bb1829322633286d50d051f5642189590faa1774ac494fc8fb313bca4746198c96256442285dd0fb21862457c8af263e158253acc8903d229d26bcc1e11675359665d8c9084a313b4128420d848a34bc1064b018c961934657445196021142691cc4902822bc267fc21b139d33f63458cbe99ab0d1499a4cd3a6224c0498b4cbfa85e187c6254ca38cb619745f64ca19f9e32ca64ac57f1c012dd65c7821b16e90cee003833b04e2449a63eca4d0742293a59ccb39148531e67198bba95572aac6de81e31669151e255854702c531dea58843098cb1a94359837297af1994327863f0c86420a5b2c6491c912d5632e84f71c79207e40f8c64967f197c2f38b3e8c334fac2458da081b3186430d88852af616c406c4b3f89ea38f259ecda30742373a59cc21b148924be324892e964f026471543af816e0ce4276939b161a0702059c4ed01660eba0c6c18d25a52c8ea7c912c83a72c8c0e9914c9647073c0e8917c8be714342f9949c961b04846164b0b985a1152583c4031de92ba608f8c90945f00dca6249eb9d5a3562404c1d929211ca611485048b8b19243fd449b89ea2ce20cac19501aa1ca4591849b1941065639480d5032a006440485c50cb219c43468b549013120466945c581aa1ca459e8cbd2a9e369a0cac5c5003227ac0ca45c58e52035434885c51ac9065600c8cd50e5203543238deb1bce1a3442186710fe2184c0ca45c580321ca406a83530b8a31e2400c3a1093d1ca639480190cda200440481a3964e1a340d14809864605045e44801971e1a344048c9a8e53006440083a117c61a345884615803228ba0cac6150cd2191c36881950e521064a65928e9003191c40086130c22465254ec68b0ff9269e54e89a686470c8c308861d21e926b609f89ac869b1b441a64ac98a8a2ba24fcc6d91dc116762dd859c81a31b642954097812e034212fd3bf04bd23962038e9e8de70d7c74c425388b6094a172c2e513f114161a485048c0707140908d268bdb071c28845c596163fe467e45058032141466a8bd717ce305c1d08f0e8a0b335406a8c0c8317139c78d4137a8aa04dc0c5449baa9e35e2190c5e719450aae19b8fde847f0ce428240d580320354155823f06a638641cb8320855700643368fff062612e47cc9120847f035411f8e1900320e5c33a88330f960aaa11fc01911ca08fa190c603161908fe33a88330f963fb424d421596022d9206ac6f3047e0ce42eb8fff160e2b2406a83210a822cfa06ac66d1ffe085400c86f3047e0ce42e280d50bd92cfe1ac8cc105320a4c05582d6961b2c348904b0786a62b263798fff047e0ce433682150db6141454cd45d162117b61898efa847f085437980191b0d085610a801906a62b246dc821481ab175c13483e10a92100c203831323b6419c11091f9047e035210ac0191a461bcc2758fff003219b46ce85ed042a0c841898a99160d085637982e31ffe367400c85c50bda0ccc10a8033031a0cb41a8866d09d607043d780ab04fe38cc1d885d706264a9c06a8e5b0806325210ac5d705c60ec45378b1f047e08522f6c2e30bda2772052c0fd014917167ff80190cda12e42e24b0786661ebc0e2818d01622c7a4eed45d224117162e28313249d16ae3e585aa8de700643798b0713ba1a34b048d7d032a12046dd4b0d8d221a3467f4b078de600641a98b070cb231f48908ff90d221a345864b079bba2c1a301c67510661f2c30146f380321bca583cb071ff231da4eec6710cb2195c65f8b3f1c3e36a2472d1210c2219bc41986711b0223944ee4d87805619d44198ba18c8e4d045d047538c7e18e46c346f38ea6448466a86f29fff0d247ff500386d61d627ffc019067a348a2f8cbef0be12ba61728ae89cb7396c2b14c2189d63bb46104ffd880614ba63ecc7d0ce12e865d086709ff30504a4995130cdd3fb630d91209c3f05041914a2f945e2e3a70cc5bb2c4537f6087829a9b4313bc9874d818c8e1fec66a868d1b41219615488649acf1ad414d42ab8c060aaa24dc49b19aa359a2d5c5ab0ff508fea15823f0f55359e6c0847f1acd24ee52d8a4314b224ec5234d999bd237f470f8e191b313fae04c809501ae038c8c74cc586b633127e9c46b0e1a0a5a533c4b714cd2cb62408a4c96573f4c595848f16593f561258254842714dc0bd82129fa712342458b389c930e847244f0ba5f651ea771c5df1e15340e68187fc9d13374c2fc4e0981ae020a35ecfd50d7936467718e89000d3486348868d1a412d5e0b2900c95272a7c5494b5180822d5a58bc33b223522d61c588b4962300648904a8f9fa62a3c0f48b5095832c447fd4a8f951e3f4c58b418b831603ca12cc2591b3d)) (q (ReplayFast.packedGroup 6 0x1ae469687ed09fa12fc65c9038814b46b4085904100da11744c680f50f861efc9c88a27021a47bc085904101be3d3415191ff014a10b4a5283751fb220bc36485f4814b042c1c6904080f347ec052807923ee033c865810d09fe47ba1c6c4411481033e8fd80a500f247dc4c680cf0e0e1bec27f91ef021e46b48208987018e05ac89140cfa3f6029403c91f7071a035c0679041021e47bc8d682a3053e47fc8f48e7f086a4b5c07d838309ca472c8918f93040a2e92067c0cf131a03d48d686f3224605ac0d28eef130d1bce22e898d01ea037c06387010f8e28420ccc1a1233d031e03b898d01b6031c4c3407988ba263406d8a050f861f0437d8d07275601e48f7810d021e432c8d6904108720e0c3798986818f38cc4f74079931a0a7c8f48079219606648f98d13018e41020ccc6e31a5212fc261819d0332467a03cc98d021641048d68d1d00f227bc77891229483034c8f94a05931a03d42438439086e432c8f9810d23de0a8c50240a5a3f60294865810b021a41048f78a410c0a181c27f91ff23fa47dc0c9900523e529068208067235a11744c680f50f7e289e5208e41144e27ba520c0670f861efc37d8029000601ea27fc6050c0e47fc27f91fc814b02948d64a279de6467a502c60723fe064c8fe40a5811a47ec22e898d01ba289c01480670002410408791ef140a47dc052826904e209b48e592bb23d12816033904115d620dc1ff84010a4e47f459280191409289e4c680f501be1efc508c487087a47cc4f5d28b23f126364c691f89357448c3b591f6931b037c4c689ab23fa0fbc4f549ab931a0f84806898d01be47fc4d589eba51647ca4d5c3f12082043c30291ee931b0f842b891f507c636cc8f946e98dd25052432c0df086a10e4aea91f6902f1574763476b833a06848cf812113191c964f7816b284e448a38bd041235a1c3e4c3870593de1bae0b586ea8de727bc375ce3322451ba60e481cb0d83467c350cef322d11a6e1c191228d032a8c0f28a328c77192442146319d863b0435b4575816e456a29bc64f0d9e2f0225ed31d19d2125a128c65104a109ce139945b0ed511e636b85bf1ca9114e2fb92568703070c12392c4856719fc91442ad9b42357c2df960e84c7166c2cf8475070109762d68a108477198c340420b9356074656b8b830272293a0cdc6f31f9105e629b8ee2804b18e46f88b0b0bae0094156902f0ac20eb40bc8b33294e22fc30385e282f31a840bc80830dd20374131829682f31a5431c86310d26178c0bc841525ae0604584847107d216646b88a7e82f311e417d8758804b1a7c2eb8179004a15741408454804b1a5c0bc82b31616416449a86a10d2a18f431c86310c7610d42eb826913d60eb41d58f5f14821c5c3ae806b03360a6c3608025008e547c40b8a7f03a221920cdc69705661d7403580990d2a10d411d80af04fe298c45f845902120a843028a7f097a275c4658a6906fa060c0e8857482f318e46f886a10d2a2c2c2eb826904160a649d7817904763db4012876d14c61c5c0cd82bd06161c940fc8459188a1bac2e482a700d2289a105c69f0bae157422a8b0b0bae114c05786950d3e157422592d71666416449a825d188a3dfc38292e51f0a3c4476b8f831e9215dc083820a857b1a6c387425d8d2a0af412e44538bae18e46f88b0b207a0d1c2ae80ef01b603b434f8453089610546b58f311666410c0e380db254e416449a8b0914821db445f8a690dd611740cd829f27b1410e34a86930a1d35ae076869f0d261a5c6b5852aa07b157434f85d708a940e6334864498db1a5ca8d8c6c96174e6c19c8c53024202dc27685d71615186e30d861d28a140de0f08dd92b41096e12d821ca05b106418441438c9a218434c82bf0efe4e6c9b2814291ff4e6c09893e30eea1ddc3c0879111fe3b723bec64b0ef9359607f8e9293d719442b3869d0c8915967e5856513d6359411649eb93d608a258dd519217d2c5e2ae83b4901b358c649814116350dfe26b837e8caf462c33f91888b53195c40685a886770cec58b4d6d9ada0fa41fa902ca06b007401883b68bdf17bc20f5033897e143a813c4770a55408e1148e1b1e79408696d92e8a03f0cdc32886930da60942343c6630d0d19c634c956f0ce1407610793e28d07198c34147f783d21fda80dd30329ba33e26eec13f1c6a164e3bb87cb05e2188cabf44a78cd614f4156915d076656f42538592890b0fac2424bb19bba2ec27c5c9951989382600e8e08906b1e643bf878b10693ad61128223007137e634588771d691216242807a9adb3e2c81942bb81fe01fa064c2bb1bf20be40644b6380da024c230939683ef0f8c38387a127220ddc2cb83a50ad62d8a00bc1f7002e08da6a5c5970b4e0e9249ec93d038934d63ad81e910dd24f60e0812110f1101e2038db28de724f437981e31a95286e35486a505a2500450d8298993b16e48174a01a0ca41a4261901c85e719246b68c9d104e0e5c10b880f05e51f5e24587d68ff313d42458d35093a215442d87cb0ff2280498850198baa511280bcaeb263e112a80ac21716253c3e3288f0ea02719348945011887a4a742cb500d8b064fa2803c5f72379401622c843710a50c9e19393c4912b0244a394467a6aa4d3c2548467112a1292104cd2f04113ffe3b28ab09fdb0a241684fd196d60b145d54ea181e2) (q (ReplayFast.packedGroup 6 0x67ca1291fb00f20f841ff8e2b020e1474063846b219501e60008086808f001482080011021001603b89ef03b601dc382400181ae001431b91ad0002432c0859041008e067403c816b2246016467d40798002432c085904100ce04348f780a123f646b40e6851d01ce1174002898d01ea036c15d86f70dfa1d3419381f1233e0b0c7204047800202948654001814247ec8d6851d08ba263407a808d0306121c3e087bf0f8a4eac3a6807903de028c0008047007a00a48e590410e1a47bc16080a680f3054c89191ad01ce036c0ce81a100f1060e21e886523e5054e05091fb235a147422e898d01ea01140d280c723e6219469d80a2825b502c7b440e7897e039c096919f02a6432c0d091ac82a7001425f812d233e039c0ce91ad033e448c0918152825b039c0ce800501b621ca073d1ad014a432c05091fb08ba00144c680f50a3a07341839169018e47cc07384fb0fd61fbc9b8874f199207b489189ef023b0e448fc40e7814247ec06f84a913d647d2063c43d1a7634a2052c005060e02848fd91ad0a3a042c07a916913de26a43a586fb030d028600280f5235a04a405091f3018e41041c68ddf0dee1bf4399874d025a467c08e80a5219646b4096919f033e448c002812301ce054a096c0a123e6031c1c690411bbe1bdc3cd80e7000a036c09681971dfa0dd2052c0a123e6031c1c690411bbe1bdc3cd80e7235a001406d81a1014a467c8fb812d032e12fc37140e7818e039c8cf819d014247cc00291ad025203d4820838d1bbe1bdc37e87330e9a04760f6851b25a212fc1838185023a45a2073c19d014247cc00291ad0252190431b864301ea03747a680c720820e340338ddf1e0e1bec865810d01ce02ac05691ef04be52b48f491f708b20b82063c10f23de181421140a1800a46b409480f5018e4104087810b00ae47bc865808d23f2249c8fa806d08b6060c15a8391224606ec022819901421c0c3d982a3084714d48ff4391880a526215ad1ad018e410402b810b219647e40c18405131a2b4a0c1c19d034206948cf919d224504a60e5830722d1031e06391f8814b069405240c7800a01dc8d6892723ea031c08691ef00ce04a48b481cb08b603d41c681830df60b8415a91e8825300140949424871b0014320863701b63d347a884ab13dd0dd625f83748333001432086370c8603747a6826904da06621bac6e323ed066612f91e8830f41040c1c98d0575033e22c91f6814b1dac8914005800a47e203cc8e1233d001603c80a523ea060c8658187021e47bc0cc91f3000a10240674005887a263446f800483334cb40c34005a35a116c4c680f501b635cc388851b097e121c3e0935f1a0e4eac1c68d19070600148fb912309ae1daca13919f1d9a06120c3c183014a47d403c91ad018f432c820803d08b6263407a8f4f06ea044406387070e6e1d2c3db87c3057e06648f98187090e249421a843903d7467c5a791f6830f03d47a5851b25a212fc1c6843923ee135c8cf81a1039207ac8598186871b03d406d8383014634644d54199930e1be43cf86f7269e00f421e8baf070604f431a418380f22634085810d208247bc0638d1d0dee4d3c03c80a50216031c07391f3021a47bc82091f50c0a181c8ff91fd08063c342b5872726d647da073c10d23de042c82091f508b603d406f80dd1f2a15ac30285f923fd031e8d687252081029603c80df1e9a3d4405291fd018e432c086860723dd031e7a88f4d01be01e405291fd124e47cc21e80e723de043c82080c70c0247fc0c18cab0d8e4a6a0c1d1f3087a01e44c680f51e9a3d441c8897723ee1164243851b0d9635ca063d1ad0f861f0437d93ab018e1a6a073c0791ea23d3406f80cf014b0ff42c38ef880f3029403c40cf8c0e47f2052d1fb0a3a46b203cd1fb00f247d405290cb235a0234036845d131a03d406f80cf00521efc2438435087210f41c691f6819f033c22e898d08d2410408791ef053e47a427f87c30f824e4468393ab033247dc1be843901ce060c20e84a9233e12fc8b4832919ed066607a80dd084603ec8e582052576216413483290332029a211c435087a108a27fc98d01ea037c7a684870c0e10d421c91fd0b0247da234c0cf08ba263407a83750f86121c21a8439087a47dc211d1f3070e39fa1bac077131a036c27f40cf80da11744c680f523fe18148f7810f235a410406791f706fa10e424384690f861f041ba8d070bdd033e8ff860523de043c0368423019d13fe37d870e884718148f791ad039a043c820845d131a03d406f85e90bd640448f983750f861fac24384fd086a12fca5a4375931a036c9c886fb15ba261c3759168819f46b4046898d01b600a437b8716814b01e48fa91fb021a47bc05280cf0c0a47fa067d1fb23ee46b40e6810d23de042c82080df01ba0dd48f4829f019e108a1bad1f70216410406e837509fe0a0495d44ffa0822d448e5437581be037437b934f0e4e033e2b585f8814b04348f7845d131a03d405286f70e024d3c3e380cf090e18141ba84351cfe47fa052d1ad039a04348f7806d08ba263407a80df1e9a029424386070c0a10d48fe91ff0b0247a417084ff2722033a2c0d4a51cfe3b4c2c08fd889ff037c1bb838dabaa47ca067c98d021a47bc30291ff08ba03d42438435294a46b40e6810b2082037c7a68f51105e15ac7698fdd23d2) (ReplayFast.packedGroup 6 0x46b401e91f300b2448c0028001020e020c077845708da11bc23891f523f601e48ff81cd0a3a07b40ce819f112e02ec8cf9041003e377c7ca81970dee12fc3f385e709f9020e04191ad23f201648918057014247d494c8aeb295a12fc1ff919f02664102050c08323f201640509041112e365c05185210f5e135c23e40a3814241046cb8897010601642ff87af09ce10ba050c45b007a47cc1bb806d00ae020c27791ad020e0164891804d082a00147a58f4f1bbe3e5437b934f0e662ebc32f80a10a3617fc8cf808f022e07240cf871b030a093c36e959f091e0b7429c882a8143001401e91f31bbe1bf43a6845b00da020c8d68107013601648918001014603cc14e80a1233e135c21740a1811e07240cf8d64810746b40838005000247ec0e6851d00f207b40ce80c480f300f48f991f9000a1d2c37d8ddf208201e455491f480f31d1c02b8005007a47cc3a586fb1bbe41049c891fb235a47e402c8baf014e119c034c0a122d1015e01e91f307c20f8c57591f4808b12fc0c0403d80b2448c01e90cb002a06948d6403d807a47e49b5840323fa11c40a9403d8882575200ac005002a015c0318069208200f48f783c304d201e201ec069002a0304134803d07c215c41c28b59259500f60349041002a0164891803d022e467c0228005023e10d421c91f7070e0dfc8fd80d1235901a600a805700c6020a02bc01500d2015c041c001010610148fc406981ce01a4060d04100b2448c01e811522d2045c8cf8015013a001442483e10ae20e149658b591d420cf419583391ce100f601e91f880f309b4a0b91e880d309a404e800101ce4f9c711403d81fa01648918045000a01a4820803d23ee38e4950403d80d2410400a80fd00b2448c022809d000a03dc8fa8571090a1bdc37c8733256e051c8d68059224600541cb80d1007a47ec28d85ff2aea03048cf4069a65a005604e800523e600541f083e323ea2bac2268069153d00568f98d290e0e1c740028f072082016489180451e9e47e400a849900f2051408e91f507fe05be03484b4823b34a438387a127221c0c21e808d00da0ddc5d78597074a1b7432f82190b4e0b7c497407980b2448c08a81170d81005669487070e3a03f40228079002a051a07bc3f715d5039e82091cb000a16848f740d180b2448c0d2851d0079031605d80230859029e25486a080d301a41c280e7259603bc06280a723f903160348e25070a039c57591f701ee56ec8ff931f2596265423980f1000218148f780d1018a0ed406a85b904b1031627480c518b903461c2805d076e13a406882d681ef10d421c83b700ba432a053c00b0002181c30091ef052a47fa051c059224600140ee81d922d246b48cf819f135101a628d8059224600148f991f900d2071c05390411bbe040c05286fd23ee1d3457583fd014611748fd81d9235a467c0cf81ec814747f400290411bbe1c043e3851b014a47dc4298607086a47bc0519298814f03bc000816e80d347e48f9851b000a46b40349041014a47dc57584b107fa47f400c8a5c80d301641ff8aeb00d245a477980a080d347cc8fb843708b2024c083851b00b2448c002800100d2072c42390cb012a1c840ce89a91d261d2414e8d0701e62cc423a85e523fd02966ef937b2009028e4fc940080b3053c051851b000a067407b90cb00b206c48d6919f0392029c8f9810703da1d2c37d8ddf014a4102053c0f7219646b40d8919f03920674051851b000a041c0f6874b0df6029c08e90410ae20aea053c001014e25b482040a781ee432c8d681b1233e0724051851b000a067408381ed0e961bec05382ba819f10d422080cf090d029e1c280f7219646b40d8919f0392028c28d8005033a041c0f6874d036e016404a83e107ea47f46df8e25014e314c0cc803881ef028c275819d0a3602740c391f3034241048d6803d07c207ac2b886a5070a31746df403d81ee00144c3803d0dfa47ec3a684ae83d713ac2979491124e15c20d0c187023a47ca0c3c18701f246b20c3c19d0146146c00091f9030e07fc6e491f507c2116c0634187833a00147839040823f261c07b8f2a8147047c8fc403d820e001401e89870df21bf49d5874d01464a84492843503d501fe083800500fe1f0a0a6c4730bfe076451591f6824b4104002807f8df601fa08fc001030e053c002811f23e601dc8d6825f07c2067478390cb0362467c04781c90569047e8d6811f024a13848b4412584be0fdc8fa84052082100c08383e1000a20fc25484b723f62d1c160850f097e072c0ce87391aba2c348cf411f84be0fdc8fa84052082100c03091ad020e0f84000814d233a044c092811f233e3b348b4883f095212dc8fd8b470a1e12fc1708739030a0684865928908824a4a170d041000a0b0637e807e856b041c00280012082019c0218ddf13c61bdc37e835f0e9a07b423d87b3053a0b0c16b91ee84bf12d48fc412396c6272c68c85e9097e39948ff40a7824a048c1c28f4d1ea2029a0ccc6fd01fe019c04780050002472c4b2840b032647bc8ff82d308be0a743444177889a05dc9b141879c7641020c1c5e923fd054e30091fe81cf0fdc8fc40a78afa0f6a023c3ff23f100168d68001000a4104023916902ca38ec89140a580024a9a03cc43d0e15011e779800520820004023807923f1028600080799e4e4cb48f9919f2246)))) (q (q (ReplayFast.packedGroup 6 0x4769cf854c823707f419d85b1165d031e07e80c6823329ac613813f1891045e6ec81ae822b17dc93240258b72009425340ff8b7208ea074c5e101d103de2748a7c819319841768b470c9e1a4c29e844f01ee129c06496230b6a4b8417c88b4819333a498e8497019256f207bc66105da2d1c2eb855105f616d2073c1410ef903461058883078e28d2067c165201d031698894f107362efa060cd2b0ac502ee29f856681732de460640a79672295a052c4ed0bb215d2051c4f50fe5028632e84f50c963412044c3ef1fe1020e32889fe80ff05045a6407b891a217a03cc0190ce901ce2768339016e0e0446d406989d254a2033c89d1bf901661fc931e80930164024806908ca019a02cc86f00b20b14024806716d61964039405980b201240338069170a421c5b5405985a201e402c83e100ce01a432c8aa708be0b4418992210b82102420183fd0ad6416c90b921900820ddc21983cc80b301a416885c700b101e6189921c80e745545ba4049976201a416880490b820166189922080932ec403380690cea20f43cc805910de0d9c168856b0626488490e85c708060ff420492172432416c024845b21b23cb40b58169225a376c8b74059976208a402c40698032019e0ac82291c360166168831323a5015e8b2903b02d246aa026c00b012a0264a1981fd1265011e7b78c64807b179c2f08c0e8053290c9ea8a48802b03741588e8e800300048d6400586523302000c0152196011c00080671ec90006026851d020e00f48fb8463039a024c02c9123000a01cc0149397282a3a4c3a39371274206740cf81f1233e01a402b91f31e963d3c1c2800122d201ec8ff8605252d000600080152196015c8f9805d017209a404a81271f0e00e418a832903ea4ffc8f4407380ae47cc023807922d2020c03488f523fe0a8c03f91ee80d3011c00a90cb23ea01a4a53857080d300f48fb837d0df64e44083805922460014039806918e64102041c0152196015c8f9805d012a013428e8107039a13bc01e805922460014000874b03da07c40ce819f058602e4781919f23de09fc14381272a2e0854a5f84d880f30a74026851d020e0734002800100f247bc03f91ff00f64dc43a58a6480f70164891811500ae47cc023804d000a01ea03fc29d002a432c02b91f300ba00047a68f51054e47a49fd827f0892111c1b482d480f3181403c91fe80f7129447a91f480f30164891811500ae47cc026851d020e07340028607058647f40f881930e9647d49b884a480af011c00a90cb009a147401e91f7000a02947b24047809a147401e91f7000a01e48fa805723e60294023904080f30f8403c91f300af015c8fc4079807a47dc1be804d0a3a041c2318005086e029424390410f8601a49c8807280af0f8400a90cb009a147408381cd000a000420281250e961f0c02b81ec80d3013402c80a7095201a48fc406d8f4a1c7a02bc19d019e4a22026d1f923f6015c026806d002a020c2b8406d800a016489191fb00fe410401f80ff00f61bdc9aa806d22d204540e593b880db47ec03c80152196017404a804d177e015c8fa803d23ee11841be800500b2448c03f9041007e03fc03d86f7269e0f3432f806d012600047a68f4b1e9e3d440ee8089039204a48cf812713ae0c348ff838b0ae600e40fa86dd0232046c31284908113025401e91f708c20df49a783cd00da024c00087b3053a03cc23b818280ff01e402680010111005602c8015224501e601e91f700ae47d4230837d009a47cc050807900fe0f340368093020e1ba42b5829d0bd24acc8ff40a1a3e6013401e91f700ae47d423080592246001428d8107086e029424390410f824eac1c18083a94e432a03fc04d007a47dc02b91f508c21ea49c887c300f2146c0838437090d01e601e91f71a0e1b8c25f88df0a1d013603f807900b2448c03f91f3009a0f8401e91f700ae47d41be8461000a146c0838437014a121c82087c308124e443d08d4b23f901fe1f0803d23ee015c8fa837d08c20164891800500021014201904123fa041c01f807b00161bdc9a783cd13ae15ba03cd1f307c200f48fb805723ea0df42308005020e10dc03c84092082377c7ca86f70df64d3c3cd86e3083e12fc2ef91ff08ee17b40914079a3fa002c000860113ae47fa02bc03d23ee024c02c9123000a249c8f9804d06f2041c22c843702de0f841ff83fd208247f40528ddf2a02146c37b854b0e661e6c8e5814d0c0e467c8f7827b022e07241278dff177209348f4403d80b2448c8d6803d219600560d28014807b020c8d6807923f6147422e803d23ea041c21a91f900ae2bac24383ff00fe410203cc03d23ea46b48fc805922462bac4ab83e107fe467c8208133097e4b5a01ec059224646b4051919f033e072408b808f00f202840418435007a47cc04d800500023d2c7a780bb053a077c07940bb87c6116c1bb806d020e01343d993971f461c643ce9391028a0e942cb82191a05028e03c8083088a110c8fc8f4d1ea2028c0d986b70a4617fa051c0a10002026c03c81d901e6135c72e83550a3101e6041803d23e60f8c22d91ad020e10d402c9123000a47ec03c81cd0a3a07b4243819f0f86467c9c880a7175d0286041803d23e60f8c22d91ad020e10d402c9123000a11bc21391fb00f2073428e81ed090e06740cf87bf233e119ca8b91688107) (ReplayFast.packedGroup 6 0x1a4c95c896712ba174c2a888fa875b024c04792f90736560c4a28da912b90e76049808f25461f943c587df0f9a4d1436b864f1c0605044db887b10ce2f042408888871b0e344ea43918f0a26da1c6c89312aa270ca6a833d12f10e160478093254649bc4e04383870227b44ec848f011e024c2668b890fca1e2c4db833d17390e061a48381067a1b5c327838313061a2c4b88939011e02348b1831f055622b21c1c8d3011e024461943818692024c0488a2512c2285c19e897f136e4e043c3437f867a22b21bad31112e90da618f8fde86830064843861486773ac43028ec4865f44b48b7816720b50cae1a28cda84f709ec5c44327a8460a6a01cc03905d241ea191cb1518c90c5e8d991bb0a9646aa186c30b1a8d078e5c48a45145a078c5794307951e28fa17ccbfb17ca2e8c4258b9085eb4af416e8ba285e7348416881591ef2056494b8bb685c3052c05342df9d663adc35b42d588020a1213cc72b09ea09e2160c2c11dd10b0e27483410baa048a160c4731e0a16f442042bf829e0aee235893c856b1eec30f8800854f47941f191e0854729cc3588066853b11ac735829a852b3f2c9fa427f8bc248f213dd3e3173909e62788b4a84db461c83a81692381097e54a802884bb0fd41f78b571fe109668ac902b02ce443a127c6811509093609f877c8477342c5ce42198b7a498a105c9c51c2507f637680d483a30c443ac41b18c9a21845898699057e085c3c58d3d0525052e0e8813b027e2b32099cb2f07c20e741cf89a7163a04e464c411580c2347c0a595910aae2fba014c133004a295c0148665036204540fe41b18362297c0128a570052293c63e8cfc8363009452b8029149e31f4aba8a531b7207f2099c02514ae00a45268a5d0b5e23445274029948a00a452e813302624a0a099c02914ba009452b8019148a421c521939b005208ec52e402983622924522802514ae1924327802914aa13a436a813314be1a2c1058a7d148e23fc51488350d31082e0998a5f0d1600a452a86d50c9e29140128a570c92029c58987fd148e4bc439688c505e904ce0148a550daa193c522802514ae04cc10c8a28826700a452a8db914a613a436a864f148a04cc53e8a470332293a099c02914aa36e4529868f0362292452280250266295a014c20b005104ce0998a42805306c40148a2914be1a2c524802514ae1924a4d402994be1a2c0d88a49148a050c0128a570c9200a2105c64f148a009452b86cf041608663968d81148e029c589420b8362146c28a820b0d1a296a105c1b11492009452b86491c8906c60d8834914bd06c601281b1014e291419e82188363093452e820b1452009452b86491b0e294c19e8a4703622942126c20b0477006452288c50645082e522802514ae082c053821d04332c4c523420b804a295c52d85330d1a0bcc2d2801924c6297208ac5a50b620bb40c340c189d60c5a012ca51004a297432c915514b50096060802514be04540ffc4b118cd045608a8a4d02f711fc0c341158182009452f8db9022a032452c41158182009452f8db914a60d040c385d509d215ac80b8a4f14a216b41e38651156a1a3c34986d5148a045452486191486041498a88c514f6291a08aca53066e0cbc4348a29118a291c825817b220500960ff8a4d0baa03042748341030e294432e868b0daa1944527864b091600942d285b914b2405c1e385e7148a082c5218e2116aa28a452982ab0229082e2ea80c109d20d0409188cb020a053c46291410cfe44c208ac81f1491009606083410baa082c10b81150baa15441cb80c106821b545228025094e4b240828a28822b29440c385d50d72296445783c70b5a179c08a420b830e1ae4528856911d24c7c01e85f704ba29620ffc0c10d161b545288a4f0fae061c2df84b1270503060ff820b19020302105ca5b03fa082c5858a55149e192c346802b104e203c49d9519042b120c0c3420b949e192c52d868d0416292428a8e448417498c0ff40c1949e192c0ff8a51041607f45858a430182296410a8a5f0d9e198463387ff0a6e407c0c385a5148e292434887d4842b2954527820f8c962cfa060c5d50a7a546433185b911d215442da80c111f1082e0fe8a2914aa293c52881ff0416083c0c38c670b7e0eb452f8963007a17dc27a841324d601546b992a6841f120c52a420b8baa23a42a88217072e4b2452241ff94ba07fc06a821714ba333452241ff83fe297c52e8a4f14aa083c1058186841f4ccc41d84ad14a1082e1058a5083ff291452e8a4f2a9e28a4585901f062612dc0ff420b94ba196452a8a4f096e07f4a8c8a59003219bc41987cb2622430c52f88c5203e2c2c18981ff85a2373c90e41fd965a29520d2d519034907c634a8c6c81fb03f495041ed80d622520d0c633034107ae6dc8d268097151402541c98a7a32720e3c1d7064d06de3598ee48367192c2d541b18d1e154a0d2d2d70b3906863158752833f018c28b41998282051a0c9c5b92c45061e5258b7f177e2214a4b8bbc819316e406441858c8e19c20c1cbc5110a2c4203ac04100ea27da0c0cff917b905be737903a82a72d1c229414d837a10dc625414782f624da0a2c64d108904ce099821b058a09e4326877905ea0694536413384363f92094c21b0496083c68541278ca251f2092c3f1227d048ea538db308a9047e5b7861d292d)) (q (ReplayFast.packedGroup 6 0x2340d38db9171205245ee41a7801a023c04689d1034e1e243a181ada5d2259a0d3c00d079903c6078808f01224aac39e8781063903c600280c5011e023407888b0829340844db40f1927e26dc3c4874300db4ba44c4400d801a01b4049809126b2206c3c58005011e052418e80f11159052606283c281e3024c048935910361e2c3a2808f011a0c7449c802903c2069a036c00d000a023c0468091118225f418e87890e86248c5c7400d864a001420f833106120da4078800d14060046271831f2a5100363458005012602449ac881b1032203c3a287bd06da227c001c011001a000c0478093011a024421f937f077e496c0d681ab08fe07841d3806d02910db6002808f011a22cc44481e111a6069e09c81a681e31a2c1b6848101e222ca1b6c481137103c6049809125561d043a2880f01e10da61848331018a266c4c280c5000a0c9420f8093011a02449ac85e1090220644cb87bd0daa138c21f87b5131e11fc48b89990cba149429987d886131a2c062809301220c244cd9359101e0efc49f430989ca001420f8331064a1764a94809306122304501835583ca1e5c9554325942e0c94062899d000a230c04980910d1a0d5442288430e861fc49559359140e36e451243558c9a2582192c9f5139a0014461808f011a0e1404780930e7a4bdc1c142ad869e03ca0f8c64b1085001648380c503e20012045c13f17b9001604580050055022e045808f0122235c18e87830f2223bc981886c811725ac0478091011503c62e8860d0d31022e619893e800b024c0468091000a022c1aa82ad06d2434c19280f11ba603360668d2681e303c40028369064a0234049809121a60d5462c836c86ff175c2a840f181160d540028369064a024c046809121a603c407784c086d30d541b480f101de57d41ae436986aa022c002864f011a02441b48e8512d20dfc1c086611b02071c78d4381966e25a21bfc00512d202340488e85055a0d54045864f27d6500c0e394830cca31da1b4c2ad06aa022ca8f93eb26620d54045951a855b077c0458355000a335c95a864f01260234748832518b64f1448e80330c8a144404680930122434c078847708e6298415688fa86ab0d5464683550c9e2f04002808d01220ca4868867d21a90d560458355072a10c41c9958e86ab001404680930122434c1948324855b3e4412290ce8117001419c84e7011606440e0408b811636045858b01055a0d54047809112fa30cc5c743558126024497342ad8126024450a925b1439022e19c864f01161b3c1b4408b89ce001419c808f011a02440458d61215d022e1bf8390800b0ce432783810d9e0da40458005011e0244156835512f230cc4aa4355811e024c347817925450ab6047809112e230cc4a541798fc6192442240058116023c049800512f627c44ae89b70f121f8c95189c6800b022c1c08005016e0ab40478093012257dc66091a281170e0400280b70116023c049809106aa57dc8d18eff05020f640e488fb02f226e42408a0287b3022c002838106aa023c049809107b227c46688a0e86ab02ac058835710ea14341aa80f287b302dc324808f01260244afb8f011086496c97b89c9254627ca1e6c9b712cd0f0e4b589b7127d0e0605b8381141a12044de4381870202dc1e689ed078613dc4ec43cd812612044d98fb713710e060028381016202dc1e6808f012212044de896f063a1e2c42e8cf913610f36273808b1576108401c84932b1d0e062738005016202dc5068381072221d421084d32b1d0e46506808f012602445ce831d0f0e203c9ac8a028703022c04780931dfe137c26e8495092613bc01c8df717390016047809301220014367839103220e045018a0d173a4d64a21831c8787023c4da8a03141a0f644f64391800a1b3c0478381140628344f685e1189a27621c0c0b706ff12040478093012226f44dc93591f6e206c4d9878b03220c744b74005836a0ce43278005063e1ada0f8c1f1000a0ce42004005926a32ec0028935264a024c0488ed51ee2213c2628f7283e31b54049809103e224d49df8f71098a52420f8c0c508020ccc47381f1127e243c49c86910c960234048892a83e3024c046809103e204fc9a2839112f2244c4b58db913064bbc3b387f126b225f20f8c08d01222204438887b136e1e1c12492ee818b0e04483930b0962031419b84eb14e6024c04884010d2e1a5449a876d14c654b40f840c58702241c1e188d3083e0dfc98584b10db20f3419a840b018a0fe21e6c08f011a228c43883cd123d107e82c8934818b193c18f8e07018a219ca9f8892818b023c046813f268a031445e87d30e8a4ba2205c4e911e50fe6047808d116622244d883cd9e164ba21e1c94b078622321bfc37f129622341e683c3916e04e41c883c2879b4c2c258826907f10dfe469930b09620f34134837f07f2219a1bfd30b09620f34134813f07220dfc1fcc33709d629cc1fc8401863e30921fcc091126a4efc3b643cd873a1cfc97887cd079a05048b843cd948a51ec4a8439d811e023497481ad027629121c2d2e912c10e0e95189cc87030e041c1838511360e0c1c0838513ea25844e6838d827e4d121c2c38d073a252c1c287e50f1626dc1e1c33d12e10eb625a930a873b0c7c047809301224a8c97c93450fc20e5c407839d148a04ec4548337075a251c2768155171e) (q (ReplayFast.packedGroup 6 0x546429e86510cd63e7c07e81cf009635a404f81ad1c32392c3dc902f07521acc1e2804d14de2ae4594812f17de06dc24a9599226e02fc63b800d1aae348a04fc53d0b76073c6b4858d248a012c095809f081d073e2dd80fd2a325524925853d039e0fdc2b0923b0d4a10dc3418bd4839f16ec927412b81fa16ec3358c3704ee16ec1e9853d0b365464aa481cf07ee0fec09541cf8b76492ca8c853d1292158491d83c50d4a10dc72786831b3d04ae29e85bb1f3e19445928413076228645948a6f022704ac5f78db7005103f613382350a7a024c2dd804b1ad24914004809f8b761634835855f013e492c2388b1a813f116c1f0856b13960df43d487ad1a0e4eac96383050b763e7c29e86510cd64ed40898a6f116a025425f90e5083a221c04f80fc82273e7c089812b025e2fbc8bf91a9226e073c0b393b8846b16ec13385dd2a320f541e9859500020f842a4924f07ee0ffc91d906b085a010c9258379086e19d41d288390f461e94378841b0e0208d430442678a7a024c2dd951907c2152433592570b3630dc2c683d507a641ac22f924f07ee252491d83c5085a010c72788fd24950926335853d05c61a5c32890828423061c12483530422169413384c92241099e2e3821101aa3cd41d9857f05c619ac87e824100360d4c54c42498b1243f433582e30d2e33a4a24858d079e0802108c33d02b20b445bb833d1ef23df49ea8bb683e314244fe41ad8d061a9447440d98d7203620d5c67f0401019e33f88ed0d6a019a0d3c2111a5e099a0c2c2b32455060e1a9814994a62e1c5ed8be929aa2e6a06ccbdb00e20e7c2d883e101b232fa038cbfd00e205240d38353170e060c58581ad0309060e5c381ab18a2060c06a821703e219cc41987771a162e6a0f8c5d70c221de40f841ad8bae006433a88330eee06b40f8c6170e760bbc10b8e4a835b45545a4954f1b69069e5fe8149034e0d4c6878b10834f0d4c4868c6a830b358c406951482932ff40d58bfa80e32ff40d6835303562e1c0d38049030a2fec06a81492a322fe40388bf6830b085c0c28c611a2a351416282731c09061610b8019121a06120d6c34917f906ae5c388df035600a43308bdb027e37745f98c3505da07fc5fb85a517ea284c6eb835317361a4416e8b6507ca2f346c08ada83570d2454481ab069234da0d5cbdb069253541a98cec834f324c6b18a97177e53541a98cf48293282c5b640f9827e164a078cd33130209bc8e940b39922053a029c3e115c9009e0b58028800f001c013402d864e3c62013c46b066a162c44e8c650535001e931846b004e03e4166870d01e221fc95380532732002c059911f225e001c2a58601087a44e45e889d7005a4c245ff40b3805204fc059850517c902ce2ec80b3029503e6013833506e6319414e86d30a5a0312013c1490ad611ac19a826906be46ec87280f9034e035c06d80df059a0c8c1b9922105360a5c36986d90b1a1814000925700d60a8468682c924961dc46b9802724a5069e23590e510fe4a9c91d8053226e37b4927870707fe4e442cb9244829300a4235826906be05248dd90e5034e0b34953801f00a644dc0b286e71bda45fc38494250e9a07bc92941a782920cd41b9922118ca0a743698fdd1631052693183351816175c0788373053a1b4c7ee80c481e30b34386887f29a1031630086072445024e80c80d4812307a45ee408f89d61b646a888091841023605b8d7a80db04c403940118c961a62006cb8f194a2c0c6678c7f12be309a002c6b308923fd458681c4800724040018019000a543c40a40058d1a000c32380930122174430992b08007000c03680c50006001439f87cd127e2624a59898e8007003400188cc801b00140468091058a4bbc124879506ce07844364005800a227a001c08f012603c439e92f70f020044001800d12aa26dc1a9897881e30034002808f011a01b407888bd12aa4ba44e1406d800a0314047808d116201b449f40f1800a023c04680f103560e740f0888c81e322a445b838d10cd004695184cd091e2702001c00d000a023c049808d000627ec46389d125461f943a281ac8007004400180f1001a2f744f6808f0126023495187e50e8a4ba45c44003801a238c04780930122052440c87e3034e000c668800d0126024492d89f08007003407883250daa238c0a488190fc6069c3de881b0f161d144078005083e0314047809103e2264c18e800312f226cc1988f0e83e30034471814910321f8c3f8808f01261334307884282930034049809102924d640d3c08f012627cc26789de82934bdc0a481f113910526049809126b103c60028093012203c43f0880f26b22302078c00d000a22f40478093099e22ea008c00501e2231c4608005001a004445e40f1818a00340478093011a03c44fd899f03ca1f6c24789e881e30034471808f012603c4955873d0e8a4bdc9a389550c9a1a62078c00d018a023c049808d127e264c9a387e50e8a01b2008c0931f6d0036006801112ce004400280c51b7222a449f83551711004600681a7018a267c0a48011141a4aac39f89d10f9a050498889e8802303c4006898306620c94002841f0021069e0788db9034e0d4c5ce41a7829203c4062835312d625c495581410e7e1f341ba414981e2003400288c706a622b2078c0050d2203c4454864d1d4e26da078c0f1011e) (ReplayFast.packedGroup 6 0x59c2c485950c0a3f320b0c16b02ce05840bece670b0a1814736416182d6059c0b08fb30b0a18147da416182d6059c2b580070d5e1aac0c585852286061c207816105363cf446a804100ca05f47dd418b82d615ac328862b0c4e193c2cc85c707c2062c0ea8fab008607762cb87b10e0201920eac60502d5062e00386af0d56058414d88d50c0a3cfc7de804100ca05f627c872682d7001c17d8f7a82cf0bec00386071ef5058603188d881f73cf40038f8f0ca21abc32786ab05363a540248e1b0e5210d407d40b39fae372a03bc0771cae013c721409591e208a2017ca2f259500561d08bd4800f005401780070ca2193c2c586e51ccd00be00380b315d61ab43558095005e317204ac015000e19441da80948167001c87e80070c9e02cc25c8fc28167001c0c3864f07da12e47d74095800e061c32784b91f4e0fcc7e1407780860104797402f914a112a00ad0fd000f001c00e8099005e025482f9432800f1ab43578077057601dc0b080071c8600a478480150611001e00380770c9e02cc328816b1c3600a40b3800700ee193c189817d0b4a062c65a8cc3194a0adc2998b8e8317193c5f28bf117aa04fc245892d182905f632886af0c9e37a46e28ce1299253543e48d1b25ee0d0c0c58d431b3105ae0b0864f01660c4c014865103fa14140b3816b017219543288b8b03f62f7a0b5c65103fa02e432a85a502d6440439a83cb067a2d820b5c34116bd059e583939b1e3a39840ea81691dcd02ce059802882c31ab435791111ab102ce17c80b280ef001c03b814f0c9e05845388e37021e531c75e4161829e1ab43558029029638dc087870d08d621fc22a819480ef01dc014814f0d5a1abc35186ab02c23a8c16f816906023a6a0b0c16702d6098c7894077805201dc0a7864f02c205f425b8f1d02d63af20b0c64f02c2351a0bec0070d5a1a8c0a7852f07fa14ac7fe86510c9e1aac0ee9425016600cc00f8fb1062609cc158847702fa2c5408692a50a0a29c413742738ca218ac313864f2465075635686af1de62ba2059cf130d5a1abc35186ab1ca209cc0b58e3305bd001e00380b30c9e05861b58312816700647ce40159e121ab4357816b053a3aa40ea81610165001e13b940100520acc00a82f3000e0be60ed827285e70daca0042778c9e0acc32882af01e60b5c1a4827705661ab4351864f07aa411c8138a668567193c32880db01be043c08682f3059a0acc17c80291c363c247218309853a05ac7198ea885f31ab432886ab0a0a115417c80a700321ab435786a30d56399c790816b02d218c42708eea85f3006479e42f3821e036c014864f06263c4c453816b04e638cc46740158ca218ac313864f27ae2d641698279002a302a16ec64f17a909de605827685671944a1e8b1504510a76328816b02d23a6c14a8ed084e709cc76c42798ca2193c81142778c9e17dc10f8fcc84e739440b48f1284df386c75442679cce061c8a18e7b07e23ea2131c3011d95092609d8cd28097106c025423b8bce08d632d8d6e844b0b14a6f414d8a660532067cac107d2033a111c67f201a4492108cb891dba2e720fec35300f220cc00c8ba0839f0e64623827d146106de1da81ab8356030a0d9cf77030d03c669980f10d7643620d2c14f0052052c5914181866e180c6a8412b89723362089c2cd069503f65ee94d517390136014804d030d033e7f983f52289024e11d8b8880bf4af431189e4809b2a546b683f507d2033c7f9401b8256006c04984a701fa0cf433683130cda0844124401b8cd614f402f80fd11ee1944171811300360cc42eb80930c2a0064095804d156a2772089c2231b79013633684b3161601e400c8353009a044c32a8181034a126c42841a59ff245546d5418183022cea089cb432a9e36ba026c50f0bae1a5c585804d0032044c5fe81a510ee451a0d2c4f10349044e5858019022613d40d2c18104f1044e32c94bc81fb03f409585d50a7a01e44198113042e159c1cb81b3172d044e03c88330eee044c30a412b83fa1852089c2ef0c3a185cacb40fd80f220cc323853a8127185429e86ed0125027e44e8db30acd017e1128df101a9013632885f08007276c00186e08097000c9f2400d80064c8a004c53d0a9215ac1f085bb001a0064026804b129215843528683001219e402f8349013e00040ac8fed24163f9c3af878d0b6d027e29e85bb00961584006805f069201344a486a50d060064a8c83e10a9209042c6931d02b23fb4113921720b6016c86c843b243606942f9842c80bf013429e85bb0096252402f858d0616503c04bcd470051017e2dd853d0cd6017a004c53d0b7619ac1a980090616017ea66859b07aa3b7a004c53d0b76012c2b0804d0cd6252419e800d0d663fb417192dd0d3a1a9434180190ca20c3c120858d013e017c04b8008813f05641978028809700341d8866b0ca214f42dd809f0096013447287591ad2157c75d8bef061a00a204fc3d5001a002c2dd866b0ca214f400c83f7164a0134472875907520ec455c93b5022629bc13b8eb51dbe0d4c1a482f2809b003400585bb0a7a19443358e191c961ee481783a90d3a2ca402683f707f6044c5378241159208c41a98262809b00340058e191c961a741d486510a7a1ee45948ab90d6616ec81781ad003219ac0258a6f003604bc0db9599072e29c417c400d8b76))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb2100c007156907ee003890483ef001c5e041f5800e29f20eec00714110756003897283a3001c4a94189800e06220cac00707bd062e00388c88307001c70b4175800e05d20bec00719cd05ae0038c6282cf001c7a24161800e2fba0a8c0071b1505260039314825b001c9664123800e0e3a07ec0071d5903ee003838a81b3001c35b40b5800e1912046c043009e409203cc2010aba315a038c4e5003501460038005172900ee00384eb0db20cd42ec8075011a05d405b8c8d016a32ec1168d48804b08040c3401b8076006c038802500a20cdc36b807904a20cf4188834701b2061c07d84831b1103ee038817a81b31044610810519a901e65fa801b00e2009493185a5067a061c06c8d170dde2f6a028c1d100a2021203bc339054501c600d807109624c2c012c025175901c60148be907c201c401280771a8232145d4813f270d01de1f0807100360cf41888aff17b601dc3fc80fd171101de03b94d50bce332a03bc5e71a2100965c38025005201e403b868b19fe2f6a03cc07917e601dc0148bdb0fee2fa203ccb6d00f2061c012807700762fe42d880a508fe2f3203cc01b0daa00ec2588c3509d601dc3268ca30a5101de5fe80d9004b060c5fe8bf5004a2fa44d78bda80372fe407d807717f601e441892732b8e006c5fb407797f607f4a2e8bfb00f201dc41940fb97fa07f45fd403b807600a207bc39f030d034e324823a812b0784722403b8076025456d81e1175902565c3803b175a2f6c07c825680ef191c2e28f3b1bf501d600380f680cb03e43fa403b867a052200cc7750eee49cc3c888910d7d001e00c80650032194432780750076411c6058019000e3f343028f8e807700ec20490fc80eb00ec32783ff097101960038fc70c0a3e2200cc03b0ca21abc355801900aa08a47d882051fa5006603280190076001c35686510d5e193c3558075080a11ac14d84551c36248416e4075803200ec00386510d5e193c3558f391c3611ac14d4065803200ec00386ad0ca21abc32786ab113a529c539829b14e2053c137401983fa177403284ef00ea0064397807710ed01d603a803b0d5a1abc355889d14e6048c0ca4075812a01dc03a40958076102404a8077029d025600386a30d561ab43578eb10c0e18c2032c06500ef00ec35686af05750196032864f096e01da03ecbdd146e2e2203bc06503fa177403a8fc117ba2e240a085a316a501d60a78ebc80cb1ab4351852a807f11d4757403b80ee001c328864f00ea15ac04a80651c9a3d9c7a381031fce1c8c37b803b07c2279c2e38f8e8077001c3288f5900fa3ca401d803f1f9605447584065812a01d403b806501a6001c08186ab0d5e194411488f103ea00841348fcb0ad61ab43518607025a03ec1af816100fa00fc0a88eab0c620cec12985831d71058637b86ff0e461dcc11b82c9053e3d0a07dc12d0c9e1aac00386af0ca208a447881f500423f2c2b580fb0dee1c8c11b8313000104b6328864f07c2171c54340fb80fa00fc0a888ce81a7025435580070d5e1944032822911e207d414b864f00ea15ac03b8e470c0e181411b8e671cda1d7c2e385830f620f8407d4095812a50641028fb100c600ec328822904d201d403b864f025a034c7188e570c0e18147b4843d1cce39b40fb85831cb1034e2b586070c0a034c7d48f531f56094c2c18fa481a715ac06986f70df24d3c9d585971ed23a5474b85831d1904b60038e4d1d0e3e0409680d2812b01d403b80070ca218ac313864f00ca39347948f47012a167c0b08f8f04d21b944f382210a96059c7c04095800e019479480771e8e3934081864f00ea15ac32885c707c21402032c64f00ee01d42b580070ca21abc355816b00ca391c303860521e6399c736875f0b8e02542c187b107c20a6c07dce591396165c46e406580ea193c03b816b0ad6001c32886af0d56040c03286070c0a3d847b185c7012a160c1f0829b1eae3d6437b934f0e4e165c7ad88d51ea5019603a864f02d601042b5865121e61d5c39193ab0dee01941f089e703ba171c07d80d3114a3ea20b5c56b00ee390c79282530c0e18147998f3d0b063cfa04ac0750ad6194432785c707c201dc00380951c9a3ca47a381030a0102562d2856b0c0a02547218f251e7e094c2c18f32812b194432780951c35058603a80770c56189c2cd859f02c2181c32786510dca012400386ad0d563ca470d81fd0e523434225816787ee3e220b0c62b0c4e01dc03a859b0bba194479e8279012b07f440e80b880eb01dc00386510c9e17046058e671f1e3d843028fcd04ce0f8404a8ed31f7601d43288229283209a474a8d132816221a04ac64f0ca2302c2e081030d5a1abc35186ab1eea0254740803f052a18c204ac0071f1e01d603a8f3c80ef001c32886af0c9e1aac11980770b82302ca158f8f02c2025479e82931c362dcc5b886050b51025600386510d5e1aac101809482c319441348229000e3e3c79e826b1ee901de0b5816702fa059c0c581dd02c205ac0ea807683bb194432783e10b8e450a0eac64f0ca20124114856b03aa17742c28fb304f23cf422d81fd0a0a010405c84351f7e12ec73e41d5830e18ac3138599080618147e340778ca2062c0b0822902d6059c0ea858500ed07568a1840f030d01de03b856b0ca218ac313864f0b32171c1f086051f6a07747d5418b82d6) (ReplayFast.packedGroup 6 0x4cb40428e8302ed00762ea804d003a00bc0258927029e12c40c382c300630344067401d805e012c493814f0962155c00e809f006101362ea802f009612c40c3800710d615449b18ef90355012e9f5802f0962061c00386d500f2012c63780610cfe01340d594a72932162c44e8085003e14aca48803f11d61ac473b811b159501360178061265a19fc17e93eb096201e436a804d2922053a030c04b06b6374c9f58db90cc21a4c5a3857b0342018471980630aae02fa031c04b0c820d6c01784b10cc20c3c53b8e33077602fa025c02f096219849f5807906a60d241ad8dd3000e36e4349801d00c602bc0638b47030e4cb40cf82d12002396c0b78061061e00049e2802903a60cbc22e81090542012c4fb40c78cfe0bdc05a823b097a4b845ad83ba815f1a4c330802f09624fac0318079030e36e40d580af017e0bdc05a8085003e125a05fc02f0962061c33093eb00f206aca5380070daa0d4c3498b471c3e4b641b780bf01e2524448a40bf96422f5c0c540af805e12c40c393eb00f2105c0d540798cc21a4c80695bb168e0bdc0914063830e54940b095bb185a21e40d540618b0a0832017ce3f0ffe00bc20386610d260bf417b80fb00c616fc0148cc700c202ba031ce3f0ffe00bc17e86610daa101c014869302be0454663402f805e38fc36a806309d201e429282f7017d018e01786d500c603fc0ff894300f1018e71f80630bba4fac01782f700f202fe330869302460322031c6d515422c0401787ff0b4a4c2c0038db900361a3c03c929900c602fc29380230191018e0a780d112062d9c4ac8ba680ab477c13890e6805f00bc16a87fe807f36e40eb8fe103d6370c0cb402f8daa336447684eb0a4e00fc01780071b2e053c1a984d106c100be00f8007005e0dc40ff8084805f001c6cb87ff005e146c15381870b7e018a01fc007178e23b427586d519b2365c1ad802f0a363f8443c803f06c202ec1b882a700a900fe47688790ffe0d6c7f084eb000e1b5466c8d97005e146c01f83e10b7e0d84031c37100ab478486391e508b6031a01fcdb911da149c24b86d519b20d6c7f084ef09d61ad40038d97178e00bc0c3949906c200fc1b882a6807f36e459580071b2e00bc985801b0cc21b5407f856705a219042a0815104ca34c45778ae7045e2bb2017c7ff000e19843498ce9263a08a42ae806300f2060c37a88ec800f015401780070ffe018c51780c9007e4faa068c14b1189032636a82c080c71b5407f81ff12850156017805500f2001c031802f0ffe15741168db90cc21a4c10440af8daa33641de4079899610340c34055800e36e4330869300aa082411681ff113900be00384b1113a00ba02dc3391ab100be258805b1286265474e837f000e12c402d8943132a00ba02dc0070d261b5402d84eb067203f46ac405b800e1a4c25881870daa02bc14780fd00b60a34143828109d2148457180df036e19842588187000e1a4c0d58079162e059c17d87e91b7502be00386931b72198410484b1030e02bc0d580c901a102be00386931b72198410484b1030e02bc0d580d1876a018c1dd84e90bb21142057c14f000e12c40c38269035615742ac8b471ada033c44185ad003a2a5406886571f7243b200ec6610d260d6c10240079b7202bc00e80df021a001c27485d90f260652003c007096202bc00e810d021e037c06d81d512863a7457592cb1e2e072401a9525024a13ac49441258962061c6dc8197024a19fc0e741259b72006c0448b2f026616c47b58d910249075600384b1030e02bc00e810f01b61a4c36a81ab076a4b8461680c102c6044e0268031830e19fc0ea9124800f02bc00e810d055e23b45e386b5000e0a6200ec0af055e007498582d6803b02bc00e852113164faa00ec01d01ca14240f8401d8962061c1578113003a00c470492cb03f60edc0d541fb83f60b5a089c2af01e6044ca0041f19ba607c41a680f283e34fac36a9026815f1b54057829104ee08dc295850b03e108de11b80af04e508de11b80af022108de6dc84b1010a008c057801f092e0374330869306a608da111d22707d24892092ca3d147228cc13a8a30815f049405786b10d6a0a4c1ad822313fa14242934223815e1ac435a829301ba001e6dc86610d260d4c0034125815e13ac27486b10a424fac09284b1030e053c44b86610daa3a7c0d5805d25120ed49708d8f01b6058c33f822303ab09f44624125815e14846e98661096213ac27488970d621ad41498db90d2626540e483b5000e0d5c0ea4089824a0fd40444125824a3fea13ccee9035502be59386d504f202bc29582958a12331213ccb2711da09e425894a70daa0d34295850903aa01741da92e10bae363c0b1867f04fa00a20eac18703563c5c1ac81870356250c349866103aa0a5469c81a58cfe069214ac14f030e17e40e4858304be256c014814b04ba443a13cc4b1294e1a4c36a80c1015636041da84b10cc21b547c581870b863a7c06142778d62359a139c3530522149c2848db90cc20d6c4fe80dd0d26001a08accd9022909be00d869502e901b668593e3042e01b2133cdb90035069e346805e800f001c0d34115800e0452131c0070ac90826003820884af001c7244253800e151a106c0070419094600382aa8477001c45a4237800e3eb2119c007059d08860038b94840b001c2554203800e)) (q (ReplayFast.packedGroup 6 0x36425c802906923cdc00a81d900aa08ec19e811904be007c05e8c3f006a018c0578129027e03ea130c46f04c10a169df84c507a21db453185c900c5036619b8d7b09d61b640758a7306221d64023c37301b20434145804685031784084427f87c20e9213cc3e1074509de1f08486830f0f9c0c3427587d6061a139c3f1030d09c61e3818684db12fc28c4265897e125a130c4bf085d097e25f8c5a8037136c00d425d89ba006a12cc4df00350946213801a847f10a400d423b8a06006a11cc507003508de26b801a8323064400d422f8926006a116c4e70035089e34a801a831b0ccc0c64223829e37e210fc041047108763248d02841b192c5aa420989022e22103c2250c16185c18c42058212573403142018b62061a0ffcc710175063e2ec8200831b0bac0c64051831e006a01ac051006907f602882f48233014408c41fb80a20c1a0f8c051182107ae02889ba83ab014459e41d180a22aaa0e7c0511d9d056602881588393014453841c780a2398a0dbc051043d06ae028862c834b0144ae1419f80a227820cbc051144106560288dac83270144684418b80a2378a0c2c0511985060e0288cf2830301446a7417780a235fa0b7c0511879059e0288ca482bf01446c2414b80a2365209bc05115c104ce0288af0825b0144645412780a23012092c0511831048e0288c4882370144634411780a230ba08ac05118e9044e0288d5a821301446d140ff80a2349207ec0511be503ee0288d0081ab014458740cf80a22e8a066c05116b903260288bd4818f014462a40c380a22fc205fc051184d02ee0288b768167014458140af80a22e4204fc051176d023e0288b40811301445f2408380a22cd2036c7fd10864bc43c0806c80f304fca1c406b80a20874adc803480c7014460a40618baa0eac05d405d865254aa02dcaaf003500b6a538a81005901460fe876f1621013656693e3159d012ea1e8fea807f094400d401da616061c35986b10d3a0144539801c80770e6c0c3400d80761a7419b803f053611ac01d869d066e00fc149941304d20d7c45f875d00d60a8415e93b325ca0f5c006403f80760cdc01f846b200500fe34f869d0d2e352465d81c0807700ec34f86950d2e11ac0c0403b8eb21a7c34a869704d206041b582fb05fa0af414088bf26f24b949d987550d260d7c76f84570019005627586d9002a175c041823f03a200fc04794a7007613ac00a80830c72175c2b38b0b007e074436c823f011e529c19b875906d60a4c1a280cd1ba206fa01fc015161613ac09380830bae03ac01f8e4b01aa3f1201fc01509d6020c02d846b00770a1c0264015802a11ac77688791af5005601d803f0a0a005201fc6d909d60cdc13140159bea0174281801b007e03ac275804b0692104403086d91ffa169429a84ef00760bf40148035192e018c00a8dcb1afe36b4059891080c709b4059936728de21547148e5f1bdd018601f8df5007613ac19b805d0a0611cc2078763067a349c648405d80962c1402ad4550655013645f92e50a6a37d2025d003007e0b3416584eb066e04b414581c10096006c0b9828901d600ec282803517ca30541818bd4809704dc26a8df4807f13ac19b8a73007e012c18884eb066e29cc01f804b030e00ec36c82fd1f1a03f437285c70a0a097c014803517aa264454d404b89d610443ac828b025900fe01d84eb066e00fc9858a73030e0ed400e403f80760cdc27586d904c614141da81c110123bb453980290dca171c35e81631ed500de0f08139022d00d66f4802919c2047c6e24031a9b6006a017c68b10c1008e198834f0f5500760d5802f0cfe1b5400e852b09d2524400383e1201a053c01185b927da38046a6402387c24034011402f8daa0074a4880608047053c9f6887714f204cc13f401d87c2008c00e80c31dd2549402e802880470f84a12803504f1007633f83e103563ba4a928096800f00bc2588187006200fc0d5803f00620074017804b0a12142c25880071df23ba478b803700465494026805480bb2a5412e83f507de40aa02ac2270326061c12f802912b6097412c404d805e012c2588ee92a4a142c2848f17009a00fe02585090a1600bc2588e09007e0abc556403f805e12c4a538007007e19fc96c82d500aa021c04280f101ba00841304055805e00fc33f802f0962529c0188187000e0214a4c8e1f003e018c48a403f805e12c4a538031003a012c2848187000e36e45a3889d00ba01540429499003e008c01f842b037623ac48a890315cd017601784b10509015602a83ef07c643b48f3827103090156111805507d243a413891e2806300bc2588031294e001c00e8031283e037402e40318062007401784b11ba24b84031c03f03750176017801d09620ed4018903500964b84a128dd10a42142428580071b72198434980f306920b44088805d02ce071c0df86b3040e013633f8096806300bc02584b1003a4b84a128dd1124e4cb4089401d803a037401784b11d920a54025401d805e12c4764804b0a4214242858db901e600740568031000a1092018c0ad089a2b44426401d805e12c4764804b0a161424079801d006200bc33f804b0a4214242588187000e0134031928b15d64034226810d0349018e114814f02de0b848924031805e053c02585210a1212c40c3804d00c2249c0184061829e0344044404d9b72) (q (ReplayFast.packedGroup 6 0x652030c045039200dc133868f0da200d401480b300c201d40478bab206e031a030c045039200dc1338035005201840c9826700d70664047406181f62ea40d48082808b00dc01a8029032a02cc368869302ea01ac0304037806a00a401b80450162018603c8192808b00a401b813f008a0d0c0a781fb096e4452022c035032600a403c8037832a00d6014864d016600dc01a804517ba01840588b0b203e03ec0918ba90d2207a45364061806e011425b8060808b00a409f81a700c500d60148035023e00dc25b804500c307240a781d12229011605980b101f61a44a1c8b130c7604c410b80df0f0201cc091403784ce1a3c05984e90da200a434980e10a56142401b817500d603546218061008903563268035023e1ff4091905d01f500de133868f039200dc1a181fc806f072407082670d1e00a406a80e701062ea409180370e860512073c2670d1e04f206ac6d1016613a429584ef04ce06ac0fa818f038e1da407d818303c20352070c0b30da204aa06ac51b086a5354a64887d0f921f4c20a845925ee1cc43a2877f18860ee40b68171006a040c81f82770f824d7c9d5817f105a06ba059c0c9090202ca05fc201197d02ce05f812700c602cc01a8de501fa032413384190d22210c0de92f70bba039a059c6d101fa1a4c06080b302ce0384a1c40b38d261b4406080fd00c602cc0f880af0bae4054725817a8167099c20c80fd0d22177ca42880f0b9e209c059860f042502fe06a80fd017e042408c9438821302fc0318deb01f902fe09680fd017e1a4465693d481ab049c03180d500c602bc07e824b00a2407206ac05104ce03f405f816f01aa4f8c20c877b0eea051c40792f70266172c30f84c709de37d207ec353019d039e36886690d9a06acb1040e5866e079a071ca0104ea490c8d284c3247d02765f684f71c2901c62ec807108a9000e0928003006a018c0d285e10c9209a418a80af10861fec3fe81bd04aa49cc3c892f1270a185c32e82ef1756067c361886106ca07e423182c7013900e63e38276800702bc01c813700c60694044864d0ff6215442187f10ffa4bc4410880b02820f9475f80e722a240243108617042e013c1cb93851c5a5344089819703e206dc2d294850af230ec1bc800281c305dc0a081a281bf086c05740d58692099c21a85dd0c9a0c5403184190bbe07c4a91823104c20b440ac90b3241a092c08b40bd81aa050407d4093811208b434780bd195a210c97b80931172018a06bc48117b902f627680c8812732b4275822d0d1e1ac400786b5012602f42788181173a06c45c440bd845a1a3c358800f0d6a06140c981b11755024e34786990efe210c3c080bd09e206041088093023609ac94b40bd830a2eac06380b7858a218205ac22d0035003e19e800f0112192c347804927aa027a040c6a5007201aa030d31d00c1012601c80ba801f064405a8697045a003c04d80d701c2038c0728d9d01be0884040400f80720ccc007863f0c8218cc0a8400f81620ccc1168039001e037c12c864325ba00e434b8221009213bc34b8221016a00e42b185a502b207aa007c0b1016e1a5c1108333045a02d401c800f0036077c0e0894101fa4b4c09482e901ba08fc05e40fd8666268c97689fc801f02c405b822d00720ccc321822f25a64b74acc842d04b64bb401a81c1001e159a05bc333045a00e411d801b01be190c12892d31346070205ac333046602c6015803986a600e204ec1cd129d00e603180af016200e40c881730216005404e8c4f0225027601c81910162123c0b980b5006a1924401809d007206443478142816300e40c8868f0216005407e8bab205a050c0af409d82be04241408c4c807300e408584eb016a00d4199809d0bb202dc0e192a528ce04c41cb8c2d082a06341238063255220543e68d750111027608584eb066607043d781310162027405a8039006a0b8c1968063048e14cc0a4881510321f343de8d751eaa05da0a4c5cd28a60a02058c10b09d61ebc0988039016a00d40ea82e3065a018c123894d0162205432e87cd111e0652058cda503a902ae32e80c28073042c19984eb0382042c27580151b3a02c401c823b0156242a01cc05b003608bc01c410b867a042c11686db0292042c11681910666052c14181c08297064478f410b82163234092810b016a00d403185e102f226940a5417980c602d401a85330c92573c0af95cf0d16123c32e820510aa204c41482db1b19042e09380b5006a042c092868b02f1042e0c58173024a042c031418b82e604940c595fb03ed062e279817727ba1f8c42d806305021b0a085c419268e54ec0c540b582160d4c19e806316160ccc05a85e106a6049205ac0af0bae02d420c864d0d1a40c442192f10fe2172c9428621048e0bbc10b93fd0f5504a619992d303be4e92085c353067a36741998697032208b408587b50db608e411d81c101560ab2085c22d03220ccc06f805b0036026c31f83930bae00e475a867b0acd037e0c8822d04b9036651d8abf29362a3205ac10902ee08340af40a982e6097202ad06d247a061c923405181a21b64275852b02620cdc6bd86d900aa04341b98311002a04c42758337037e1b646bd8055021a0dcc1a4810b050a088405680a901be0764a2a833d05fe0bdc48e80b501b209b402840d9963e176a02ac13109d60cdc0df8ef71af6) (ReplayFast.packedGroup 6 0x1d92085ce3f000504261768002820757d40014101aa52000a07fcb47000503f60028f2281f7001436240f5964a000a075c4b10005039e36a800281cb198c00140e3800a33aa070c0051751037e0028c8281ab00141ae40cf800a0b5a066c005150503260028a8a818f00145da40c3800a2a3205fc0051aa502f62dc8002817716f400140b9800a0b4205bc005176502ce2df8002816319fc00140af8d0a000a056c0051aa902ae0028cee80a7001467840418202010402989f68153001428a409f937e00a201cc03915ad02560028baa812700145be408f80722bda03fc6650005006e00d8d7704b101be001800505ce00cc332824518820c3a030c339045a3242016c02d045101666168991000619dc2ab816080a33bec0014047972600a45f3813f034e305a01cc00500062e0c0a7804717ba01b4014813900723a948869115090219fc25a8bdf179201844b140478052000c5c18007000a2ea43268be70d16025201cc005175207943248ea5012a00a2002c003062200140688349000a088c01c403f9fde00d40554039867a014402f9439172d00d602c802584e644ba00ec07f17b9005604585e70069003624089d2800b000c006930b000a005425a400580061b5c19b8373055e38bc001800d000a00741da83370dae0dcc5ac93372616009425a92cb2a4a3e6a01bc0370321007600186d7066e0dcc99b801d00060cdc36b837327ae003415782d312622d6473c8003001a0014970960f0a860cdc19e9263069239cc2ad94af044200fc6b9825f01c50076001893100060cdc36b837316b2024c006c003001a007419b944b15fe03ac00286d706e60abc0ce805106be4f5c5ac82d3155a03d40868d51037608b4098952519ca3bc42c8806f104a327c0e98a01000200a4511805708ba010470786f70dfa1ccc0f6874d203a07bc8ab817f232d0036001801d066e1b5c0068039008e354201cc3490006498c2df930b0cee003457f8039005202a40ed82528073000c075822d20664c2c931840307fa09a40ce8ef10372199c014800301d640cc9858403081216fc1af8a231212147408381ef08ba2f7473a874f074200e2031c0631d1241a200ec33d003901a61148057013e288a00ec34900061b5c19b8373055e3bcc0eb817315fe03ac00280512616498c0d084090eb2007416985f700d21ac414581c5026224dc0148b9d026a120438a40698006199419b9535007e06d412f88ab02d5007600186d7066e0dcc985926308121d6457f8da903ae001416680030cca176c01f825f025e095a002c0030dae0cdc1b982af09da02c400e80eb15fe11e40fb946d00d2075c7798b5905a6098c556815b0a26039405681550242001412f844d005208dc02b81351b7600f405c406980060cdc36b8373055e02c466f401d800600741d6403f80061b5c01f40518166000c03480af1932023c0288a4501d62e241a48ca70ff22bfc19040af800601440758208811f000c02880eb171201a42408c9a80a3000c1888003011e053c98584b500a202bc89780691a7d02be001808f029e4c2c25a805100d20ed44988b8d263e2e14048c2712261023e0018a45261612d403486d7066e13ac53980b308220244a94949103be02bc0128dd1011d02be2398ee91e2e54946a3406980064c2c05780b7096a0c4400ec00309da0cdc048801d00d102de0018b85015e29140758b8901622e3c05b8c1d0176308c2ef87f9069230a205dc219000502de00180eb17122e14057847916022e3c05b8f3b10aa573405d40b7800603ac36b80af03ee2e3c2d980b7043231ea05bcfd50bc202da058c0030dae00340ba40af800602bc0588da9000629140758b89197a32bc57e824901770d2467140b1800602c40578751171502c65c18003261602c400384b48163192c5c98b8d170a1a2c2458b3f13ca01445c440af815e02c4566800301d62e245228b85049202de1a48b9281670c4400140b1800602bc57b8311000632a452280eb17122bfc65883491afa32da057c201015e03dc5c140af80064c2c25a8051171e525440387d109422e0a055cfef04ea44c2054c00326161b5c6a3836f1131022e0458b88813f02e4279875a81270f74012409194e61d62047c1c5000a0b62044c64b0d16210c95e92730c2e4e14706408397ba04fc0d38c028103069c70640798006198c2dc86830b6a1b7a039c03d0456304a036cba90122093a031d1351c66288a030c21720250126076930c806b19749ca9310801f209c3fe88050f9a0ad2001c0af00c2000c00780bd006a0122001c33d0005018600781c92871003e326800300c21a4c05986d302ea018c0ff8061001e02ca035c03b25c501860018061016206940288089027a030a030c08900da033a024c1cf03f9000e00180ae802303dc05f4003806a022402480030c96018c79d885501564e12001c0630d1a0334008877f000603fc6e380ae8007044c00181150c964f52024c061016604940318cad00d6018406485e10d16024c42192730f021fc402495ad1ade40b436184150c2e13bc054831a80930124067406d80f200a2035c09f015e1a2c05b4061995a003c0358061015d01ae031800f00d6027c09280bb0bc2081a007c00f019d01ae01a80ae80c31a44036400f8102003a022d301260900de0978264806b011401b80610686099c01a819300d6)))) (q (q (ReplayFast.packedGroup 6 0x2600b80eb01ee00a408d85a5027e127c3e787d3100a1dfc08e40079b06005c014811b0b4a03ac0738bd917d62e1409f80f7001e1554aba8bcb04de2daa002c68b005200e40028b851b622b62002c01701a2053c075811b004a447c01c868b1b0600a42d280e70916001407b800f1342127c56a83710fa601d43bf804c800b00e434580290c522b7a000c0cf000202dc05d814b0d521a9c0068c7900225584120834f0d4a0024002805d005623c4011812b1ab1001600080b70176052c35486a7001a31e40089561069e00240028759005a03f464881c12a4a004c93d800700162e7a008c14b01aa03ec1218e692abd003600080b70176052c35486a70012001407681db03be075c5a28351192207046728fcb00b604ac6608bc300d2029a005c4ed021600aa003c3050311001600080050016529c00b932d293221345498007225e00ec10a8bce801702ec06b814a800b000400b800b001202ec2028223001a004400281350226006c050807d00bd006e04a811f021a35e2008c58f0e1a0c5a006c14f0229002e000800b042a2e246038bdd0d16004400e8080801705142c68078800f022c647813f0019000603f800b0a92007c0008a2f287a3f2c65093f50c8618f40be80968003007c0d0800700fe02dc00b800b004210241fe875900023c548d99029236a023401483771fd209f46a3819d02c23d7485e843d1a521c1c9c887a1175e04f413c4001802e02dc005807f000e007c01084090eb20ff42d281a10c92009c8058edb22ee45d48b2801b005209f46a3819d19ca05847ae891b2156000421e821f008215dc4114027816e002c003801f0052072c00b807f0042041c20483fd20021d642d281a10c9205a46a3890900ae394c8318ce502c2013c00d845b1eba09a448d8fdb000210f411e82a10552208a010c14b1baa0c5c014816902ca008406b806d0195008674c906a803f007c010903300925094a13803100dd0086779801f0042002c2a48027013a016c0b18061024a043c05794ea804f02dc00f802117da055c0039239004e028c0234027a372005c083860108be1814929921f08120ff409290692486018c7ca40219de600842fb801f026206ec115846b237a009c836402d8d4e1c4a010c021045644348de80ef1c6500860058649008e179c0108b89148a07a404a87f901c100863458ca30042017c5ee40218bce147471e401f829e088c00f910d000a017c09a401f829e007c43b8e01200e01f4002820f0219001e05b801700160e5c201814b0d4e1aa400384e11776088c317801f91060482003c017016e100c0a586a90d4e10141cb800b003e17ec1c48007168a06fc01b8122800f1924111827d0c5e001a00fc0b7002e10143ac802105ce007a010c07f03b9007e6168096803715240a48b38802b01fc043808501ba036c010801f048a054c659400b801600b40238ca3025213d40508dcd1c79002e5c4800b01062b0a005c02d002a005c25a8bdd0166052c35286a70bee0144099800b05ca010c2b48561003650a4062401b8c7e01fc187837b1de6006a021cb890c9a0e5c97187cd153900b60168ab117122f7404581a71bc100b60238029012a07a46518bed012a179c61c4015802a2acc6d38cbd027e069c6f34015808602fc2778155002a2b1c70880ad17be01946714015802a218c2f38855237a1f2c08b802d041e2a92016d4c90059010e021804709ea2e245ee8abd01160222021c043158e38440568bdf19c60114a644043817e010c00acbdd002a2af2021c0bf016e04b49218017025e102420190692472010c92485e724aa11c474540a3a2fa3bcc24e8489091e02d2021c043079210dc13f879d0f4a1e6c3808d191662377c24785df014605a424e412f817e02dc096924324a615b42fb9254825b005c58083fd106e0fdc0a5924924721a9435384370896366c59f8d92817f2fb466e8e0b017e387456287f71b81045608a8af481df03b407785fc825317dc3258dcd1f4104860a3910c821f02e4114875b026e474a085c5d9152103d69cd82a51dea0e1c50f40e5914208a206bc46b00da0572032c0652609029e11480a7025e474a067c14f01a2032e054910c816f12d400b4025913a205c0128fee815f2dcc16280b680a3179c105402d83d2038200bc051002e0cfc06780f5017603940578129005a043c54094a7025900b60a88ee101ad005e06780f50176160c92080170196043c0a84017819e03d42c192410b0a000407280af0d521a9405d85a5024215ac90e81511f323e5ca53802d21c6005c8ed40cf821605649268d7300920554067833e82b3042c0ac8bed008e13d46004159821617dc928810b04550556024937c82a70b8c06a40d7a46e09cc833403b8076035a0a8c27520cd0366348861d17322e5c5b78b7a80db1a9c35482be800b00140364007800a0362001c0070005008e002802280970014025414b8946000a0a4c0051a69051e002819a828b06b40014143800a3f4202ec00500b90506002943e80cf019c0014139800a2ada09bc00510ad04d600281e28267054c001412f800a373a096c005143504ae00287a68253001475041279b76000a092c0052801048e00282b882431a1c001411f800a3ffa08dcc89000504663418002822f001453a4115800a2bea082c1050005032e00280ca822700143b0410d800a) (q (ReplayFast.packedGroup 5 0x208a002c029000e001409f8009002a04e401780e0802b00540038005027e04c400b939b0071005e03f801c802b001c002813f01c2022c0f480090c9a1a2c72280e080130014003813f001100160018007002a2e240028877011e04ec00c8af8800b000c0038015000a011c5c4801701c2025400ccfe302ca4e2a00bc68b03d24e2c60f93d50c9632a2002c003008e00545c483af0902001480d8c9a802b005400180470d16360c1e08092802b002c5c28b83171e19749c2800710aa1f2c00a807f021201ac5c0401590aa039c06887dd0f9601ec1374007800e2e0c00180470d16001c09e8b84800f005400380e0802b004c00b801516d22e5c71395d8802b00545ee807f021200642ec801a8033005c00a8bdd001601fc084803917b22e5c2758077067219749f181010032178a00bc01517ba002c03f801701ce01d400ec109003705ec5e4401782720d8c3c8878f0eee49cc1788617270a2f8a00ac00b1bba193434581e90ff61fd428f84f517b1004e30d805e8003019c000401181620002006c0f719f9002e00180468013000c5f340058902037a001c003000a360c014800b001203845f1868d1835002e6c1802918be306c0494009805203e409f8e35000f069c06340058052020c5c440018052002c00080ff000e02ec00b84090d2600340048d47000a3d72006c00101fe001c05d835b01661a4c03f82528017005c00080ff000e100c059800b0132026c445943d0282012c62380f11231002e005800d005200041a980d8801b00a4006800101fe001c1a980b31602000c3fe8e4525e207a4045827a801b000407f8007017602cc04a80e1001a03240668c2b01850036070809500020d4c00680e329aa037a006c0010006082400380e1012a000407f80bb06a602cca6a813f015614c4029400b800203fc00380bb002e0d641ad80030806113408180f300161644093400b800203fc00380170806102403880b90221002600080ff192a0682003c001000602da002c03300fe327c0b540018002046c2d2801701d600a40238005002a170c3ac800701a2041405c800b027e2f840708b690272179c004400b971a024c5af85e7058a002661881f2800f000400b80eb008e001400a87590236170c003800900b254941ed85f7007a0152004c0b90236005c0758fef225a00d405780910285001e3ac80010236005c07580e70182053c01f40058d1600a40738119000a001c0048bdf292e2e2a004c0e70232001400b80eb00122e0c0bd8bc901ca03d405c81390ca6474a004c68b01ce046400280070236169400b80eb091603dc004957d2aea2e04113817504062d7c5bd80e9171d) (ReplayFast.packedGroup 3 0x4411a8c09001e2f4a008c13f000f2f245ef814d17c500060018047000200142d280110272360c0038be28023011c34580290022273c04940118002011c014801116be26b45b540118c961a2c9ea400180021a2c0054001800a16940008b83000600245c5821d25822e3405d80f68013011c6c18005017a2e3432d85e70166004471e84ef042a149c5c440018016000401480050b4a153c4e78bde80031ae400280b3017a175c00480150072004401480d10002053c6438ff7030e3f3c8a04015800a02f405981050bee01cc53f889d1e81002600280b300122c2c0d94009800a004406880a9029e4452003c68b0bc2))) (q (ReplayFast.packedGroup 2 0x3dc126400f808e1a2c01480b3001e26fc3294007800e0054008801a802b005458580110071005600285a5002200545ef4013827e004a003c003008e00a400285a5017602cc0398007001e004400ac003008e00e40528be28023000c023868b013d003e34589bf17bd001e6c185a50006011c34580070052) (q (ReplayFast.packedGroup 1 0x1e0698b8c80071ae40048001800a000c0238007000202f400880e116d22f8432d85e70449000600280010006001c0078029002a004c5ef40158ca6) (ReplayFast.packedGroup 0 0xb000a00045c185a500062e2c00380bb0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33982 : (runProg 6 (evenMask 217) (s33982,get4 s33982 0) p33982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h54 h56 h64 h76 h80 h84 h90 h91 h95 h104 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R Z6749 u80 80),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R Z4658 u117 117),Z7612,(R u1 Z827 1)⟩,⟨Z1854,(R (R Z5173 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z5828 u117 117),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3999 u76 76),Z6871,(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R Z4819 u76 76),Z1108,Z1108⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5340 u90 90),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3118,Z6048,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7060,(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),(R (R Z4948 u90 90) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2427,(R Z5549 u106 106),Z2427,Z2427⟩,⟨Z3359,Z6271,Z3359,Z3359⟩⟩,⟨⟨Z618,Z4416,(R Z7256 u28 28),Z618⟩,⟨(R u1 Z1677 1),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2644,(R Z5716 u106 106),Z2644,Z2644⟩,⟨Z3589,Z6502,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3827,Z6773,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z4729,(R Z7695 u28 28),(R Z887 u20 20)⟩,⟨Z1895,(R Z5201 u90 90),Z1895,Z1895⟩,⟨(R u57 Z2946 57),(R Z5859 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,(R (R Z4052 u20 20) u84 84),(R Z6897 u44 44),Z268⟩,⟨(R u7 Z1135 7),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5367 u90 90),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3199 126),Z6108,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4220 u107 107),Z7088,(R u65 Z418 65)⟩,⟨(R u95 Z1475 95),Z5005,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2481,(R Z5582 u117 117),Z2481,Z2481⟩,⟨Z3422,(R Z6342 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z654,(R Z4474 u106 106),Z7325,Z654⟩,⟨Z1729,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1729,Z1729⟩,⟨Z2664,(R Z5749 u117 117),Z2664,Z2664⟩,⟨Z3635,(R Z6565 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z6808 u28 28),(R u1 Z38 1)⟩,⟨(R u91 Z958 91),(R Z4750 u76 76),(R (R Z7750 u28 28) u44 44),(R u91 Z958 91)⟩,⟨Z1957,(R Z5269 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z5972 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4107 u117 117),(R Z6939 u80 80),(R u7 Z302 7)⟩,⟨Z1184,(R Z4887 u76 76),Z1184,Z1184⟩,⟨Z2308,(R (R (R Z5386 u90 90) u107 107) u117 117),Z2308,Z2308⟩,⟨(R (R Z3234 u31 31) u64 64),Z6162,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z459,(R Z4264 u90 90),(R Z7154 u44 44),Z459⟩,⟨(R u95 Z1582 95),(R Z5027 u107 107),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u121 Z2542 121),Z5625,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3455,Z6400,Z3455,Z3455⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4555 u106 106) u107 107),(R Z7467 u80 80),(R Z702 u80 80)⟩,⟨Z1765,(R (R Z5132 u20 20) u84 84),Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5774 u106 106),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3690,(R Z6690 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3903 u20 20) u84 84),(R Z6840 u28 28),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R (R Z4768 u76 76) u90 90),(R Z7829 u44 44),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z5290,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z6014 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4143 u20 20) u84 84),(R Z6995 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R (R Z4919 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2347,(R Z5406 u90 90),Z2347,Z2347⟩,⟨Z3319,Z6206,Z3319,Z3319⟩⟩,⟨⟨(R u91 Z531 91),(R Z4307 u90 90),(R Z7200 u80 80),(R u91 Z531 91)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z5059 u20 20) u84 84),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2607,(R (R Z5663 u106 106) u107 107),Z2607,Z2607⟩,⟨Z3517,Z6442,Z3517,Z3517⟩⟩,⟨⟨Z770,(R Z4613 u107 107),(R Z7542 u44 44),Z770⟩,⟨Z1818,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1818,Z1818⟩,⟨(R u56 Z2827 56),(R (R Z5798 u107 107) u117 117),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3738,Z6729,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z6753,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4668,(R Z7628 u44 44),(R u65 Z847 65)⟩,⟨Z1864,(R (R Z5178 u20 20) u84 84),Z1864,Z1864⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z5837,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4007 u76 76),Z6882,(R (R Z193 u76 76) u84 84)⟩,⟨Z1115,(R Z4830 u76 76),Z1115,Z1115⟩,⟨Z2083,(R Z5346 u90 90),Z2083,Z2083⟩,⟨Z3124,Z6060,Z3124,Z3124⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4184 u20 20) u84 84),(R Z7069 u80 80),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u91 Z1381 91),Z4971,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,(R Z5557 u107 107),Z2435,Z2435⟩,⟨Z3376,(R Z6294 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z625,(R Z4431 u106 106),(R Z7274 u44 44),Z625⟩,⟨(R u65 Z1694 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z5725,Z2649,Z2649⟩,⟨Z3595,(R Z6518 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R (R Z6783 u28 28) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7714 u44 44),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,(R Z5207 u90 90),Z1902,Z1902⟩,⟨(R u121 Z2950 121),(R Z5871 u117 117),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z284,(R Z4059 u90 90),(R Z6902 u80 80),Z284⟩,⟨(R u7 Z1148 7),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2207,Z2207⟩,⟨(R u126 Z3203 126),Z6114,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4228,Z7111,(R u65 Z427 65)⟩,⟨(R u95 Z1487 95),Z5010,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2503 u80 80),(R Z5589 u107 107),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3428,Z6358,Z3428,Z3428⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4491,(R Z7360 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1741,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1741,Z1741⟩,⟨Z2668,(R (R Z5756 u106 106) u107 107),Z2668,Z2668⟩,⟨Z3644,Z6622,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,Z6815,(R u1 Z42 1)⟩,⟨Z1027,(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7756 u28 28),Z1027⟩,⟨Z1969,(R Z5275 u106 106),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5980,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4121 u20 20) u84 84),Z6957,(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),(R (R Z4900 u76 76) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2318 u46 46),(R Z5391 u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u95 Z3255 95),Z6172,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z464,(R (R Z4274 u90 90) u106 106),(R Z7168 u44 44),Z464⟩,⟨(R u95 (R u91 Z1586 91) 95),(R Z5032 u117 117),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2560,Z5632,Z2560,Z2560⟩,⟨Z3470,Z6408,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4575 u106 106) u117 117),(R (R Z7484 u44 44) u80 80),(R u7 Z707 7)⟩,⟨Z1779,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1779,Z1779⟩,⟨Z2735,(R Z5782 u106 106),Z2735,Z2735⟩,⟨Z3707,(R Z6700 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u76 76),(R Z6845 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4778 u76 76),(R Z7849 u44 44),Z1076⟩,⟨(R u7 Z1996 7),Z5296,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6023,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7014,(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z4927 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),(R Z5417 u90 90),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3325,Z6224,Z3325,Z3325⟩⟩,⟨⟨Z551,Z4370,(R Z7217 u28 28),Z551⟩,⟨(R u95 Z1634 95),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2612,(R (R Z5676 u107 107) u117 117),Z2612,Z2612⟩,⟨Z3528,Z6452,Z3528,Z3528⟩⟩,⟨⟨Z777,(R Z4619 u107 107),(R Z7568 u28 28),Z777⟩,⟨(R u40 Z1824 40),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 Z2832 56),(R Z5805 u107 107),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3752,Z6734,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z6758,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4686,Z7641,(R u65 Z854 65)⟩,⟨(R Z1869 u104 104),(R (R Z5185 u20 20) u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2938 57),Z5842,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4014 u76 76) u107 107),Z6887,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z4837 u76 76),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R (R Z5353 u90 90) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6080,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4192 u90 90),(R Z7075 u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨(R u91 Z1427 91),(R Z4982 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2449 u107 107),Z5561,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3385,(R Z6308 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z635,(R Z4436 u107 107),Z7290,Z635⟩,⟨(R u65 Z1701 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z5731,Z2656,Z2656⟩,⟨Z3615,Z6532,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z6790 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4740 u76 76),(R Z7729 u44 44),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5246,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),Z5954,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z290,Z4071,(R Z6922 u28 28),Z290⟩,⟨(R u71 Z1165 71),(R (R Z4869 u76 76) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,(R (R Z5377 u90 90) u106 106),Z2285,Z2285⟩,⟨(R u126 Z3207 126),Z6126,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R Z4240 u117 117),(R Z7130 u28 28),Z440⟩,⟨(R u126 Z1535 126),(R Z5016 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),(R Z5612 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3439,Z6372,Z3439,Z3439⟩⟩,⟨⟨Z683,(R Z4519 u107 107),(R (R Z7434 u28 28) u80 80),Z683⟩,⟨Z1754,(R (R Z5121 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u56 Z2678 56),(R Z5761 u106 106),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3651,Z6644,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z6819 u28 28),(R u65 Z62 65)⟩,⟨Z1041,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R (R Z7765 u28 28) u44 44),Z1041⟩,⟨(R Z1974 u104 104),(R Z5279 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5990 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z6972 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4908 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2325,(R Z5396 u90 90),Z2325,Z2325⟩,⟨(R u126 Z3293 126),Z6178,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4279 u90 90) u107 107),(R Z7188 u80 80),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u95 (R u91 Z1591 91) 95),Z5040,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2584,Z5637,Z2584,Z2584⟩,⟨Z3489,(R Z6412 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z4587 u106 106),Z7510,(R u7 Z720 7)⟩,⟨Z1791,(R (R Z5142 u20 20) u84 84),Z1791,Z1791⟩,⟨(R Z2744 u54 54),(R Z5789 u107 107),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3713,Z6713,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3983 u76 76),(R Z6859 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5308 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6029,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4165 u20 20) u84 84),Z7041,(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4935,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z5516,Z2402,Z2402⟩,⟨Z3335,(R Z6236 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4383 u106 106),Z7241,(R (R Z572 u28 28) u44 44)⟩,⟨Z1650,(R (R Z5067 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2623,(R Z5698 u117 117),Z2623,Z2623⟩,⟨Z3545,Z6472,Z3545,Z3545⟩⟩,⟨⟨Z783,Z4627,Z7581,Z783⟩,⟨(R u40 Z1831 40),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2840,(R (R Z5813 u107 107) u117 117),Z2840,Z2840⟩,⟨Z3757,Z6740,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z6766,(R u1 Z18 1)⟩,⟨Z873,(R Z4716 u117 117),(R Z7690 u28 28),Z873⟩,⟨Z1879,(R (R Z5192 u20 20) u84 84),Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z5849 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4042 u76 76),(R Z6891 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z4842 u76 76),Z1127,Z1127⟩,⟨Z2145,(R (R Z5363 u90 90) u106 106),Z2145,Z2145⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6100,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4212,(R Z7081 u80 80),(R u1 Z395 1)⟩,⟨(R (R Z1469 u30 30) u31 31),Z4990,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2453 u107 107),Z5571,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3412,(R Z6324 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z649,Z4447,(R Z7299 u80 80),Z649⟩,⟨Z1718,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1718,Z1718⟩,⟨Z2660,Z5741,Z2660,Z2660⟩,⟨Z3619,(R (R Z6555 u28 28) u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z6795,(R u65 Z34 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4745 u76 76),(R Z7745 u28 28),(R (R Z941 u20 20) u27 27)⟩,⟨(R u40 Z1928 40),Z5257,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2958 121),Z5959,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z294,(R Z4084 u106 106),(R Z6928 u44 44),Z294⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4879 u76 76) u117 117),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5382 u90 90) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3211,Z6142,Z3211,Z3211⟩⟩,⟨⟨Z452,(R Z4259 u90 90),(R Z7136 u28 28),Z452⟩,⟨(R u126 Z1546 126),(R Z5021 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),(R Z5618 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3446,(R Z6386 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z4539 u117 117),(R (R Z7450 u28 28) u80 80),Z696⟩,⟨Z1761,(R (R Z5126 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2694,(R Z5767 u106 106),Z2694,Z2694⟩,⟨Z3668,Z6664,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,Z6827,(R u65 Z66 65)⟩,⟨Z1049,(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z7799 u44 44),Z1049⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5285,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3021 57),Z6002,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4136 u20 20) u84 84),(R Z6982 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2342,(R Z5401 u90 90),Z2342,Z2342⟩,⟨(R u126 Z3306 126),(R Z6194 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4286 u90 90),(R Z7194 u80 80),(R Z514 u27 27)⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5050,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2596,(R Z5649 u117 117),Z2596,Z2596⟩,⟨Z3501,Z6424,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4595 u107 107),(R Z7524 u28 28),(R u71 Z746 71)⟩,⟨Z1814,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1814,Z1814⟩,⟨(R u126 Z2818 126),(R Z5794 u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3722,Z6720,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3994 u76 76),(R Z6865 u44 44),(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5334 u90 90),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3114,Z6036,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4170 u20 20) u84 84),Z7051,(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),(R (R Z4943 u90 90) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2417,(R Z5538 u117 117),Z2417,Z2417⟩,⟨Z3352,(R Z6256 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z606,Z4391,(R Z7251 u28 28),Z606⟩,⟨(R u1 Z1666 1),(R (R Z5072 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R Z5711 u106 106),Z2635,Z2635⟩,⟨Z3566,(R Z6493 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),Z4646,(R (R Z7593 u28 28) u44 44),(R u1 Z817 1)⟩,⟨Z1847,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1847,Z1847⟩,⟨(R (R Z2874 u117 117) u120 120),Z5822,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3762,Z6745,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,Z6750,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4659 u117 117),Z7617,(R u65 Z840 65)⟩,⟨Z1858,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1858,Z1858⟩,⟨(R u56 Z2885 56),Z5831,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4000 u76 76),(R Z6878 u44 44),(R Z190 u84 84)⟩,⟨Z1112,(R Z4827 u76 76),Z1112,Z1112⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5341 u90 90),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3119,Z6052,Z3119,Z3119⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7061,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u91 Z1376 91),(R Z4950 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2429,(R Z5551 u107 107),Z2429,Z2429⟩,⟨Z3372,Z6272,Z3372,Z3372⟩⟩,⟨⟨Z620,Z4419,Z7265,Z620⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2645,(R Z5718 u107 107),Z2645,Z2645⟩,⟨Z3591,Z6504,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,Z6778,(R u65 Z23 65)⟩,⟨Z897,Z4730,(R Z7696 u28 28),Z897⟩,⟨Z1897,(R Z5203 u90 90),Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z5862,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,Z4055,Z6898,Z269⟩,⟨(R u7 Z1139 7),(R (R Z4861 u76 76) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,(R Z5368 u90 90),Z2200,Z2200⟩,⟨(R u126 Z3200 126),(R Z6110 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4223,(R Z7097 u28 28),(R u65 Z421 65)⟩,⟨Z1481,Z5006,Z1481,Z1481⟩,⟨Z2486,(R Z5583 u117 117),Z2486,Z2486⟩,⟨Z3424,(R Z6348 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4475 u106 106),Z7337,Z657⟩,⟨Z1734,(R (R Z5113 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2665,Z5752,Z2665,Z2665⟩,⟨Z3639,(R Z6568 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z6810,(R u1 Z39 1)⟩,⟨(R u91 Z961 91),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7751 u28 28),(R u91 Z961 91)⟩,⟨Z1959,(R Z5270 u106 106),Z1959,Z1959⟩,⟨(R u121 Z2963 121),Z5974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4115,(R (R Z6942 u44 44) u80 80),(R u7 Z304 7)⟩,⟨(R u56 Z1191 56),(R Z4888 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2310,(R (R Z5388 u90 90) u107 107),Z2310,Z2310⟩,⟨(R (R Z3235 u31 31) u64 64),Z6164,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z460,(R Z4266 u90 90),Z7155,Z460⟩,⟨(R u95 Z1583 95),(R Z5028 u107 107),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2547 121),(R Z5628 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,Z6402,Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z4559 u106 106),(R (R Z7470 u44 44) u80 80),Z703⟩,⟨Z1767,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1767,Z1767⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5775 u106 106) u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3691,(R Z6694 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u107 107),(R Z6841 u28 28),(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R Z4770 u76 76),Z7830,(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z5291,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6020,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4147 u20 20) u84 84),(R (R Z6997 u28 28) u44 44),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4920 u20 20) u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2377 126),(R Z5407 u90 90),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,Z6208,Z3320,Z3320⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4308 u90 90),(R Z7201 u80 80),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5060 u20 20) u84 84),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2608,(R Z5664 u106 106),Z2608,Z2608⟩,⟨Z3519,Z6446,Z3519,Z3519⟩⟩,⟨⟨Z771,(R Z4614 u107 107),Z7544,Z771⟩,⟨(R u40 Z1819 40),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2828 56),(R Z5800 u107 107),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3739,Z6731,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R Z6754 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4670,(R Z7633 u28 28),(R u65 Z849 65)⟩,⟨(R Z1865 u104 104),(R (R Z5181 u20 20) u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2933 57),Z5838,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z194,(R (R Z4010 u76 76) u106 106),Z6884,Z194⟩,⟨Z1118,(R Z4832 u76 76),Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z5350 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6064 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4186 u20 20) u84 84),(R Z7070 u80 80),(R u71 Z361 71)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z4973,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2437,(R Z5558 u107 107),Z2437,Z2437⟩,⟨Z3380,(R Z6296 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z629,(R Z4432 u106 106),Z7276,Z629⟩,⟨(R u65 Z1695 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z5727,Z2651,Z2651⟩,⟨Z3596,(R Z6519 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z6785 u80 80),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4734 u76 76),Z7716,(R Z913 u84 84)⟩,⟨Z1919,(R Z5238 u107 107),Z1919,Z1919⟩,⟨(R u121 Z2951 121),Z5886,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R Z4060 u90 90),(R Z6907 u28 28),Z287⟩,⟨(R u71 Z1158 71),(R (R Z4866 u76 76) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,(R (R Z5374 u90 90) u106 106),Z2209,Z2209⟩,⟨(R u126 Z3204 126),Z6118,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R Z7114 u44 44),(R u65 Z428 65)⟩,⟨Z1490,(R (R Z5012 u106 106) u107 107),Z1490,Z1490⟩,⟨(R (R Z2504 u80 80) u104 104),Z5597,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3430,Z6360,Z3430,Z3430⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4498 u117 117),(R (R Z7401 u28 28) u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1744,Z1744⟩,⟨(R u56 Z2671 56),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3645,Z6626,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,Z6816,(R u1 Z43 1)⟩,⟨Z1032,(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z7757 u28 28),Z1032⟩,⟨(R Z1971 u104 104),(R Z5276 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5984,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4122 u20 20) u84 84),(R Z6961 u28 28),(R u7 Z311 7)⟩,⟨Z1210,(R (R Z4904 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2319 u46 46),(R Z5392 u90 90),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u95 Z3257 95),(R Z6174 u80 80),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4275 u90 90) u106 106),Z7175,(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1588 95),Z5035,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2576,Z5633,Z2576,Z2576⟩,⟨Z3471,(R Z6409 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R Z4582 u106 106),(R Z7491 u28 28),(R u7 Z710 7)⟩,⟨Z1787,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1787,Z1787⟩,⟨(R Z2740 u54 54),(R (R Z5784 u106 106) u117 117),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3708,Z6708,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6846 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4782 u76 76),(R Z7850 u44 44),Z1077⟩,⟨(R u7 Z1997 7),Z5297,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6024,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7016,(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z4929,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),Z5510,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,Z6226,Z3326,Z3326⟩⟩,⟨⟨Z557,Z4371,Z7220,Z557⟩,⟨(R u95 Z1637 95),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2613,(R Z5683 u117 117),Z2613,Z2613⟩,⟨Z3530,(R Z6456 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z779,Z4622,Z7571,Z779⟩,⟨(R u40 Z1825 40),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2834 56),(R Z5806 u107 107),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3753,Z6735,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z6760 u44 44),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4688,(R Z7650 u28 28),(R u65 Z856 65)⟩,⟨(R Z1870 u104 104),(R (R Z5186 u20 20) u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2939 57),(R Z5843 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4019 u76 76),Z6888,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z4838 u76 76),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R Z5355 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6092,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z387,Z4199,(R Z7076 u80 80),Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4985,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2450 u107 107),(R Z5562 u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3386,(R (R Z6310 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z644,Z4439,(R Z7294 u80 80),Z644⟩,⟨(R u65 Z1703 65),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z5732,Z2657,Z2657⟩,⟨Z3616,(R Z6544 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z6791 u80 80),(R u65 Z31 65)⟩,⟨Z917,(R (R Z4741 u76 76) u106 106),(R Z7741 u28 28),Z917⟩,⟨(R Z1923 u117 117),Z5247,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),Z5956,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z291,Z4079,Z6924,Z291⟩,⟨(R u71 Z1167 71),(R (R Z4870 u76 76) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),(R Z6130 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z443,Z4248,(R (R Z7133 u28 28) u44 44),Z443⟩,⟨(R u126 Z1536 126),(R (R Z5017 u106 106) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),(R (R Z5613 u106 106) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z6374,Z3441,Z3441⟩⟩,⟨⟨Z686,Z4523,(R (R Z7445 u28 28) u80 80),Z686⟩,⟨Z1757,(R (R Z5122 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2680,(R Z5763 u106 106),Z2680,Z2680⟩,⟨Z3661,Z6646,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z6822,(R u65 Z63 65)⟩,⟨Z1044,(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z7766 u28 28),Z1044⟩,⟨Z1975,(R (R Z5281 u107 107) u117 117),Z1975,Z1975⟩,⟨Z3018,(R Z5991 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4127 u20 20) u84 84) u90 90),Z6976,(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4909 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2332,(R Z5397 u90 90),Z2332,Z2332⟩,⟨(R u126 Z3294 126),Z6184,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4280 u90 90) u107 107),(R Z7189 u80 80),(R (R Z491 u90 90) u106 106)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5041,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R Z2585 u54 54),Z5638,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3495,Z6418,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R Z4590 u107 107),(R Z7512 u28 28),(R u7 Z723 7)⟩,⟨Z1794,(R (R Z5143 u20 20) u84 84),Z1794,Z1794⟩,⟨Z2745,(R Z5790 u107 107),Z2745,Z2745⟩,⟨Z3715,Z6714,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3984 u76 76),Z6861,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4792 u76 76) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5309 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6030,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4166 u20 20) u84 84),(R Z7043 u28 28),(R u71 Z333 71)⟩,⟨(R Z1312 u28 28),(R Z4939 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,Z5519,Z2404,Z2404⟩,⟨Z3337,Z6244,Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4384 u106 106),Z7246,Z599⟩,⟨(R Z1658 u80 80),(R (R Z5068 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2625,Z5701,Z2625,Z2625⟩,⟨Z3550,Z6484,Z3550,Z3550⟩⟩,⟨⟨Z784,(R Z4635 u117 117),(R Z7589 u28 28),Z784⟩,⟨Z1834,(R (R Z5165 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2868,(R Z5816 u107 107),Z2868,Z2868⟩,⟨Z3758,Z6741,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,Z6767,(R u65 Z19 65)⟩,⟨Z882,(R Z4718 u117 117),(R Z7691 u28 28),Z882⟩,⟨Z1885,(R Z5196 u90 90),Z1885,Z1885⟩,⟨(R u57 Z2943 57),Z5852,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4043 u76 76),Z6893,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z4843 u76 76),Z1128,Z1128⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5364 u90 90) u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3195 126),Z6102,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4216 u106 106),Z7083,(R u1 Z396 1)⟩,⟨(R (R Z1470 u30 30) u31 31),Z4994,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2454,Z5575,Z2454,Z2454⟩,⟨Z3413,(R Z6328 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z651,(R Z4455 u117 117),(R Z7300 u80 80),Z651⟩,⟨Z1723,(R (R Z5107 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2661,Z5742,Z2661,Z2661⟩,⟨Z3620,(R Z6560 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z6796 u28 28),Z35⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4746 u76 76),(R Z7746 u28 28),(R (R Z942 u20 20) u27 27)⟩,⟨Z1931,Z5263,Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z5960,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z295,(R Z4087 u107 107),(R Z6934 u80 80),Z295⟩,⟨(R u71 Z1174 71),(R Z4882 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5383 u90 90) u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3228,Z6148,Z3228,Z3228⟩⟩,⟨⟨Z453,(R Z4260 u90 90),Z7145,Z453⟩,⟨(R Z1547 u90 90),(R Z5022 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2530,(R (R Z5621 u107 107) u117 117),Z2530,Z2530⟩,⟨Z3449,Z6392,Z3449,Z3449⟩⟩,⟨⟨(R Z699 u80 80),Z4548,(R (R Z7451 u28 28) u80 80),(R Z699 u80 80)⟩,⟨(R Z1762 u106 106),(R (R Z5127 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2695,(R (R Z5770 u106 106) u117 117),Z2695,Z2695⟩,⟨Z3670,Z6666,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z6829 u28 28),(R u65 Z67 65)⟩,⟨Z1054,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z7801,Z1054⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5286,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3029 57),Z6004,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4138 u20 20) u84 84),(R Z6988 u44 44),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z4913 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2344,(R Z5402 u90 90),Z2344,Z2344⟩,⟨(R Z3315 u120 120),(R Z6195 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z515,(R Z4288 u90 90),(R Z7195 u80 80),Z515⟩,⟨(R u95 (R u91 Z1598 91) 95),(R Z5053 u117 117),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2598,Z5652,Z2598,Z2598⟩,⟨Z3503,Z6426,Z3503,Z3503⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4598 u107 107),(R (R Z7527 u28 28) u44 44),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1815 u107 107),(R (R (R Z5149 u20 20) u84 84) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5795 u107 107),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3733,(R Z6721 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,(R Z3995 u76 76),Z6866,Z163⟩,⟨Z1103,(R (R Z4797 u76 76) u90 90),Z1103,Z1103⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5335 u90 90),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3115,Z6040,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4171 u20 20) u84 84),(R Z7053 u80 80),(R u7 Z337 7)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z4945 u90 90),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2423,Z5541,Z2423,Z2423⟩,⟨Z3353,Z6264,Z3353,Z3353⟩⟩,⟨⟨Z609,Z4399,(R (R Z7253 u28 28) u44 44),Z609⟩,⟨(R u1 Z1669 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2640,(R Z5712 u106 106),Z2640,Z2640⟩,⟨Z3568,(R Z6494 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z821 1),Z4647,(R Z7594 u28 28),(R u1 Z821 1)⟩,⟨Z1848,(R (R Z5170 u20 20) u84 84),Z1848,Z1848⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z5824 u117 117),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3763,Z6746,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,Z6751,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4665,Z7622,(R u65 Z843 65)⟩,⟨Z1859,(R (R Z5176 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z5833 u117 117),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4002 u76 76),(R Z6879 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1113,(R (R Z4828 u76 76) u106 106),Z1113,Z1113⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5344 u90 90),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3120,Z6056,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4182 u20 20) u84 84),(R Z7064 u44 44),(R u7 Z342 7)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z4951 u90 90),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2430,(R Z5552 u107 107),Z2430,Z2430⟩,⟨Z3373,Z6284,Z3373,Z3373⟩⟩,⟨⟨Z621,Z4427,Z7270,Z621⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z5723 u107 107),Z2646,Z2646⟩,⟨Z3593,Z6508,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R Z6779 u80 80),(R u65 Z24 65)⟩,⟨Z909,Z4731,Z7705,Z909⟩,⟨Z1898,(R (R Z5204 u90 90) u117 117),Z1898,Z1898⟩,⟨(R u57 Z2948 57),(R Z5864 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z270,Z4056,Z6899,Z270⟩,⟨(R u7 Z1141 7),(R (R Z4862 u76 76) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R Z5371 u90 90),Z2204,Z2204⟩,⟨(R u126 Z3201 126),(R Z6111 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4224,Z7100,(R u65 Z422 65)⟩,⟨(R u95 Z1484 95),Z5007,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2501 u104 104),Z5586,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3425,Z6350,Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z4478 u107 107),(R Z7355 u28 28),Z663⟩,⟨Z1735,(R (R Z5114 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2666,(R (R Z5754 u106 106) u107 107),Z2666,Z2666⟩,⟨Z3641,Z6602,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z6812,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z7752 u28 28),(R Z966 u84 84)⟩,⟨Z1960,(R Z5271 u106 106),Z1960,Z1960⟩,⟨(R u121 Z2964 121),Z5976,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R Z6949 u28 28),(R u7 Z305 7)⟩,⟨(R u56 Z1197 56),(R Z4889 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2313,(R (R Z5389 u90 90) u107 107),Z2313,Z2313⟩,⟨(R u95 Z3246 95),Z6166,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z461,(R Z4267 u90 90),Z7156,Z461⟩,⟨(R u95 (R u91 Z1584 91) 95),Z5029,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u121 Z2548 121),Z5630,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3458,Z6404,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u80 80),(R Z4562 u106 106),(R Z7472 u80 80),(R Z704 u80 80)⟩,⟨Z1770,(R (R Z5136 u20 20) u84 84),Z1770,Z1770⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5777 u106 106),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3692,(R Z6696 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),(R Z6842 u28 28),Z88⟩,⟨(R Z1074 u117 117),(R (R Z4774 u76 76) u106 106),Z7832,(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z5293,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6021,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z6999 u28 28),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4921 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2382 126),(R (R Z5413 u90 90) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3321,Z6212,Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4310 u90 90),(R Z7205 u28 28),Z547⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5061 u20 20) u84 84),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2610,(R Z5670 u106 106),Z2610,Z2610⟩,⟨Z3524,Z6448,Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z4616 u107 107),(R Z7548 u44 44),Z774⟩,⟨Z1821,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1821,Z1821⟩,⟨(R u56 Z2829 56),(R Z5801 u107 107),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3741,Z6732,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,Z6756,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4671,Z7637,(R u65 Z851 65)⟩,⟨(R Z1866 u104 104),(R (R Z5182 u20 20) u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2935 57),(R Z5839 u117 117),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4011 u76 76) u106 106),Z6885,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z4833 u76 76),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z5351 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6074,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4188 u20 20) u84 84),(R (R Z7072 u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z4975 u117 117),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2441,Z5559,Z2441,Z2441⟩,⟨Z3382,(R Z6300 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z631,(R Z4434 u107 107),Z7281,Z631⟩,⟨(R u65 Z1698 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z5728 u117 117),Z2652,Z2652⟩,⟨Z3613,Z6524,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R Z6786 u80 80),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4735 u76 76) u90 90),(R Z7719 u44 44),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5239,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),(R Z5894 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z288,Z4067,Z6915,Z288⟩,⟨(R u71 Z1161 71),(R (R Z4867 u76 76) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),(R (R Z5375 u90 90) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),Z6120,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4232,(R Z7118 u28 28),(R u65 Z430 65)⟩,⟨Z1498,(R Z5013 u106 106),Z1498,Z1498⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5609 u106 106),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3434,(R Z6364 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4506,(R (R Z7413 u28 28) u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨Z1750,(R (R Z5119 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u56 Z2672 56),(R (R Z5759 u106 106) u107 107),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3647,Z6632,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z6817,(R u1 Z44 1)⟩,⟨Z1034,(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R Z7763 u28 28) u44 44),Z1034⟩,⟨(R Z1972 u104 104),(R Z5277 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5986,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4123 u20 20) u84 84),Z6964,(R u7 Z312 7)⟩,⟨Z1222,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨(R Z2320 u46 46),(R (R Z5393 u90 90) u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3258,(R Z6175 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4276 u90 90) u106 106),(R Z7178 u28 28),(R (R Z488 u76 76) u106 106)⟩,⟨(R u95 Z1589 95),Z5036,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2581 u54 54),(R Z5634 u117 117),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3472,(R Z6410 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R Z4583 u106 106),(R Z7502 u28 28),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5140 u20 20) u84 84),Z1788,Z1788⟩,⟨(R Z2741 u54 54),(R (R Z5785 u106 106) u117 117),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3710,Z6710,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z6847 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z4783 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5302,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6026,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4162 u20 20) u84 84),Z7020,(R u71 Z330 71)⟩,⟨Z1296,Z4932,Z1296,Z1296⟩,⟨(R u126 Z2394 126),Z5513,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,Z6228,Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4372,Z7236,(R (R Z569 u28 28) u44 44)⟩,⟨(R u95 Z1641 95),(R (R Z5065 u20 20) u84 84),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2619,Z5692,Z2619,Z2619⟩,⟨Z3531,Z6464,Z3531,Z3531⟩⟩,⟨⟨Z780,Z4623,Z7577,Z780⟩,⟨Z1828,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1828,Z1828⟩,⟨Z2836,(R Z5809 u107 107),Z2836,Z2836⟩,⟨Z3754,Z6737,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z6761,(R u1 Z16 1)⟩,⟨Z859,Z4691,Z7672,Z859⟩,⟨Z1871,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z5846,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4020 u76 76),Z6889,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R Z4839 u76 76) u106 106),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R (R Z5359 u90 90) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6094,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4204,(R (R Z7078 u44 44) u80 80),(R u1 Z389 1)⟩,⟨Z1447,Z4986,Z1447,Z1447⟩,⟨Z2451,Z5564,Z2451,Z2451⟩,⟨Z3388,(R (R Z6311 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z646,Z4440,(R Z7295 u80 80),Z646⟩,⟨(R u65 Z1704 65),(R (R Z5103 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z5736,Z2658,Z2658⟩,⟨Z3617,(R Z6548 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z6793,(R u65 Z32 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z4742 u76 76) u107 107),(R Z7742 u28 28),(R (R Z938 u20 20) u27 27)⟩,⟨Z1924,(R Z5249 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z5957,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,(R Z4082 u106 106),Z6925,Z292⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z4875 u76 76) u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5380 u90 90) u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z6131 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z446,Z4251,(R Z7134 u28 28),Z446⟩,⟨(R u126 Z1541 126),(R Z5019 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),(R Z5616 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3443,Z6376,Z3443,Z3443⟩⟩,⟨⟨Z687,Z4527,(R (R Z7446 u28 28) u80 80),Z687⟩,⟨(R Z1759 u106 106),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2683 56),(R (R Z5764 u106 106) u117 117),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3663,Z6650,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,Z6823,(R u65 Z64 65)⟩,⟨Z1046,(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z7767 u28 28),Z1046⟩,⟨(R Z1976 u104 104),(R Z5283 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3019 57),(R Z5992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z6978 u44 44),(R u7 Z317 7)⟩,⟨(R Z1232 u120 120),(R (R Z4910 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2334,(R Z5398 u90 90),Z2334,Z2334⟩,⟨(R u126 Z3302 126),Z6188,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4283 u90 90),(R Z7191 u80 80),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u95 Z1594 95),(R Z5043 u117 117),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R Z2586 u54 54),Z5642,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3498,Z6420,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R Z4591 u107 107),(R Z7518 u44 44),(R u71 Z742 71)⟩,⟨Z1797,(R (R Z5146 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u126 Z2815 126),(R Z5791 u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3716,Z6717,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3986 u76 76) u90 90),Z6862,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4793 u76 76) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5312,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6031,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4167 u20 20) u84 84),Z7046,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4940 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2407,Z5524,Z2407,Z2407⟩,⟨Z3341,Z6248,Z3341,Z3341⟩⟩,⟨⟨Z602,(R Z4387 u107 107),(R Z7249 u28 28),Z602⟩,⟨Z1659,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1659,Z1659⟩,⟨Z2630,(R Z5704 u117 117),Z2630,Z2630⟩,⟨Z3563,Z6486,Z3563,Z3563⟩⟩,⟨⟨Z811,Z4643,(R Z7590 u28 28),Z811⟩,⟨(R u40 Z1837 40),(R (R Z5166 u20 20) u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z5819 u117 117),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3759,Z6742,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z6769 u28 28),(R u65 Z20 65)⟩,⟨Z883,(R Z4719 u117 117),(R (R Z7693 u28 28) u44 44),Z883⟩,⟨Z1893,(R (R Z5198 u90 90) u106 106),Z1893,Z1893⟩,⟨(R u57 Z2944 57),Z5856,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,(R Z4046 u76 76),Z6894,Z247⟩,⟨Z1129,(R (R Z4849 u76 76) u106 106),Z1129,Z1129⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5365 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),Z6104,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4218 u107 107),Z7084,(R u1 Z398 1)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5002 u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u40 Z2463 40),(R Z5577 u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3415,(R (R Z6334 u44 44) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z652,Z4463,(R (R Z7303 u44 44) u80 80),Z652⟩,⟨Z1724,(R (R Z5108 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2662,Z5745,Z2662,Z2662⟩,⟨Z3632,(R Z6562 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,Z6799,(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R (R Z4747 u76 76) u117 117),(R Z7747 u28 28),(R Z943 u27 27)⟩,⟨(R u40 Z1937 40),Z5266,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2960 121),Z5964,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,Z4091,(R (R Z6936 u28 28) u80 80),Z296⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4883 u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5384 u90 90) u107 107),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3232 u64 64),(R Z6154 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z454,(R Z4262 u90 90),Z7146,Z454⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z5023 u107 107),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u121 Z2535 121),(R Z5623 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,Z6394,Z3451,Z3451⟩⟩,⟨⟨(R Z700 u80 80),Z4551,(R (R Z7452 u28 28) u80 80),(R Z700 u80 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R Z5772 u106 106),Z2700,Z2700⟩,⟨Z3677,Z6670,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R Z6835 u44 44),(R u65 Z68 65)⟩,⟨Z1060,(R (R (R Z4766 u20 20) u76 76) u84 84),Z7822,Z1060⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5287,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3030 57),Z6006,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4140 u20 20) u84 84),Z6990,(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z4914 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2345,(R Z5403 u90 90),Z2345,Z2345⟩,⟨Z3317,(R Z6196 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z518 u27 27),(R Z4291 u90 90),(R (R Z7198 u44 44) u80 80),(R Z518 u27 27)⟩,⟨(R u95 Z1603 95),Z5056,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2602,(R Z5653 u106 106),Z2602,Z2602⟩,⟨Z3505,Z6428,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4606 u107 107) u117 117),(R Z7529 u28 28),(R u71 Z749 71)⟩,⟨(R Z1816 u107 107),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R Z5796 u107 107),Z2825,Z2825⟩,⟨Z3735,Z6724,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3996 u76 76),Z6867,(R Z164 u20 20)⟩,⟨Z1104,(R (R Z4798 u76 76) u90 90),Z1104,Z1104⟩,⟨(R u40 Z2041 40),(R (R Z5336 u90 90) u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3116,(R Z6044 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4172 u20 20) u84 84),Z7056,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z4946 u90 90),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2425,(R Z5545 u106 106),Z2425,Z2425⟩,⟨Z3355,Z6268,Z3355,Z3355⟩⟩,⟨⟨Z612,(R Z4407 u117 117),(R Z7254 u28 28),Z612⟩,⟨(R u1 Z1672 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,(R (R Z5713 u106 106) u117 117),Z2642,Z2642⟩,⟨Z3569,(R Z6495 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),Z4651,(R Z7595 u28 28),(R u1 Z823 1)⟩,⟨Z1852,(R (R Z5171 u20 20) u84 84),Z1852,Z1852⟩,⟨(R Z2876 u120 120),Z5826,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3773,Z6747,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z6752,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4667,(R Z7627 u44 44),(R u65 Z845 65)⟩,⟨Z1860,(R (R Z5177 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z5834 u117 117),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4006 u76 76),Z6881,(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4829 u76 76) u107 107),Z1114,Z1114⟩,⟨(R u40 Z2052 40),(R Z5345 u90 90),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3121,Z6058,Z3121,Z3121⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4183 u20 20) u84 84),Z7067,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z4970 u107 107),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2431,(R (R Z5555 u107 107) u117 117),Z2431,Z2431⟩,⟨Z3375,Z6292,Z3375,Z3375⟩⟩,⟨⟨Z623,(R Z4430 u106 106),Z7271,Z623⟩,⟨(R u65 Z1692 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R Z5724 u107 107),Z2647,Z2647⟩,⟨Z3594,Z6512,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R Z6780 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4732,Z7710,(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R Z5206 u90 90),Z1899,Z1899⟩,⟨(R u121 Z2949 121),Z5868,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z271,(R Z4058 u90 90),Z6900,Z271⟩,⟨(R u7 Z1145 7),(R (R Z4863 u76 76) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2206,(R Z5372 u90 90),Z2206,Z2206⟩,⟨(R u126 Z3202 126),(R Z6112 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,Z7107,(R u65 Z424 65)⟩,⟨(R u95 Z1485 95),(R Z5008 u117 117),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2502 u80 80) u104 104),Z5587,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3427,Z6352,Z3427,Z3427⟩⟩,⟨⟨(R Z673 u30 30),Z4490,(R Z7359 u28 28),(R Z673 u30 30)⟩,⟨Z1736,(R (R Z5116 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u56 Z2667 56),(R (R Z5755 u106 106) u107 107),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3642,(R Z6614 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z6814 u44 44),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z7753 u28 28),Z1023⟩,⟨Z1968,(R (R Z5273 u106 106) u117 117),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5978,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4119,(R Z6955 u44 44),(R u7 Z306 7)⟩,⟨(R u56 Z1202 56),(R Z4893 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2316 u46 46),(R Z5390 u90 90),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3254,Z6168,Z3254,Z3254⟩⟩,⟨⟨Z462,(R Z4271 u90 90),(R Z7167 u44 44),Z462⟩,⟨(R u95 (R u91 Z1585 91) 95),Z5031,(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R Z2556 u117 117),Z5631,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3469,Z6406,Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4567 u106 106),(R (R Z7483 u44 44) u80 80),Z705⟩,⟨Z1773,(R (R Z5137 u20 20) u84 84),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z5779 u106 106) u117 117),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3696,(R Z6698 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3975 u76 76),(R (R Z6844 u28 28) u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),(R Z4776 u76 76),(R Z7838 u44 44),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5294 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6022,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4151 u20 20) u84 84) u106 106),Z7009,(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4926,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2384 126),(R (R Z5414 u90 90) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,(R Z6218 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4311 u90 90),Z7208,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5062 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z5671 u106 106),Z2611,Z2611⟩,⟨Z3527,Z6450,Z3527,Z3527⟩⟩,⟨⟨Z775,(R Z4618 u107 107),Z7550,Z775⟩,⟨Z1822,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1822,Z1822⟩,⟨(R u56 Z2830 56),(R (R Z5803 u107 107) u117 117),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3750,(R Z6733 u80 80),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,Z6757,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4679 u117 117),(R Z7639 u44 44),(R u65 Z853 65)⟩,⟨(R Z1867 u104 104),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2936 57),Z5841,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4012 u76 76) u106 106),(R Z6886 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z4836 u76 76),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z5352 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6076,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4191 u90 90),(R Z7074 u80 80),(R u71 Z366 71)⟩,⟨(R u91 Z1391 91),Z4977,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2448 u107 107),Z5560,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3384,(R Z6304 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4435 u107 107),(R Z7287 u44 44),Z632⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z5730,Z2655,Z2655⟩,⟨Z3614,Z6526,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R (R Z6789 u44 44) u80 80),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z4739 u76 76),(R Z7727 u44 44),(R Z915 u90 90)⟩,⟨(R Z1921 u117 117),Z5245,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),Z5950,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z289,Z4068,Z6920,Z289⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4868 u76 76) u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2212 u44 44),(R (R Z5376 u90 90) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),Z6124,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R Z7129 u28 28),(R u65 Z431 65)⟩,⟨(R u126 Z1530 126),(R Z5015 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5610 u106 106),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3437,Z6370,Z3437,Z3437⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4508,(R Z7416 u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨Z1751,(R (R Z5120 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u56 Z2677 56),(R (R Z5760 u106 106) u107 107),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3649,(R Z6638 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,Z6818,(R u1 Z45 1)⟩,⟨Z1038,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R (R Z7764 u28 28) u44 44),Z1038⟩,⟨(R Z1973 u104 104),(R Z5278 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4124 u20 20) u84 84),Z6965,(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R Z4907 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2321,(R Z5395 u90 90),Z2321,Z2321⟩,⟨(R u126 Z3291 126),(R Z6176 u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4278 u90 90) u107 107),Z7186,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u95 (R u91 Z1590 91) 95),Z5037,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R Z2582 u54 54),Z5636,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3475,(R Z6411 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R Z4584 u106 106),(R Z7508 u44 44),(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5141 u20 20) u84 84),Z1790,Z1790⟩,⟨(R Z2743 u54 54),(R Z5788 u106 106),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3712,Z6712,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),Z6856,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z4787 u76 76) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z5303 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6028,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4163 u20 20) u84 84),Z7026,(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4933 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,Z5515,Z2401,Z2401⟩,⟨Z3333,Z6232,Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4379,(R Z7238 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1643,(R (R Z5066 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2620,Z5696,Z2620,Z2620⟩,⟨Z3534,Z6468,Z3534,Z3534⟩⟩,⟨⟨Z782,Z4624,(R Z7578 u28 28),Z782⟩,⟨(R u40 Z1830 40),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2838,(R (R Z5812 u107 107) u117 117),Z2838,Z2838⟩,⟨Z3756,(R Z6738 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z6762,(R u1 Z17 1)⟩,⟨Z864,(R Z4715 u117 117),(R Z7689 u28 28),Z864⟩,⟨Z1876,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z5848 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4022 u76 76),Z6890,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z4841 u76 76),Z1126,Z1126⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5362 u90 90),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6098,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4211,(R Z7080 u80 80),(R u1 Z392 1)⟩,⟨Z1464,Z4989,Z1464,Z1464⟩,⟨(R Z2452 u107 107),Z5565,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3390,(R (R Z6312 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z647,Z4443,(R (R Z7297 u28 28) u80 80),Z647⟩,⟨Z1712,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1712,Z1712⟩,⟨Z2659,Z5737,Z2659,Z2659⟩,⟨Z3618,(R (R Z6553 u28 28) u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z6794,(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R Z4744 u76 76),(R (R Z7744 u28 28) u44 44),(R Z940 u20 20)⟩,⟨(R u40 Z1925 40),Z5253,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2957 121),Z5958,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R Z4083 u106 106),Z6926,Z293⟩,⟨(R u71 Z1171 71),(R Z4876 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5381 u90 90) u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3210 126),(R Z6132 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z450,Z4252,(R Z7135 u28 28),Z450⟩,⟨(R u126 Z1542 126),(R Z5020 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),(R Z5617 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3445,Z6380,Z3445,Z3445⟩⟩,⟨⟨Z695,Z4531,(R (R (R Z7449 u28 28) u44 44) u80 80),Z695⟩,⟨(R Z1760 u106 106),(R (R Z5125 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2690 u20 20),(R Z5766 u106 106),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3665,Z6652,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,Z6826,(R u65 Z65 65)⟩,⟨Z1047,(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z7768 u28 28),Z1047⟩,⟨Z1977,(R Z5284 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z5998,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4135 u20 20) u84 84),Z6980,(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2336,(R (R Z5399 u90 90) u117 117),Z2336,Z2336⟩,⟨(R u126 Z3303 126),Z6192,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z4284 u90 90),(R (R Z7192 u28 28) u80 80),Z493⟩,⟨(R u95 Z1595 95),(R Z5047 u117 117),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2589,(R Z5648 u117 117),Z2589,Z2589⟩,⟨Z3500,Z6422,Z3500,Z3500⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4594 u107 107),Z7520,(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1813 u107 107),(R (R Z5147 u20 20) u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2816 126),(R (R Z5792 u107 107) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3719,Z6719,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u76 76) u90 90),Z6863,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4794 u76 76) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R Z5331 u90 90) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3105,Z6032,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4168 u20 20) u84 84),(R Z7049 u44 44),(R u7 Z335 7)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R Z4942 u90 90) u106 106),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z2413,Z5537,Z2413,Z2413⟩,⟨Z3351,Z6252,Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4388 u107 107),(R Z7250 u28 28),Z605⟩,⟨(R u1 Z1663 1),(R (R Z5071 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z5710 u106 106),Z2632,Z2632⟩,⟨Z3564,Z6492,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R Z7591 u28 28),(R u1 Z814 1)⟩,⟨Z1846,(R (R Z5167 u20 20) u84 84),Z1846,Z1846⟩,⟨(R (R Z2873 u117 117) u120 120),Z5821,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3760,(R Z6744 u44 44),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z6772,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z4720 u117 117),(R Z7694 u28 28),(R Z885 u20 20)⟩,⟨Z1894,(R (R Z5199 u90 90) u107 107),Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R Z5858 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z267,(R (R Z4051 u20 20) u84 84),Z6895,Z267⟩,⟨(R u7 Z1132 7),(R Z4852 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),(R Z5366 u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3198 126),Z6107,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4219 u107 107),(R Z7085 u28 28),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5003 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5580,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3420,(R Z6340 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z653,Z4467,(R Z7322 u28 28),Z653⟩,⟨Z1726,(R (R Z5109 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2663,(R Z5748 u117 117),Z2663,Z2663⟩,⟨Z3633,(R Z6564 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z6804,(R u1 Z37 1)⟩,⟨(R u91 Z954 91),(R Z4749 u76 76),(R Z7748 u28 28),(R u91 Z954 91)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5268 u106 106) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z5968,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,Z4092,(R Z6938 u80 80),Z298⟩,⟨Z1182,(R Z4884 u76 76),Z1182,Z1182⟩,⟨Z2295,(R (R Z5385 u90 90) u107 107),Z2295,Z2295⟩,⟨(R (R Z3233 u31 31) u64 64),Z6160,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z456,(R Z4263 u90 90),Z7150,Z456⟩,⟨(R u95 Z1581 95),(R Z5024 u107 107),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u121 Z2541 121),(R Z5624 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,Z6398,Z3454,Z3454⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4554 u106 106) u107 107),(R Z7466 u80 80),(R Z701 u80 80)⟩,⟨(R Z1764 u106 106),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2706,(R Z5773 u106 106),Z2706,Z2706⟩,⟨Z3689,Z6672,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3895 u76 76),Z6837,(R u65 Z69 65)⟩,⟨Z1070,(R (R (R Z4767 u20 20) u76 76) u84 84),(R Z7828 u44 44),Z1070⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5288 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3032 57),Z6008,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4142 u20 20) u84 84),(R Z6993 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),(R (R Z4915 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2346,(R (R Z5404 u90 90) u117 117),Z2346,Z2346⟩,⟨Z3318,Z6204,Z3318,Z3318⟩⟩,⟨⟨(R Z519 u27 27),(R Z4306 u90 90),(R Z7199 u80 80),(R Z519 u27 27)⟩,⟨Z1606,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1606,Z1606⟩,⟨Z2605,Z5661,Z2605,Z2605⟩,⟨Z3506,Z6440,Z3506,Z3506⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4607 u107 107) u117 117),Z7539,(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1817 u107 107),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2826 56),(R Z5797 u107 107),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3737,Z6725,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3998 u76 76),Z6868,(R Z166 u20 20)⟩,⟨Z1105,(R Z4815 u76 76),Z1105,Z1105⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5338 u90 90),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3117,Z6046,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7058 u28 28),(R u7 Z339 7)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z4947 u90 90),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2426,(R (R Z5547 u106 106) u117 117),Z2426,Z2426⟩,⟨Z3357,Z6269,Z3357,Z3357⟩⟩,⟨⟨Z615,Z4415,(R Z7255 u28 28),Z615⟩,⟨(R u1 Z1675 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2643,(R Z5715 u106 106),Z2643,Z2643⟩,⟨Z3570,(R Z6496 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),Z4654,(R Z7596 u28 28),(R u1 Z825 1)⟩,⟨Z1853,(R (R Z5172 u20 20) u84 84),Z1853,Z1853⟩,⟨(R Z2877 u117 117),Z5827,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3775,Z6748,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33982 ok33982)
