import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29384 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060389932) (lf 90117) (lf 90117)) (node (lf 87045020344130017658339344) (lf 1144034160575987796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259986953) (lf 8560145015501272629268) (lf 57729259986953) (lf 57729259986953)) (lf 141303956185305)) (node (node (lf 614411) (lf 1144034160575987723) (lf 614411) (lf 614411)) (node (lf 57727112241161) (lf 792716001010696200) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 7305793443383040573466) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 5570207763) (lf 94561892663336) (lf 5570207763) (lf 5570207763)) (node (lf 35737416605737) (lf 909834881834975240) (lf 35737416605737) (lf 35737416605737)) (node (lf 140202833862815) (lf 1071975469710950438) (lf 140202833862815) (lf 140202833862815)) (lf 3473729)) (node (node (lf 120407194837147) (lf 12885590080) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 7010528436916257636364) (lf 1581121) (lf 1581121)) (lf 1949898) (lf 3539321))) (node (node (node (lf 1335429) (lf 1106006) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 101165405528090) (lf 123708011454621) (lf 123708011454621)) (node (lf 14698504387) (lf 972868789043773462) (lf 14698504387) (lf 14698504387)) (lf 2089087)) (node (node (lf 6346382602072256233604) (lf 10201022488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1044919782924828680) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034163352) (lf 972874287273082912) (lf 15034163352) (lf 15034163352)) (lf 3293467)) (node (node (lf 10182728842672787832836) (lf 16643981352) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819308723) (lf 5903624713299868942348) (lf 12819308723) (lf 12819308723)) (node (lf 141302345490593) (lf 972886382974910512) (lf 141302345490593) (lf 141302345490593)) (lf 3457357)) (node (node (lf 1279039888305586188) (lf 13690912844) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557105825) (lf 999900281742016524) (lf 106115557105825) (lf 106115557105825)) (lf 17114718383) (lf 3539327))) (node (node (node (lf 4630585349) (lf 139646432919563) (lf 4630585349) (lf 4630585349)) (node (lf 3422871587) (lf 693631310173929480) (lf 3422871587) (lf 3422871587)) (node (lf 120960038027404) (lf 6051252716781923729434) (lf 120960038027404) (lf 120960038027404)) (lf 17249067257)) (node (node (lf 1187975) (lf 1116976278525247512) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 1044925280483049480) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610245066955) (lf 972868789983297572) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 10671562903) (lf 11543199788) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974287270038) (lf 7305586270103599759372) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 61029942616103) (lf 122060287705182) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 8117288054694580748428) (lf 17046683734) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 8781695091172493295628) (lf 13624713411) (lf 13624713411)) (lf 974899) (lf 83571943997464))) (node (node (node (lf 581639) (lf 981896874993221643) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 747678904554258440) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 828755800259641370) (lf 16040714443) (lf 16040714443)) (lf 3514795)) (node (node (lf 3288473613) (lf 10469572636) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 891809487940616200) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 972874287675736102) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 119307817394325) (lf 918828887621337132) (lf 119307817394325) (lf 119307817394325)) (node (lf 12684992669) (lf 6493974566855176880140) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365787996358) (lf 1044953874094161990) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3285391)) (node (node (lf 10805829787) (lf 1144050653250650170) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 7305631310497920057364) (lf 56630687899719) (lf 56630687899719)) (lf 7986798679) (lf 105557411561483)))) (node (node (node (node (lf 155655) (lf 1008900880973791243) (lf 155655) (lf 155655)) (node (lf 87046201075363972785569808) (lf 82471224000520) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7047028745) (lf 8191246162823429537812) (lf 7047028745) (lf 7047028745)) (lf 1153058410315186360)) (node (node (lf 1663115) (lf 1144037459110920203) (lf 1663115) (lf 1663115)) (node (lf 57727649128457) (lf 909809593067159560) (lf 57727649128457) (lf 57727649128457)) (node (lf 119860928987282) (lf 972888580521803802) (lf 119860928987282) (lf 119860928987282)) (lf 3162391)) (node (node (lf 10134659219) (lf 94563771711528) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 118760543928328) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008928926708908190) (lf 972874287944171562) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205)) (node (node (lf 8043492070650799079562) (lf 126456722931776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 8191120057635816423436) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 893005) (lf 3391869))) (node (node (node (lf 1597575) (lf 15033491552) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 101166076616740) (lf 123708011454609) (lf 123708011454609)) (node (lf 5167996941) (lf 8560081966206000955414) (lf 5167996941) (lf 5167996941)) (lf 14093884496544902398014)) (node (node (lf 7527046286980775231620) (lf 10201235480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532859376786292772) (lf 101165807435784) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354476007576) (lf 118759605141536) (lf 136354476007576) (lf 136354476007576)) (lf 3440925)) (node (node (lf 702645114753925252) (lf 139646432919592) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819308695) (lf 6493920523659648335884) (lf 12819308695) (lf 12819308695)) (node (lf 1013431976714764448) (lf 891817192172601406) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260753)) (node (node (lf 121506840682651) (lf 136353133035596) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197630113) (lf 7305793435686459179020) (lf 141300197630113) (lf 141300197630113)) (lf 909421) (lf 105562176487435))) (node (node (node (lf 2483200005) (lf 105562176651328) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 765688905285599240) (lf 11476967587) (lf 11476967587)) (node (lf 647243) (lf 7010483408616565243930) (lf 647243) (lf 647243)) (lf 17249018049)) (node (node (lf 1302667) (lf 1008889885857857560) (lf 1302667) (lf 1302667)) (node (lf 846771849111306380) (lf 891803990382395400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 999920078253867210) (lf 828759099465662500) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309863)) (node (node (lf 18143619768341) (lf 11543412780) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 6051225687487578062860) (lf 12953526425) (lf 12953526425)) (node (lf 61029808136231) (lf 972886383914434622) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 8117414157133615890572) (lf 126458870415456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 8559964871516177481748) (lf 14161633475) (lf 14161633475)) (lf 111830139851395718072385586) (lf 1008889888475185176))) (node (node (node (lf 22541666164741) (lf 123154362794068) (lf 22541666164741) (lf 22541666164741)) (node (lf 10847144904496058220550) (lf 882786895388639240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231113) (lf 7453250302382673575962) (lf 5302231113) (lf 5302231113)) (lf 3227913)) (node (node (lf 139273) (lf 119857237147676) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 104465953177608) (lf 16040468655) (lf 16040468655)) (node (lf 53332690001951) (lf 891813892429758502) (lf 53332690001951) (lf 53332690001951)) (lf 3359035)) (node (node (lf 972865490711134356) (lf 12885426234) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956091) (lf 7453205258689818394636) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720617126) (lf 8781695136252470034526) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457393)) (node (node (lf 10671579287) (lf 123151745450056) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 972867689397911572) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17114783975) (lf 5771689995)))) (node (node (node (node (lf 548875) (lf 1138746) (lf 548875) (lf 548875)) (node (lf 106113677910169) (lf 666609718516678668) (lf 106113677910169) (lf 106113677910169)) (node (lf 12175256455500821782538) (lf 7305604289999667413014) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1007707)) (node (node (lf 81000833945388945089052676) (lf 7526974227183351070744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 747682203089190920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531287650685190164) (lf 6494001599448057430048) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3293463)) (node (node (lf 10403111059) (lf 12885426216) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 999910174259494920) (lf 105564995961004) (lf 105564995961004)) (node (lf 1144036915530023070) (lf 999900283755282474) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227975)) (node (node (lf 1286173) (lf 688200) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 7453277316283856453644) (lf 106115691421857) (lf 106115691421857)) (lf 8523735143) (lf 3506557))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 118759067967536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7315496973) (lf 7305766419586253045782) (lf 7315496973) (lf 7315496973)) (lf 140204310388927)) (node (node (lf 90119) (lf 126454038577176) (lf 90119) (lf 90119)) (node (lf 103915728511147) (lf 118757993480200) (lf 103915728511147) (lf 103915728511147)) (node (lf 12765696389844703002698) (lf 972886381901168672) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211553)) (node (node (lf 85771907383428) (lf 126450682888232) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259559) (lf 7305577262904345001996) (lf 12819259559) (lf 12819259559)) (node (lf 1153045214430691488) (lf 909834889216999492) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3424597)) (node (node (lf 121506572230797) (lf 15033172052) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595480224) (lf 8191246158425383026700) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 909361) (lf 136348502523915))) (node (node (node (lf 13221601413) (lf 1008911878707740736) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 891789696731021320) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 7305649328194964455450) (lf 5302214727) (lf 5302214727)) (lf 3187075)) (node (node (lf 1695879) (lf 9371954879332323426328) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1044926379994693640) (lf 3288719399) (lf 3288719399)) (node (lf 999919527894007962) (lf 891813892295540772) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424553)) (node (node (lf 1261025489527685128) (lf 126455380754476) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136352328261784) (lf 7010456379322219577356) (lf 136352328261784) (lf 136352328261784)) (node (lf 131407277777095) (lf 972886384317087812) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 7010456383720266088468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16510501042) (lf 85770967367708))) (node (node (node (lf 79790579942186610048679940) (lf 123154362794070) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515811) (lf 999880487445102600) (lf 15503515811) (lf 15503515811)) (node (lf 630857) (lf 7453277323980437848090) (lf 630857) (lf 630857)) (lf 3178765)) (node (node (lf 10805715085) (lf 139648446742556) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 14497021960) (lf 12819226791) (lf 12819226791)) (node (lf 69825364418639) (lf 1044936279760633894) (lf 69825364418639) (lf 69825364418639)) (lf 3522875)) (node (node (lf 1269787) (lf 704570) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 828752500785184780) (lf 12953575599) (lf 12953575599)) (lf 7047274537) (lf 3506547)) (node (node (lf 14966579351) (lf 1008926169741606984) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 828759098391920660) (lf 126457193447558) (lf 126457193447558)) (lf 1693419988264583272) (lf 126453166161960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 589835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 101165002874900) (lf 106113677893785) (lf 106113677893785)) (node (lf 120410282221763) (lf 8560009908611962896406) (lf 120410282221763) (lf 120410282221763)) (lf 2105565)) (node (node (lf 112711552868493) (lf 10200875032) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 882790193923571720) (lf 11611234467) (lf 11611234467)) (node (lf 12618104422856248672326) (lf 8560036935707285307424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162395)) (node (node (lf 14161240211) (lf 704552) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 130856380121096) (lf 105564995944592) (lf 105564995944592)) (node (lf 123710025212121) (lf 1044936280431722544) (lf 123710025212121) (lf 123710025212121)) (lf 3162443)) (node (node (lf 18143888187405) (lf 15435874376) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 8781442889593360089100) (lf 141300197744817) (lf 141300197744817)) (lf 17114718439) (lf 3408255))) (node (node (node (lf 1089541) (lf 105557411708939) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 118760544362566) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 8191246163922941165590) (lf 121509793849485) (lf 121509793849485)) (lf 1153061708850118846)) (node (node (lf 647199) (lf 918817891968155672) (lf 647199) (lf 647199)) (node (lf 103915460059277) (lf 765702099425329160) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610379350219) (lf 8781695102167609573408) (lf 122610379350219) (lf 122610379350219)) (lf 3178789)) (node (node (lf 10256524826167014998022) (lf 123151745450024) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577454247) (lf 8559955859918876213260) (lf 16577454247) (lf 16577454247)) (node (lf 15570862244) (lf 999907981276201030) (lf 15570862244) (lf 15570862244)) (lf 3359063)) (node (node (lf 103914654638221) (lf 14630469718) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 8781559983183671934988) (lf 4765294659) (lf 4765294659)) (lf 1657385143260479536) (lf 83565568262155))) (node (node (node (lf 1105927) (lf 123154362794056) (lf 1105927) (lf 1105927)) (node (lf 10773096719422698307588) (lf 675621309442588680) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449731143) (lf 7305658335394219212826) (lf 7449731143) (lf 7449731143)) (lf 3326211)) (node (node (lf 7600842271574581133446) (lf 774704902646890524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 118758664650760) (lf 4228243499) (lf 4228243499)) (node (lf 15101305037) (lf 1071975469576732708) (lf 15101305037) (lf 15101305037)) (lf 3195179)) (node (node (lf 101715631349911) (lf 8265006130714777223212) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104751532957843482) (lf 8191048000041778364428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108608413863) (lf 8560289157077627813956) (lf 128108608413863) (lf 128108608413863)) (lf 3490145)) (node (node (lf 6375596059) (lf 112155823800378) (lf 6375596059) (lf 6375596059)) (node (lf 112163408068740) (lf 6125039689778361270292) (lf 112163408068740) (lf 112163408068740)) (lf 8121147495) (lf 327691))) (node (node (node (lf 1138699) (lf 139647037456470) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 720658405899026440) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644405983100600336) (lf 909828290133966874) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3326221)) (node (node (lf 1204243) (lf 85767679016988) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 891817184522125320) (lf 26941189365801) (lf 26941189365801)) (node (lf 123710025195727) (lf 7453376409769309945894) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 85232590831888008332066826) (lf 16643981370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 828753600296828940) (lf 140200686117023) (lf 140200686117023)) (lf 66527500509225) (lf 3424633)) (node (node (lf 53328528777241) (lf 981896874993287244) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 882806691967041556) (lf 57729259987013) (lf 57729259987013)) (lf 141303956300009) (lf 864785690750451723))))) (node (node (node (node (node (lf 155653) (lf 94563771711499) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1144040757645852758) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047028805) (lf 7305793440084505690132) (lf 7047028805) (lf 7047028805)) (lf 141303956054201)) (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 101165136265224) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 8560172040397571784730) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 1812127763) (lf 94562832187432) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 118760409694216) (lf 3288703017) (lf 3288703017)) (node (lf 140202699612367) (lf 8560289140584953397286) (lf 140202699612367) (lf 140202699612367)) (lf 3506497)) (node (node (lf 120407060603027) (lf 12885606464) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 7305676342096147333132) (lf 35738356162593) (lf 35738356162593)) (lf 1949866) (lf 3187075))) (node (node (node (lf 1597573) (lf 704523) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 909811794976522266) (lf 106113677861009) (lf 106113677861009)) (node (lf 8043708269824413548682) (lf 7305676347593705472022) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826438225983)) (node (node (lf 7526974222789667537028) (lf 105563317338136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 738678302235164680) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007576) (lf 8560081971703559094304) (lf 136354476007576) (lf 136354476007576)) (lf 3326235)) (node (node (lf 83418980732527781374738436) (lf 17046683688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606375) (lf 6051198665889813790732) (lf 12416606375) (lf 12416606375)) (node (lf 123709890961569) (lf 8191246178216592326704) (lf 123709890961569) (lf 123709890961569)) (lf 3178833)) (node (node (lf 88521223397525) (lf 119860458373196) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 7305766414088694906892) (lf 106115288670369) (lf 106115288670369)) (lf 140203773452495) (lf 83571943604235))) (node (node (node (lf 1409392645) (lf 105562176553024) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 720652908340805640) (lf 6644097059) (lf 6644097059)) (node (lf 990904631520952460) (lf 6125039693076896153626) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249067233)) (node (node (lf 1302673) (lf 1143997876692123672) (lf 1302673) (lf 1302673)) (node (lf 846773498580123812) (lf 792724797103849480) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610245066907) (lf 8560036937906308562980) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 10671546515) (lf 105564659515436) (lf 10671546515) (lf 10671546515)) (node (lf 1107986675349635222) (lf 7453160222693544607756) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 57731273252903) (lf 127557845844072) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 828744804740546580) (lf 14161584323) (lf 14161584323)) (lf 1007699) (lf 918817895927611416))) (node (node (node (lf 1237127) (lf 1008918473160097803) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 792714901499052040) (lf 56627600613411) (lf 56627600613411)) (node (lf 14966972615) (lf 7010528444612839030810) (lf 14966972615) (lf 14966972615)) (lf 3383707)) (node (node (lf 139277) (lf 112160655638556) (lf 139277) (lf 139277)) (node (lf 11879702699) (lf 909823886718533640) (lf 11879702699) (lf 11879702699)) (node (lf 53332690034775) (lf 8560081975002093977638) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 119309428007061) (lf 918828887755554860) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565801250972) (lf 828750301761896460) (lf 105565801250972) (lf 105565801250972)) (node (lf 1108016365787996326) (lf 8560289158177139441734) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3309935)) (node (node (lf 10805829783) (lf 918839882737614912) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 972865490374623252) (lf 56630687883331) (lf 56630687883331)) (lf 17114800375) (lf 9060286504)))) (node (node (node (node (lf 548871) (lf 1116987274648551468) (lf 548871) (lf 548871)) (node (lf 88521357631641) (lf 82471626653704) (lf 88521357631641) (lf 88521357631641)) (node (lf 1663051) (lf 8560181044298291658772) (lf 1663051) (lf 1663051)) (lf 1153058410315055288)) (node (node (lf 1155085) (lf 1117019160485757030) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331929636) (lf 118757322309640) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1531287650685304900) (lf 8560199061995336056858) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3211543)) (node (node (lf 10403094675) (lf 1008900880973791272) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 999907975236206600) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621479582) (lf 891813892698193962) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227973)) (node (node (lf 981871590655615114) (lf 136352327729216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926222913568) (lf 8781415867995595816972) (lf 175926222913568) (lf 175926222913568)) (lf 892973) (lf 3416479))) (node (node (node (lf 1204363) (lf 15033524320) (lf 1204363) (lf 1204363)) (node (lf 7084274890716363292816) (lf 101166210785318) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 42336231399437) (lf 891813891356016662) (lf 42336231399437) (lf 42336231399437)) (lf 141304358887647)) (node (node (lf 139275) (lf 10201251864) (lf 139275) (lf 139275)) (node (lf 11068532859376786292748) (lf 882793492458504200) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1794139) (lf 8560145022098342395936) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 702645114753925252) (lf 105558888153128) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416508055) (lf 828743704692031500) (lf 12416508055) (lf 12416508055)) (node (lf 9445746397716005191840) (lf 909831590682116158) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342673)) (node (node (lf 86322065875085) (lf 139651667968076) (lf 86322065875085) (lf 86322065875085)) (node (lf 7121298999747529801888) (lf 8191237151226128269324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7449976881) (lf 112159246352395))) (node (node (node (lf 4630683653) (lf 105562176667712) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 792710503452475400) (lf 12013838499) (lf 12013838499)) (node (lf 647239) (lf 7305631313796454940698) (lf 647239) (lf 647239)) (lf 17248821441)) (node (node (lf 1433739) (lf 1143997876692238360) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 909818389160312840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999920078253867162) (lf 7305703376888051138596) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326247)) (node (node (lf 13745439023113) (lf 11543429164) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 6125012663782550487052) (lf 16711688377) (lf 16711688377)) (node (lf 65427854647335) (lf 8560181067388035842110) (lf 65427854647335) (lf 65427854647335)) (lf 3162463)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 6051225691885624573972) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 774704907143184412))) (node (node (node (lf 40133852274697) (lf 126452897726548) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144907794660253702) (lf 891794094777597960) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 647241) (lf 972870988335497242) (lf 647241) (lf 647241)) (lf 3260681)) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 107764488110088) (lf 11745452199) (lf 11745452199)) (node (lf 52232909938767) (lf 909828290939273254) (lf 52232909938767) (lf 52232909938767)) (lf 3391803)) (node (node (lf 972878684850667668) (lf 589882) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11732417495893935505438) (lf 972865489837752332) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1908841) (lf 3482023)) (node (node (lf 12819095707) (lf 119852807929928) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 828753600833699860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2089207) (lf 123154362794024)))) (node (node (node (node (lf 286739) (lf 12885426187) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 666609718919331852) (lf 123705863954585) (lf 123705863954585)) (node (lf 12175256455500754599946) (lf 828750302432985110) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1007675)) (node (node (lf 81000834017446539126980612) (lf 702645110390882328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 765696601867108360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 47834326425623) (lf 828753601639006240) (lf 47834326425623) (lf 47834326425623)) (lf 3326231)) (node (node (lf 12013723795) (lf 589864) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1044946171204288520) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843297) (lf 891813893100847152) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 18143888236565) (lf 704584) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 972874285930905612) (lf 106115691389105) (lf 106115691389105)) (lf 7449927727) (lf 3539325))) (node (node (node (lf 1597587) (lf 16644137080) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 1044931878425788464) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12249124496039062568972) (lf 7305793441184017317910) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140204310257855)) (node (node (lf 253963) (lf 136349643374616) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 999887084514967560) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765696389844703002650) (lf 8560181050895361425440) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244321)) (node (node (lf 85772108734596) (lf 136347495497768) (lf 85772108734596) (lf 85772108734596)) (node (lf 12819259543) (lf 7453151215494289850380) (lf 12819259543) (lf 12819259543)) (node (lf 15637979301) (lf 118760410644548) (lf 15637979301) (lf 15637979301)) (lf 3473749)) (node (node (lf 88521223348365) (lf 15435874388) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 8560181039900245147660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 893033) (lf 139647037456395))) (node (node (node (lf 11074183301) (lf 1008911876090232843) (lf 11074183301) (lf 11074183301)) (node (lf 801734203301724323) (lf 118756651139080) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 6375989323) (lf 7453223280784909303834) (lf 6375989323) (lf 6375989323)) (lf 3195139)) (node (node (lf 1433759) (lf 10469310492) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1071947978161569800) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 118759605174308) (lf 15101305051) (lf 15101305051)) (lf 3457321)) (node (node (lf 1261025489527668744) (lf 136350985551916) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638576050203) (lf 7305604284502109274124) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777063) (lf 8560181070686570725444) (lf 131407277777063) (lf 131407277777063)) (lf 3342687)) (node (node (lf 6375612447) (lf 139654620758136) (lf 6375612447) (lf 6375612447)) (node (lf 11953832472922519257092) (lf 7305604288900155785236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 991349) (lf 1008892087498440732))) (node (node (node (lf 79791760533807327459983364) (lf 123151745466379) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 1044916484389896200) (lf 15503581351) (lf 15503581351)) (node (lf 794701) (lf 8191147086930162090010) (lf 794701) (lf 794701)) (lf 3195149)) (node (node (lf 11879456909) (lf 85767544700956) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 122058139484168) (lf 16040452263) (lf 16040452263)) (node (lf 105784551419033653416149022) (lf 1071957877524906022) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211583)) (node (node (lf 50031738724379) (lf 14630469690) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 7305649320498383061004) (lf 12953575583) (lf 12953575583)) (lf 8121032777) (lf 3252619)) (node (node (lf 14966841503) (lf 1144034160575987784) (lf 14966841503) (lf 14966841503)) (node (lf 126457663250566) (lf 7305703368091958116372) (lf 126457663250566) (lf 126457663250566)) (lf 1693419988264583272) (lf 136348502523944)))) (node (node (node (node (lf 1106053) (lf 1138760) (lf 1106053) (lf 1106053)) (node (lf 123705863938201) (lf 909808496441638932) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758980291) (lf 7305649325995941199894) (lf 13758980291) (lf 13758980291)) (lf 2105533)) (node (node (lf 95118293049477) (lf 83566776352792) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 891797393312530440) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12618104422856248672278) (lf 7305676353091263610912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 14630469672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1044957166320730120) (lf 1466419) (lf 1466419)) (node (lf 123710025212065) (lf 7231979457584931782704) (lf 123710025212065) (lf 123710025212065)) (lf 3195211)) (node (node (lf 1279039888305635348) (lf 16643981384) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197744801) (lf 882806691430170636) (lf 141300197744801) (lf 141300197744801)) (lf 16040911055) (lf 3441023))) (node (node (node (lf 872488965) (lf 112155286781963) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1044943973456347206) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 8560181045397803286550) (lf 121509793800333) (lf 121509793800333)) (lf 1153061708849987774)) (node (node (lf 647215) (lf 83568655663128) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 792723697592205320) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510733439179) (lf 6494001601647080685604) (lf 121510733439179) (lf 121510733439179)) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 139646433132584) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577454231) (lf 8781316788803793485836) (lf 16577454231) (lf 16577454231)) (node (lf 1605796) (lf 1044943977549987910) (lf 1605796) (lf 1605796)) (lf 3408215)) (node (node (lf 121506840682637) (lf 15033172054) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 999917873928060940) (lf 5033730115) (lf 5033730115)) (lf 958547) (lf 774702701744422923))) (node (node (node (lf 73735) (lf 123151745351691) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 693635708220506120) (lf 11611185315) (lf 11611185315)) (node (lf 7449862223) (lf 7453232287984164061210) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 1187857) (lf 9371720694350722990108) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1044928579017981960) (lf 7449468971) (lf 7449468971)) (node (lf 15101304989) (lf 828755801064947750) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 119307817394327) (lf 8486367059599694495788) (lf 119307817394327) (lf 119307817394327)) (node (lf 11585104749883086422042) (lf 8781343810401557757964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805726941383) (lf 8191264204709729747014) (lf 135805726941383) (lf 135805726941383)) (lf 3514795)) (node (node (lf 4228112407) (lf 112155958018106) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 828750302298767380) (lf 1630279) (lf 1630279)) (lf 8121147479) (lf 1138728))) (node (node (node (lf 106507) (lf 139646433148939) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 738672804676943880) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 118759605092378) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 1543675923) (lf 1008892084881096732) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 118760006991880) (lf 35737416622121) (lf 35737416622121)) (node (lf 140202833862875) (lf 972886382303821862) (lf 140202833862875) (lf 140202833862875)) (lf 3350935)) (node (node (lf 85232590957989897477251082) (lf 17046683706) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17114325167) (lf 7305658327697637818380) (lf 17114325167) (lf 17114325167)) (lf 16712016103) (lf 3449251)) (node (node (lf 53330676293661) (lf 1144026463994544204) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 891813891221798932) (lf 40136939708425) (lf 40136939708425)) (lf 141303956299993) (lf 94567328710700))))) (node (node (node (node (node (lf 286725) (lf 981879282806915083) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 81371712356360) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512329) (lf 7453376399873705295892) (lf 4899512329) (lf 4899512329)) (lf 136904835801273)) (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 57727649128485) (lf 882787994900283400) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569923) (lf 7453376403172240179226) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 3422740499) (lf 918828887084204072) (lf 3422740499) (lf 3422740499)) (node (lf 4362477613) (lf 999906875724562440) (lf 4362477613) (lf 4362477613)) (node (lf 140202699612319) (lf 8781650069469870669862) (lf 140202699612319) (lf 140202699612319)) (lf 3522881)) (node (node (lf 120407194820755) (lf 119859653066816) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028272) (lf 7453250294686092181516) (lf 175926223028272) (lf 175926223028272)) (lf 1654954) (lf 3219847))) (node (node (node (lf 1204359) (lf 14630469643) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 101165808181280) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679437) (lf 828759098526138390) (lf 1679437) (lf 1679437)) (lf 14093884496544902529118)) (node (node (lf 7527046280383705464964) (lf 10201137176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 747685501624123400) (lf 59926403964965) (lf 59926403964965)) (node (lf 16644776088) (lf 8781442900588476366880) (lf 16644776088) (lf 16644776088)) (lf 3375389)) (node (node (lf 86321931657363) (lf 105557411708968) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416606359) (lf 6124985642184786214924) (lf 12416606359) (lf 12416606359)) (node (lf 141302345441441) (lf 8560181059691454447664) (lf 141302345441441) (lf 141302345441441)) (lf 3211601)) (node (node (lf 88521223397517) (lf 123158993305676) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 7453340366678639755276) (lf 141300197695665) (lf 141300197695665)) (lf 140203773452463) (lf 9060024331))) (node (node (node (lf 2483134469) (lf 105557948629003) (lf 2483134469) (lf 2483134469)) (node (lf 3422904355) (lf 738667307118723080) (lf 3422904355) (lf 3422904355)) (node (lf 120960037978252) (lf 6272613645666841002010) (lf 120960037978252) (lf 120960037978252)) (lf 17249067201)) (node (node (lf 1433745) (lf 8265060162915189489688) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 101166210138120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245001371) (lf 828755800930730020) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 711652314142883974) (lf 11543314476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1107989974287171734) (lf 8191029985643268849676) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 61029808365639) (lf 130856380727406) (lf 61029808365639) (lf 61029808365639)) (lf 3440987)) (node (node (lf 8117414157133615939724) (lf 136354072559706) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 7305586274501646270484) (lf 13624729795) (lf 13624729795)) (lf 811059) (lf 83568521052171))) (node (node (node (lf 1368199) (lf 1144026463994478603) (lf 1368199) (lf 1368199)) (node (lf 10846892702916925472774) (lf 101165002031112) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040714439) (lf 7231889373497756303386) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 2214731785) (lf 10469670940) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 118759067353096) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701915) (lf 855785095410728998) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 119309428072601) (lf 1144008871808516140) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 7010483400919983849484) (lf 1564735) (lf 1564735)) (node (lf 1071984270166769830) (lf 8781650087062056714310) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3375473)) (node (node (lf 12819112095) (lf 112155823800392) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 8560009907512451268628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130791) (lf 112159246352424)))) (node (node (node (node (lf 155659) (lf 1144008871808172043) (lf 155659) (lf 155659)) (node (lf 106113677910173) (lf 12349038600) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 6272586621870053474326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1121531562716496056)) (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940892388331913224) (lf 1044917583901540360) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1531287650685304852) (lf 8781650062872800903194) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227927)) (node (node (lf 12013707411) (lf 1035922479140667432) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1044943972181000200) (lf 106114751766673) (lf 106114751766673)) (node (lf 9371954918371161129118) (lf 909828291207708714) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439)) (node (node (lf 981870491076804746) (lf 139650862661696) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691421881) (lf 828759097855049740) (lf 106115691421881) (lf 106115691421881)) (lf 7315497005) (lf 3441021))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 8264866511433774596240) (lf 101166210834470) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7315497029) (lf 118759605059606) (lf 7315497029) (lf 7315497029)) (lf 141304358756543)) (node (node (lf 253969) (lf 119856968712216) (lf 253969) (lf 253969)) (node (lf 11068532857727317475340) (lf 891800691847462920) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909905995) (lf 7305793446681575456800) (lf 52232909905995) (lf 52232909905995)) (lf 3522845)) (node (node (lf 85772108734610) (lf 1008911876090232872) (lf 85772108734610) (lf 85772108734610)) (node (lf 16577405095) (lf 7010429357724455305228) (lf 16577405095) (lf 16577405095)) (node (lf 1153045214564941984) (lf 118760007991358) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375445)) (node (node (lf 103914386186389) (lf 704596) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 7453376395475658784780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 909417) (lf 9060401163))) (node (node (node (lf 10000375941) (lf 105558888153099) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 101164465094664) (lf 11476983971) (lf 11476983971)) (node (lf 778319) (lf 7453205266386399789082) (lf 778319) (lf 778319)) (lf 1157564758855778496)) (node (node (lf 1302663) (lf 8265123213309972791320) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 118758396182536) (lf 1433647) (lf 1433647)) (node (lf 999920078253801626) (lf 972874287541518372) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375401)) (node (node (lf 18143619768329) (lf 119858310889516) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 6272586616372495335436) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798886) (lf 999917877283504190) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244383)) (node (node (lf 2214846491) (lf 139653010145376) (lf 2214846491) (lf 2214846491)) (node (lf 42336097181763) (lf 6125012668180596998164) (lf 42336097181763) (lf 42336097181763)) (lf 2023603) (lf 10469212171))) (node (node (node (lf 40134926016521) (lf 136348502523988) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144907794593103878) (lf 909808493555515400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 794703) (lf 8191120065332397817882) (lf 794703) (lf 794703)) (lf 3293449)) (node (node (lf 270353) (lf 126454307012636) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 108863999754248) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451415) (lf 118759605190694) (lf 69825364451415) (lf 69825364451415)) (lf 3473723)) (node (node (lf 972878685320454294) (lf 13690830906) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11732696719620923834398) (lf 8191075021639542636556) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 8121032807) (lf 3539313)) (node (node (lf 14966579355) (lf 123151745466440) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 7305658332095684329492) (lf 113263053914246) (lf 113263053914246)) (lf 2023655) (lf 123151745089547)))) (node (node (node (node (lf 548883) (lf 12886040640) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 101164466003980) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416455883) (lf 7305631311597431685142) (lf 120410416455883) (lf 120410416455883)) (lf 1007725)) (node (node (lf 95118293082253) (lf 702645110525100056) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 792718200033984520) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 52232641372183) (lf 7305658338692754096160) (lf 52232641372183) (lf 52232641372183)) (lf 3490073)) (node (node (lf 14161207443) (lf 13690830888) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 122060286967816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510338081) (lf 118759605272624) (lf 6510338081) (lf 6510338081)) (lf 3293511)) (node (node (lf 18143888236557) (lf 14630469704) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 8191147079233580695564) (lf 106115691389089) (lf 106115691389089)) (lf 8523735087) (lf 3359103))) (node (node (node (lf 1597603) (lf 17046683659) (lf 1597603) (lf 1597603)) (node (lf 8265006124671490523280) (lf 14497022069) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 121509793849541) (lf 7453376400973216923670) (lf 121509793849541) (lf 121509793849541)) (lf 140203773386943)) (node (node (lf 385035) (lf 139648178307096) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 1044923081459761160) (lf 103915460059301) (lf 103915460059301)) (node (lf 12765696389844702937114) (lf 999917875270238240) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277089)) (node (node (lf 1237015) (lf 112155823800360) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 972858892767887372) (lf 12013854871) (lf 12013854871)) (node (lf 1900740) (lf 909835988728627270) (lf 1900740) (lf 1900740)) (lf 3490133)) (node (node (lf 103914654638229) (lf 16643981396) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602263833815416992) (lf 8781541968785162420236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 892977) (lf 702645113813434392))) (node (node (node (lf 13221666949) (lf 1144019866924613643) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 999876089398525960) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 6272640667264605274138) (lf 7449731147) (lf 7449731147)) (lf 3252619)) (node (node (lf 1695903) (lf 85765799608348) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 101166478606344) (lf 7449485359) (lf 7449485359)) (node (lf 14832853197) (lf 1044936279626416164) (lf 14832853197) (lf 14832853197)) (lf 3522857)) (node (node (lf 88520954929301) (lf 139649520484396) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957909034) (lf 7453178237092054122508) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135805324288199) (lf 8560199085085080240196) (lf 135805324288199) (lf 135805324288199)) (lf 3408225)) (node (node (lf 2080595991) (lf 112155286896698) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 972862191839690772) (lf 13758931139) (lf 13758931139)) (lf 958549) (lf 1116978478555529244))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726550) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 1071938082556772360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 794697) (lf 8560081968405024210970) (lf 794697) (lf 794697)) (lf 3244301)) (node (node (lf 11879587985) (lf 918820091528314908) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 127555697704968) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424664121374) (lf 7305766428382346068006) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244351)) (node (node (lf 50031738740763) (lf 15033172026) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114341567) (lf 972867688861040652) (lf 17114341567) (lf 17114341567)) (lf 8121032745) (lf 3375481)) (node (node (lf 1318945) (lf 1144037459110920264) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 972874286467776532) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 206716307161204) (lf 11543085067)))) (node (node (node (node (lf 1138821) (lf 13690830859) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 909809595953266710) (lf 106113677893777) (lf 106113677893777)) (node (lf 14698520779) (lf 828753600967917590) (lf 14698520779) (lf 14698520779)) (lf 1810621)) (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 909811792090447880) (lf 1417261) (lf 1417261)) (node (lf 136904298930329) (lf 8191120068630932701216) (lf 136904298930329) (lf 136904298930329)) (lf 3244315)) (node (node (lf 1220629) (lf 15033172008) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 5534689831825006821388) (lf 1466531) (lf 1466531)) (node (lf 141302345490649) (lf 7305766433879904206896) (lf 141302345490649) (lf 141302345490649)) (lf 3244363)) (node (node (lf 1279039888305635340) (lf 17046683720) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557171377) (lf 909828289194442764) (lf 106115557171377) (lf 106115557171377)) (lf 16040911023) (lf 3473791))) (node (node (node (lf 1409359877) (lf 112159514787898) (lf 1409359877) (lf 1409359877)) (node (lf 6644080675) (lf 666609712007053320) (lf 6644080675) (lf 6644080675)) (node (lf 120960038027460) (lf 999917874599149590) (lf 120960038027460) (lf 120960038027460)) (lf 1153061708313116862)) (node (node (lf 81605370723245044590002182) (lf 981868287690866712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 101166075904008) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510733439131) (lf 828753601907441700) (lf 121510733439131) (lf 121510733439131)) (lf 3227941)) (node (node (lf 10256777031044749778950) (lf 1008926169741606952) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 855785096216887446) (lf 6272568601973985820684) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1892455) (lf 1071965575314260038) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 103914386137229) (lf 15435874390) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1071975467966119948) (lf 5033746499) (lf 5033746499)) (lf 1007735) (lf 10201686040))) (node (node (node (lf 188423) (lf 112159246434380) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 720657306387382280) (lf 11611185285) (lf 11611185285)) (node (lf 13893198023) (lf 8560036932408750424090) (lf 13893198023) (lf 13893198023)) (lf 3449251)) (node (node (lf 1140957193) (lf 10469457948) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 101166881308680) (lf 4228243495) (lf 4228243495)) (node (lf 14832738461) (lf 828759099599880230) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 119309428007063) (lf 94563637723180) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559213) (lf 6051252709085342334988) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941351) (lf 8781560015069509140550) (lf 135805726941351) (lf 135805726941351)) (lf 3539297)) (node (node (lf 6375596055) (lf 139646433132602) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 7010483405318030360596) (lf 47833655337027) (lf 47833655337027)) (lf 8523800679) (lf 3892641803))) (node (node (node (lf 221195) (lf 1008926172358901850) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 747680004065902600) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 999900282681540634) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 1812111379) (lf 1035913683047972892) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 1044939574134423560) (lf 3288719401) (lf 3288719401)) (node (lf 123710025195679) (lf 8191246172719034187814) (lf 123710025195679) (lf 123710025195679)) (lf 3408193)) (node (node (lf 85232590957989897410068490) (lf 12885491776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325151) (lf 8560036924712169029644) (lf 17114325151) (lf 17114325151)) (lf 16644907238) (lf 3473785)) (node (node (lf 35736342700049) (lf 8265123241897275113548) (lf 35736342700049) (lf 35736342700049)) (node (lf 7047028807) (lf 118759605043220) (lf 7047028807) (lf 7047028807)) (lf 136905775456473) (lf 918828887084204043))))) (node (node (node (node (node (lf 548869) (lf 1008900883591462956) (lf 548869) (lf 548869)) (node (lf 87046201075363972919787536) (lf 81372115009544) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 972886381095862292) (lf 57729259970569) (lf 57729259970569)) (lf 1153058410315186392)) (node (node (lf 1400971) (lf 1144037459715145824) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 891795194289242120) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 8560181047596826542106) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 5570224147) (lf 94563637493800) (lf 5570224147) (lf 5570224147)) (node (lf 4362477609) (lf 1044942872669356040) (lf 4362477609) (lf 4362477609)) (node (lf 1144037465621479630) (lf 828759099868315690) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3547567)) (node (node (lf 711654513434574986) (lf 123158187999296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028256) (lf 972870987395973132) (lf 175926223028256) (lf 175926223028256)) (lf 15973564586) (lf 3375485))) (node (node (node (lf 1335431) (lf 14630871130) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 909815093511405600) (lf 123708011454617) (lf 123708011454617)) (node (lf 5167996997) (lf 7305703369191469744150) (lf 5167996997) (lf 5167996997)) (lf 14093884496544902529086)) (node (node (lf 7527046286980976582794) (lf 112160387203096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 792721498568917000) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354476007576) (lf 891813892027105312) (lf 136354476007576) (lf 136354476007576)) (lf 3391773)) (node (node (lf 86321931657349) (lf 5637619752) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819308711) (lf 6272559594774731063308) (lf 12819308711) (lf 12819308711)) (node (lf 1153045214564942040) (lf 999917876343980080) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244369)) (node (node (lf 103914654638235) (lf 126457528238156) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695649) (lf 8191210129628363997196) (lf 141300197695649) (lf 141300197695649)) (lf 1144045712428351662) (lf 94567060045835))) (node (node (node (lf 4630618117) (lf 918839882200645643) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 747674506507681800) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 828750302701420570) (lf 1695823) (lf 1695823)) (lf 17249018081)) (node (node (lf 1695889) (lf 981868287690981400) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 855775192826560520) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410684874907) (lf 972870989006585892) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 1107989973884518550) (lf 8781325796003048243212) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 56631493189671) (lf 1044957171689521246) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 139652607492186) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 972859992816402452) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 83571944112152))) (node (node (node (lf 1630343) (lf 5772050443) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 855765297221763080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 7305676349792728727578) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 3288473609) (lf 10469687324) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1044931877552914440) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701911) (lf 882806693175001126) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 828750302635278484) (lf 8265123224305089069100) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356244527) (lf 7305631306099873546252) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108013067185733798) (lf 999917878088810570) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408241)) (node (node (lf 14966595743) (lf 1008918473160097864) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 7305649324896429572116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040055) (lf 9060401192)))) (node (node (node (node (lf 286731) (lf 475147) (lf 286731) (lf 286731)) (node (lf 123705863954589) (lf 14496522248) (lf 123705863954589) (lf 123705863954589)) (node (lf 12175202411205714526218) (lf 828747003898052630) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1040507)) (node (node (lf 80999653353768227677749252) (lf 702645109585575960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 720660604922314760) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 7305649331493499338784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277079)) (node (node (lf 14161191059) (lf 475176) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 118760812396552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621381278) (lf 118759605223466) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211591)) (node (node (lf 981871590588432522) (lf 13690830920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 7305703363693911605260) (lf 106115691421873) (lf 106115691421873)) (lf 1957999) (lf 3473789))) (node (node (node (lf 1597579) (lf 15436177510) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624773784) (lf 891809491497566256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5167947789) (lf 999900282413105174) (lf 5167947789) (lf 5167947789)) (lf 140204310388959)) (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 909815090625380360) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 8191237162221244547104) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 83572884127876) (lf 1035933474257109032) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577405079) (lf 7231790286609372577804) (lf 16577405079) (lf 16577405079)) (node (lf 1153045214564909216) (lf 891820490707484740) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391829)) (node (node (lf 103914386186381) (lf 14630469716) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 972886380558991372) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449944113) (lf 123154362793995))) (node (node (node (lf 11074117765) (lf 981890277923356683) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 882782497342062600) (lf 12013854883) (lf 12013854883)) (node (lf 909391) (lf 972865490777276442) (lf 909391) (lf 909391)) (lf 3162371)) (node (node (lf 1433735) (lf 9371927857734559154200) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 999890383049900040) (lf 3288719403) (lf 3288719403)) (node (lf 990912328639266970) (lf 8560081973902582349860) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408169)) (node (node (lf 18143619751945) (lf 123156845821996) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 828747003226963980) (lf 136902151184537) (lf 136902151184537)) (node (lf 135805726957799) (lf 7453376426261984362564) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)) (node (node (lf 2214846487) (lf 136354877866086) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 828747003763834900) (lf 46734412161093) (lf 46734412161093)) (lf 1728691) (lf 85770967351324))) (node (node (node (lf 40134926082057) (lf 119852807929867) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 118757188075528) (lf 11745419427) (lf 11745419427)) (node (lf 6510190665) (lf 7305703371390492999706) (lf 6510190665) (lf 6510190665)) (lf 3326217)) (node (node (lf 401425) (lf 136349911810076) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 111063023042568) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451407) (lf 999900283486847014) (lf 69825364451407) (lf 69825364451407)) (lf 3506491)) (node (node (lf 972878685320454292) (lf 688186) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 11732696719070832476190) (lf 8781370831999322030092) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 7047274569) (lf 3359091)) (node (node (lf 12819095703) (lf 139646433149000) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 972870987932844052) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2039929) (lf 126452897726504)))) (node (node (node (node (lf 548899) (lf 1105992) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 999876090942701580) (lf 88521223381137) (lf 88521223381137)) (node (lf 13893214411) (lf 972865490508840982) (lf 13893214411) (lf 13893214411)) (lf 208915397509228)) (node (node (lf 112710479126669) (lf 9371648634557661675544) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468587) (lf 101165404733448) (lf 11745468587) (lf 11745468587)) (node (lf 65426780905495) (lf 972868789714862112) (lf 65426780905495) (lf 65426780905495)) (lf 3522841)) (node (node (lf 12013756563) (lf 688168) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 127557845188616) (lf 105564995960976) (lf 105564995960976)) (node (lf 193520556818464) (lf 999900284157935664) (lf 193520556818464) (lf 193520556818464)) (lf 3342663)) (node (node (lf 15944730714125) (lf 15033172040) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 8560081960708442816524) (lf 106115691323553) (lf 106115691323553)) (lf 13503584176538181550126) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 17046790270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 14497022075) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 972886381230080022) (lf 112713566560397) (lf 112713566560397)) (lf 1153061708850118878)) (node (node (lf 385055) (lf 981868287690752024) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 747687700647411720) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696388194831515674) (lf 1071975469308297248) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326241)) (node (node (lf 47830836387863) (lf 981896874993221672) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819161239) (lf 8191020978444014092300) (lf 12819161239) (lf 12819161239)) (node (lf 1900708) (lf 118760544862278) (lf 1900708) (lf 1900708)) (lf 3539285)) (node (node (lf 121506840682645) (lf 17046683732) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 8191264172823892541452) (lf 1597507) (lf 1597507)) (lf 860209) (lf 83571943735320))) (node (node (node (lf 13221798021) (lf 112155286896651) (lf 13221798021) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 1044912086343319560) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6375989319) (lf 828753601236353050) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 891806189405683720) (lf 3154468903) (lf 3154468903)) (node (lf 14832853149) (lf 972886382169604132) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 119307280507029) (lf 864785692227010604) (lf 119307280507029) (lf 119307280507029)) (node (lf 11585104751532957909018) (lf 972862191302819852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135805324288167) (lf 1044953873959944260) (lf 135805324288167) (lf 135805324288167)) (lf 3440993)) (node (node (lf 4228112411) (lf 5637734458) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 6051252713483388846100) (lf 13758931077) (lf 13758931077)) (lf 8523817079) (lf 94567328481320))) (node (node (node (lf 79791760605869320014209030) (lf 136348502523990) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 693636807732150280) (lf 26940786663461) (lf 26940786663461)) (node (lf 598033) (lf 891813891624452122) (lf 598033) (lf 598033)) (lf 3260685)) (node (node (lf 96767761850508) (lf 9371864809538799108124) (lf 96767761850508) (lf 96767761850508)) (node (lf 1450033) (lf 130854232637448) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424395685918) (lf 7305793449980110340134) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277119)) (node (node (lf 85231410240267290920763402) (lf 15435874362) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117039) (lf 6494001588452941152268) (lf 140200686117039) (lf 140200686117039)) (lf 7047028777) (lf 3408249)) (node (node (lf 35736342732825) (lf 1117019159478976584) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899528773) (lf 8560081965106489327636) (lf 4899528773) (lf 4899528773)) (lf 206716307144808) (lf 94561892663307)))) (node (node (node (node (lf 1204357) (lf 688139) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 765696606900404250) (lf 123705863938193) (lf 123705863938193)) (node (lf 14698537163) (lf 7305658333195195957270) (lf 14698537163) (lf 14698537163)) (lf 17181671612)) (node (node (lf 112711552966797) (lf 774702703623634968) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 118757590777864) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644833497) (lf 7305703374689027883040) (lf 16644833497) (lf 16644833497)) (lf 3277083)) (node (node (lf 46731190542357) (lf 15435874344) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 5682263784414951669772) (lf 1466515) (lf 1466515)) (node (lf 123710025179297) (lf 7305793455477668479024) (lf 123710025179297) (lf 123710025179297)) (lf 3342667)) (node (node (lf 1279038238836817932) (lf 13690896460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 118759604977676) (lf 106115557171361) (lf 106115557171361)) (lf 17114718415) (lf 3506559))) (node (node (node (lf 2483101701) (lf 5771837451) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 675616911396012040) (lf 2886000675) (lf 2886000675)) (node (lf 112713499443340) (lf 8560289131788860375062) (lf 112713499443340) (lf 112713499443340)) (lf 1148553160883421374)) (node (node (lf 1187979) (lf 1008889885857742872) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 118758261948424) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510733373595) (lf 7305658340891777351716) (lf 121510733373595) (lf 121510733373595)) (lf 3309861)) (node (node (lf 10256777031044682629126) (lf 1035951066443415592) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287270054) (lf 7010438364923710062604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 61029942616135) (lf 118760813297738) (lf 61029942616135) (lf 61029942616135)) (lf 3490135)) (node (node (lf 6936696433977169445004) (lf 16643981398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 8781650055176219508748) (lf 13356277955) (lf 13356277955)) (lf 974931) (lf 83566776221707))) (node (node (node (lf 319495) (lf 112155958018059) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 738671705165299720) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 6494019610548032061466) (lf 14966972619) (lf 14966972619)) (lf 3482023)) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 882802288551657480) (lf 7449468967) (lf 7449468967)) (node (lf 1008927827197264028) (lf 7305703377987562766374) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3391789)) (node (node (lf 101715631349909) (lf 1008900880974020652) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559197) (lf 6125039685380314759180) (lf 12953559197) (lf 12953559197)) (node (lf 131407143297191) (lf 999917877820375110) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)) (node (node (lf 6375858207) (lf 1144034160575987770) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 7231844334202947633172) (lf 47834058006599) (lf 47834058006599)) (lf 8523800663) (lf 105562176487464))) (node (node (node (lf 352267) (lf 1008926169741606923) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 765694402843820040) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 7453340374375221149722) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 3422724115) (lf 11543085096) (lf 3422724115) (lf 3422724115)) (node (lf 4362477615) (lf 891820483057057800) (lf 4362477615) (lf 4362477615)) (node (lf 140202833862863) (lf 8560181054193896308774) (lf 140202833862863) (lf 140202833862863)) (lf 3440961)) (node (node (lf 87421711769747) (lf 112163071557696) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019871287591070) (lf 828755799320117260) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16040681643) (lf 3506553)) (node (node (lf 53330676293657) (lf 136347495612500) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899528713) (lf 7305766418486741418004) (lf 4899528713) (lf 4899528713)) (lf 136905775456441) (lf 94567060373548))))))
set_option maxRecDepth 524288 in
private def p29384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a09cc0fb029204e276cc0f3062d1bde0f180d88db3030c06385108d031b6414a40bd817a1a043b086f706d93b5e077844d01793b5634080bc9da7196c0494e2985d20c5a6bec05b017a016c71444ad895a35f2768c07f1c893b3e38686648caf016c04086571d7139a673482069d9b0ef42094e0585ae381238dc7850e353b2e04382e301b13b2602d80bd0cf61e0c3328075000a3a8a716c0f504591c4605e8e2d027519fe05e867b0cfe1e0c3b986650e2201cc00383e49d8f019417280d89d8b101423c4e5383ae01f47294ec3818e3b0606b83129d7f00ec0494e2b9c5602f275ec0c7062d3ae6224805b077a3ae275dc05b1d730ffc1f34eb59d6a02f275bc65b011d3ad633f866900e91a1634280bc9d6705842504eb180b6053409d4eaf81863ab606983129d5719a4393465580b61952754c0bd0d021d8437b836a86df02f434087610dee0dba735c14d1cd53a9e33d80bc9d4b0d4c1b74ea39c0e099a750c1f1068d3a7e1df83d89d3b058c0944e9b80b609e401f80709d330534072827d05a21b2274bc51510e53a5602d8041080e01ca749c1cb0186034c311836d1c2f0e0418b46c980b638cc3a886c904ca004c0028e169c67016c33686911c6538ae715826a9d231d8437b4e8f853a0c3a70ec019017a387432946dd8ea21b72746c063028a07bc19f4e8b82123a2603181f102893a1e08f896e8e171dcc3854e8584920b1a38bc6fb0e2d3a0e1c983169d030424097465b8cb602f273fc04f056e1a1e124825e8cfb19f405e4121807a016c072819300e61a1c0904e7d9cba0e2a73dc0f3061d39e602d80dd011e01cc73bc6690ce90a461a982909ceb120427184b29ce707ac738c2e706fd399e0698e668517395c14586d30ef9395e2e98e569cdf0da41c24e6d8f321bae3c586ea9cd7016c07281cf040204e4734c68d0d65399e06183169cb703cc72d4e6581ea0c5a731c72b0df619e2730c053025d397e07982bd061d38fe04180f3057a38fa72ec7790dfd396e15e83128be717cc72cc6170eee1e2c3c446d38ed61b4a330c6610e69395e2eb85f29cab1e643a1c78b0e85380618383848ef31dec3bc46838d0602f26dbc73f0eb61e7a397c78b0e5d1b5e36b8db7061118a62ef84e70c5137ae0788e008f2b1e5c3ca8dea8d0f1a1c3c286669ca7040c7224e5185261b6605e8e1d0db1393e3c186d69c9b08fc2a4826c8d8b1dcc3624e4b8d6619a63b986689c87017c13e8e429c93017409c4e47829a0802722c05d017a38b409f46e98f2e1ba2721c03d00e119ce3c286729afb172430b8d7d0edd390633186289c7f013c0504e3d8d8638de3c286d89c5738ac3624e2784420ed2360c05f1c6d196e33d87830ce1195e38b80bd0cb61a12328c6c10d92194432b86650e2a389a71dc67f0179195605e867b0cfe194432a86650e22389e71380749c731dcc3884e37847e099a71ac3bd092a0faa719c071000604e2372c08f061219cc3c286e49c6338b405e4e2f9c5202f2346c7730d1938b63468e2b8ee619fa714c6811b5604e2373c6570dcd389e00383e69c03020c0d98e008d131e0c3444e2580ba00fc072814d1c4701c4701c0bd1c06199234fc7610d3d383670680bc9c27384c3604e2183aa04e270fc7830d811a6e3c2869a8e1b1e0c3864e1d8f0a19f270dc39706fd386635782029c1b3834341418b810a062a347c68f0ec21b1a70bc13900e238563448e138f061992708c6b11c1f1e143434e0d84ca382e32b86c89c1303cc1894e078d9202f432b8682831f02140c74e05847e09920c7c111031d1b8e18480bd0dc6380e3c1867a9c0301340504dff80ca0bc412382748f3b1e743b4c5b90cbf197c3b44dfd8bae189c6fdcd710be137e603383bf07e137de011803504bd37d631386638f2a198c3c3c7870c2d37ce042818e9ae7175c6b94df181aa0dfa127c24f0ba11986330877e9bdf07e428b4ded812e11120cdc173033537ae2eb8dd68cbb1de432e86ff070937a62ea847d0919379e2f083e10931379606b850e9bc7179c324834b0c1537866d380369bbf07fc28b4ddd8baa11f43ab87310919376e0ff83869bb30c1c6c44dd78c1e18a22fac5d30be9375635487318ef61cc23a0c7410f2e1a926e9c5e30c711a5633086949ba31d1c3ad86ee9b9f1e5c3a04dcd8e821e5c3ba4dcb89321cb439cc7970e7137261af861e9b8f0bb414d4dc589aa107421e4dc38ef21dec3ab4dc18c8218226dfc5d508fa122a6dec01f00660f626ddc249056a0a6a285c3c50a1536e61fe8b089b6f1e0c3714db58186031c2844db38c8a36c61ae861e9b5f031c06a822c87db019c1f64dad8e2636ae3b0868e9b5315542e84da7849617426d2c06708ba0fb26d1c5e30a0d36860af81289b3f18140b284a89b3b119c06c4d9b821e12226ccc4d90881365e0f385089b2b0584254474b8f061d2a11ac4d9088908be11a80c3045d364e2f1860a9b2303d46c7c3a3062d363623c870d0f061c8a6c5c2e90b4d142e044845d08450fbe03383bf07dd141e28580d50a0d362630b83850f121e2c37e4d8789ba36161b0861e9b070d7c6c0c4dd0c3d35fe25886170e8235f63cb87869af7093414d4d79855235de30b86e10ed61e3a6bac4d90c3d35ce2f986271ae31dd46b7c7970f2935b630884e3090212c26b5c3050b160aa22f8c5d30be1) (ReplayFast.packedGroup 6 0x292188c319018a0c427e5c3af036e187a7e4c4dd013e07227e3c4671b153f16324861e8267042c0c3412d8266007c0964fc385de36ea7e0c4670b4d0d3e1a7860a9f7f110c73f85849f7b0f141fa4fbb8d5a067a7dcc051086e3ede1e083d89f6b1cd43c64fb388fa3ec6397848a9f5f0f2c6e24fad86d20d627d5c5890edd3ea626a85d7083a13242c0858f09c218927d3c5370a6a015c1e183d89f4b08841d74f9389aa3e4a7d1c5ad0c493e8627284b49f3f1dfc2fa4f9d8e6212327cdc5d70be93e66176837e9f2f087c10780d89f2b0c141554f93883a13227c8c365070d3e3e3a384b69f1b39642fa4f8b80fa01ec0fd819c9f1315ac7c3c3cb0a693e16325861e9f0711fc25b4f81810603c406c4f7f803e097a7bec61d08793dee26a84ce8d630804358808e9ef301440514f778ce61c3a767c3bd080236b61f38ecf00e91e2602e84950f1236b409f4f758086017406f8f7502721a243384f758332023a1b5c2d307060daa203c04101ce0a2420380749d530b4c1c18ea89ee7136c0e44f7180820fec1f38f6f9d9e01ca7b6c1e90222061a297c52f0c3214a27b5c08f0d62080a7b4c1db1c913d9e0718047085e024a7b2c187031604642644f63809a04ba7b0c5250c3d3d7e226844b1ab53d762ad85d09eb717ac31b4f59878e1742340c07f05b20d4c3404e139c26099a7abce9907b13d561d483a10c3d3d4e1c783149ea30b9c07a8397061d3d3e23f84b09e9b138c1014f4b83c605127a4c2391de23a6a7a3c0f51e5d3d163328f43889a1c627a0c06303de036279fc39d0c3d3cf601d8405085e01cc79dce7701213ce62cf86369e6f0ba418946f780c61bda79ac3971e670b9c7324f3185b638ea797c397062d05de1a981d702ed3cb61c982e7062d36760f98d9c9e570ee41f24f2980ae0f62793c1451e4b00cc1f64f2384060244358c6730d613be62338ef89e430cec19985d09e3f118c1fa4d9d85ea367278ec46307e53c6e0f78e4c9e33392c1014f17877e3c5623183ec9df318d477c4f13806204ba788c2031e1f1acc786c68d02713c2e21780909d8b3b1433a4f098aa20fd2783c2c10c3d3c1637487869e070efc1f64eff8e321a1433287171dfd3c0630284a49dff01d477ec00707c93bee24a813e9c331c6470c4ef985ea169a77bc191026118b6316861e9deb009c12f4ef38cd201d2778c6651ddf387c1324eed87720f9a769c46501b13b3639184789d8b1b141324e6b870239aa75fc73f0b913aee3448e209d6319d43468e488daf01fc14f823b0dad3a9e30b8ea38e0a0e1a74cc3c30ba139e60ec87189ca701c470a8e209b2719046c946638cc61892372c2d104ee038402282a70dc9393608481449c8305347104e358c0a15f21a2c04d1d010cf619e85cd068913ae07784ea8daf0b3c36b46e580f61b92715c07b1da5389602f8ea29bfb017c7154d738c1e390232bc4510cad194603086508f2f073c712429180fe0a423c9c0e91d891e460408ecc8f1f0b74729478b80c239323c4c4531c69048607e81208f0b01ec73c47838c1e35ca09cc1cf02711dee0e78eb08ee7073c74c476b88963aea3b1c07b1d7d1d86029825e8ebf183c6fe407580b601d2038c05b00e101ce02d807280ef016c03b44b58c2212d2258c611096105de03e817684cb017c132409380f6024a149c07f052505e603e817882fb01f40be43e780c20f9a047c07b011d103e040840e87cb01841f243eb80c20faa1f4c06107d105ee03e817a84d3017c134426d80be09b2133c05f04cd09ae02f826a827f017409f413b80ba04ea09ec05d02791036040840c88230204208409180f60242248c5d50921123e2ea848e891b1754246429580fe0a52209c08108251896307862486ab184c1aa44b78c2212da259c61109650d6e309835a86b3184c1ac43578c260d5a2fbc5d30bed122e2ea848a8c4f183c313475b8ef61d7a39ec77b0e791b463bd86d08eb31e2c3c446df8f161b7a353c78b0d4d1af63b986bc8e331e0c753464f8f06193a383c7830e311c1638387048de31c1c37846d58e0e1b52356c7070d591a5e38386968ea71d6c3ac47478eb61d1a39fc75b0e7d1cd63ad87348d571d6c35547218ed61c8232cc7970cb11bee37d87528e571bec39547518ea21d8a35fc7510d7d1d3e3b0874e8d6b1d8435a46538f0a194a384c7850e111aee3c286ba8c2f1e4c30b478d8f22185a3c4c7890c2d1dc63c786168edf1e3430b45c98ee2172232cc76f0b91006632c80188ca7194c00c464f8c9e006276bc35303ae0b641b54e0580be3812710c10300ba388273ac6111ce918a630786289b8f021c6e34dbb810e36ea211c089084502a604180a8814b020c052427580ca09d214dc087053535ee0438d7a8147020c05140a181060282053c083014d05160318144831302140c44187810a061a0c6c08503190fc603383f087e7019c1f94da5878a3692721c6430c3d1b5e36b82928dc31dac37041c181ce390a0dfc1c10c3a06fa33dc2d301d60e0c18444eb9dae145433d87830d5e0c14103436f89da13ac1b74eeb836601340994ee983ce147c1164ee78a3e08ba1fac06707e93b9630284a69dc7147c0f3850e9dc338cc37cc7510df10ece30c861d07590eae1d9861b07553b7e0ed86c88e3f1bec38f4edd8ce21a663c186989db701ec07082a7008a)) (q (ReplayFast.packedGroup 6 0x194530806314b2281402c87ad10ee43443c1ca670f0618d443c4661911621ac43a8493092e123c33085f08fbf019453080cf0182153c2e8834906420c5c5338a63070609dc3ef50e18e2638e46d58e3b001a04ea7e4cfc915a1437e1af8350a1bb0b7436450cb819a03048654eb182ca429a0d6c025003606b40984c4b80763ac40484b5396a6312c0cb8b6696a706640c98b52a1b71a2472450d980ce018c60a814b17c1435e3d28718a1ab175c31250d3883a160215fc2bf061d434616e8e30a19f027c22250cd8f82127a865c165046543260b184a6a18f0ef420650b5819a00946f9508da102297451e819514b542068408a43032e2a3a840c199032629023d5c07b01021eac526843715dd1f8e3d687108f831f8c84087c10c0a205c86380cf0182019c032908d19d242d418b9082a11b033c060806507fe0fdc5628aeb216a14cc18b908ca18f18143f58851019e03040338317060e2b741ff8d12a18b42dc57650c380ce2bb41fe8af4a183019c53983fd14d51f0685c87c09b5b005c0028daca15b019c0318a8d07fa2a1a852c067156a0ff455647c18f820d3485247c1a1661f02852c7c1215a03440668dc10a1d1f063e090a51b83178c6e047c1869a1f02840c34b210142fe020807307a61c2433350bd88fa379a840d0bd00ce420485f8d38a10303440669080a17f0ffc40b50bd81a203345799081a102143a85dc06721760ffc2028c02a177019c53583f714d12f6e0318bdaa173051c25087e2a16f0ffc2028d2e9eef3ddc04850398bce0d2c81c50ad80ce34166108d6308122c2a610c3ff07fa2c6a421c3ff1a711f8e6f190ad216e34143f187c1019a030411980cf184209f44218317194142de68290ad019a03046f1823310862ac2682d0ad1bc603340608233216e42cc06680c104662ac40678d0508ea214418b830715c942de859806700c60ffc61b814d196142ce23a87c8a15b42cc1a690aca16b11d43f150b3869a3502858c30707153dc61dc8f70a15f019c0328ac9197e0a0c66f4c9784ee09e45724c2180ca018c5668c21029a325a856c0d1019a42b4320850ea15b0344066860b0bc6143a5edcbc317b629940318c1382922a0a5edc06315522f0e5ed814d029e2f0a5edcbdb0296304a347c26d0d1e04fa855c025003604ba854c34b0465429e06680c11ad308cc1af822c9a0b1fac0ff87de9a0735a46818cfd0a7e34126b4cd691ac615046b24d698a8615246b450a5819e03340328063067a179c81c837ea147164431250a18702424a84fc385213b1c143d04fc984ee2b9a42cc3611f91210e42c87c103fe210a84dc3e10fcd426630f909789ba0f6284acaa504fe2a9a849c0cf01820c5a648c28105123242848c4d70c3d423e033806318562bb40a68ca6a11b2af413b8adca11709f413c8cc8a11309f43db508780ce01942b3508580ce2bb413c8cd0a107019c576827d1a254206032806306ea0cf283fc66b0e260ffc1f2800700e50dae0e8836aa0fb0b4471246518ca2099a83dc5cf04a541a608b810d03853b7607181d9032e12bc7858edd20d141e626b81c8a0ef08e416f82669de711e47798726a0eb1c2c38e507388ca0fd2838c55920113266651827d193141be2cd8560a0db10dc835c3c1084541a607e819702f1419e2f58638a0cb130c6f9506380ba07743415061818202fc1e08055006d05560aa8144a0bf1314285505d85ae09b2099c1ab0265416e39886fea0b30d840e28f73021637ca82bcf97209d41560328275005a03623a0c7410339414e2f48636a0a317642f84db18c9636c2827c4db0a5940562f58375202941360f28fd89f8716147e18580a097107422150498a6e14d402b8fb6a08f0a5c2c150458c32105c220504389ca12c2820c361013e0b1a81fc051015140f61d682f70b7140ee2f290398c921822709ce1300e940de04480831b3140d608f8de8a0670d9431c5031854e2dfa817c2d70e311cd66b786268b93172439a848aa05b020c015801d010a04bc0e3502b89ba1102814c7770b161d625e7cbdb179e0654595502389a6408a813c58f0c7140965eb819516453eee7dd8616a043174c81050238112021427d84cca04339642ba85f0a03f11fc24650158c8a18ea3b8c7690ee13b3e06580bf062d31262288ece97bb0224043858497a3184c3ac4b6597a240545ee819716c92f465e88c48a03b00ec0398e770ec5406e041808509b6086c0e250198cbe1dc27cecf9d0edd405e7da848a97a32f440cc8b50a02b064c0ca8b2c96d7065c5b5501385d6093413a50119d2a403e70a8e48a01b0b94804500b84a21742804c24704e9401e07a83a3061d401604084530e31400e1448cf0a0030b740ef8e3a84af09e411c82569fff03cc15980a49ffb07ac0c34ffb8bba189a7fcc0f51fef079406c4ff581ea3fce0f380d89fe311941f94fef85c60c4a7f6c2e3055e3fae124829a9a3b0e8c1ca8d1c9fd3040c0ea805d0cfa38ec72286530d8a0f8c13647958f2a1dd27f3c47f09653f961828d889fc716e432f877c9edf3dbc1f24e559caa12ca7f0c03b085202427efc4af08193f7673b808e9fb703a422487109fb3021c17680d89faf03ec0818b1e9fab045c6f9471180ba1c427e9c057006d3f4632186369f9f17b42e84fcd859e08ec14f82929f7b11747de4e31839e38c409e431981e6) (ReplayFast.packedGroup 6 0x13ac22b824102be018c1ff83fd14b229cc24a84770a2614546cf8a5c88ef14a42998a5f08ee13da294c07b010228f421b8a6c89ef019453082390cb2018c52c81dd00b238ec34286c50df613dc136862101a2033c29e85910b4e29d2275c24102be0414294847500ce29ac2048c0b10fa2f843c1806700c62f14535814d0f620774074806517da016421284eb166210dc60290050cca14cc74d8be689d7019c0318bc514d605343d881dd089a03a402c807b00763b5471586b509d6081c8508bf290fb019c535840918161ece302816509491ec6032806717da0b4416e8bf317fe1ea61c990928a530904538815e891f29941ff8bfa8483041424784570052006c1ec84250482057c270806500c600941ff83fd218629945628a830f5614a40ee8495155203b428a87a90a5a1804321812f00b2051c868887721ee21e23d4c0630f622a0a247c15f020a019c5fd8529194e1454247452982c242aa247c06715da423c8718ca68483057c08280670052006c1ec84d909aa10d485a824107fe2fec69a8c77215612bc0b0887d0a2a329a120c02900360f6426a90b5086a13645328aef152e42ac257816110fa1454554415f891e0414270806721de43d4294815f0f661ea443587df1962101428a82411aa11ece270852902be0ffc3d9415f819a03040db815f045914a6012801b0a5e136c6d0448f820a019403190ed21ea14a43d48457091e2b945458acd01de0b441fb849516061eb42999063157e382c3d7c23904ee0992294d0ef07fe019c3ef886b09c2018c6908c37080a03a4226827d05a207746a8853319ae00fc2948a07196214543d787968a530334060806700b2149c294864b02be08ac0c881b3175e01ec1538eb6a1f3039c13e82d10e321c44332800300e143de445875ea1eb019c879ca6f07fe301a876d0ed21de43c61ce9092a1db43b4877c06715e20ffc69b448f87fe123a876c61f074a424a3d9c06315622a2c28a87b1892a21c23d4c0671611123e0338db9162d04163d483ff020906b6012801b06c204a2082c105091e06b43d487b300ce34dc2028d511ea61ec2360c2d70d8143ae15d8760a1d309e47a450e7804a006c0984cbfa1ca039c0338065197e2dec01f82a70ec639dc03850e585ee09f485747b38c961ecc1ff8067212634823d9c3ff10d6357c03387730f65357e0338063186d1ece6af852119611ea60d6848f020a019c5848af100ce36e458a8b1707ee112c5818f530a662afc3d487b18a62432430f47a980ca2b3411c80631516016432586430c8e14848498ab115ca073c07682d104ee1ea413286c51c761ec43d985b10ebd1ea616881cf00b20e0c13287a91c0d1e563ca8e56a193057c012801b036a04a27a9c029003613641ec4d61830e2a6a400cadb0542200255cc5e30c0d29260678027053a0a6c55c8a45053e292256ac29b0b092ae615082a7157128164258305100106b65028105035a29c457941ad820a123c5028d6107fa11d406780c100ca018c28f85190a3a42ac0a38163158a2a0c554861f035a2a5c08190c905ae0b741688ad515d22b741588f52a1930fdc575802900360f6421287ab00ca2b1457a8533157a08e407680631506073c22580cf0182016438c87110d5e0f841038e25070209dc18b8adca183033c06083129ac32814082806714e22bb2502c48f020a11d40338a051ac2147c86090c902c642dc871c01b01ca019c0328063004a0ffc2048c2b1a7633a40e7853319a23a6c33586b51dee080a864d0ab020943060338a7107fe329a741c3ff19593586033802500360ffc69c8c0982c604ba538c16321552816012801b028e04ba247d0cd140a29c4247886987ee2c0a247c4750f8222144348a7100c62a2c5028067079636e42fb87770e5e123c249887094e30ffc502c067140a4334533cb0914c710146a84a5b86c2201a502c475140a0412503c0cd0182019c0af822d046606440d983810dca2eba502c7c100ce281c502886a940f019c03290c915da33a42048d3b0a6642143f54a0596121f7c120c5330482335a435c06700ca33ea3efc4091ac1041623a81050fbe019c5358409181642ec0328bed0a6609045f347df820a019c53584091816301c07490bb1812018c5e2806517da11d428f85190a3a2f840e7814d0a662f9c30f803f047209e474d86670cd61aec35a82590406081c14e819107020d8a3c1d0bb0cc300a400d83d8820b0ffc082424384fa1faa120c2790fd504165388661020a1f042538a6e820b0194530806314b2299406880590fbe29740e78a6f2176430422583fd01da181408283e104821964121807b010201f451e8a6d14b61314836465980ca298406780c105ba0b445338e8314c5090e0e786831c1609b2120c06514c208e42998a5e820f090c1208658820b281c0328a6100c6296450280590f5a21dc445878305ba38ec7228e39002a041408383eb0a96151c435478394ea28143c1488b8a920b7c71d8e3907d60054722486b8be219643ba47df8a3e29ba330ca650cc229740b28a6e8cc301945308a7100c6296403381f502d2433424e83fd07ee1f7c53a85490cc217b42b447df80c607d40b485190a3a42ec860861f0a66297c014801b07b203b41fb83fd089612740a38a5914ca033c012802710d60f8433087df091213046cc858510eb0ae414d486b8b1e))) (q (q (ReplayFast.packedGroup 6 0x1f3e03384eb08761f421e6c06700c6305407d8065192a047486c803d00b200a400d8b6700f603743e787d50cea023c048829d084a21f46478e9b0472199c32983cd07b232b23eac06716ce03740328c95023a436401e866900e23a6c1408c8f196614cc3e8c40519591f3e03380cd004a06440c38b52861f041412082bf00ce047486c8065192a070433386bb007a01940338c9504fa033c013840508123a0c6598533191e08e412c829d053e0a6c64d42bf820a090401e806700ca018c072814f061e0afc3e781cf183e309c202840908ea070413e8c331876199c33586bb0d6a0824031806700ca307c2998c1b04720c1412c47cf848204140a780e5007a019c0328405081211d410186b30cd201c444587cf038233dc2998cfe8f9f019c68f85331a491ed60338065210633a215fc30f057e09040728105007a019c08e80cf00ca018c3da84750f9e33a46158a69039e217426d8f73210a3e1472f47cf820a090418784050f6a1f3c03380630052006c619909709d51f3e07d8e6b21251ed61878241020a053c08e80630f6a05a41208105029e1ed420284090cb212743e787d10faa11f42ed85f11f621dda187c025032203340828241080a061c1874a618052006c26a83d894bb1354220480780b238ba187c1930322053c072806701820194031805900362d4c62c8c771822320405181cf087610dc64284eb0102112463781c105a2380a15fc241020a019c060806500c6006c30d861d057e14b4403830f0322064c2028a5d16a6316464080a3014210dc15c82c1190a31dc2758c6718a202042248c1111160b5c3cb430f848204140a782bf0c3a186c298852d09c20c3c403851301ca00f40338063080a297453080710cd61ad410181cf039a3042530c35f06c2033c0608a6094bb019c014801b216a212c2628a5d1751201e30e861b057e14b42708531048204140a7811d019a00a4012801b0116066418781bf1be613146cc840507b206640a780e500ce018c6198d4f01f6073c2148c4a861f1ed424e87cf0fa21f5423e85db09321cfc7cf42bf94d20c3c082811d00ce0afc0df8b530cb311d43e942bf8c3a186c120865908ea1fac44583a5057d0c3e120806700ca212c4038b7b08ea0c3c1218b8e861f01940338b7b0c3a033c06083a50fd60c3c13c82bb16e529a61208105029e047403181672165201e08281991096201c120814f007a11d40e780e5019e03047b587d310ba0a741af8a61861e21f44454807820a019c0318c2b168211d4403484b819a00940d78186900f033c0338063004e06643e983610536201c61182a105461874033887d1096332a15fc0cf01820afa445d0e500ce42bc13c8cca90fb006c77a484b819e03041d2830e8483019c0828aed1116212c55682410a26019c0318a87029221f2528c19901be0242425c0671612018c54380fb1096432c0338063150e0e5457c81db00ca2b241d18ae105a22984077846b1c8a1e3c03d8a9b034a2942425c067161205940318a870a3e2c2c0ee884b01f62984110835094c3059403280671592018c54380cd01823ba41158b0b0746077457082d101de113452fc7ad1c89222e033888b161129766cc83d8940f033401281a7030d222e0338241020a018c5438aed1116051c0a48137155a148c292884b14be187a425c0670a3e2c2c22685250a46019456480cf019a030402c80290036009c302884b07b2187c212839f045606440dc836114a20a6c03d804301c6024456b902f0ce1222e033824100c62a1c503888b0a3e2c2c0ee844d14b9297e1cf835094bb1e8c033810500c62a1c07d806515922bb406780591b222b8416880ef1c5d296623887c2949f191c6ba4a0780ce2bb40b2888a940b012c76e488b820a019c1208513155a21f6076806700c62a1c0e780591e22033403380250322064c6b0478383323c8a32cc01b004e3c1c12f424180ce04145768241069a019c24f8b088483019c0318a87019a030458484a70f8209048548aac8483052428a87c8820b1e0c12080670cb209043c18105109521e60338aab07ee2ab2425c06702c62bfc2018b0c82c70ff40afc3f7160d041685d815f02c60414772480187ee293a0d6c3f715bd04163c1824102be019c0828801035a212c556887d14d5212e0d683f714d221f455548018f0609040338658820b1e0c1208067020a1966576847787ee2baa1fccffd152d04163c1815f00ce04145388a6a820b057c1208105035b009400d84db1d3a42ea082c10504821e0c0fe8495035907f603183f7150906b6120878302be041450381ad0c3e42ec321864b0c06115c0e9887910ee15cc23b823510961eb406780c100b2058c3e381f703fa1f4444590cf03561d7c18a8a050f1e2a520d6c06307f206b452c8a8d02c6439c30290de87f30fe45388a68835b125422b81d3019e009c29d8a5d0cb229cc52b816321d606b4573829b1001196630e80590036009c3028a71147a196412f807b01be36c476a83511b56051c09e4a5d8036009c160825e940f1e0c0af8065158a29c45304783880a1e0a43ed0c91ec121760a68f1900e11ec615380928f070ffc120815f0812019c6978d530c0a300c0b184a4848300a400d824107b111de238885c848309040af80250036302423b452980ca03b455244f78e36103a275d093074b0e9479f4477820a) (ReplayFast.packedGroup 6 0x16141598ae28d6316e47d987668cc317c43bb877d0f021cbc32f87050b72162c1c2848b0ffe36c4424465d81da073c28980590f5a21dc09d868d21a21c4435982d1040e19742fb45218052006c1ec8425089603ec02c8aaf214a02041de85331546012400cc23900321c7c20744a780d60e2423a8871092a43321efc1ad0052006c1ec81ad057e10d427581ad086e090c035806507be01ec5238a4b07fa295c2998a4504ee1e921efc1ad086e10941c48243057e0594035810507be2a9c521844b214a03bc25381dd03aa2acc54784c52169129e0218065154a0b4402c8e2b054e14cc55143df835a10dc212838904860afc0b28147020a03ec03580cd00ca016401281cf0a42291c525844b01da11d416884a707be12541018a5503224204319c4c5031114860e78147020a010c06f84750f05129e0e780eb0e2106b612184a700d606b41c482bf02ca21e407581cf028e0414066802507ee11d429082030322064c0c38a988a43016478743df8d661abc346871907be04ea253c24307120afc0b2814700d6041443c81cf2182424c29d829d07020af440080430332037c358446b891217421c4c06b07fe0e221fcc19903262d5a1c4c10500d60474031838907f205a423583df0f8d11ae1c48105023a018c1fc816915620afc3d181cf01f6016423580ed1c5d11ae0328acd05a20b7457287a915f50fe61c482bf00d604141fb844b1606129c23583f901f60164717807b0102294c58784370cc111ae06780ef08d50fe603583f7160614847a981d5153e281c1fc452188ea20a2253c065159a033c168846b9b222b92234c7530e050e260358869020a05245588147057e0334060802900360e241168233214e0e9c84c4389820a0afc0a48ab11ea60e241d3839f0c3d0e267a9806b020a051c0a48ab1019a0304115838907f301ac2258065159a041407d82bf0c3e13ac2908ae5162a0b4407781dd092a297a1c4c44b00ca2b3406780270372069c1b08a53153e0a6c03d804301c62b6416b823f1fd10afe08282bf07120fe40a58af087f30e240318c2c871301ac031838907fe2a0a1c4c105023a0afc5ed814700d6052c410849515e6147c85c84a6857f01ac082824307ee430c57582bf009214cc55e42bf8c6610942358243020a018c54180fb00d6112c1fb8aeb0712077424a846915ba0fe43458673057e430c0328ac5019e030402c8533157a08e432983bd15de10d421b8f55149a038c74780928c67090c03583f70cc22baa235c24300d60fdc57587ab084a1982234c0631506019456282d101de1f8a1c4c2bf048601ac1fe90ef00ca2b14033806315e6147c23a87c1110a0cf41b2838887f30afc121806b07fa43bc0828063150603ec0328ac500ce3da457481c115e6147c23a87c1110a0e263ca88870c6a18cc57b85490ad2220a15fc24300d6112c08280631506047402c816715521e8c07684751e1a018c54181cf00ca2b1402c80250d6638ec10182dd0322064c1fc8ae884af00a400d843b07b1090e1ff806a84830ef420741c183ba125409d406b80ce090403590b70482019c03581c1081234ea0e0c10500c6019c0358c2b0482052c0328ce901d207043328e9b0a6633420e0c06b0482041403180671856052c07d82bf04ae070428f8d3903ba436a0e0c24100d6019c08280631856052c074806519d201641218d3903ba11341c48d130f6a0b440e090d70cc90e2603582bf0712033c0608f2e8713018c032833c848701ac15f80630ad6019427087c108ea2214121838906ca0cf21c4c0671a2607d4694839710a20e2472e85f684870904033806b08ea01941218ce884af019c69b806b857e019c3e8806b1a4201ac3d981050482019c0738d5f0296095c435827d05a214cc7a48cd684af019c3ef406b8f66041412082bf0fa200f4033806302ca1fac299888b08d2052c0358c27183621f461882571682298c23581a501fa304212bc06300ce01940a58c1f02ca00f4060805900f60a9c37181911dd2095c61c86bd089a4002371c23905a23b1442e446b80c6019c0328c1f05a2059402c8a63034a1b8c608869f00fa075c2358ed494c70334060801b045608b405085231b611b8e031806700ca307c16880d1019e01640138191034a304403e81d702ee05e461184ab20da0a6c61a829d08921b8c1c087ce90fb018c0338065183e14cc60d823905a2059406680c1072a08ac0c882650d8619cc42e87cf16812176153808e88d3090408282bf0fa2019c3d987eb0a66222c0b2803d00c603a403886650d1211a48448c2701f63da468e90cb0a3e348c3e1c1dd1c9111a603387eb0a661f4401e806500c6307c66f80fb00c6019c0328c1f01d205943d18059111601c4332868910ba33d416981db0e3211a422487c3197e10dc67c485d80c6019c0328c1f072a432c28f8e4903ba33f23f5c1650fa21fac0a587a310ba0e54865851f0812052c033806500b233fc6928d6305a203a40e081dd1e8921763f5806700ca102467f8d251a960b44074827d1dbd1fae0338063081230ea3d9c24100ce1f541208067057e1ecc53147e5860a0e2a3eac4050812354a3e8c3a321251f3e06680c102ca432c11583cd8a461494187c1b90c3d0afe120810500ce019415f8ca7192a0c3c64f83cd21821f3c15e8c8f04f2030400d80a309d61f9426d846f0fd5)) (q (ReplayFast.packedGroup 6 0x4440c445218af61482524c57b0a6929162ee90a28a4317942b0450d8a1a1482521c30d059529060698232947f370c2fb4a0b8b6a0e2a504c5db1381281e067803693ef0f5c12e853a9267174c2ea89b492630d6c4bd488b8b223fea443c3d70889221602e8e30910715b42c88388902f183c3ac87771cad006600c881690fb0b8c18b487983fe223243bc5e30c7521d60f0823090e339b4313486d8c1e175c7c6486b9cb217da434c4e7071121762ed8f8c90a303a4779484b89b64162340c1d70d012126074907e9053324464c482180be40023c4c1dd0f11202e16c8ea48caf03a432b47b1808a1ec2403c4d5209520060718f0a8fff0b9c7fc47f381c63cf2148c2d905211fae22887908f170b6c3c54121829e04823c2c03b0f090afe22482be82a307b40a847e783da18ca3f1c04314a11f7e26e90ce8fa70ba46c8415583c6055209cc05d02711d8e06e87628f4719143d144eb83da13aa3e8c2ed1b751f3e3208ab88f9319046e947c785d635ea3e0c5490ca11ede23387b585de03623d9c7790be11eb6110904e8f5715ec30483270ac51ea66bb82aa8f4f177c31247a386ea419a33fc67f000200447b7479588461612134cdad04d11e0e0a690dc8e23039c32846e39c2a01ca35ec29f0cf519466d686508d7308fc82e46b18c8618ea34ac05302610fe61fc8b6b189d198607a852e8cbb0ffc3ea45298a5219662b68575126114a6499857113ed14362868db88a432c5c286c3ff0fbd090e01d824289d7046483243dd84720b74132438d81c6113c71543898bae37ec31242bf8776109c20642578aa241ca121c0dd1fba01c2104c119098e37ca0b1cf5b06fd054622f84c50a19041620d858081a308641af8645075d01ae17282748093014405040298772112c21780471ece38ac33a81371c720f9200dc22d1b6208aa00cc06b0032006c1ff80631515006e0318019057e01ac0a8801b07fe29e46cf90ac803701ac1ff801900d600a400d804907b20342024c1050032018c0b18a3f033207d40248151023a19640fec4dd0391058e00c80631412282c0a882bf00d6034412b83fd215a11d430284eb110a2a042fb87770b6a1d62024c01900d601241e583fb03f9012615f81511d62018c00c806b07fe29e40248a8480b31c1c20740498032018c0328a7d057e01ac082844b215a11d4076853314f6012411c90f115020b440b18a3f1096016453b836103261f4a0b1c475020a06641538a5b0cb101660b180c100c6016400d884b014a028453b8437037203f45448a79077a073470e4163819e018c013807f00f629fc43a8a3e82a300641218063215a01ac06881510a6629ea0a8c0630032090c15f806b01a23d4c8568605020a058c1c68a8101de0ff4225806514fa0164024823904ee1edc3f987a50fce0b441f083dd0bb641f413385f10d861dd43bf86530e721a54080815103a6126a0b1d0ad1ea6144c03180290036059453c83d90a66109453d816309d62a020b1c06300ca29f411c814705a209dc0b1806300ca29f413b8239009203b4060801b0ce21abc35c8a5104b228fc14e83050142064410441639c3e426c13340d187fe07f200cc06b07fe00640688389057e01ac0b184a4894f069405141638c0a058a1efc47b091506b623f848a8033034408281ad0292296408281ad0292034423a87c91ea61e8c07681cf00d60ff41ff82bf019e019421284a707be295c5688437162614845738019074a012472f8ac08a43052416886bc803301ac1de83ff07fa019456881050292073c0768475094e295c06887a3089603ec15f80cf00b22b9c1d28e5f00322b02253c0430f050f7e1c482bf0c0a034425241ad80d60ffc0688389057e06b41ef8ee521490f7e06680c10052006c11690a707be42620d6c1ad00d60ff41ff80d107120afc0828f53094e14942908a5714c608843e745218a66181422580cd0182019430f838d073e08ac3e78361034e291c5228a4b14922904024823901de0b443d38fe8894f0ffc78090a4835b01ac0688389020a06b415f43df874e432a1c6c3a506a106b60218f0107fe00a404581ad00360f6421a838d084a038c03d83fd0896033c06680c100ca016401390a515a2149428f8d7518420e7c0ee822b03220d84048829b0ce240bc56d438d8952181430190a5214e187a0d6c02900360f6406680c1071a366426e84a9045a181485240d18712041415f80290036059412181ad01a2022c1ef8f5314c20f6485a84dd210219621efc3df035a0344045838d8052006c22083d881a301ac08282bf0712090c0d683df0896059403284a70a522b2c52384750102095c06884eb158503460328165154a073c0a380fb004a034409d87110d1a0b4c3598ac7040606440c98ffd1521034612b806502ca2a940a380d1019e033424a8acf0a420b4c16a8ac715a618d4287851d0c3e0e341bf4521839e1ac2253c10500d60afc1c48243035a0f7c0b28521035a00a400d8389094e0f64082806b04860f7c7a98441093a0ff4225814701f6197424a86610d7a020403e8b11153a1474425861e8d7b03b40e7844b0d6303ec403466180d6041407d8389028e090c0d683df08960ff4253849d0052006c1ec865d0926125c7a983cb00b20b7416882df0cc21a4c09c466180d60f74212844107fa112c38f866110da1ac42c5880b081e) (ReplayFast.packedGroup 6 0xf3c48a4d078c2625ea4efc6110c26277a663c36918113316683903119892dce05f80c916e52e1e6f981c4956302245584b7596ea34245c982a319992dd65ba829f054e2e1a5bacb750542331a77ac36906ad2ba60c18ae89de70b8c17485829dcb0b8c14d4edf83d20512736c5371cda3b7602b8534994314546504801808e200264fc24b193d3b4e0f58df2978f00c47bf4ab1878200da40bc5d3102d29be5588be314de05345e34c17801a1c62558cab11516053c60b4ab18292052c55843c98792108a746ce8d06853b165788d1504fa33b275bc2f104e93ac61b483869a9b10842c04d27996a35341c18d269d4b06042654ea38b962b8a74ec5ed1cb2174274dc03d00e538c67188abd211632f2747c3431d0704542e84e7d818a030c1bf4e6d8b0a1a1c29b4e59863a39b2718ce591c61033e06785829cdb0c7c01b4e6b85e609d264dc5d71935397e02f90f89cbb0da46eb8e6d06b1396614182771589346657a8d1904fa33c272ac48109da379a467c5cf067d21c61b4887106b1233645684ed11550d561b483549193053c56e48c7918e233427688c89197233c27188ca9c6333748458adc8cff018433f4e1d80aa04ba70ac5e71b41384626d8a609c071cbc3ac848b0b1227626e1c10d021e17426dcc0c701aa08ca6d6c1190ba1368618f833e8417085c1054a099b4233741408adc8887137422145b989ae1322237c34d067d033e237853704b614d402b8585078216e4230808906c2282426b8dad0c3e193406784d70bca167484385d1006e04348348117038e132c0f38f80819f16e42c2846f0a6a14dc02b825b1412135c1e08dad08c202242d380cf01a600dc0c18e1094130f04230808906c2108c83684dd20820ba418b80c101ea00dc42c810b038911be6dc856b0b720d842998e031492193430f84d709ba163c5048dc308de0d943af8d7a94130bdc5048d7a9c07161423085a70b720ba417a8e029c23143c2654e03a08214cc2374d1b86d2222a237cdc308de2ffc4ba891d136226944cb8369060e0f3c68d446f930e25f4237897e9b8727346ddc99d08de26aa2dcc5851b7641242c284611b7236ec12e825b0b1e15ac70185b890973e5c06c8095109516e61b084db14c216e44d48471133516e600c84db01120d842fb85b905ee0b1c04a80d91b8610840c084fd006e2ba624384ca8b7316e44c6897f0b122ba2504ce110b7217c472b8a088b731df43c0865f0e0a16e42c4838513560da44b64dc39c220c1c48c891b1b86248a708c98d1bda0e22701c36109b629842ce857c9bf70da44874ded930a13b44c14dd38b1217ca6e6c3511805280e2f88e571405370e27683889b77027c820841d05d20c5c061821f109536e61b082c9058602547144dad88c202242e58487006e033c84385a69b4309fc1448ac49b3f16248104d7b935211cc4e54d71854e090a6b1cd150b6235126b0c5270a6213fc7cb4d5f8bb617ca628cc510f0d35462ef8d3b0c49353e2ef84ed09023954312434f8c8e12741a74d4b8bbe37d24ffc47f13fd21762e9885c9a7736dc24d4d398b8e12ca697c6df0df934a673184789a471c1c3384b0b961603623b2c3db0ac11cd639a87649a3b177c24084ed1caa375a67ec34d0c11231e27284e7118d2b5e3ac83650ece2b5c3e44cf985de1f2267bc6410f92119c43b4cf580423c4a665c45f0a1132fe0338ed29963138c28b4cad9eb20fd2653c1c31ec6071264fc53500ae097a64dc5f51ae2189a64cc65f0e0132562f486389923163c1b287c8991f052428b486d8ba621b2640c3030b713166182877098a3373c2594c4f89ce2912625cc1f00a2071a61cc3cf153530d61a6860c986714d41e581ac97cf2f9c2674c31860a16e2615c031006a12224accc2b12b20c1c4854c2b860a0c0c4964c27818e143a611c3cf1b7d30860ff838a983f070c0e380f10149306e010803507b130562df8a9a982315f429a488787aa14ea04ec4dd013a221a154c303055130261808384980b020c04484408acb0fb42b24c03828a0cf25ffc47317e711d44c74bed88be11845474be788be143a5edcbdb138e138c4e04bdb89ce13944dc4bc59346138c4d04bc18ae615d4489486b8ba621aa5d4c4671b2d2e660428083038d2e3e0408fda96f70b748744b73846607125b5c1c3038e03c41194b678b1e14825abc0d70a112d060918e1104052c462b985f6961f15ec3064b0b843a0ec257cd09f0c4d1e9e27687a695d713b486a4ae99fc6395a571c5670ac62b6e23283ec95b305c425b4a77890229da557c611155d2b5e2c785b8951f19045474ad3809a0282567c5cb159d2b462e98f8c940717642ed8a02959f09c42b445f38ba617ca565cda50ac92b1e2f385d093ff12044ff4ab989ba37b2559c5d50eb12abe23f8a9a955703c40504aa7823e22d2552c495166d2a8e2738624953f034c1154a9b8baa405a54ac7370d2e054a548c1fb03ee22ba547c5e30c6d2a2602780a8950b0f242e84433811a10ca541c04f01452a0624f8cec94ff3a8c3d04a7d9b9a3e0a53dcb990b6e2f0253cc5e50ad129de27684b094eb177c2768d7294e30d747e24a6d8c8221da176c2ed14d307ac1bf446988d20e2a531c033004604ba530c6470c3d297e17b838a94b739f42fa420b8416036252cc6450c6d29562f4856894a315b48284a4d83d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc16c8e3aa2870564595511388961124226844f16622ccc59b8b3b01123ef47b191131651450613c8b2b06562c927e9ce991fa544fe8928b2aa27b04440a24e179c2e081a89dc5b1165144e651e9127050600fc894513786ba0b2289ac39316552a966ce8aa4a2673994898c3a3165544be2d88b3aa25b147c250512b8b6e2ca2894c0e900e9449e1ff8a3ca24b0cac58e512386562caa890c1410681447e1938b2aa23b03bc16f827d0f830ffc3e04ac18a82384c560511b8a7a0b447098ec9089644666d28b309c2700040078e12a22f369459951158102112476451138aa244462db8b38a21f404c593415d9656057459a454f8a9e174284ac361012a072280ec3f707fe2c0a5e7cb63179d391e0728e469e9b227446b811f12913a9626b8ea49a33137421e4cd5885e109c5994cbb829a04f25bec4651fb6157c01a83f496ef037480e4131809a04c257ac05502612b0616f82811d912aee0ea8dab0d3e1ad409d8f4d02f1295e809900d0591292e00a83e484f709ec66a8cf104f22bd213dca4b050209ec55e4a4b997a0a1c5624a4794ae2aec525827f148d2aee140828916ed295e5cb8b7d14ad28265048d18905320a484a8ab4954f2a9c4784ab7822e061a142cac1050a32ec55b8ac1050a32ec55d4ac39b863872142cac1050a0a1c13d8ac2956f09fc55b42ad8b1a0ab267ec5e719f944360ff84690a2d442e1a6833c82bf0ffc0af5025893a141a21ac43509724302740c0551d013f961b490f697ab11fc08f848c87f30fe45ea4fb589b6390a5b9c4e12029186e30c861b16e531066f485d51f692f5e2c58fe48fab15ac20087d4979740945e54b5d96ba31040cb8bd699770a04144828719752f4e24084b296bf065c5af4b5396a62f4a884c5cd0acd441e28784d3099d44160ca8202a1df17a48775103862e0b12857c033090a3dec85784c896170d8458544f9882a13e42645101a026160a87fc475132543f62628d9696173e7c58550fb81ea0b2a468c0e91091232e1248fe8918f231c46588d0a1f316642c150f78c26362287ac33f068607bc7478144a0670e142c79032a1e317441988568a1df16642b050ed8b321e8a3d5c6410f561f227e4c58f0f453d8e2338f6299c716645474ccf88ce117c2c04cc38bd216642b14ac199863f245604cc3998609f413c8cce9987330c1418ce2987f07540ec8c3e950f016c02e8061150d081628a8204a1d7016c07382cf1da9435627290d49a77177c69d8dd6968303ec0e78b40a1cf134c26d8188a1cb187416350758776103c83a83d29b9736fc23e8dca988f17544544b63a1ca311c5b150e583322d8a5a5c19903262d2a467c5cb119d1f0622c87c097c70e8c7144be181ba01d21bcc64506f218ea5e9cbd316612f365e68b2497b3159c2d34bd5966a2f540ca8be297a72f840ca8bd2979b2f340ca8bd896c72d8c0c98b4e988f065c6234b7d84fa2df285ac03f2169438e1448076a1c300fc03950df84ea0cb412750db8076023a86ccdc30251435e0818178a1a3051c0a250cf86be0712866d00b0535432e22f84c520d543260f58f64a1870ffc60550c188be41aa85dc4ab031142e68058dc6a16b0a0c03850b3807601ca857c1ed030d42b603f807d169942ae5948b230dae2c9a734c1cf215639a472450ab82922caa854c195008a0242853c3611c2142963238530a14715ec29b4b6b96d6078c0e14edf82223b7a84fc88b060e427a850c2e91d7a362a2cbc45b0b2d426e26984fb09952a5654a84908d2f1a5c39b509988be108a81ec3650ece40f2278c4f11da9425e2c7875ea11f0844845c3730755422621084c8a10f0d2410c83aa9fd3015c5584fa38f323e8a7cdcfe91f351c461688710a10b07840c3430f83760c3a70dc1e51c353ad602d8eb48faf021c04182c50fad420e2ac83eea10305e47978072a0ff0c8c1968caca0fb11441de83e4a0d303f40e68178a0cb04443f34efb83ba3bea82ec0e700e941661af9090a0a31c2c1e9504b889638ba818d09d1d61120e07d8483093540be2e98bd09ceb05cc73a501788fa1262725c0e50402392c03950018296052455a4ff9892a1dea7f4cfb30eed3f7603380651e213f6e2af8e6a9017075c4054443813e110a3d6c64b0f591ec607087b090ef190443b4ae989ae2ba27e5c60f13bd055608481549ee7179c323834d1ee500a602e80289d270b847494e2f80ba38ba7d8c35f1f953aa60e88ea89edf017487047ab8bca1eaa424c405008201ca3bdc14d10920ffc6d5877b002a000c7b74f9f861a0c2c06c4f618c86134c7b0412b80aa36f40954f8d83ee375243bc5e30c6e0bd443b4f859b7a38722d2c5e90b4a18e27bfc48102e612ca7b9c49d0c153dae02a83d89ba71404296456d8ada374a6eac47f023e12346ea819a9ec70ba47fa437986f20ddc06c4f6189f614b27adc1fb0a2d30b65fe8af1029630b2521c09514853d4e2c187c70ad11b9668a8cd3173e1b946764f499de60c4a5b9c08501062dca7a2c0850112133a79fc5cb0b9a046a5c3cab1099d085e0618217170d3cf61b4896a940f032c5034f2f8d36199a791c55d0ba13c4e1af82211ee514ae270852a9e2317b42b34f0f9f3207940f581c49e1b096c29b4a41818a2902785c1e11be5304e0e481c5021639825e1c32f0ba12aa65e18aa918262992684c9171226) (ReplayFast.packedGroup 6 0x16be1f48b1d004e2c940f781f101aa034c29e85430b4e2ce4536857c8aaf0fdc79543e98896009c59281cb07d22c840768557092a2cdc0f981ed165a2c7c7eb82dd00fa38bc0a68a3c8aaf0fa4590844b01da0fae3bd8a3c87d3112c0138b2503c2079c0f28a3d163e2cdc59680e9092a1e3a1b5c3c504ad0a960f281ef1642053458e41a19e062cba09ec027164a072c0f881f303ce2c745968783164104ee0738a3c819b039c85a4027a246009a036c55904e9009e0368b3b163a28f433f8027019901b658e80d300da39047ed8b31147a05345908b2b03c2079c0f28b1f1fae2cdc596813b1df501b60368027163901b6123824d164e01b40618b2103c2079458f8b2d16560d4c5f18b2716462ca4162829f120104ee34586931c6e1c5c09d8237048e09345918b2705220a7414f9007165104ee13a8fdb0a7a154c5988b3908ae100460b40cd9642079459681e7166e078458f80cd1c822cec710845b05c21a446be86f901ce32ea066cb2103ca2cb40f08b1f00da035406980cd019228445098247049a2c8c59383531136082c10888d5124a068435686ab0c2e1c0c152890114be0b12013ca3d00da03940a6813d16763904123824d16462c9c01f80710cca19b434486e7004e2cb41b586bd1109009e0e581eb004e3f5c09d413d947a053407281cb158204f40008003007e38bc59182d505b62ca47f68b26827b053403680e5039604f4038800d201d04f633f805b00da072c0728e531c462c7c17081eb165901b689f80d3147a01b433f814d00de2cec5908e3303c2079c12390091fae2cdc7ed853d16623bec24a84570d261c5c1f4406d8396034c51e806d2012404c5918e33164e450459d807f05b62c7459583270b5e2c848a880e903c23f5c717406d9b1e2ce451e853d0aa615642ab8b3b166211640368b1d03c62c840728f71165e0334064827122820cd40a18fd3164501b66c78b390aa62cec2ac8b3108b228f40368b3703e6079c2d78b2080db2cc424a8b3b0a7a072c09e86930e2e305c1f5806d0022005471782e122d5363e51e80c301a60a245958b2906560c9c58e836b1b1e2c82720c0d304ea154c59c8fdb166214f40e58a3d0802390459b845722462c7424a914d182d39060f881f303ce2c741b58b209c672c8c1438283110b2ce44428b288cff2cd40a3867f16723c0459546c787e62cc233fcb2b15821b1c592867f22492b0622c8455222e2cc2363c54105020b7c0e586c7163a078c59080e508122b02363c2df0396053459081e103ce079458f8b37165a01f41358dfd0d8e039c7488cbb9d262ca233fc14d164219fc5954c17892a0fa2552c80b164d19fe0698d91227516be1b58b39147a039459680d50b5e2c8c1418b291656221459d867f1662156483f48858186034c2a98f37062e404c89b467f83960b8422c867f092a2cdc0f68b1f1fae01f4717467f9ede221403f867b80222c9c1f5853d202516be1b58b39147a0394069907120122cc429e8553167611647b8916486d728f40728b2d0b5e2cec1b5867b050e2c8c80691710a7a2cc4200867f166e07b458f8e410d2636ac38b866b00e6001c3b5467b8b5e2cec51e80e5039619ec591803f1ca601c458f866503da1a2459b8cbb092a2df4598467b8b5e2cec51e80e5165a45c459884010cfe01dc59b866503da1a247208b1e86d716bc59d8a3d01ca2cb40e580d501a62ca4169838305123b8471986210df21b9c1b5867b053a1f1c2d38b270abe0d4c59890ab163e19fc0f68b368b5f16bc51e80e5229e2c7c0f68b3708b62a940e580cd0192016c8b9828716462cac123832d0646174408c8fd3165e3a548088c170cc945ce5968b3701ca072c71986f91d253b86072838305123b841b6517181a6157c804467f81ca072c06180d30802125422b867f05a60b645948b2722df0abc189514f954a28f48a78b3108b235f28a7caa5147a35f422a8b33078a03541f64d7d820601f40e58d7c954b035406180cd147a02bc16d82e105aa2c9c5968b29209a07bc0f58b21163a2c7c0a68fed164600fc1438e528f2f03a475a4027849a2c9c1238b23005a009c8a7855f0f2e2a94598514f849a2c9c1238b23006a00b401390731662125459b8b3508ce367431a914f1dc603da8b6c55f20e545ae88f8b2c84d31004140854304d145a60a38e49166a073c0b28b20a2cf117c59b51658a662cba8b1d00d22822c8a8b0c0f50ded457e22483bb081d45762bf8b26a2b7003472445af8b5e2ca28acc1db00ba1a3c71d8e450d8a004c136468f801a003c3475153a2b22c723cbca3d0abe2cc42a98b3901b600fc200828700ea199472787971f9a2ca23cbc7970896113c598855f16751e5e07a8b2101b61a24386853d00fe454c598876b002a1e5c05b82d9165a0cdc58e814d1c913a0e0898e828f2f016c3cb8719163a07448acc3371659454e01f855916721024894853d0cca387c8a98b250abe156459d91578b5a2ce28a9c23b05ae09e4133514fa2a2036c51e80f51642453c59280c522ae2cc48a98274a2af03d45908a3d029a073c03f805b01b60ffc3bd849521c22cdc33286690e32451416d8b2d22ab3be459d5153806a031c1fa51518892112c5998fbd1661453e0a682d721d1441e0f986350afe441c288514d8e2636ac09e514b964e45261578310a28f07441698718a28b)) (q (ReplayFast.packedGroup 6 0x76c342871f01ae05dc59b806b163e35f45988b350a3e0ce46cb8b3309561faa33dc06b163e0464019801f004a00ac0188e9d04e916be23386351dc50ce622f90fc82ef05dc59285af00d62c7c08c8117067217422d7cb2d1afa2cc407c80bb163a3bec34987170d1a05dc59281dd092a017405788851c8a451433d41779afa2cc40bb8b3b0a9202ec58e81dd092a02bc07c88850d1e391222cd159165a2cac1c98e6482ef02ec58e81dd1afa2cc424a80af01f22214722810780fe0204593857f166501ae6be8b31089601f40358b2501762c740ea8107165204ec0bb853d015e37f4148c27d1479041e0838b3b01762c740ea807d1afa2cc405780f9004a00ac01382e9110a0a4406c80f5147a2c840a6904a8523041c59d80bb163a075403e8d7d16620174057844708c2119c3428b33166e1c5c1de8495224e0f920bbcd7d1662112c5948177165a04ec0838b3b01762c740ea807d1afa2cc405780f91c8a12540becef9166d05de0be813b020e2cec0358b2501762c740ea807d1afa2cc402e80af004a00ac01389010cfa1a0c3c781770e361be424a8b27166e2cd43c880d90afe2ccc1de841309561b6428486210a3e0db41c18b2082fb04ec0838b3b00d62c9405d8b1d03aa35f459880af01f2009c06b82f505de2cb45938353052205dc0be845709562cdc2d0851082373ae459941079afa2cc422c806b164a152405d8171163a075403e805d015e03e45088a13063e046c23d88850d061a147178e451bfa382c38b84970b6209b400b8239020e0f9c366806f07fa0a32035c0310b5e2df409d806b16512df64808b7d05d60bc41728b27165a05dc5944b7d8b5e2df2480cd7d08962cc22d7d11f110a16bc59c85531afa2cc459d8459017605c479f8b1d03aa01f405780f91c5e051c59a831f1e020d020bbcd7d166202ec58e807d03aa03e40578e45166a125459b8e2f028e017434186f90cfa1a6c0bb83531dae064475483811dce2c822d7cb2d1afa2cc422580bb1afa05c42b58e33110a14f458e81d500fa2cc402e80af01f200cc00f80250056009c34186851daa1be438b8dab1df62cdc23383fd07ce0ef459985af0c4224042884e339e7e1582710c0c707d9386e2d891549b1f05345904d7d9e4a118c59b80bb163a111c0ee888501f202bc22e8b3301022cd4717814708ca2cec59585ad1e022ce265dd08316712f8e3508074978709f434086a1800a0992148c6a10df21b7434e86c5047e0a4413283011dad2b3e599853d1f791e46223846508ce11845988b37166612bc3c84ac1850228f232ac62f0ba102ee32a8b2a815f2b0459d8acf166202bc05d80f9004e0c7c5e1853d0aa616642cd8f23167204542438b1d0a222cdc77d86930e2e0ff460b4bc3815e0b345bec03104e92b061708ac116592b3e057916b015e00cc170916d16752b0688f80ae8f131e2458e4aa59e062cc2057cb2505a22ca4013802b059a2a9451e82dd165a00943ff8b2101b20b5c59382df167602ec05780330062371c1868f99063e18d452f8599166e04548398b1d1ff22cc2552cb2505a22ca416e8b2d05be2cec05782cd01f2009c2338b37154a386c1bf831f16420e041c985151d1e0cec7348b1c954b0b7c2cf8b3a94bf18c42e84a5783be0ca4596492583ba07640e98b1d163e2c84088802722860512480c4871d39235601a83f0913707740ef91528f070c745678fce8deb0ba406c831708ce405200ac1db00ba22140a686f50f061994334870d0d12392400680150dc62cec5be8b3108961dac8a2853d221d1e0e4428849165e3a6403983ff08122cc459c855907e11bd60ed805d110a00040038003007e392459186930d1a403438b853d0ed62cc42af8b3b0dc7113c1708e3a82b32cb40ed8b1d03ae2c7c08881d11642009c0ac81448d0309f482e4655863e04545e143e987d2077c0e98b2d164244d479943e987fe221422c806105b601fc76a87190d0a36ac332871707d219542a48b25201a2c8c01f807522c62c7424a8a4b1df5195603f82db08b20fa403088850d06382c342871707fe195460b8b1d22c61e2c59243e980c2221434287170e3219941ff80270a7a1dac60b8007163a01cc0a38145063e04547e742a585b60a4a09ec53d027a2c9417283170626072e1ae8a56827b28f429e844b110a018401385491676119c1748d8b1df21884596813d1d9603645938085047e1a0458f413d85ba018c58e81db16561f4c8498b21070205341b686f51d221a348ad8ed480bf382c35c4027947a009c1f48b3101aa10140d04027804e112459983e92231009e51e889b16422214013807d0002003458f81e903d62c74596814d0dc63da2013c89b164222143c18027164a072c5088a1300be2ce4140813d1d922cdc16e82d10a2a2cb415280770cd61ad410385b31b1119fe395847880bf0fa4598805f167615445958e351669017e44283e91662009c592805f0396035433f82df1c7619a442481a0913722143c18027164a072c0f181e103ca28f458e8b1f1fae2cb403e82dd1d9238bc13e8b2b0cfe2ca43e98b3a910b03a451e47838a7a0fa459880d507e51af68288e3a8b5f15fc55243e9804e2c941f48b1d03de2cb416e81cb03d22c7c03e81e3164203b402f8a3d07fe112c71d8e390d7a15242d78b3a8d7b19441f3827905020ee459191651671) (ReplayFast.packedGroup 6 0x11742328b23166e2ccc59d8239010241dc16f8e0b0616389208dcb2b110a2ca40348067017a05dc59c8a3d00b6009c593807f05ae1b043628e0b027a046c06c844708c61a0c59b830b94ae418c58e411b8112046c3f8413d964e01fc4428a3d00b60ba41738b3b165a0564371411b8aa2161a083c6cd165101a60838b31017a009c08d8b3300d22c9c0438ecb1d8e2c941f48063163a28f409e865705ba100209ec1cf03b604f2034cb31017a28f408d8b331d721c5470580690d722c92034c28f0236041c0bb8b39004e01a42c3411b9662112c51e8885020e016c01380891d8e2c9418583e9164e0c5c7148b2b05ce2cec596815902350fa601390931d950c2e083802701123b1c5928b31017a0c2c59d915d089628f4442805b16560e4c5968159228a1b1435c430b889628f4442805b05be0c2c13c8b2316560e8c1c98b21165a07443668b2702374514362878a820f2cc406b83171d82111c05e8a3d020e2c948988b2101ca0fa459d846708c2046c59b8b331c7202044108401a26a2cb21f4ca3d05be0c2c13c8b2316560abc1c98b2702b20fa432b8690861728f444287c0823728f4230811a820f035c51e9133020d0b8e1ff91288397101466a83bb2252016602c8664827b1be459640bd817a38a459d81cb164a1524598853d1f7a2ccc51e813d1bf22cba09ec4550082101466a9074817b072c592853d017a3cdc1898b3b05c615245988fbd0b0902f60bb81cb164a0c2c14e853d167228f42be80bd166215241ff813d16760a1c59182af226a29b46c583f588c21612143c279047200fc894826984b21afc33640bd8a7a072c59280271f7a09a423180bd08ca2cea05ecb37166611240408885070228f402d82df226a2cb431181df017909a603380d9005e0fd20e5c53d20262c9c0e58b3b0e262cc451e83e9027a2cda0e5c2e51e6e072c18b4177947a2f74134853d050e1c445928177201a2214591803f0e262cc429f8401167601d423084670cca2ccc59b870d20fa2cac24a91248e270b941758a3c8e2309a45ee80270a82150c59d8b3105d232fa134ca3d04d2019459282810fde09a42b58fdc8abb093c13a426984d216b459d426997ba28f401382e901b22214223846508c22cc45998eb90e2a382c2ae8287189200fc591900d04d22c92143ca3d05020a1c592900d164515765ee8a3d08c22ccc2328b311d721c5c33787151c16119c59b8447081222141748269164a1574388912300e62c745958d911b1d1c4651e80170006010401f8b2f1646091c7e983350f1109a61348a3c8df30e5c59046d996522c8c366c2e322dd1a4e16a8e3a854b0c4c14e82a48d23459c5994685898a37ca33dc44b07ee3bb2131cb31164a0b440308885088e16c459d846108ce2ccc59b8081224e249434187191c1619941314459967611845998467166e02040308885088e091c1268b23164e0b3c44d86830dba3f32175c2eb08ca2cec8ab83eb91aa01b2175c13f004e4152148c02708c60a44172813f20a90a462318b2907ea00d4735912e82ef009c763813f81ea041e590801596560cac193832d06462c7400a8b2c81770b4433486c5178502be13e82d1027614f488a911b166502b659c8551167501ae0a28b1c80d30bcc2a9905480bf0efc12b402583a6401200bcd7d1662112c00b80691641005e6be8b3105d62c94893802b004a017c59d8177166e3d8c594806b147a1c4429e80bb163a02bc02e8017110a041c77f81db1df22cb2035c05f16760bac5928177166e0094015806916423d8c51e827d165101a644280171afa2cc405d83eb1639017e44280171afa2cc405d8b1d00be0fac590405f80be16c4594801701762c741758b25110a02bc6be8b310a92116202fc01705d62c946be8b3101762c74057805f00d22cec2a49159165a0b9c89d405f802e0bac5928d7d166202ec58e80f9015a04ec59482e905c604fc59d8b270d22152402f4069802e02ec58e80af01f20bd41778b2d164e076c7684017910a35f459880bb163a2cd41758b2502ee2cdc0358b1f01f200940158017039e076c5908b2d0a3e16bc51e833916762ccc2a483bd00d244743b58b290e263fd41cb8dab1b7245a459540698a3e031406b8ee31b2e0ddc0c18874802f35f459880bb163a0bac592805d015e03e41488b3b020e38ec33e8e2f0cd21b1400b83e107c601a4131cbe3147901a61758b2501762c7402e80f904c6194c0348a3c802f02ec58e80af01f238bc02e8e3b0d8a38e41758b251afa2cc46fe826d002e0f9c0378a3c85230a441758b251afa2cc405d8b1d00ba02bc2a4867b1c7638e4362826d002e449c1f3467b9afa2cc41758b250a92163c0bb8b3700d62c7c012802b004e02044168b3308be131406c8a550db10a461758b2502ee2cdc0358b1f1afa2cc401380d7052201fc0408b2716660bbc2628b3b0a22152452a882c852319ec59482eb164a02ec58e805d015e38ec36285b116760bbc59382911c0919ee1758b251afa2cc405d8b1d00ba02bc17482e316762c9c2a4807f06db381c35c42eb82ee2cdc33d82eb164e01fc05782e5165204ec05d8b1d00ba0bc459681db0d0a1c7c36686830df2035c013869316420e0c0ed85110c420db2366c06b163e35f459884ab098a1fac59946938cf60bac593807f015e0b94594813b01762c7402e82f1165a))) (q (q (ReplayFast.packedGroup 6 0x3fda033c147025a2aa2031c0eb0d25009e22680e3085212bc0bc86a30d3e1c7c33b840d000e024200bc0ed1e8500560288ab080270fd42d3400f81e60acc7f74005882e1602001c0050006019c592400d9ffa371c6f984d72129000e5958107163a28f40068b21029a018c06d8013164600fc00182dd165a0b44594839305ae2c9c0078017004e0c441588e53163e3ff483c8df28027000c16e8b2d05a22ca41c982d72295003e0018a3d001e2c9416882dd05ae09e45948b2d164e2c8c59583932291003e0068b21000628f488f8b2d05a60054594400d80c603d4002cb2900060b4c59682d1223e2c92001c00308962cc405c8107163a018c06d80c7147a0014592844f08922cec59983c5001a03d4590814d0d922b047848b38801b000c03180c1222603da002c44b166228f4226844f166e2cec2af82908007000c592911f0019000e0018005164608e47788005164628f401f800300c6031c09b82e3154a2cba002c00300c6030451e80170026003c3328137165e001436586c51c161c5c034807f01022c9c4658b3280d328f40318107163a04dc59780db00b638ec831806b166e3c5c59883ff1dfa0b8a002c003147a003c3328137165e015c1328a3d026e2cbc03180c1017e005c11b8005006e0b8c1df8b30801f003451e8107163a004c595814d16420e54001806301b6016c00b8e1f001e1c640ea81dd1c0a2c7c59b8b271ffa1f440d4862d1cf9003e00782648027000c0068107163a018c06d8a3d00b628445098013165201a41c0806d0cca19ac33680ad0d6a1b9c5908309039e391c2c5871900fa3eea036c00300c6036c51e8071017a000403640ad872a2caa034c0131652000c0068107163a018c0628a3d004e01a403681dd166e02b4598911d167618d41bf40ad820e2c740ee8b37001a16dc2d880ad1c3502f60318107163a077459b80db147a212403b8b2f224e3c5c598406d80262ca40018107163a018c06d80c7147a016c38c8e3b1c46397c33286c5000a01dc13383e10a7a1b1a034c107163a018c06d8a3d01661b22009c003020e2c7403180db147a03d459081cf0d91000e0838b1d00c6036c51e805b04fa2b0413c8b2916722c8c07a8b21029a073c03487190cca004c0018e2e80d3041c58e806301ea2c840e78a3d029a01a2009c06301b6031c51e884900e62cbc1ff8aa4801b2cb40098b25027601b4597801700fe2c9c12680811666018c0608fe9164601f458f800d0002041c58e80c700ce2ca407b8b35017a19943448f0316623bec59b811b8a3e0ce205eca3d0506018c06d80c700ea44e408d406d827600340008107163a076c03180db147a01b459480f5164210140a6900f00e501b609d807f164e02f43869111049a018c062901300da04f205eca3d0cca101c59c80bd202504ee0838b1d03b6018c06d80c5147a016c38c8e3b0cca38e4033813b16522cbc09b840705062ce45919071201204f6598853d0cf504ee0838b1d03b628f402d806301b61c6433280c7018202fc00b806716522cac191832d015e2c8c01f828322723ad408dcb31081232ea057c2471fa5019e031813f1479004e0838b1d165a076c03180db018e28f402d806721ba43a41408b23167201a438c8e3b1c5e1994362800300262124039826d165e0ffc29e83ef166101a60318107163a036c51e800d1c9214cc6d58b2f0cd62122033c107163a2cb40ed806301b6031c51e814d164203d4594827d00ce2cbc7818b3107fe046c000800f1de21a02033c041026e101475a8665001e3bba031c063166204ec0338463124a2cda033c0af00c62cc40338069164a0b4451e827d027a199470f826504d6001429e8fbd07de2ccc0e58b2e827b018c5988a3d00ce01a4592827d026e068209dc0af00c62cc40338069164a0b4451e827d027604f45978041080a3ad47098081159d04f60318b31077e018c59883ed00c62cc40338465225d04de0208405225102be057844d166d02be0318b311e2e2cbc51e80b900c62cc40338069164a11242028b33015e3ef2083c017004e05740a2406b828e005c013813700d502ee0ad814480c70f6c0338069164a0b4451e827d0276009c88e826307fe112c59d86510a7a02ec593808705de03640318b1d020e1e9408dc05b1c763ad436286a0820f076c09e8b2c817701a45928a3d00ce09f4168844b02760ffc328853d223a2cec1ed8263047e041c59682f5023604f458e8f41010a022458f8b33077a02ec36d871d052a05d4209413d83ba05f208dc069164a08fc03f844b147a019c168827d0276016c706410780d22c9411f807f089628f403382d104fa04ec02d8e0d147a0ffc0338069164a0b4413e813b002e009c0ed8b1d04ca387c33290d100ed01a6033806905e644ba034c06705ee01a48958b3880d3019c03480bd8aa644ba034c0691662019c17b8027227609d422c905480d315641f54067947a2ca40bb8b3900d2019c59282e50ab20baa033cb2900d2019c013811b017a113c2248b3b16660ba404480d8817b04f40838b2705ae01fc51e8885165202f402d836c827b2cac5948f2d02b1046e0838b27047e0b5c51e8b2b110a2ca4034805b01ae111c2318465166e2cec08d8a5703ba2c7208dc07f0d061b741524107947a041c13c86d8820f2214594806900ce02f40138b2b02363b2c083844708c6) (ReplayFast.packedGroup 6 0x18fa65fc0c701aa08aa5cdccbf0852109c5cd4cbf9a6210bc5ce4ba9997e071a31cc63b175218e2723cdf3219d36ae20e85a29ac30d846d54b6b9dbe2daa54fc5cf153d240e1538902827b11f409e47b789b6358200cc0190f6d2e0e00c8b8296fb00645be46d980321b6258fc019163d1be600c86f88c5b006431646c980321b2219cc0190671041e00c81069c8b006482b401580320052720c0191fa538d600c8fe88deb006437a4069803201a2585c019161538ce00c8e9c86f300641bc4e2f80323e7a714c0191ec5082e00c820a956300645584e2780323962425c0191095389600c904c9c4700647fa4e2180323f623ffc0190ffd387e00c8f809c3700647cb4d9d8032367206cc01901b100de00c80369c27025c07b4e0d83f642c2703c11f114937f60fb838a9487290c2964de189f63e4a6b0c0190c8635822b4cda50ad137762c6885c9baf3d9426645bf953616fc568421789ba025c10b4ad986c2027c22181c708162b626eac35f09ba3f126e8c0d301860c4c38f4dab813e0b224f4c47313d1365e2e583c917763ce26acc35d076935562cf8a8e990735646aa84af190502a6054903f009e14ea6c8cef31cf5363e2698a609aff135420e90c9099935f600c8b7d211200da599c4fb166535ce27d8fd09acf135430f4d399bba3d6a64cc7e519321fc205cc28f0171347627d90149a33166482940d186ea034266ac61312d532fe78581c8997718446bf487d81ea21f2652ce8302890f461dc83d0992b34dc67685491a893126325835f1c4d126e23e849a98330d8404f82ca982f190c64a4be583a6080a5edc4d71b0929562cc8a5497970a0c566465d8b02161417790cc82bf19740af8b0c93ab11d423989d48f5716643d54247848e14da5aec4290ec52d265e58b5d0332064c5a44b2597b62c944e14be39b4a16025b8c29f16e12f861df8e2096ab01ec0408b54978717445ddc4c108be0f22594c5151651202e0b98d1c8d171a2c38483d28de7112421484791cc6024a34dc1d710160d4c379869b02f52e1e735910096732ce42844b838ba22df62438485006d2cee18386b8967314443218638966f14c40f38526966b27f42c34b338c86149a34ac69515ea14ea598c43b1ef1278611280f685af183c30989e0847f08fc16b8292965f1dec7978070965b0a642c147b7810e1eda595c07d1cf12ca622480ed004a3b32593c1eb156d2c964e684ed137527be27284e313dd2c8e1a383491d112c8609281be963f18e47b1863a963b2c740df4071807a03940a78070963b41e40c74acf80fe0b3c71d4a7f80fe01ec5c1488b94fe222a024c441009210f2560c41d1b312a9e230906a954b16243c34aa38bd613ec3584a9f85be15a2549c29904a5299e2be853683f307e46ea4a5d8c22184c4b94a5783da062a160cdd11f410ae615c82c10a763ee42c249eb81c627aa521c1f51d4d28fe04182c4947b0bd41bf42e584ea404c17282c494272a9c4db4a11922e427c4d949fd8b3a16024f9cdbd15e904de09b88ac93e33a1c45049eb88521124715492581e208aa480c8b311de047c4da48d586d2183c3c38d730dd2170477a48cb97ca400460c489b8b6e16b465248858baa245a3b9cc5f188a3154606877315250b6616e82d919b521d62e68563066218e2424cd6717762c542148b7686170c2c267482188ea11c44fe46cd839a1b323f8c58b18611fbe22b8c168fd7177c551415f87fa057a20cc419215d1f0603f90ea81bf037c85440e781ce438a3dac35f14851e9613e90028f231144863478f884e457a2abc44b0aad02ee0f180ba89f3134c27c478b81ba42ca3c4c03b17c11dee0c990688e3f0d24847436d8c860db2133c1a304cd07a603d90ac831f07a40c745c98baa1722014c3f700511c5e18f8e8e8e2b1214751471393d627cc27389f08e23369422046f98b02161423287b48dcf03c47bc46e38ba62712253c0f1094d030626280c08db3014c6f046cd81be4412365c2a121b51b260f58fd887330e3c1cc861e8d8f407453346c5947e37ba360c4b1081634622b6c5d90ad91afe0d78a5c8673191419c40af869602ba35cc5df06d239bc84e8dd68d473dcc0a244598c961162350c4d91c851a4e0b98c508d233f8c2f8413d8baa04f2340c58b102d19b62d583848caf162c3b746518af640e2154c58b055118b62e7831d030e2e1a2d1c5990b01161e2c285810abf0bbc2d3455980fe3942287c0f50465116626d8530880f324c60e814d15891006300861e87eb17547ce4339867218ea1f5c1f10a1d0fa61b48628878b112c3bd43ad839e080a1b6c5e909fe168c31b43398c8a0ebc1d68f630c710cb637587431a720d5a185c187031a07b4264430981c600ec7bb8eb885d7022c1508cc485bf3d641f642a5818a2a7a14ac8ed1366047c45840a781e2029a148c4531fbd09b60e2804d038508c605f80c9046109ae085818884cf042c0f0818884cb013405142639eb20fc20e5c5690ace163c2b58388834343fc4dd417d8b0a0b24230906c82ef13f47524175806a0a6c177810482bb162440b41598b1230e209fc5bd10d504f608f8f9c827700cc0118128826f26bc08f88e8820f022422f8ff2818307b466540bd8b96173c1a040af8c960d7c7d2406580ca02ba05cc58f0b0502b6092885880db10742c2406b889a077c38c406985ea)) (q (ReplayFast.packedGroup 6 0x434c0368299006e2df47bd8f93022e19524eccdbd18360f645be8be692771874165493593b236fc4ed48f991f214da2dfc5bf1275241e4838dbf1231241e483858d126924de49a81ad126d28365148a2d143228845128a0d04f22cba3d9c5bd0f65012620e90d31fae01224b1cf2f0eb116962d2858b1b7e258a3cac53b183636f470285a10f2a0a6c6ab503b881640ea76bc5511dad412e04a809b208f398c7ef44b989c212e41c4903b8b1e1602819c6131b3d407629b84a5192e2afc2a98f52a023404c5c3826f1dc1403e84b858291b723dc2c688daa01b192c1364e3d89a6132a702c5830b020a6c06b906a828717ac0a147d781062afc3eb4d3196ea242c23989048faf2dd43eb4bc38b462f0c69840cb810e020c05f80cb2205365e6cb858492c32f7418c414386fa050c1a3423f9c0a38f411f43198b42167c06c404f809e0c622d2c58b0b1225821bbc64506ee169252cc28f08161612493c5e90b32168c52c8db28ee3174c3b845f3926a16242e1c5f10be61ddc30985c30e5e122c4935005883a3f0a348c3030d21296625c8a5898b3162c2c4890494b70c1c52d4adf8b16316245cc8b915bd22de3088613116d3c062f58f00990f0f84643500387ae14ea800c5850b0216847f54ff98bd60d04744863a9dfb3bf41e085849fef079431d4ff58536371c06980d70b422ce431f4ff39da637cc0f6863c8f2b008c01085a10b3e0a6c3ca4fe9831607ac0f6863a917f231445f42e3807e0b8a235ce9908d53f8e2308dd69fbf160c0438d4d006d058e06a81629fbb2f044354ec988ce161a6f0c47520e935fe27d8de11afe3b227edd0c314e528063b785bf140132ae1ea8036951b163c869488b83ee222a45dc8bb151a29ca600cafd1956053c6004fd996fa132a0bac17516053f5e06280c70b4d198e30786629403183c3088a009fa700cc5f34f498b0a0bbc2c04ddd8c8e182a68fcafb07fe3522659c57310d531f62a9858297cf10841854bc983ba31f258bcbe709952c4e30c83a9219d2c0e20d85848a5314a46a148cb895e2c4a460c3ff196522ee465814f029a2f2245cc40507fe347a201cb030806101458b489f99aa227c45c88c11bba22ea546d0011519231623a8471118933066d28ff10b0115066608ac48a7f14fc2a085431a7914fe674853f19e5355e29d8ab10b09223e4478ccd88e22242660c3ff19d1325e6d285510b012f2e07a8f4885df0bbc14d4b039aae10245814abf9796325c55f827d19992f2e6708bcb19813f4602a90d89f772afc1ff8cd69f670ffc6684fa58a6611da7d1ccbd16f20a8c66d4ead959a0ffc67d49f58aaa0b7a4f7c0c501a608b249dc817127527b6756822c8e2727b438989ef13e93e7e01e803b00052b7e56f83f715c11f56072820682bf1f540af447788ee43127cecf1d1fe22a3a1fdc3fb1a653e5e2bd903a88ef42dc23b43fb95e20fec69b4f819d6e0d0a7bbcb3712493dbe2f58d7291fb021c04182c891f317bc2be48f391f223f41f088f28d83138c3604f69860e39ba4abc30312ad21f660c887d1ac13b262e586b09c0f3b244e64a919c0e238243cca9110f11b2e06e86ca8d1f02d4347420581da08121e2c0e507893cde2e68f369b3707ac0c543c38786366a20cc4d508313b063218ec096ab01f45aa41b782c206dc09646938c261a4a0bec17d0b0518b618f862c801b07ac0064abb82062aea7b1c467220d00a6071802885d70bdc175430988520c22347c0b30d1d3d0e0759146802f074c00b42dd85ba4562013c1d9004d08160e9820490f321e44754a9f8b962a7a79bc5cf1e6e426a7a0ce1b03853cfe2528d429e271e04382877d0cbe0c1481987f098870c147374bcd8442136c789810b219d029606180a486330af418c4b5f96a6150c5a5cbcd16962d7c6214f39844a0362541ca8305853cde27d8b270d611f563ea83fd08062bfa313c5d70c4d16fe79785be9e6704b40014f2f8b86122a185c4d306152d5e0698b569e5b2f5c47f4f25997e14ba78fc5db0bb226f2785d0731e3e18da784c3d50a693c061be91209dff18d42964efd8b0616142cf84229df72f1c6fb825f0912369a591c5eb067e2c8c80a4ef19c5e08a41ae83b08417082c0e44eef81a63292776c567077e2b8a6e4c4db0c963722773cb7d09913b860098582821f043c70e46598ae6196276bc50b0b013b4618880f6917f22e423988be9d9b0c8c19a816a9d973d5429642138426059a764c97506d2261a654c2751cd6411a4eec61313b928f60f58a3c95072a0c1634bfd95e22ff40a78ca89d8f327c29b4ec18bd60df4280863a84db134c30f40bd817a1572052c20d06be135c0c0826d014a433a75ac20d075d3aa61af9078984f030c6134ea580a20722751cfb30f313a761bd80d89d2b0efc56d4e93864e0cdc0b54e91a02a119c3d140d186920342034c22500d12cce2698b329a7713b4240833f06860d9409a8d3a9d1f09c47884e5986ea39622d9c4e70ba616ca743c2d300d516ce7d185b30eb137d63078df49cf704241a14b4186e603624f4c9e913c905260a48b409cf3136429849ed8e26139427689ec9cd3027c26e81c488b3088422c4ad989ba2b62731c59b0b3a036272fc59b20de11742c045698ad216023a0c741096d39662f583490671394e2cc810507da43ba728c63d03ca058a698c5e90b32) (ReplayFast.packedGroup 6 0x5dc779831701ea03cc19a831b02d60d8426b80cf061a07141478d7d1fbe05c4270858f071224c20b5cbc1007223e41d2853b02ee3bcc18b80f5066a173c73e80f301b6030c29b81470bee1ddc6de83cb15ea072c0c3830b1c7a13841d982b10b06163c2a9838902d623dc2c48222876717b413682c90a3a15fc7668568866b0f2c7e7821388f617dc1d9877682ef05dc0e5cbc10bee1ddc39786eb0396379a0bbc8f9074a14ec60d8dbd0072032c1da85cf042605dc1b0904b0595084e2f685cf1b7a276457a830b00a2107c16282970afe15a4191833504263ce40b343b5807223e45e085f70eee14ec1e58fcf08f60ece11182118bee1e0438287770e5e174c30a848b135a08442ed85f31c0616241838e6f13f50e9647c853b0a6e17b45e08c97074a16647a943a5879617dc3bb872f0b4a088a09ac13509350e8e5588ee6873b0d441888d6286ab038c379430d824e3a92111c5d30442205c4ee87588443174c11087770be216f460a42218e5e258a0e5c039178214ec1e5848b1b7e171c4c1897103962702108c58913c5072e1aa8369051e403a0c6c1ad1b7e26e20bec53b0796174c5f38a0082df035c6f8416d9b861a520b5cb4916ca42345bd8b4a8283078c19e413f9b423a2419e40a58442136c5e68e468073072c29d8bdd0a6e17bc60d8dbd027e029414e835d0afa05ac0c887b5031a3bcc0a0817d1dae0acc0b683a9041a08647aa839703522c2c73184a9088e333c2c08ab100722e7c69b8d451a5a31ec6a080e3011e01841708b2b0ce105b624f8dbd02da387458e821082db05bc0b683c31e42063c5898fb082831ed41ae84d71eaa127c0a08e1d194e3aa40c0904a828305bc0b681270282411a0c6c7b506ba14ec5ee82cb1f721604731820d211505ae29b85ef014a15f42f6853b027e36f40e58bdd13e6088c1868f7902d6137c0c68f55093e05bc1c9416b861a3de44f985ef093e3bcc2f7857d02d60e746d786f714310e761088f6d07272ff44474211955222fa0b5cef302de05ac10891611cc6107c2c042238a7627cc0e5835d17820b2c1da86e700a23ee432283ab1eae16041b283330b1e2aa40b3875f118a230a052c53b1b7a306c29b85ef072602947798bcb062624f40798ea91dca41842c240a58a6e17bc29d893d0bde072c24f839306be14dc09f85ef0afa029426b81910a7636f460d8bdd0702088c70e8c4b073a08740d28e630b061f1c372439d86be14ec0e483ab00a2371c6ab4223a10e088c6e381271aad0e4e09f853b1836072c29b85ef13e602a447c85ed072624f41ce8ef306260e6477280c30b0643e42a988cf14420cfa1cec49f0a6e0e04111839d13de0a6c2c18b750aa63d347628bf517d22fbc07786d6873b2f7484583ab01ee371c7318582844717b45ee871f02de088c73185811a9a3d4c20f83ec872723e4054853b13e604fc6de8c1b03962f042f786190c3a137c1c98ef317960c4c77283af018616142c190f906ca061c25d858f093e3c843af816f07f22aa444b43938a6e14ec60d83b31b8e160c2a9849f113d04fe29d8dbd03960f2c5ee8537178217bc1a484a91c3a04fc1ae857d0bda12e43da83930c3e0e941d382cb0bee070c04d8fb91eae16041918e63157e060449b43938bda0d7414e83490a7636f430c84d702fa0e741c983a305663cbc58e8df314de03540f6906b202a231c4628848873b0d7429d82cb01360c3c1ce44b98a6e17bc09f857d0bda0d7429d8349039612a41e58bc109720e9416585f71ef201440618f570c5a0c8c55f8936897304fc29d81cb0a6e17bc2be85ed06ba36f41a48e1d09520f2c5e0861909be249c2fb84bf07460c347bc82c9051e12f47e7831b0646325c2b489db0afe12e40b885f70eee1cbc375886b06b6162449a44b989a20fe425c88f0897b1ddc39784df08f612f424583f911f611cc47a44bf86ba1dc209fc4bf074a23e429d83490bde0f2c5e08f7b18b204fc2e144bf91f214dc29d8dbd069238740e585ef097e135c49e44bf8bda14dc29d83490952306c05484df192e3d4c2ce85530536161425f84bb1f9e0c943ca9007113f2afc698479594de0fe4666889e845308a43d141cb97ba072c46d8794876b0d7416586e70769236e32583750f463a447608ef106311e560e5835d201a14ec7e583cb178217dc43587770e5e2f9a3b8c2cb0dce01441cec3b106423d5a0e5c1cb06ea2a8c3ca41cb9b922b5451484ab178214ec1e589070c3a0e74054864b0a6e17bc4f9857d183636f42f68c971ea6163c2ce8553053638c42c282f717963b2c27087e703962f3c50688db0ee10ce61ba85eb06710e7629d83cb0a6e2f042f7834915aa0e742be8f9319a6241a7c9c5370afa3dee2f6901c95ab14ec29b85ef201a24f2514c5ef0a6e14ec49ec57d183638142cd859d20d62b52483c5f714521ddc397890692733b5c52a49378eee1cbc49b8473127206b449e45a58b121692797c361037e0acc1d84de7933e11cc4d84be78b122f9a669c36d0b3217a42d18d7320d52f9e4cf81ad1345251e2c4858b128d2cbe6698af10506345251cc99d08e226aa514c81710d624a63098928944b13846f3488f979e223a510cab7162d276e4ed8cd4943330b445f4a0f8422088c4b049db941e0ffc51c4229842a08a44b04587883a434c26a858708ce03546eb4655883a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c5a4c147080e2a0e0a78a82967302440c88ffc9523051c2038a839c9a2faa461c7e317d51afe20e84a9099a1afc30f487d9bee2f1c24447eb8fbe14da20dc6fd198d0e9e2bd841a83870e9c0e147df883a0632237c5e708dd1c5660d88f68a1f079c287464d9b8a0f5446183628a532df471944b99b8a01b414c8fa907ae2df220dc5e714920f5c3af85d11706091c38a421d8bca181a10cca911321071e7108019167104961b0812510b239a40858218824b1f7c0e382191b8602b4092887d1b72106c10e84dd06c2187c29983ed0bce1fac6ca864d0a1a17a42944219843a27dc5ee88c1097200da0e3c21d06c2137404f81c703c22f7443e89f70c3e02b410c864d0caa2ea47ea811912c717ac2e8487d97ba13741b0861f015a027c7da80cf208a0a5c70d421986c2137404f81c717ba086408c8117158d106e056887c843b0f543ef4219815a230443e40ad89ba027c1b0861f17ba086429b80ad18263d5410e820d20820a5c82280d8843327dc5ee836104322164734810b0836358429d82991955106e5ee85330836230210cc4dd1eaa306429987de815b086405647d39de62a0a2d3c61906c2025487d9094865b13940b9832c872b039470c42a597ba398a0f2c1e50c8e149c26d852f1ee6378c2f38cbf054a169c30341e58c8e149c26984d909b6187429781f50f9e178c53681e51b2621dc3e98a1906ca0e547b98321197e387c2e88c2b12c60b2c29986c712fa33543da8ea7166b16244c7442b898a4262148c3bb08560a446918090965f30ec3028c36955b01fc798428185020ff42048aac9647007401783d88723192c30e83910a592c5e25484c89627221c01c4b0f86be19146c04b0b8bca2c3a56ac58b190118262f28608959340c41f44ac186be384254bcbe30a412a161ff87ae94ab3cf44be48c184ba096c01b47c381f61f0a3f5c5e706a11ebe7cf80728503230455a427f85021ebc586827f15911ebe144827d19fd0a066928ae10502337a3cdc0e500ed1dc617990df06463c8a345c2d10f5d0f4e1dc83d289f31dc452a43e390d602e46bc418d8b0a06347f5415988fa056209cc47d0bba139c3f584f91aa21e643cd879f0e5e1cf43a98de90932145c025813907c61a2a525c4e708fa1fac6a887990f3e1cbc3a98c8f1bd128fe13c8aec945336946fc843c944b192c6ba4a21885e363433d43f98eee1dd43a18d6f07f128662a88ff081c3038456745a78af6169a506c449084e1e4a22bc6890e1a125422b8a4b038128066158da683cb07940f38a6c93f73d64785492b852e0b22484c95712120c144954957860e255a4fcc5990ad127be06b8ebc93c73c7479283f2918b072446281c693bb143c0698e6493b72a1421149d985ce1f224b1cff51b2d250684683ff16a524f62f38ddc82772a5c1ff8c76825304ec0948e271cf524de78e8ff10c6d210e4218af2926b17ac1ba813f202924c626b8b168b7f172c2df492999d2115c67749279426164414a48fb9f3239c416346098af6182244dc89b197216c465140ad9e1202b447d49079d6e39ac3e448fb9e1a00dc12e853691ef096c29d48698c1e357c2d4886891eb135453848c583c2143a461c9f70ca922fe3208d86913f107473648978bce191c304488f9b6e291239fc58b12a51426260850889bf162c2ea8adf0f1a163c39f84de9093162c2b88591109121ae2c58849a03232023dac5d513211ece6fc85348f3b2e1c38b47958b163d323b8c7c718f905063248141075d157613a8c2b0ab91d7e1ea83d71c4d1cd621084a903951c7e1b88e0886730d7419c43419d1a37fc804834101a605122e3c60f125102f62f380bd067905060a085c68de700c418e8ff88dcb1e747fd46d79c9a2daa316c173138918567488509202917ce28290148b8f385460145c386be0dcc75a45bf8b9e43d22d9cd7f012e2b02221c5df09da198a20dc41b0885169639a87f08b3b183c4ee44f99d461faa25fc5e10b2212fa26fca8f08fa289225fc4e70cc512f626c8f4509f2036225dc087147d12e614c8d6089533b242c04445883600da0e2c09f06c2137443e8d61183221640e282970532042c18b902b20c211120e5c4d715d2072a24dc49b1792303a24dc1d503b230ba0b8c171051e0d6a1fcd0d52076410a1dac6431d8217ac18c863720ce13fc74e43b38ba61bf437f87b30eb10e962ed89828727250446e808d12d90cd62c78568861b190c6e9430b97ba1be20a1c31f0285088e2ef85b284271844628420b9732082a108c3751645072e0658d7c831b035c59a417d832204da0bbcbd112d905ae2cc8c168197021404484cc807323e401c85ef019614ec6de8cd30b460f047b585990bda127c2b4816b06a222fc5fe8f4b185905ae2f68ecd1d262f0a065cbc1019617dc3bb872f0ef205f2065c8f9074a14ec6de816b1c3a306c01c80cb0bde05dc1b084d7019e424414b864d031a03540c08f40831b135c1b0904b039239941654177807214ec1e58bc104260e940b585ef094a14ec6de8e1d00720d4406581cb13b20c2c02881771de60c5c06180f5030e0e4a0bbc16b0bde0e9401c83510a762f042fb87770e5e0f2c68a8b2f058a16fc2bf85ab1a8905ae5e080390bee05ac3bb872f0a760f2c111818d042226b4240858913f105ae01c88f9178217dc3bb86eb074a14ec60d8dbd0196) (ReplayFast.packedGroup 6 0x39dc3d840138022039c05f80c7018a005c67482011926388c66e842501ce2de4008842919d62eec06285b70b6233c4679857f0a9e1744317801284032de4562803b08962f3406d8a2d03ea13dc07b80e10cea1a74359871d0e4e0bdc3c586650756339c10084790d9a1094214836798ae432c675420180f6112c03080db1456144c6da84ab07a210a42188ceb098a315c0ca81cd040205ec38c836721ed0f4606d80c30fc602443c88be287571e2c33387090cca1c3401d842f1ece155c3f183d10b163102073c01719d200445e680f301e22b1466e80e10526339c1d582e301ce10362998cf0875719943868011002e03c4070829319ce324c0798cdd158a33a42258061179a16c4679835519ca3be429e8eb91f7233aa1aac36507063d0c1d58844852703c464980f319ba2b14674844b00c22f3406d80411ee201cc29e86650cd21c1c2d88cf31df233940e891450f1e18c466d40e199262dac56240178022031c00b8cf101c22de407985b719b903860638011002e33c478b8ce7085e038466e80f5158a0d542d68cf3052632b43178d8a8527339c217808b00222f3406d8f5d0ab60a4c675844908f2144c6138635067d0d5664987270e4a19a43398a9111850a4e2608bbb046a36d2070c011018e02dc00bc9f51e3900460638cef0022145464980f519ba005c67480b714320fcc54f8da8816f16dc678401799de11cc00b8ceb0186031406385151926387c5bc80f519ba038415080b681c3030c06280c70a2a324c70f8b79158a00ec02d80f519ba11345e680db0ec619d471c86690f4a1e2417182fd1c5613a42ab805d8a66339a00bc515192603d466e80c3018a031c70f8b79158a11345e683bd0852005c5ae86750ce238e4383907d09c6103200bc429179a103c38e866906061e22008ccef00ba33a40088b790b2a324c07a801706aa33aa00bcac501ea337400b844d179a036c07084790e4a19cc3b182a116e9038607a8cdd158a01ec030844d179a036c061842f0afe339c66d82cf01c21b6c71b86dd0cd219f4831878b03b230740a3913d18ad038615082cf00c20a4c7e68237197a38d43a780e103b2077462b811118391d3e33485330f491d360aa8c1c8b2b01ec030844d01b6074c2ca8e3b09ee2b122cac595158918c62bf8cea8b2b074c00b858f089a2f3406d80c7145628b427b87270e9a11e42128429086210bc6758ce720d615fc25582d909ea352c27944f783ea2f340618594804b38746734017889a2f3406d801719d60ef4214847909ee1c9200bccf30b62337407a8061004a005a2cac669169500962d88cdd01ea324c0e98ac5089a2f3406d80c70b2616545108ce7004a1c9c3a6847909ea10941f2c4ab20d500965e680c31c7219a43f7878b183a051c5414017992601ec5e680c3002e19945b2401180ba33a467780f319ba004401283c98b6233ca012cceb158a33bc1e4802519cd0f2650687250e361e3a012c58519d603c464980f319ba2b1401282e3056e14cc73642e3958a38c41718cbc804b0ef404081d300c211345e680db01861994335870d004a3d0c35a8eb907ca339429e849505fe3f5c60e82070c62051c65240b78b622f2a038c57f19e500460788c9303a603cc66e8061089a036c03885b70b6233c4679857f19b60b3c56780111c7202da008c0f319ba018406d8011077219f46738e37173d02de5e680f319ba16c4679844d01b611e421280f11926074c56280c70ed614f42bf8fd719b618843e0874f09ea12ac1e4896280e303c46498ac500c211345e680db0e462ce40798be080bb33bc5f3807119d602dc5bc80f300ba337205bccef17ce02dc5624be199ba0b541678bcb96ea33ca05bc07119d602dc5e680db00ba337407a8c9317962fac0a781991e321e2a5e5c44d179a036c0638a910cde1cac5e54a91979a030c5f0878a80e311345e680c317de1c9c39286690e3619cc0388cdd01e603d45bc8c93158a10a43f18a910f152f860a38e4d080d01c616982d519ca01c45bc8bf517c2339a5fac2bf100212ac25781911b36315a3d2c7a50f1101c617b8bcd01e22b146498bf519e228240738071028e101c78d8bea97eb33cc02f878f19cd2fbe5e680db08f210a42138b7919ce03cc66e82d517dd2f9e677800b16f203cc0788ac519ba2f9c2d885b700ba33cc6788ceb00be28346734be7958a016c649844d179a036c3918b3980ea2cac0a3840706d73b7c62b407580b61c9c3918669002e0004039405d8b6216dc679836b19e1002e677844d179a036c063807b0016307402e81dd0e322f9a005c07b19de11345e680db018e031405f800b192645845628cdd00b600ec03a8b2b00d6315c6728b3910a210bc67385b117df16dc679805f19e12ce60888ac5007633745e680db0f4a2fd43c586670ce62ce42d88bee97eb051c76f407580762f3406d86650e4601d423c85b10f4a2fbe2178cf300be339a1aacac5007633742268bcd018a10a41aa8851053a0a847188be99fd6336a005c07b19de11345f48707002e002c6d28ceb0852103a5f4cbcd01b6031c5f3c723179711e42178bca97c72fac3198cea979b15040638bc917973c0c6734bc9880a2b125e1c5b119b92e7e2bf8cdb0a663f3465e4b998a6632f2319c191032a315c085863296eb15fc66d4b6b828e101c0a78e8b17d52d965628c931697)) (q (ReplayFast.packedGroup 6 0x16c0798cdd001a33bc0148c9303a61454005844d00222f3406d80c30126336c00b82b71c621e6c332866b0d6a3f541038c5705fe2caa049c05b03a6145422687c1159e1ad43348207060e1e6a00bc011018a024a00ac013002a2de2009c00d19de00a46498515089a2f3406d80b708f21c943398013012200ec5624013802e2fac0148c930016030c0c88195002502de21780b719cd005e0068cef0052324c28a844d179a036c0218199002e339c05b8d29012102de00580c7084a10a48358cea8053004406380c3018a387c07a8b7919ba153c014409384a20a6a014c0290cea030c06280c71c3e2de4562803b0016036c7b38b5d0126339c675842520d500a60148beb018603140638e1f16f22b140088bcd0cd21e2c0a58c1d00c633b2014c0c3018a031c70f8b79158a00ec07a800b001a33bc00885cd0b9e2f3405f810d04ce315c0ec8029016e092c36c83b701ce282412f8533053a339c21784e91ecd039e00880b70496030c06280c71c3e2de403d8ac5007603d466e800d19de11345e687890f2e199c16a82cf0ce633cc66d829b0afe0a745ae8cea816f030c06280c71c3e2de403d8ac5007603d466e800d19de11345e68e31197a1e243cb82a70cce0b54167867319e6336c5ae8630805303d466e80c3018a031c70f8b79158a2f3402980551c6232f46738789054e39dc7b3400b801a00442e784ab001600a462b84cb0c3a135405b8b79032a065c6498beb01ea3374073805300aa38c465e82cb19ce0a9c217890481cf0044255800b0052315c05b8b79032e2fac0868ef6816f0044255802918ae002c0c880f11926064c5f5810d026100a600581910022030c55b400b801a33bc2268011179a036c00a8b7900f6002c64980f5158a337402d803b19da00a40318c1d01ce435c62b826b016e023c6728e870ce1039e01d805b00f61a7434f86690cee3b543c482f9011d02de07a8cdd158a00445e68b2704d6068c3c2814b17d5018e08980ba80530034677801103ba077c031400b802a2de40068cef089a00445e680db03ea14540e9800b19ca0ccc60e801719ce00a427986fb0d6e101c1014029801a33bc06384951e0633a200bc42f1a522002005c00d19de074c28a81f5002a2de400880db0186002c1018147080e044c0a2400b801a33bc0e9851500f611345e680db0d5e1adc3a5872b09ea11e4311842919e633ac2bf82d900161c640308ce8802b0034677844d00222f3407980f1158a3374649805b002a0ccc6728383040a0d543574015801a33bc0788c930a2a03cc66e8ac5179a036c0638c1d080e0eb435986af0cd2115c46880e719d216c467383ef0aa233ca006c011179a036c0148c93026600346738ac5016e234402086650cce19ac34c86730d6a045c62b80151002392c1018b790a2603cc6da8cdd09560e0c0bc8ce50206005a00ac01516f200a4649811718ae064c5f58011021a08040984117801a339c05b8ac511a2199438382010022030c08b81890fce103a00ac00d19ce00a405b8ac511a219943838201192600440618195002a315c6758117031212ac15f42018402315c0c8800d19ce00440148c9302662f3406d8ac5016e234402087f30cca19ac7258b790d321ad4079820319ba144c1c18db519ca12ac199817902063072100c191001a339c0088029192604cc2e685cf01b6031456280b700b623443f9866916f203cc1498095012e3374866905f19b633ac2248ace801b0034562413383a2073c031cce5002f0ccc60e40158332005a006c029192613dc60e81cf016e016c00880db1e2e33a4225820101e633741718669159e336c128800d010201f46758c57022e0052006c0110052324c78b8ce9040203cc66e805b09ee30740e7844b01b602dc1718669159e336c12885cf0186155c672806319e63d8c08b81330019155e0148c931e2e33a410080f319ba112c05b805b1e861994171c2e30a66039a27bc0b700b600a46498011179a036c199811319ca0c7427b8beb007a3c5c0398ce90cca112c10080f3002a337467580811e8513de00881131d12055c67640b7805200442e680c3028e329420340298052051c8968cec805300a467380bf018e03147118cdd0186387c5bc8ac5002217342e78bcd0f16199472780b7084a10a467583c10856315c1358785032e2fac0868055006e1b641288cbd1f9a336a05bcbcd016d00a605f80c7018a388c66e80c31c3e2de456280110b9a173c5e680db085e13dc62b80290fe62ddc0cb82a717d632f408686d9076e42fa014c4f718ae030c06280c71c3e2de456280bf1c46337400885cd028e329460e8ced03aa16c467985af19ca0b4c014854f853a0a9c1508cbd19b6092c14d4029885e2f3402d85b119e600442e680c3028e329460e803b0ec600a44f5867519d233ac3348fbd0aa21e9227bc0c3018a031c70f8b79085e02fc7118cdd158a09ac3b1867119da1c1c28f8db50182103e255840e84d700442e685cf018a0a74150826a881f0afc675426ba19a336a073cac5179a1e2c3cd8b7901e6282205bcb77054e32f429980b680bb112467540178c662faa009c26b18ad00460738b79002e33a400880c7018a02fc56282011926388c66e8013016e0f4402e8c9300762f341dc840f09d3414433a440f817e031c0628e2319ba1d8c14e82a117d10f4666e8cbd05c6) (ReplayFast.packedGroup 6 0x1ad40de840919e23dac2998e690035023e00a84db0322144c045808f19ce2b1406f8c93007615041df87111ed500ee06e800d0f1600ec3358cef0d6a2f92070ccdb0d96337206fc1910346315c3a68091158a037400686710cca3f843c58ceb01b736942a04091801a3aea047c191001a01de3f98ac480eb1e2c06e8f3a807703b4006803b0f16199c33586730d6a02447f086cd084a0d9a035c1d301da0034393872900ea19a435a878b00ee43843ea8b7905f632f471f8cdc800f33c41ed8ac5001a38e4334878b00e601dc5bc8007141209ec3b5853f05d2396a015c00b084a10bc1328b78802b33b400a8eb319250056676802b025a055c60e81cf158a0054673800d17922344332868900d604c407c8e4880d7003467388d10cce19cc3328707145a2de41d58ce91b4a1e3c675402b958a0054673800d032200ac3f98b7880572f240c881ab18ae01f40e680ed001a002c562805b0082234472586650cd60e0435a820308da1c6416682ff062e337200acced00d6109425081611926055c60e8ac5002a33a42a083c5092a33bc674844b01ca127c006802b0a6632f487086650cce1c1c339824119d63ee40608b7901be315a035cac50942058464980e502ae307424f801519d2018402a83cb023a00345168f6b076e0f04675808108a215041e28495092e124c67789e909221cb46e7802b0a6617f465e8f57007e438418d86650cce1724383823d0ca6040c2598412805733c46e085b70b5a337467982e908ce3f1c2f28bd8802b005457a8df91b861794540401580aa0efc1ec8125002a2f1c014c3bf1b8614dc2aa83f0802b01540978ced00aa0efc1ec81250322005462b800d1e2e055c0b08cef09362b1460e8c9301ca2aec00d85331bf2127c2f28eec803719ac072805b00fa00340058cbd0a6e033402f8cdd19e60c4c22782cd1da90056085869500aa0efc1ec84dd03561c42008c00d0a0e231c677400d958a006c014800d1926051c0058011045a148c676401180220034649814703c6005460e401b828e002c014800d192600ac00d822a8057003464981e3183a00a40a38ac5029604b45f5401b805600a4008800d1926051c10a8ac5003637ac5558beb003e052c0a28c1c8037002c0a3800d192600a40158215003500ae0068c930016051c014822d03c630740088ac5002b052c00a4029802200346498147001606cc0dc8beb158a052c60e8ced03c600a4119802b0282128a015c1bb03720e6c30f40298022003464983cd19d9009e23080258b2633ca00aceeb17d500460088029001a324c79a833c80230034649814719da004425281e3028a17f438b401180522b1400a854119d20034649815517d62de40a38edf18ae065c0f18145005600440058cf1004a33ac02385ad19e5009621483090ae2009200ac00d192605545f58b79028e3b7c62b819703c6051407c801519ce3c5c6d28cef004e33aa023c2e908c21bda014cced028e00546738ac5001a324c0238c1d005210242a08cf1077e018c1f885bf1b5100a6014819116f22b1401d8cdd00d632f47188edb1cee44a2035c02903222de400a8ce7158a00ec66e80e300ae14cc3d286670ce61b2c035808e816f14cc5044047805206445bc801519ce2b1401d8cdd01c60034649814b17d601540da804719e2282420491290cce19cc76d86cb011e32f4035ccdb053a1a1a023c047009b337402f83c8808f150466e8b790a6632f471882cb120500a60a3801519ce2b1466e8b790b6216dc6798cf100be33a42a08029183a052c5f5812b084a14cc1e84029828e3a0410c8bea804b00ec89486670ce6038c04888510322144c116401597922de421783cb001a324c00a80291e6a0092014c00d19260044562805b085e051c79a8029053a3d9c33c872b0f26144c4ee83a90742011c71681e3183a33b40a58beb036e187a023c00d19260e841d4829d1ece19c46728011041a38bc02382e119e6187c7d88e2908c206a45f58cef19d6281462b404799ca038c03d81470e32076c0eb836b183900a60068c931e6a33940088ac500b6038c03d800b0052064440086710e0e0c4c75782cd0e3201ac0ed81d719de1e3c60e8c5719d604443424029828e00346498f3519ca0044562805b085e038c03d800b00521c94391871b06260b3438c806b03b6075c677878f183a315c8328cea80531e4c28989ec804b339404280870112315c66d843f06a620f200acac516f23374012870b158a33745bc8015004b10bc33a871d0ec616c41508cf319b615fc8af8cea802b3374562842f008e19a43d283d319d216c450c8cf2802702ec60e4011889e11346798e2919dd0036562800d03ea33b42038147002207bc19f85e7094900460fa8b48801b07d40708cef029e2fac203810901ca051c2e6801116f200ec199831d1c3a339c00a802519d224a4777836b007633bc0e980e5032a0a446758ce5007633bc02d80130052336c16c800c805301ec14d857f053a33cc04782e10cb5009676f8c57032a0a4400bcda519d500560848e1d080a339a009c02519ca00ec03d805b00163cac3878e390ce638ec04782d3053a0c4c66e401183ea053c5f58407028e0d12006c35300fa0dbc1a9807d02f61a6c34f84f0801702fc00885cd0052324c0098b79158a00540c8800b028e053c5f5804d0251002e0098b79158a))) (q (q (ReplayFast.packedGroup 6 0x9e16680250a2a03b40e9800d0016009c66e803b19e600ac34686b31c2d00ae0038beb01f6006c6738025001a00aa01dc2cd00122de400d8ce700a2002c17082db19ca336c7ff82b308760e6418a40278b62009c679402b83823a546744027800e2fac07d801b19ce009428a80ed03a600342db82ff19e2081c02f86b319d21a340e0401b804a145400b8ceb001a006c562402599da33bc0138541001a001c5f58ac5007a039403986650d12009460e80fb039e3922012ccef005600245bc80510106264c0138ce9002e33ac22883bd001a001c5f58ac5007a039403986650e1a0f9c2f080610102002c5158a2d03e200940e6813303a2315c67281111b3a0cec6798e990a8a00dc11b864f01fe040475f8482804b020c00b8ceb08a20ef438683e700c202040058719059a036423380248057005c675802719d211446738427000e2fac025801720ea33aa013c0291e3a3c5c524849e802f005c5bc8027192600260038beb0332002200bc043000e2fac0138c93009e315c0e6807d008e00ac00b84250076339c044800b00ae0b3406c81f319ca0b8403882d880af0fdc22583b900c203b402586bc809f011c00b843919da013c0d7861f0a3a0302027c047098a295a023c0170076339c1fb844b004e324c0768425001a33bc02381d30a2a080c23c819100d62b12015c0170076339c1fb844b004e324c0768425000e2fac006845f082a33bc02381d30a2a080c23c819103261c8c62b8457149a307200bc027192600ec673800717d6003400580ed002e0354223845d08be11846748cef008e33cc0e98515040606440c980a318ae2b1400f88d11ee2062433284ab0e96164427a401780862b1406d8017004e324c0038beb0056144c060812118ad00ae006803b19ce234433586b50896018400b8027192603b46768089000e2fac005802b01b20b340278c5701821314215851d0a2200cc18c8ff2809f01f40e681930729005e0138c9301da00ec673800717d6003467781d30a2a011c10181910326315c562840511a2199400b8ce908ae3db460e40178076005c6734047801a00ec0278ce6804f010c006803b19ce2b1446886650e1a19a4074805b19da002c33d8047183a00540f18c5700fa009c0ec81d719de339422f810706f63b8a013c44b0112002c71d82cd004e0362023c44b19da004c006803b19ce2b1446886650d1219a4074805b00160704677851f0182041c62b82cd00fa075471d4013800e2fac07c80fb0025010e6d28ce8807733b40038beb001a3ee45bc8da519d200240718199032e324c62b8ac50a821ebc3328015183a115c08d8cee802b044405d4009801a01dc01d8057158a002466e80151412090c14e808e802b01dc299803a801301dc045829d001215041df8ec307d90026045829d158a01dc01d8057000e2fac00a80fd18ae021407d8c1d001203e40718043001a002c03a878b084a10a43348ceb07822ac4215824919de336c22680b71926011c7a88cf319ca077c556403b81be00ec045cac5000e2fac00a80fb183a03f462b80f900ee022c00687850a820efc67683ed01763b0c7b683611639005600a8cec811f0a843438cda80770a74045800b01be3fbc7d1401580ee001c5f58043001a2b1400a8ceb085201d42a08409077e33c401483f10af6127a00acac500ee038c0038beb0086022c0068da519d2150454280750f0a19943338425053a1a2434c8e0f024600ec6498473002a33bc0e08c1d02b602ec76f8031022a023c71e80dc802b001c00680e3011636946748a850cde1cac22583c10112147c00a80c1012500ee006800717d6010c03a843100ee0f2c05b803b19de144c0608aaf0ef6315a03bc00d00ee339a049c4ab0126315a06fcac5197a003466e8e311ae103765538e04816f001c5f581990a2a00ea049c00717d6065c07e86650cce1a643398179000e2fac0cb800b03b2075c6778ce508be38943ff80e0811f078c003800b028a35a41168233003e307c49a84d7002100a601483bf1b4a0fb406a800b06150176212842907b201445bc402b800e2fac00681f103ce07b460e8c9318ae064c1d64017801a005a014cce70a2600345628017802e006e4688eab1419005622f909920da10945bc80e308f1001e6768015000e006c0148ce7077e3dac26c87108053001c562802b0892005a00dc0150016006c13284d9000e00a46d2843c8053017400d800700522bd202ec0150016006c13284d915a62b140068e3f056e023c7838cdd19b633bc29280ef089a324c015809319ce10242064007802a2b14289800d19d2150422580e90056339c02e842508f21c9c334800721c22e62047c5190a3a3c1a02ec02b19ce03a400d80150a2600340058f791ed62de41e0878b19d619bc214867e8057006c00a8513001a00ac4688eab0f25006e00a8513001a06440478b79036606ac6498c57039a006c67380ed0406013e359866911a22b1200dc08f16f206cc64981ab18ae073403e8191002a144c00680ed04061acc35b86690e56006c67480610896386456285410f36438402e82fd197a013c66e401b958a023c5bc81b3192606ac62b81cd002a144c006819101da080c35b872b0d6619a400d879b21c232f402e804f016d0176212843700ba11e200dc3bf011e2de40d98c930356315c0e680150a2600340c880ed0406) (ReplayFast.packedGroup 6 0x36c5ed84df129d036e30989748143176c4dd40938aee2472047c4190ca901ce30886170de2235477a8fad09de09142ac406b80da227c2998e7f100d018e2be8c3280bf22ec1948c00809f30a4573814b17ed00ae56e860515cd002e183828c8013002427d86431a3100267b08ec1204617ac02f800b1e6e2a8c0048e1f0ffe013c0158d1d00d63db4842803100c501ae3218ec11e6e2a8c2f58d1d2136121c652835100c63a341a0824d058a0d8c136406386a23e0202fc59f1edd013e5518f6f09f63b0481184d304363f8c034402b8bd600245998aa31ede13ec7608d1d2046134c24e859f063216cc00587ff1c3e3cdc6eb85d10afe121c53090490c0a3a3480482c506c5009600b80250ca2028401288a5002e009c62388b316221de401588ad0c22195c44e8db309b201ca015c0271b560282012cc470056005c01380251142184c458805f0f7a2264435889d06720d2c00b402b802e3f240134025916222cc5288779004e02844528017161e01cc00b8027014213646bf8db3116e023a00bc0270142228c01588b3114a2c4403187750f021ce438288a9004a22c400b838b03ea21e426c86431156129429590bc802f005c4514025804e0284451802b1166018c45488a516221e0438287770e861cbc44685a31b56102c4568f83203e064c012402b804e0284452802b0d4201ca015c027014200ac2c5889d117e1ef42f18641114a04b44518899060e22343d588b10c9a0ae44558f9d115a3fa445083e102e62d4c6378f35163d00ae4528073004e228c452804f005622a46238f9d00d6228203ac311145d01ae050802709b22264183861300d622b455780750796022e3028476809f00ac45888a90126028445280271146022c45587b307c228ec02788bf09be2272027c0a1004e22ac23e88a5149e136432088a306c62a6c29b804f0796005c45c40b7848e241a051c3071fc9009e01380a1914e11c44524093914a15dc44c405f8ae22262013c8b51156177c04988b300be17c43bb872f115236fc1e58c470ef2183c32b889d094a229404584d9113236c41a8802707f6325c2be406380c62262049c08b114a191c26c802b1162024445588b5115a23344478e5481231afc2c3408f8cae2272045c8af08ea2292015c8a50056229c04587ab1169022e2c488a9115611f43078c388057229403988ab0f7a0e9c3d588ad116a13b42bd88a5115622a43de802b0116229c78480511c65022e2ef8c23079e1cb46e58d6f07b62d9c312402b8af622ac454808b1f4e15ec3de853507960e9c015408b8af6162c7d3889d09b229c444c88a31676228203bc57b043901d630b8705071607d4852407388ea22ba038c34b0f4643b43208375126a1bcc735406b95463dbc1b2858f070a229438085770ed1018e2f78125113a017c4528475115e17dc3be865f15aa163c25284590739017e2b988a480bb14dc0288efa80b725ac4b7896d184625c202cc05908a6116c6ae40599ab611546b2405784320a541f088aa80a33b7429b404f8576187a026c9011e6500a6322859906ee34642f48028809713840e5404788fe0fe2021c4ed09022bac81d84b0807711a47ad402b955e22b2014d0f9199e1f1c54f90cc804f15e479f4025a162226200bc307113100565e085f6801f2f04007401399fa1282008c817001f326c72b87810e0a19b2006c30506062442005ce1b001313ec6b982f50d61001e00b8ceb000e339c1dd8ac5001a03a42028427217d001e676800b077e00441f6846319de2b6c6fc8ac50012324c00b8ceb001a001c031815b1dbe16fc62b8da909a212bc67884091179001e005846319de33cc223853d183a001c0078bc2800f077456280e919e6016c00b8ceb0102001c5f5800d19b62ab416d866920c619f474d87510e36165c27684710821003e005846319de3074679800717d6003400786650d121f0a007c00b08c633bc60e81dd158a03a40038beb007a016c0048c93001a3a6c0098ce505c211c4761800f053a0e345bc401381ae3d1a008c0150016004402f8cf3077e2b140048c93002e33ac00683ed08c633bc67680130942056c60e81dd171e013417089ef072e339200ac029001500466788ac50812264a005cced00220024649801b002e33ac0038beb001602ec0ad8015022a3ba462b8cef09a212bc09b40118012324c00d81e3002e33ac0038beb001a0644562803d19da02ec0ad8013002a045462b80110a3e33bc2a081d9095e03a484040118012324c0058233126a24c4008401b958a006c2a0800717d600f400b8ceb19d20ef4228800d01d20164039401b983a109400b8ceb0012324c214842716f2339c02884a718ae006c0748ac48037001c5f5800d158a150401e807301221992004c00d001600940e9800901da14545bc801b19ce009c2128f790322080c35980430036339c013801719d60efc02e4027804e016c5624027804a1454076801719d6114c0e98081000e2fac0068027165238640c8819318ae15040048b790036339c0058b31002e00942708f0301aa3d92013c01b19ce009c60e802b00863a5467982d500763372021c5410cd203b40038beb001a3a6c562402b80122de400d8ce700a2020c012851501da074c2708017000e2fac006800b0d66080c103819103260bfc0508b3118ae337415982bd022229341d1907b0991)) (q (ReplayFast.packedGroup 6 0x1e4040807b0136008403985cf0986131c5db86f90b022eb4152809f1dbe08cc5a18b69092a3a5a04fcb8708dd01ce03c800109ae026c0c0836100e6049c04f85830b020a5c20f820a813f0a9458b841f0afe362c163409b830606041b0809b006e03ac14c8b2d1de60a94770409b8306060401a90470e6901ce0c1818109ae00041b0823303923984165892b062d00662f286d880030d8400c864121220064000809f053a01f404087150f5632a403982b70a763ee46fc8a9d0226316c1438c5280e701f403f85851dfa142c6328c6707ee216c23988568033027c14e80ab016202cc05a807d010201fc00c809b0292214c431887f12ea16247d680730dde16ec7c7414980fa020403f84730292211a04dc88908e6219200cc019013e204c03e807f08e6219441d8fad0de21e841f4885e812b11cc432836910750066000809b013e218c2c484d711120064307885300f201f403f89751f5a1bc43d08d1b105a1084294807d00fe0a6450f86168033214c03e80811446133427088d512e900060ca80010302025404d85810b0a0a6400c81ca800306540bd8641034a06ac04f829d032201f4040807f031e0004239884710ca052641d886105823eb2000c0ab000202c405980b500fa02044298863111221fc4ba858900e617545138a1d0292286a0cac17b0c82065415b80ce832b026c04f8fb70a7505ee0d88d8482f3429c0a788130fea203c40f86130baa01ec03f80db0b1635da0b0c6ed0dc2036a0adc0db1a5e1f920a7c14f1062207c6f1849d02b637243e6415b82ae1aa43988025206a208a0abc07d00f6067c08f802482ab12846f1414f802211d440c414597e230940a58adc82830dc45a0413989aa36ca099c62d12f103ae74282ca81cb03940758ae681130224222413193e22372097c50d1bf2100a095c60f109104a666c82791631048e3078df50eb240f2090ca8b162a1254584411b9f86299a08bc5eb0d61044e54e83ff1909044632185011fee0c32086c2e913b1024623984750212139c2ef80910f32313c312858f0b0236944cd8521133102463a18e7517e60434084862101222952086c10909ce188431487990f3e0cb43a98f5b08ea25f4048c99b132a192426a88f501210426307822310d1040e2c18ee11fae1f4a048c7eb0af60242080c917023e234a07fc4db1b0903f60ff8ac8800b001472940fb8b1a10ca07cc4851fa503b60f58fd4800b166c00240e18c1e310206fc0870fad037649c8cc281b7162c7ca40ad8af614e2050c58b196501d62c58cd51fb9012609c8992802301244e5801100ea02844e490ed01c102865e0801100ea14f42ec80ac809301d4008804911ea37544e188eb014227344ba817301b627242c88d4f1375036e32880108143004403a882b01270d2c19c404981262692008c011134a16244ba80491396174c5e887770141012606d80490f56272206dce0712ea184c00889a50b12261c4d885d51bb22472008c91d002215dc4cb4011802201244e48075024a23ac2d18dab0f56102c4e18975139605cc4d88a7d014100464e68049139220ac70380111396036c1d389c281b72734703897501ba163c06f898700ea24741838af90b82036c77a40df81be261a06ec9870b06434c4ba828f1386037406fc6eb0dfa380448e40dd80ea0d6406dc173024a23aa008c011130d012602489cd01be261a031c31b0ba1012604989a50092272c03a81250a7a20ac4d88a510eee1cbc4fb808f00c6270a024c0750126269409288eb12ea265c4c3853d0bc6190402489c31fd205cc4d880db069a26ec49b83e118ed036e7c68024812711c44cb4075932e03744c380931392253c2b780ed012627244dd83e101b6272c32085e3126e15bc4ac8987129e26c403a84de81db27342ee85911c0e169206ec91d132e036c4e5834b0126036c4e580dd20262e1c80885e70b0a093c80a84c11855037600380ed01f2024c29d8df91392037451f40ed8126036c4e58df707e203b47d2903881f3024c076853b1bf203a2076c0db0696272a074cfb31579024e04980db0f56272a049c9970126253c0748987060a036c4e5857b139a183c2f2882b123a397c29b853506222f1c64f8df7146601942b2858f10d503a606d89cb0696036c7cb89ca81b7253c2c580da81cf35ac05c87f081b7036c07389c881b7253c2c580db139a03a42eb8bc10bda14ec12a891d06060a2c34882610669036e87c828f129e162c2e990ed12b203b412a80db1af103b65e0894f0b1614ec1e58221136103a61e589cd13623e6c4dd40a1978202842f840e192ea03845e089cd1cae1dd46b787770e8620ac2c489a5024a27dc25c88eb138605cc07481050b1e2c941c440e99c6611ec59284b281c32f044e68e5701c21dda056c97506ba17c43ba8d6f0eee1cbc4e480e9139a29148178589134a02b42c38b2481d320ac32280e71cb2162401289a5161e359c4d888eb17aa270a073c9750c261764810891c81c340bc4ba40dd87c226ea024c0dd10560e9c26a80e10c9223d482c804881c3261c41583a71392273406fce07213e247206ec641123a135430f882b074e27244d889bb0bc203744c3835f20720d2c2f987a3202a23d420c8257132e13844a783e10606372c68983cb0dea03cc40340dd93620e0441583a71376190448e89c90ae2135430f864d132e) (ReplayFast.packedGroup 6 0x2a3440e40019062053c0bc881300a60064000807d00fe203c039834d106a3eb41b486eb0dfa0e14758809b060220240ff87ba81371fb46ed87b880e701f4040807f18f234341768d2b06d220d2029c01900a6138400088130162027c03e807f00e625d47d686eb08361fb2039c09f000201cc3e3801900a6117c05986fd0f32026c66383e90fd1026e3ee8301181230841b2809b0f7d02ce03d80ab80fe1b7c06d409f803220d204dc3eb221501ce00c8835102600640298151000202ac03987f700fa01fc630834d004a1f740ff8301188a143c62f407389c201f403f8e5d06d217742ef8c6303e60dfc1788c6118aa0ca43478c0c80a700640008053003220d403f809f013601cc03d8b89034a3274059883903fe1efc1a68d108167026c03f807d0166177c72e88128167213400c8001013602c41b480b2816301f403f87f90fee203472e85df1005026e00c8001013602c405a880909ce200a05ac0010032026c05880b512ea139c41f40b58032000402980010032026c05884e50166213c20e8473108d02ce03e807f06b21bb4370807b01b502c603e807b00fe215440680b11081026e00c8001013620d42738052816305841ac409f803201cc000857f0f8e027c05880b3159620b47de8d02816706bc0d8861f1b22069417686011a4e204a058c0010afe027c03d8bbf0b620c445ca409f8162027c00080730622000400c805300f602cc28a85b10b5a2d845cb81a9034e1002059c07b0b622e4a058c09f000215fc0398019035e06c430f80531b2214540d280b10c02226a058c5b11941027e03980010032014c04f857f00f614545de8b6f0352069c0f0861f041218042fd900b1dca29ea04fc0010032014c2bf81af0362069430f8d910a2a226c3008cb680e701cc2bf800100fa01ec04f8b59191a36442d88c72815700640008052813f000400c80530a2a11cc055809f10aa211c27290d3109d02ae3fe880d21a61394402409f80f601fc0ad407380fa01fc636809f00e631aa04fc0190002014c0f4807d00fe14541878c4480e701f403f860318c1014e03e807b00fe214c4448975101205847d6401980322fb4029807314da2a3c43b857f06fa01e406c807d00fe07a46308e1f01e60ca4193877280e7014c00c800100fa01fc03981e9013e31841a680ab188a03c45208106815701fc03e8c6300fa01fc1888c5f07061fe418187e0813f006400080730c6a160a039cbed0bc615fc3e481f30a1242e2029c0190bc60004029857f151e1f2427590b880a7006403980c10bc601ec03f8a6d03d608245bf83210ba1006632080010032014c2c0808100fa01fc6348001013e371c12887c718b6166463c8c89105a19042f1807d010227ec3028c850a86322a04fc0010032190403e808100fe1f2404f8c6918fe1f1c1778c5b04920c3c6c88c53189a31c413b83830fc1027e000801900e71904029c1af0362187a00cc5e316aa006453684eb0cb9006632085e300f6020403f8b8516aa371c85c825109d62edc6718b9d13f60ca45d68311168612545c889570fd100060008019013e014c5aa807314da2a3c76980ed0232297a039c0730002014c5aa807b010201fc5c280ab174a39f436440ab8102014c03d800101622ee400c809f01562eda058c00100f602040298b55147a2e940398019031e2d0c04f8bb7013612545d68f03149201ec040807f0abe2e12039c0190002014c04f8d5500f6020406b8b55031e2d0c5db8a69174a01cc23280eb175901ce040807b176e02ac5dc40538032014c06b80d517da11841bf80731faa08245634053813e0064000805303d202c405985e3117e29b407689da81670d840f480b300f601fc51e8b810216410473380b4821701fc03d81e9031e2cf45c4850b14fe03ae24a809a816b37cc019810b1cca216421140b385d20b1a058c00103d2027c1b08a8f016239cc16340b180f6000403f8b8b013e2a3c5c4801901562e02029c5e7013e00642bf8a8f00a63e640398fd504121742039c09f151e0064000807d00f62d645ad80ab16a1014e04f857f151e00041b0807d00f601cc26e8f0f00a62d645ad8b510c4620d2029c361020a2cb4000807903c205fc0fe803700a60712039c09f151e0064000807b0a1641ac21189db006602c40c78ed30166026c05a8a17168a2ec45d5849301d601cc42940eb810205244328881085a32ea05ac09b00f602ac5da8495168d02ce03d8ba717462cfc24a887310f6139443740b1813e2a3c00c800100fa01ec5ac8b5b01562d441908b4e8157188c04d888909c6220204fc019000201f403d807f013e07b40f98b55169a15fc3e48506813f00640008ccb1b462d5404acfd509d6174200cc12506c2006432090908033135c000836100fa01ec03f8813013e00645a68f0f012a2d4204fc07d00fe218c4448975136216243078fad0baa3c12039c88906d225d200cc073184e031c06284d70306000403c809f0b72108400c80ab053200dc058805300aa14ea058c42100f2135c6c288c10b4d02ae1b082c9058e398446240198b72108426b83610416049c0e580eb05322cb46c580190591027e1b08001030223ec26b8079010201ec03f85cb0b9e131c5c28ba5176e0a645be809b013e1b5c093820a813f020403d8b43092a0b7c5d6409b909a21ec1b4883e80e70d84000818111f6)))) (q (q (q (ReplayFast.packedGroup 6 0x42e722904f08c20c3c81540698c8600a4034810b06c635d2085c069002a1ddc0048947020d01a632180090bd600543bb8069021618ec2708743020e1624471896d13423dfc4d1410b8052002400a877700d22f743c0870506ca042c0fa8107070e16244bf410b876a031c03480390c8600242f5810b056e16146cb816d1e42276c190816715520092085c10b0769044e5e78b9b00ce2242085c069007200142f78c1100123bf415780f680d3190c00480290bde17ac26c8bdd076a03140638099046a36641e080051aea299c3af855d056a23042e887170b0604541a8834700d23bfa083c5d314ba1d62082c581218241ac0b1863c81f311b46f040ed91ce260c56c80e7129501ce2c580728117022c0af407b998a01ec5b88b8c81931e8c11480c9141e0552064c2291af600a601480c917ba236a068cb211faa36b2064c02906ba43b406480390c8a0dd42f580d10bde18e41d882af1dfa3042064d01506ea17ac322802906ba03442f780050c2a18e45ab80c90762157453382af02862c0c46040298bde00a43d185a114ce2f1c80482110afa3b1a068c0ed01f20d24068810517ba0ce2082c0150eee001401c85d315123c7c4a38ad117a20e4c50a40f98c8a416400480ed178240542708011004a1b1423988e281db03b432290051acd03b629b85ef000a15f2075ca6b0812302a065c0cb1fb103762f5837d1d4218ea031c06301ba0494417891f0cb217dc3ba87811ade1c14075813909722742075c8ed1c1a262206ec5d3134e16245e88976813b02744a340dba00600e203fc4d91b6101ae23a89d680b72ffc008400580fe016c00880150f021c143bf8753000a07d428b847509c2244c80a90b112f90016035807f00b600442f7849f002a1dfc3a980db000a4054587834909c200946f7847511c1001602d806b0bde127c03f80db0bda0d4487c8599000a27e464b878304e60cac06e816d02d1036e00a8779146e174c3b785990b523512036c29900d901fe02d8bc10022068423a8869133901ae06d805b002200e400a87770e861de42e98bdd21f216642d1806b0492102c6b689d50c261dbc03f8947134603046a6852881b7016c00880150eee1cbc5e080eb10d201ae23989a080b7036c00a87770e5e01ac075806b00b6251c436405b80b6036c03580a1802a1ddc3a187751ade028406740eb938226dc4d58c231339033e00a87771782174c3ac881713bd02862c489a11346010c4d5405b80d6036c00a87810e0a134c6d8805b102a204441b8f690fb5016e01c825b0182036c2f680150eee1cbc3758b8316fa0c6c713805b09a636c407c8421019e05c4267406b81b600543ba8d6f0eee1cbc26c80eb00d62f7420e84b901d901ae07580db002a1ddc3978bdd00d614ec58983cb07ae38cc23d848b129226442ce80a081d7036c0758105020e183c08584ed129a02844ca410b8c1e252c0508992820f26744e389550c220282082c4d9002a1ddc3a1872f024a36c408289c1136e248c4e388f1131a03b42ed8de914b6102c0c98f82820b00543c087051bda04142768919060e39bc4b84105802a1e04382891b060e39bc4b940ed938226dc6df83cb1f7e14ea075c0db002a1dd439c87770e5e03ac4e089b7133a176c80b83f71b7d03ae26c85ed002a1ddc3a187791782174c30783890b1e2f742c081050ad2102c139827101d603046d88e3308f61dbc25885ab1372261435c897281d72f041c4858f0536160a06ec1250535036e1b68643001217b400a87770e861cbc87c816b0b3234642d180db09c2102c35087d11b4a14ec87883cb08f6122c25889ae81b716642c080dd0662276a060c25d13ee00e205ac58b0ba602d400880150eee11d466a8758816b00345e085eb0b16174c32180b51e260ecc2fa83850b7a0d948138ade816b00242e989850c2240a41d285f48003000470c40b380021a0a058c22f196902ae5038274813f13fc0e3409b961218145864071938e178c1a78071138d01f61a5837500f9023606280c7109502062c48ad080ff162442e407d8c82178c31d86f3120e04fa015c02b15c901ee66282eb0546332203cc5e7186901ce18183e2803326a4477808d12a50006000801900c71ddc00a4019803200042fa85db104500663ba8d6f0032018c0008079103a04944fb8081011e12e441a40638fea01ec055807280330004212801900721b7c12a809b0fe9006621280190072000200cc7430dd601cc03c807d00fe006412e825b16fa203c7d6883506b617ac031409b80f601fc1564073800201cc00a40818e86006603e8081003101ce40987770dbe01ec03f87d9013601cc3fa409b8eee00045e0874300f201f4040835d013620d4322901511b639642708011004a12d4362882517b61f3204dc7770eea35bc3a1800100f201f4040809b002211cc7d0881d0972209204dc35d00022f043258d7502ba2072039c58b06060aaa00cc0731049000604d80190002053c03e808100f6209440987cd0022207c23f81fb0e81026e03e808101361a946e780730032209204dc09b029e204a04dc00100fa01ec04d87cd033a055c0fb87c481373dcc41840739f0612dc24088668033006441a88310002053c00487cd102600447c581fb0d561c0c7c88f8b0d5a1d74536805389c23d6a00cc14f1026203c03e807f104620642ef847110e2) (ReplayFast.packedGroup 6 0x191c6f18f770a61000e00980cf09fe3c0c6c980030b321f241938a788007178c06784ff058a3c0c7dd9013157e009400183d721b204048794003819e13fc78190131d5a00242f18ec1038e03142f18fd10472009406784ff1e060a746f180090c8e041431a8d1f07ba040436180030d76011412c40cf83ca2a3a065c5e3214e00247fa8efc8173002400740b19f5e003a057c01111de25e473a89be814b0c8c884400b922e002c4c04093992e330203ac4d5001d01ce2c3857d1866003a034c0130aee004c2b7891e805313f40c280ca802f11dc009400f801e00a400b835f0c9236041a585c300d220840094069989202bc05290a70e3d005e4c2800f0026297400b853b0a6a09542b5891b135e175423889a3024a01cc4a64017802e004c413875f0125005e0098029002e3dcc034401780260e04007801700ea14ec29a82550ad6246c183806f051a1b3c36a86df0eda039c4a68125012711c44d140758052179c2e8810f00ea15ac1c080170026246c03783070052003c01583111cce3bcc76c8e65024a06fc6de8df280eb00a42f385d10a6e003c7d3812510f901762b78012805300a400781250126268a014c94d138a0174014898480bb00543be865f0eee1b7c5e0807501cd00a60078dc90162004c02e89c50052004c4e385730d0102c60078dc9001e049402d409388e2265203cc4710025003e03c800f138901e603c8f7300e101e603c8024804f183c2e987770eea1e043ac8d6f0e0a19b4313400f804e261401e89c7019e003c1b4897280f301e4009408185be010203cc9b9004e261447481f7123601bc4d780790d2e40d203cc14702fa054a02ec47512cd009e02e8027138a005401489c70c1e1de437186571299017602e8027138a00a44e3860f002a1de4371807f1f56268a02ec05d002101d612a800514cd017601389c5005201744e34027804e01c6009806988ea0042032c4750025009e038862100263dcc1a5891b004e04b4037813714c9017608489b8809305b4001401380d201244cc80130f562672009c01312fa01a402480808027244c1838993132201a40098f73004a0174470903520b637f202ec0690026264c2ef8381009226642f2881b12d6295435c8af909c213b42c789951b1e2ba41b090a30af6292476380650ac5004e024899900d201d42f386511492428c2bd80131226024c0a3834d00f24094776871300ba09cc6a3829d15e60a2468b8ed9055e2e845bb8585084a4122049c069012612845854093804a01a4009857b1492194403a85e709423bb4389850700ba0cac61e8b150126053405840138af6190400987ce812701a4524812500a23a7c7d385210ee23c4203ac07500d2004440d8473074e263a040c651133101d64cc80498102244c03a809301721624024898f01a201fc008404980d2192404980b90b12164407f8dd513ce01244f240d192d623840488992817302e403a8912817301a404989130ae20d7432485910bba1ed41a58122810302044ce40b5a0260bcc77040b39c1602ca04ec5911861024e3da8945010226740958912810302044be80691226027404986fd016a22fc85880b9004a3dcc47081fb002102e61838dfd11c102d6049873b0dfa02740348913060e15c40408cd50622380485887b506ca07d404687c914da1fec2d084e1016a00946fe8c2111b2257c70983b4816b14f4034834d12ba264c05e85e10269024e03489130ae2335405a87b5012502d63a1809d00d222fc40d896b11c227dc05c8f730022264c73a80b4817327dc03488bf11c225ac40d86a7004a07dc10c819b016b023c4ca409d80d2244c183857119aa1ed459a8ad71b11024e4a2808d97ae324456f408180d202045ee809281031ed4489857119aa25147e4886a80eb25f452a909e80d3266c03a806880d72b5405c82a880d3266c4a2803d133a00144cd801500d225f41ae87751ade26644c98591189e2bac008900d132901a61c0899b002a1e043828a551c02244a020cfdb07fa03aa01ec005002a1e0438287770e862f7401e80690052004405a806b018201044b4898911be184c2ec808112fe023c4c28e751305010601e80150f021c1403480110eee174c020890f11a607ec5058bd0808300f401480150f021c140348011016a01ac060800511f209543be86d30eee1d0c3978bc117ba11cc858830703f60a3447288e3011e23a40d6804101a2138c473406b91fe250c70688d6807b00543bb872f0bd600f40928bdd02ea01ac04680db0a76389c1e583df0ba1023601e812502ea2f7400a877720021074083808d013a389a046c03d005200543bb8bc100d209540929001083a041c2c5806b00221df432f87430e5e1b7c0c885eb0ba211ec246848b023a0f2c4a686c101d901ae03489b1002a1ddc2e9806b0c261d642c5847512b900f603485eb011a00e408a80150eee174c01e894702ed00f65ee8029002a1ddc12a80110efa1b4c3a1872f1782097412d891512fe0c1c146803d17b62e0c0e5862b063e3f7a01ec9a3203e06b401e8bc501a1045603480f988e60042068c0f91e9d0236046861312dd023600a87770ba61d642c4899e80d301a40688361011a136c80d902c811b3b04004808d0769034600a877700d200242f785d314ba1d644a38ec1001217ac5ee83b5018a087c04b8ab90f6e1d7c25280d108d5)) (q (ReplayFast.packedGroup 6 0x3a021c473012900a600a87751ade1ddc5e08001004e049401e80051b920112011c001004e372401e800513a200440238063001d000601e8027000a2f7447c9011031a00a426e87df082e2f1c000835f1b06008c7308ba9012e39fc0a08ee101a637cc0e18c0280470d7c6e8821701b205047799086800300142f780010afa0142000c311000a23e45e3803d00521f7c7e5800f031a105c2059011002a1dd46b787770e862f0401380690bde174c04486870b063b842c782f501a60b346f985111b9a3ef45008001002235b486a898315be2592000c1470322144c10d80130afa2824011827f10520cbc61f806101ca34142268000805300f403e4027807a00140348f1f0052009c4bd90331355009e014802700d60d7401e80a1201a00440028f1f002a1dd46b780690c1e010c6cf89a08087313c23989a6805301ac013803d002a1ddc3a180050b0e01fc0078b25002200a402388831365009e01e85ef002a1dd46b787770e5e2f0400280450b0e003c0138073136d009e3ba8d6f0eee1d0c021898312e20da40134045812a16240224095934e26ac4b68d1b12fd01ae01e807d012a01a42ba800514061dd46b7877d0cbe1ddc3a186df11f2161c12a800f00d6010c4a5409580d215d40028a030efa197c3bb86df11f20954035895481170c0c183895a80fb00543bb894717820112034c0150eee1dd439787431ade001401e85c7122e246448f89230ada36fc02180b1122900a6478897b1cea270200fc01f083a2df40148d99013212f202cc4c9001d01563219066808b174c3ac88171a0d008e62e8c7504fa2a8200dc3cf002500267af845100b1000e034800900aa004c001808b1e3a3c5401a802304be02b2004c01b1836032c02a849d00d2006c6de8e891f0a3c5c28f8003001201140628095013e37dc03e409fa07e3b4204ac0c5207e3e1479480f7062201f62f186510aba02fa022c01b164601a427f850101b2015424e8003008a0d8c1bb807c808b015403485191c85006e00d80c5206e0ed200dc055206e01a428f84ff0a02127400485e301b2006c04b8ab9158602540df401b813e006c1eb80030012178c77d8536803701540348f17093a04b428f80090bc615ec29980450aba006a04fc05500d2004c5248f1d011501a602a85e30d622a3c05b83751d8221dc24e80030012011404f80c3019e3704009853306222a1c42180e900d20d0c0038fd5004a126c0a2844d01de0b44059868a819f181419085d110fa14da061c5e300aa2a3c35880b70116004a05bc5e314322b6c6e083211eb1027e0098a631b862b6c70e808a80ab364c760834d0bc6329402a40698aa6157202ac09f0f92364c034834d000600242f18025016e29bc02a83c30ee20d1c18f831d1562197205bcde30006027c53687c91d82191c28d861f06c6087c4b0409f816e2a3c6c9832706f601a41a68329013e378c00185e30622009406f87b706c6030c28d8e4281873f4453740b78c6a033a04fc7cf0a6601a6034804e80832a642578b008007000c02080688103040444c40698c8e01dc7ce40038082013c00180410a661f3a027c6c7002501060208f9d06da3c0c5244041800600242f18013093a191c04085230a3e3c1c358809f07220d8415d8fe9025a022c29987ab008202dc0228069009e260448b8307148e09fc63a819711e5013e0968025009e040408f830711bd027e04086470a46187a040c49d0006191c04084db06c23c1c60940818006191c0408f07056e136400980091dfa022a040c7ab093a04b40018013053a022c2998dc10502010414a856f008a22ec02b8b2f1eea2eca022c49d0bc63b0465240038012178c3238003021a020406180f501e6027c24e80d109b2361c3888045025a43e42ae8537194a006a068c09f093a000c04080f301ea031c06185e301b63e747818da505be0fb4793803314c6034426d909481a31274004818901a2181408940d18b32034206dc09f0026000c040849d01e603d406186470116306c6de8e1d214603fc17286a3017f14dc00dc0130c0a123c074801b00ce226402b8a3e813f000c04080f301ea031c06180bf021a1edc3238e79013e3e7478180da813f004c85286471cf2002400786110d8e36f44f990e70d4625040b48a6f1122224c0ac88948103000c08680811bc60c5a040c0030102187428c88fd151e027c06a86f4813f187447e810d0bc60de473380d8810304346d98316808b0ac472140038bc6011416280030102355425d80451276178c162800301021ac40738e25061902060048501013d000e04084bb018a1edc02289e1000614ea040c013093a031c02282c50012003c2f180eb0a3e087c3588a8f1b3615fc0408dc11432210c09d84af15de0ffc69a4081825a004c2f18605064e0a14190802502020202075c04501ed03266528066808b0324022861d058612ec76080eb01ce13fc06740eb9d82178c0758e830d4503ae02284db019203c4075816914de0092075cf730259039e06c8e2119f1036e00987cf00123b5c36340c9808a136c26c85190a4621dc064849d002600242f18647126e15740458f791b7a14dc06186a30c0a019c71888988193011428c8ce2808b12ec02280990769011602290a7093a178c08880c90a7636f429b86a30c0a019c01240d18c8e21d2064c0c91249011632380ff1ee6) (ReplayFast.packedGroup 6 0x8e27184e51381007e00086070bca022200cc0890a66013a00ac0d31bc900060228015004e183c0298029000231040028070802b00540238018802b007c00080191b6624cc26e80c4800300a40218015007a17540218053000201cc01184e1060a029c01c804508fa018402e8ab300d600ec008405d80861754000805c80731754000802300a6009c3078ab30dfa310c01c40a78baa010c03984e100a601140538d390021029e0358c4080c307ec0088193042602e2021c0790086029c0308039126602a401e802700460da45eb40a9803e029e09280468127028c220406391ee096c14c80ac80a300d405740198032144c0314049843e425200cc0110c86006407f80508033024c00880051b92006402440938022029c1b180a90afa024c27c40a98172190c29b853520020f9406b84ff0b3e394482740a78c86029c30f40498bd602a402440ad859210dc2c2404d83c242ea025cbaf0182294a023c0710c86011c02584e1126617ac31b863b05ea042c026404b80e202e402585eb126605d4056840b1e92197401880ae815b02e40298cba814f023c308893300a6029c000803d00e6012c011801909c20c143d48a591975029e26d84dd00c5014649980008037006c24840059b9201440338933000201440338029008a11f403c804300d6372400280230606162c54d83cb017e004c512853b046a3df471f8da515c1019e24e8de280a337240408067015a3d340288de30a463f147aa839f014d02b66e480511bc6148c53840679b92032c02880030102192c1a58067075e0d74761860900af249c1f98d8b15ee34f4037805680cf372402885e70696032c17b8003071e0dcc033807f019a023c05680cf0b123e5c064810305662d8a064c0c91121033e1b280510696284c04080b11f2e0a5449386e4819b3724538805080cf0dc41b98dc901960e3c028834b0f2a0c4c0798fc506ca01442f380031426047404780ad179e03340338337066634ec47340cd988e29d444a40cb9b920144040864b069635647a680a786062b74037802480ab2c6c4658aa0809b032c039803d0c9601ac000801500a6013426c852d044e009402a8028809b00640218023002a00a400d864b009a089c296808f035a1ccc39b87210d5a03ec0ce84af16da40fc657404d809a0144096903f014e2f7a065c0cb00f2010a065c073007a07d432584d90a5901ce000802300e201ac5eb807106ca045c0138369007101ae30786110172009a02ec6fd0fca008a000c01500a60a7400f80390c2603140218001007a1dbc5e8875b0dfa032c0398613154a1ba432180b91a3205cc03585eb022e18dc1b2858f1c020d5c1ac823f0b8a170402e854c8197007c0628043002a00e43098aa51b9e13842398011017205cc5e9804480e701cc0084001818a0004021801f017203e2050c59f01421602000c01f008e236c01c861300a61e1c6e78000818b00e4309801f002a014c3c38dcf018a36cc03a802902e62dcc7f340c58072014c062801517a21bf4008803d00e707ec03940c5803e00e4309801500a6136432180b900fe00f402284810d26138408b83651485004e1fb801281870ff400940c187fe004a05fc405002502de204801280df01bc00940b387c2004a058c577002502be2558488815b12ac0c5400f899a003a051c41d001d028620f800e813f140c0074091890e003a047c4d3001d00fe141803e80e742c400240699846004a02ac13d0089007e02a8039004e014c499801f09a636c4034401f803e018a02ac933001e009c30780530f1a1d1c02a858f0b02102c53b804480d300f4051800480ab003c02989330886011200fc125002a009c01c801f0122004200fc125008e00e44fb8015004e01fc00f803d0142003a029c047015e06440348589008627dc0298027013e02b400f801080a7011c05781910b12010c03489f7011e003c014847f00e6014c2cc8055096e0004205811b0d41015602285eb015e06440b6802900a616640358589008601a402389f7011e01cc00785a10e8a1d0c3988755206a009402a80111d821a8426c83b503160ae45148225002615f42ae8b5f190d015602280b1007a02bc0fd8cb080a702c401e8589008600e405790d30b0602b4039828f004e02cc3a487430de21d541ac83650bd6015431f8053002102ce2c48043015e434c2c0840b00e6003c02584b6816316240218069008e00e44fb80af03220d7403f8011013e009c047800f005207e472c8024815f00540348589024a010a056c00f007216240348043013e0494008801500fe00f4050c3691016011200fc4d9083a161c20c89fd003d027e0348039024a0054048c091008901b6307813c803f01b400f8036807f00fc066829f047609a204ac09b15d90226097801280fb14142444001800202ba00cc001003101ce0008132809b0004026406b8002273a034c0010e7d018e0008d7a80c3000416b405180022402025c00113fd011e0008832808b00044df4043800226a201ec001131500e60008978805300044da40278002274a011c00112a5005600088ee800b2484000c001007a008c4db80150eea35bc00289b312de009c092899f1106346c23984e113021eb40084023800200540138125005200443ba8d6f007a001402180231b76000400a8027024a00e4014801104b6030402388830096))) (q (q (ReplayFast.packedGroup 6 0xd401880151e0202bc00381270126061c03a84370132003c04f80d8800f00540a3801901a2044c07380052026005c6fc8533014e007c00c80a7002e03440898df915da2b7400380b30271001600c800100b60064002801701ce00740688113006214cc023875f07ae0f5406e8343067e174401b80bb06f602bc54980a100ea036430f809701bd007600e8083010e021400b801901ce00040238c050a6604dc26e90e502da01ec0838bcf0f950076017801d07b2005e00c80d1002e044c08840158032000400a401980e2001406d80cf008e044c01683f301aa329400c402d80e2033c0898033005a045400280db002e14cc01f80ff007604ac02b403b807600b201fc071022a005c299802d019e044c053803ba02238c2018c031008e1e72016c071022a15ac00280db004a248c016803301020174053891f015a23fc2c8830511923262019c071000a036c0168115006600ec0228cf50ec214ea01dc0a714ca2fc401d8007008604e2019c071000a036c06780ff025a00ca016c0cf0225007e0608cd11a1600fc689401981ae04ec05e401589420012003c08b121a0c1404440058082046c07c80051a82309c00a801f0186358a002c00502560062002cd6301f200144de80731246139c49f4005809600147f88d36800b00b46a1804b01f2040c68a8061000e014403680cb0c32151c2a5807700b204e4273800480b3001c07c81031a2a138451b8a35053a08fc687855f0afe035469f80ef119e0cfc2da8059063612b203bc0f900e701840818ec480db03e403081031d8a248a030c0f90169012e025910119290146023806c80970fcc0958d62805b15ac039401f802a3f0200ccaf1017e030469983ef1a6d0026020801f019a0024067807704c6007c00480cf0a4e023c26c804f1b7a006200fc0cf003d006606685d11d3202ba004c0cf0b9a01b419080cf0a4e136c29784d9005a1734036804f011e00241f28067021d002609a802d0012033c29384db0b9a14bc036832502da01dc06983230ad613640278019018e1b9c02580e300a2030461b8cfb180e335c0a58b7a80a3026c5668b19151604842a482dc805b033c29384db0b9a01b403b8067022d008601a8047005a091c571803507e20082016c035004202a41f84021804200d4018802d009e306c0288061008e389c03880cf09b22cdc069853304a603bc084834680c70324054856680c3014412380a920210146068807701f217ac0288035006200b4010806304de0c9c03080f301d601f406c406380a2013c60d80f101ca14cc04a806305720a64162409580a2013c072853301e22afc442856b00ca00044ba890b012a184c04640f1821a030a063cafb01823522039c04700e501460388021006a00b47138047018e00c402880612016369c129405180620144078808f01f5025e0928097014e03da063c0a9018e00d41f68e8e81e300d406383ed01e2013c010802d0062306c01a80471c4e1744057809380ea024a002c00512b1000e00288de8003000c000410d821a0002045c005011502360468000805700ac000409b8136000209dc00502dd04e60028908826f0014767407780ee0002006c005001904d60f28000826700144ee412f952e0002095c00513dd049e45f800082470014733411b9616000208cc9070001045e00289e2822b225c00041138c12000205ec0bd000104467ce8000821f001465f410b800a39c2084c6a30001041e0028230820b001430d4103800a4282080d0a3000103ee852800081f3364c00040f5800a36e2079ccf7000103be0028f9881db292400040eb94da0002074c0051cc9039e6e0800081cb1f3c00040df800a0d8a06dc49d0001034e303800081a3190400040cf8c8e0002066c5ff0001032e2fc80008193179400040c5800a2602061c005062d02e6002822e816f00144c440ad800a2442055c005131902a62bd8000814f00141884095800a24b2044c005125d01fe302800080e71834000406d8c160002035c0051285019e1a6800080c3093c055405da14e000202ac00514222602029c0051305013655987668017002c47240478bce0002022ce1d000217f46e14041927a000201cc0010c8e01dc2c084a903c9009e7818da507da0f1c0138058801700e4012800b00f2267a01cc0011ee600e2005c917016226b400280011302245c1838dfd0dfe1b44037800b04aa428c44389b307e202cc04a403394ca00cc01dcdf9017e2fe201cc06513610016000803b000900a60378028800b00041a58001008204b46f184a1000a00940228bf9007201bc532403980723422022c001008204b46f184a1000a00945328f9700de247c6fc8919008702cc5fd40418002378c56084a0807300046ea80390ca2000201cc03900fe01c201cc001007226b44d980b300ca0044033800509b200940968a29122e01bc5354039807200f6000800300e100e62ea80391246247c48c88ff0b16183c23e84bf07ea00140084039800200e401dc06700e100e601c802500de00ec47689d112a2162c036403b8002378c25084d9000a04b40598a2914d500e62ea89c1137a04ac4a5403394ca03045fd4029816229ca013cda507da00a4019804c8027004c05b8f8901862bfa009c027160e004c5864029805200e405b8f89008100e605b8f89160900a602a80bf1905009e05f80c11aa5) (ReplayFast.packedGroup 5 0x2c310800d11fe0014009400d80060a74053800d015a221400c856b001e248c518808c801f02a448f858b015a245c2b5860f009a0272002c923110a000c054891f0bba164400280190cc6138403280090021001600180a9123e248c0568589122a049446980051115002e01e8922800700740018024800b003c4914003800a006c00180150015000e01e80030022005c01080c4802f00f400280030022005c023801f0156139c52585df0b1e164405b856107b63e1c6e5401f807a00140018011002e009c491801f060e008c88640278006004423e8005008e139c52585df06d2377c2c785910eae25dc39e87650931007e01e84731356049400f40179382014c1b48970801f37ec05640038036003c062811f00060174053802e801f033c00780050036051c1b480790262243c4b683071b0e029c014400f819e006c0a3803d0156284c26d8923060e00a46c280a6800b01c4002803d001e248c307800f110a3cb4056400f814e01bc058802f001e2b9a002c01b023a009c00289ad00a6047c473891909b6012400b4027803604740a3803d0156284c26d80491246005e03780b1060e2b9c57e82e70185001600d811d004e015448b80170009009e2ef801b028e047c02e800301020c1c70088dd15f21bf435c858f0e5e13b42c080a300d2238a010c9b712de03f44d6401b805a006c056802700e1006e0a38021003601bc058802b006204cc55a401b807a248c00d890e8063009c016401b80423ac437e872f06d200b40188917003624540388917019e361c48c903511a5008601a81ff0022033c01e803312460c1c0108a38806b07fc008802d004e243a019c1ff002207dc0168369006201744694031807a01bc058802b0246042c57e402d814e00bc053803d0056248c47f8917005a2462017c06b015a0c0c014402d8b160382015c307005301bc058802a804f051c03780b100ba04b45394021816201bc0a38ae70052029c6c3812c803f028c73640058162017c002401d80ce001200cc07f0009005e0548005002e05942508019041e087c5ee8e63025d0066002801702ca03240fa80b9021e147c2918027014a3a3c0318561000e1dc45ee85370b1e0f2c720847b0122002c009848b003200044918a1300de2a5200cc7370e0a1cb46b787a700a63ac44b84017800a032406980cf00ce03d405c8017024a0404076825d1e0602947ab4017800a032406980cf00ce02e408280c90a6a3b1c0808021178e390200ac005007a019c5098131023e0da40014013800a019c012400f860a0c1c47f4007800a013c03f8012800b005c00c801d01a2044c0028119183609bc023824f063a)) (q (ReplayFast.packedGroup 2 0xc1c03280110002033c29e858f0072160c7de9013001a3bcc06180e9000e198421a8530801b33842a48d20801700f405580ad000602a405b85910032002c00e802500de00a40818b18801702b400180a9016e00f429e801d004a002c2c882f7000600640379011157e2c642998ff1000d002e18380aa800b) (q (ReplayFast.packedGroup 1 0x25da003c0650022000429e901100160c1c003801d00520092003c007000600640328011000214f40818d010b06000c00c8fed0251001e00180190016) (ReplayFast.packedGroup 0 0x5000e002c001801901520c1c03880010012274427089bd0d72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29384 : (runProg 6 (evenMask 217) (s29384,get4 s29384 0) p29384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h44 h46 h56 h64 h68 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29384 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4218 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z779,(R Z5767 u106 106),Z779,Z779⟩,⟨Z1828,Z7143,Z1828,Z1828⟩,Z3114⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4647,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R Z6753 u68 68),Z980,Z980⟩,⟨(R u57 Z2095 57),Z7370,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386⟩,⟨⟨(R u1 Z396 1),(R (R Z5059 u84 84) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1193,(R Z6857 u68 68),Z1193,Z1193⟩,⟨Z2437,(R Z7629 u44 44),Z2437,Z2437⟩,Z3617⟩,⟨⟨Z629,(R (R (R Z5342 u26 26) u90 90) u106 106),Z629,Z629⟩,⟨Z1606,Z6973,Z1606,Z1606⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R Z6255 u28 28),Z800,Z800⟩,⟨(R u117 Z1914 117),(R Z7223 u44 44),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3211⟩,⟨⟨Z294,(R (R (R Z4785 u26 26) u90 90) u93 93),Z294,Z294⟩,⟨Z1079,(R Z6777 u68 68),Z1079,Z1079⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z7440 u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,Z3447⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u91 Z1368 91),Z6886,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2490,(R Z7714 u44 44),Z2490,Z2490⟩,Z3675⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5364 u26 26) u90 90) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1646,(R Z6998 u28 28),Z1646,Z1646⟩,(R u117 Z2866 117),Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4419 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R Z6715 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7293,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z319 71),(R Z4847 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z6804 u68 68),Z1119,Z1119⟩,⟨Z2332,(R Z7497 u44 44),Z2332,Z2332⟩,Z3498⟩,⟨⟨(R u91 Z525 91),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1390 91),Z6910,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2620,(R (R Z7763 u28 28) u44 44),Z2620,Z2620⟩,Z3733⟩,⟨⟨Z700,(R (R (R Z5389 u26 26) u90 90) u107 107),Z700,Z700⟩,⟨(R u65 Z1692 65),Z7036,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2941 57),(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4523,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z6735 u68 68),Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z7333 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z6832 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2401,(R Z7584 u44 44),Z2401,Z2401⟩,Z3531⟩,⟨⟨Z585,(R Z5258 u106 106),Z585,Z585⟩,⟨(R u126 Z1546 126),Z6935,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2660 u113 113),(R Z7828 u44 44),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3823⟩,⟨⟨(R u71 Z733 71),(R Z5586 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z7075,Z1773,Z1773⟩,(R u57 Z3032 57),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4227,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,(R Z5961 u68 68),Z784,Z784⟩,⟨(R u40 Z1837 40),Z7155,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4671,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,(R Z6758 u68 68),Z989,Z989⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7384 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R (R Z5064 u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R (R Z6865 u44 44) u68 68),Z1203,Z1203⟩,⟨(R Z2449 u107 107),(R Z7639 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3633⟩,⟨⟨Z647,(R (R Z5347 u26 26) u90 90),Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),Z6979,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u62 (R u56 Z2786 56) 62),Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4286 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,(R Z6363 u28 28),Z804,Z804⟩,⟨(R u40 Z1928 40),Z7246,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R Z3234 u64 64)⟩,⟨⟨Z298,(R (R (R Z4789 u26 26) u90 90) u106 106),Z298,Z298⟩,⟨(R Z1098 u30 30),(R (R Z6783 u28 28) u68 68),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z7449 u28 28) u44 44),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3454⟩,⟨⟨(R Z487 u90 90),(R (R Z5114 u84 84) u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1373 91),Z6890,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2502 u104 104),(R Z7734 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3692⟩,⟨⟨Z682,(R (R Z5371 u26 26) u90 90),Z682,Z682⟩,⟨Z1652,Z7009,Z1652,Z1652⟩,(R u56 (R u40 Z2881 40) 56),Z3923⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4430 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z6719 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7298,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),(R Z4869 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R Z6811 u68 68),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2342 u125 125),(R Z7512 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3505⟩,⟨⟨Z547,(R (R (R Z5198 u26 26) u90 90) u106 106),Z547,Z547⟩,⟨(R u91 Z1426 91),Z6918,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2632,(R Z7778 u44 44),Z2632,Z2632⟩,Z3741⟩,⟨⟨Z704,(R (R Z5398 u26 26) u90 90),Z704,Z704⟩,⟨(R u65 Z1703 65),Z7051,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2948 57),Z4022⟩⟩,⟨⟨⟨Z155,(R Z4562 u106 106),Z155,Z155⟩,⟨(R Z941 u27 27),(R Z6740 u68 68),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u40 Z2031 40),Z7337,(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3353⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4944 u26 26) u90 90),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1165 71),(R (R Z6839 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2408,(R Z7590 u28 28),Z2408,Z2408⟩,Z3589⟩,⟨⟨(R Z594 u68 68),(R (R (R Z5327 u26 26) u90 90) u93 93),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1557,Z6940,Z1557,Z1557⟩,⟨(R Z2665 u113 113),Z7852,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3829⟩,⟨⟨(R u71 Z742 71),(R (R Z5665 u100 100) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,(R Z7091 u44 44),Z1790,Z1790⟩,(R u121 Z3055 121),(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z790,Z6029,Z790,Z790⟩,⟨(R Z1895 u53 53),Z7181,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z269,Z4740,Z269,Z269⟩,⟨Z1044,(R Z6766 u68 68),Z1044,Z1044⟩,⟨(R (R Z2162 u44 44) u46 46),Z7412,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6871 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2453 u107 107),(R Z7649 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3645⟩,⟨⟨Z652,(R (R (R (R Z5353 u26 26) u90 90) u100 100) u106 106),Z652,Z652⟩,⟨Z1635,Z6986,Z1635,Z1635⟩,(R u56 Z2830 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4307 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R Z6519 u44 44),Z808,Z808⟩,⟨(R u40 Z1940 40),Z7258,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3255⟩,⟨⟨(R u7 Z307 7),(R (R Z4794 u26 26) u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1104,(R (R Z6789 u44 44) u68 68),Z1104,Z1104⟩,⟨(R Z2316 u46 46),(R Z7470 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3470⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5133 u84 84) u100 100),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1378 91),Z6894,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2506 u104 104),(R Z7742 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3710⟩,⟨⟨Z687,(R (R (R Z5375 u26 26) u90 90) u106 106),Z687,Z687⟩,⟨Z1656,Z7019,Z1656,Z1656⟩,(R u56 (R u40 Z2888 40) 56),Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z6724 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z7313,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318⟩,⟨⟨(R u71 Z329 71),Z4888,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z6816 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2347 u125 125),(R Z7524 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3510⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5203 u26 26) u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6923,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2645,(R Z7799 u44 44),Z2645,Z2645⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R (R Z5411 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,Z7059,Z1734,Z1734⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z162,(R Z4594 u107 107),Z162,Z162⟩,⟨(R u91 Z958 91),(R Z6745 u68 68),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7347,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3372⟩,⟨⟨(R u71 Z362 71),(R (R Z4951 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2418,(R Z7595 u28 28),Z2418,Z2418⟩,Z3596⟩,⟨⟨Z599,(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),Z599,Z599⟩,⟨(R u91 Z1584 91),(R Z6949 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 Z2673 56),Z3840⟩,⟨⟨(R u71 Z749 71),(R Z5680 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7118 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R (R Z3092 u44 44) u64 64),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,(R Z6131 u28 28),Z796,Z796⟩,⟨Z1902,Z7200,Z1902,Z1902⟩,(R u126 Z3202 126)⟩,⟨⟨Z289,(R (R (R Z4752 u26 26) u84 84) u90 90),Z289,Z289⟩,⟨(R u117 Z1056 117),(R Z6771 u68 68),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2210 u44 44),Z7421,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3441⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6880 u44 44) u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2481,(R Z7695 u28 28),Z2481,Z2481⟩,Z3661⟩,⟨⟨Z663,(R (R (R Z5358 u26 26) u90 90) u100 100),Z663,Z663⟩,⟨Z1641,Z6991,Z1641,Z1641⟩,(R u117 Z2862 117),Z3882⟩⟩,⟨⟨⟨Z35,(R Z4371 u93 93),Z35,Z35⟩,⟨(R u1 Z814 1),(R Z6639 u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,Z7275,Z1959,Z1959⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4838 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1110,(R Z6794 u68 68),Z1110,Z1110⟩,⟨Z2323,Z7488,Z2323,Z2323⟩,Z3488⟩,⟨⟨(R Z514 u27 27),(R (R Z5150 u84 84) u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1385 91),Z6899,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7751 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3716⟩,⟨⟨Z692,(R (R (R Z5382 u26 26) u90 90) u107 107),Z692,Z692⟩,⟨(R u1 Z1663 1),Z7026,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u56 Z2900 56) u64 64),(R Z3979 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4486 u100 100),Z88,Z88⟩,⟨(R Z887 u50 50),(R Z6731 u68 68),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1996 7),Z7325,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3327⟩,⟨⟨(R u71 Z333 71),(R Z4925 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R (R Z6825 u44 44) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2388 126),(R Z7563 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩,⟨⟨Z578,Z5240,Z578,Z578⟩,⟨(R Z1471 u30 30),Z6929,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2649,Z7815,Z2649,Z2649⟩,Z3762⟩,⟨⟨(R u7 Z720 7),(R (R Z5532 u93 93) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7069,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u57 Z3020 57),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4618 u107 107),Z194,Z194⟩,⟨Z973,(R Z6749 u68 68),Z973,Z973⟩,⟨(R u40 Z2052 40),(R Z7356 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3380⟩,⟨⟨Z387,(R (R Z5012 u106 106) u107 107),Z387,Z387⟩,⟨Z1183,(R Z6849 u68 68),Z1183,Z1183⟩,⟨Z2429,Z7612,Z2429,Z2429⟩,Z3611⟩,⟨⟨Z621,(R (R (R Z5338 u26 26) u90 90) u93 93),Z621,Z621⟩,⟨Z1589,(R Z6961 u28 28),Z1589,Z1589⟩,Z2686,Z3860⟩,⟨⟨Z771,(R Z5709 u106 106),Z771,Z771⟩,⟨Z1821,(R Z7129 u28 28),Z1821,Z1821⟩,Z3102,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4219 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R Z5810 u107 107),Z780,Z780⟩,⟨(R u40 Z1830 40),Z7145,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z3116⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R Z6754 u28 28) u68 68),Z982,Z982⟩,⟨(R u57 Z2099 57),Z7375,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R (R Z5061 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1195 56),(R (R Z6859 u44 44) u68 68),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2441,Z7630,Z2441,Z2441⟩,Z3618⟩,⟨⟨Z632,(R (R (R Z5343 u26 26) u90 90) u107 107),Z632,Z632⟩,⟨Z1614,Z6975,Z1614,Z1614⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,Z6269,Z801,Z801⟩,⟨Z1919,Z7231,Z1919,Z1919⟩,Z3231⟩,⟨⟨Z295,(R (R Z4786 u26 26) u90 90),Z295,Z295⟩,⟨Z1082,(R Z6779 u68 68),Z1082,Z1082⟩,⟨(R (R Z2291 u106 106) u107 107),Z7442,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3449⟩,⟨⟨Z462,(R (R (R Z5087 u26 26) u84 84) u90 90),Z462,Z462⟩,⟨(R u91 Z1369 91),Z6887,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2493,Z7715,Z2493,Z2493⟩,Z3689⟩,⟨⟨Z679,(R (R Z5365 u26 26) u90 90),Z679,Z679⟩,⟨Z1649,Z7002,Z1649,Z1649⟩,Z2868,Z3895⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4422 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R Z6716 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1975 u118 118),Z7294,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z320 71),(R Z4848 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R Z6807 u68 68),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2334,Z7499,Z2334,Z2334⟩,Z3500⟩,⟨⟨(R u91 Z531 91),(R (R Z5195 u26 26) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1391 91),Z6911,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2623,(R (R Z7764 u28 28) u44 44),Z2623,Z2623⟩,Z3735⟩,⟨⟨Z701,(R (R Z5390 u26 26) u90 90),Z701,Z701⟩,⟨(R u65 Z1694 65),(R Z7043 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2943 57),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4527,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z6737 u68 68),Z921,Z921⟩,⟨(R u71 Z2021 71),Z7334,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3341⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4941 u26 26) u90 90),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1158 71),(R Z6833 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2402,Z7586,Z2402,Z2402⟩,Z3545⟩,⟨⟨Z588,(R Z5259 u107 107),Z588,Z588⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6936 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2661 u113 113),Z7830,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3824⟩,⟨⟨(R u71 Z736 71),(R Z5598 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R Z7078 u44 44),Z1779,Z1779⟩,(R u121 Z3045 121),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4246,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z785,(R Z5963 u68 68),Z785,Z785⟩,⟨Z1871,Z7156,Z1871,Z1871⟩,(R Z3120 u122 122)⟩,⟨⟨Z247,Z4702,Z247,Z247⟩,⟨(R Z992 u28 28),(R (R Z6760 u44 44) u68 68),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7386,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z5066 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z6866 u68 68),Z1210,Z1210⟩,⟨(R Z2450 u107 107),(R Z7645 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3635⟩,⟨⟨(R Z649 u93 93),(R (R Z5350 u26 26) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6981,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u56 Z2787 56) 62),Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4288 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z805,(R Z6409 u28 28),Z805,Z805⟩,⟨Z1931,(R Z7250 u28 28),Z1931,Z1931⟩,Z3245⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1100 u30 30),(R Z6785 u68 68),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2295,Z7459,Z2295,Z2295⟩,Z3456⟩,⟨⟨(R Z488 u106 106),(R (R Z5118 u84 84) u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1375 91),(R Z6891 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2503,(R Z7735 u28 28),Z2503,Z2503⟩,Z3696⟩,⟨⟨Z683,(R (R Z5372 u26 26) u90 90),Z683,Z683⟩,⟨Z1653,Z7013,Z1653,Z1653⟩,(R u56 Z2882 56),Z3931⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4434 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z6720 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7300,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z325 71),(R Z4875 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z6812 u68 68),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2344 u125 125),Z7515,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3506⟩,⟨⟨Z548,(R (R (R Z5199 u26 26) u90 90) u107 107),Z548,Z548⟩,⟨(R u91 Z1427 91),Z6919,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2633,Z7780,Z2633,Z2633⟩,Z3750⟩,⟨⟨Z705,(R (R Z5401 u26 26) u90 90),Z705,Z705⟩,⟨Z1712,Z7054,Z1712,Z1712⟩,(R u121 Z2956 121),Z4056⟩⟩,⟨⟨⟨Z159,(R Z4570 u106 106),Z159,Z159⟩,⟨(R Z942 u27 27),(R Z6741 u68 68),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z7339 u44 44),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3355⟩,⟨⟨(R u7 Z342 7),(R (R Z4945 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z6840 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2412,(R Z7591 u28 28),Z2412,Z2412⟩,Z3591⟩,⟨⟨(R Z596 u68 68),(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R Z1574 u27 27),(R Z6942 u44 44),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2666,Z3830⟩,⟨⟨(R u71 Z745 71),(R (R Z5672 u100 100) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R Z7097 u28 28),Z1791,Z1791⟩,(R u121 (R u91 Z3057 91) 121),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4263 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z6031,Z791,Z791⟩,⟨(R Z1897 u53 53),(R Z7192 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z270,(R Z4741 u106 106),Z270,Z270⟩,⟨(R Z1046 u53 53),(R Z6767 u68 68),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2204,(R Z7413 u28 28),Z2204,Z2204⟩,Z3430⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6872 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2454,(R Z7690 u28 28),Z2454,Z2454⟩,Z3647⟩,⟨⟨Z653,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z653,Z653⟩,⟨Z1637,(R Z6988 u44 44),Z1637,Z1637⟩,(R u56 Z2832 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4308 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,Z6525,Z809,Z809⟩,⟨(R Z1949 u46 46),Z7265,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3256⟩,⟨⟨(R u7 Z308 7),(R (R Z4797 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z6790 u68 68),Z1105,Z1105⟩,⟨(R Z2318 u46 46),Z7472,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3471⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z5136 u84 84) u100 100),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1379 91),Z6895,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u114 Z2602 114),(R (R Z7744 u28 28) u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3712⟩,⟨⟨Z689,(R (R (R Z5377 u26 26) u90 90) u106 106),Z689,Z689⟩,⟨Z1657,Z7020,Z1657,Z1657⟩,(R u56 (R u40 Z2890 40) 56),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z859 u113 113),(R (R Z6727 u44 44) u68 68),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u7 Z1992 7),Z7314,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z6817 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),(R (R Z7527 u28 28) u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3512⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5206 u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1461,Z6925,Z1461,Z1461⟩,⟨Z2646,Z7801,Z2646,Z2646⟩,Z3757⟩,⟨⟨(R u7 Z714 7),(R (R Z5417 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u50 50),Z7061,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u62 (R u57 Z2966 57) 62),Z4094⟩⟩,⟨⟨⟨Z163,(R Z4595 u107 107),Z163,Z163⟩,⟨(R u91 Z961 91),(R Z6746 u68 68),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z7350,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3373⟩,⟨⟨(R u71 Z363 71),(R (R Z4992 u100 100) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R Z6845 u28 28) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2423,(R Z7596 u28 28),Z2423,Z2423⟩,Z3608⟩,⟨⟨Z609,(R (R (R Z5332 u26 26) u90 90) u93 93),Z609,Z609⟩,⟨(R u91 Z1585 91),Z6952,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2683 56),Z3854⟩,⟨⟨(R u71 Z751 71),(R Z5686 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7121,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R Z3093 u28 28) u64 64),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z797,Z6145,Z797,Z797⟩,⟨(R u117 Z1903 117),Z7208,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z3203 126)⟩,⟨⟨Z290,(R (R Z4754 u84 84) u93 93),Z290,Z290⟩,⟨(R Z1070 u93 93),(R Z6772 u68 68),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2212 u44 44),Z7427,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3443⟩,⟨⟨Z436,(R (R (R Z5080 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨Z1235,(R Z6881 u68 68),Z1235,Z1235⟩,⟨Z2484,Z7697,Z2484,Z2484⟩,Z3663⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5361 u26 26) u90 90) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1642,(R Z6993 u28 28),Z1642,Z1642⟩,(R u117 Z2863 117),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4379 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z6647,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,Z7276,Z1968,Z1968⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4840 u100 100) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,(R Z6795 u68 68),Z1113,Z1113⟩,⟨Z2326,Z7490,Z2326,Z2326⟩,Z3489⟩,⟨⟨Z515,(R (R Z5156 u84 84) u106 106),Z515,Z515⟩,⟨(R u91 Z1386 91),Z6900,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7752 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3718⟩,⟨⟨Z693,(R (R (R Z5383 u26 26) u90 90) u107 107),Z693,Z693⟩,⟨(R u1 Z1666 1),(R Z7031 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2936 57),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z897 114),(R Z6732 u68 68),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1997 7),Z7326,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨Z334,Z4936,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z6827 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2390 126),(R Z7568 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨Z579,Z5242,Z579,Z579⟩,⟨(R Z1472 u30 30),Z6931,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2656,Z7820,Z2656,Z2656⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R (R Z5533 u93 93) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z7072 u28 28),Z1765,Z1765⟩,(R u57 Z3021 57),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4619 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R Z6750 u68 68),Z974,Z974⟩,⟨Z2083,(R (R Z7358 u28 28) u44 44),Z2083,Z2083⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R Z5014 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1187,(R (R Z6852 u44 44) u68 68),Z1187,Z1187⟩,⟨Z2430,(R Z7614 u44 44),Z2430,Z2430⟩,Z3613⟩,⟨⟨Z623,(R (R (R Z5339 u26 26) u90 90) u93 93),Z623,Z623⟩,⟨(R u91 Z1597 91),Z6964,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u114 Z2694 114),Z3861⟩,⟨⟨Z774,(R Z5716 u106 106),Z774,Z774⟩,⟨Z1822,(R Z7130 u28 28),Z1822,Z1822⟩,Z3103,(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4223,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,(R Z5957 u68 68),Z782,Z782⟩,⟨(R u40 Z1831 40),Z7152,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3117⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4666,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z983,(R Z6756 u68 68),Z983,Z983⟩,⟨(R u121 Z2126 121),Z7377,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R u1 Z401 1),(R Z5062 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u56 Z1197 56),(R Z6860 u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2443,Z7631,Z2443,Z2443⟩,Z3619⟩,⟨⟨Z638,(R (R Z5344 u26 26) u90 90),Z638,Z638⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6976,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4283 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z802,(R Z6311 u28 28),Z802,Z802⟩,⟨Z1924,(R Z7238 u28 28),Z1924,Z1924⟩,(R Z3232 u64 64)⟩,⟨⟨Z296,(R (R (R Z4787 u26 26) u90 90) u100 100),Z296,Z296⟩,⟨Z1083,(R Z6780 u68 68),Z1083,Z1083⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z7443,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,Z3451⟩,⟨⟨Z467,(R (R Z5102 u84 84) u93 93),Z467,Z467⟩,⟨(R u91 Z1370 91),Z6888,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2499,Z7716,Z2499,Z2499⟩,Z3690⟩,⟨⟨Z680,(R (R Z5366 u26 26) u90 90),Z680,Z680⟩,⟨Z1650,Z7003,Z1650,Z1650⟩,Z2869,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4423 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z828 1),(R Z6717 u68 68),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1976 u104 104) u118 118),Z7295,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z321 71),Z4852,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R (R Z6808 u28 28) u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2336,(R Z7502 u28 28),Z2336,Z2336⟩,Z3501⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1392 91),Z6914,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2625,(R (R Z7765 u28 28) u44 44),Z2625,Z2625⟩,Z3737⟩,⟨⟨Z702,(R (R Z5395 u26 26) u90 90),Z702,Z702⟩,⟨(R u65 Z1698 65),Z7046,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2946 57),(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4551,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u27 27),(R (R Z6738 u28 28) u68 68),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2022 71),Z7335,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z6835 u44 44) u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2404,(R Z7588 u28 28),Z2404,Z2404⟩,Z3546⟩,⟨⟨Z591,(R Z5284 u107 107),Z591,Z591⟩,⟨Z1553,Z6937,Z1553,Z1553⟩,⟨(R Z2662 u113 113),Z7831,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3826⟩,⟨⟨(R u71 Z739 71),(R (R Z5653 u100 100) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z7080,Z1787,Z1787⟩,(R u121 Z3046 121),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4251,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z787,(R (R Z5991 u28 28) u68 68),Z787,Z787⟩,⟨Z1893,Z7176,Z1893,Z1893⟩,(R Z3121 u122 122)⟩,⟨⟨Z267,(R (R Z4735 u26 26) u90 90),Z267,Z267⟩,⟨(R Z996 u28 28),(R Z6762 u68 68),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7396,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5068 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R Z6867 u68 68),Z1222,Z1222⟩,⟨Z2451,(R Z7646 u28 28),Z2451,Z2451⟩,Z3642⟩,⟨⟨(R Z650 u93 93),(R (R Z5351 u26 26) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1633,(R Z6982 u28 28),Z1633,Z1633⟩,(R u62 Z2792 62),Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4295 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z806,(R Z6411 u28 28),Z806,Z806⟩,⟨(R u40 Z1936 40),(R (R Z7253 u28 28) u44 44),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3247⟩,⟨⟨(R u7 Z304 7),(R (R Z4791 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),(R Z6786 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2306,Z7461,Z2306,Z2306⟩,Z3458⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5120 u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1376 91),Z6892,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2504 u104 104),(R (R Z7737 u28 28) u44 44),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3707⟩,⟨⟨Z684,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z684,Z684⟩,⟨Z1654,Z7016,Z1654,Z1654⟩,(R u56 (R u40 Z2884 40) 56),(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4435 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R (R Z6721 u28 28) u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7301,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z327 71),Z4876,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R (R Z6814 u44 44) u68 68),Z1129,Z1129⟩,⟨(R Z2345 u125 125),(R Z7518 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3508⟩,⟨⟨Z551,(R (R Z5200 u26 26) u90 90),Z551,Z551⟩,⟨(R u91 Z1430 91),Z6920,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2635,(R Z7791 u44 44),Z2635,Z2635⟩,Z3753⟩,⟨⟨(R u7 Z707 7),(R (R Z5402 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1713,Z7055,Z1713,Z1713⟩,(R u121 Z2957 121),(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4582 u106 106),Z160,Z160⟩,⟨(R Z943 u27 27),(R Z6742 u68 68),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z7340,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3357⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4947 u26 26) u90 90),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1169 71),(R (R Z6841 u28 28) u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2413,(R (R Z7593 u28 28) u44 44),Z2413,Z2413⟩,Z3594⟩,⟨⟨(R Z597 u68 68),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R Z1578 u27 27),Z6943,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u56 Z2671 56),Z3832⟩,⟨⟨(R u71 Z746 71),(R (R Z5673 u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7100,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4264 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,(R Z6063 u28 28),Z794,Z794⟩,⟨Z1899,Z7195,Z1899,Z1899⟩,(R u62 Z3181 62)⟩,⟨⟨Z287,(R Z4742 u107 107),Z287,Z287⟩,⟨(R Z1049 u53 53),(R Z6768 u68 68),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2207,Z7416,Z2207,Z2207⟩,Z3437⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R (R Z6878 u44 44) u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u40 Z2463 40),(R (R Z7693 u28 28) u44 44),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3649⟩,⟨⟨Z654,(R (R (R Z5355 u26 26) u90 90) u100 100),Z654,Z654⟩,⟨Z1638,Z6989,Z1638,Z1638⟩,(R u56 Z2834 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4311 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,(R (R Z6553 u28 28) u44 44),Z810,Z810⟩,⟨Z1955,Z7272,Z1955,Z1955⟩,Z3257⟩,⟨⟨(R u7 Z309 7),(R (R Z4798 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,(R Z6791 u68 68),Z1107,Z1107⟩,⟨(R Z2319 u46 46),(R Z7483 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3472⟩,⟨⟨Z493,(R (R Z5138 u84 84) u106 106),Z493,Z493⟩,⟨(R u91 Z1381 91),(R Z6897 u44 44),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7748 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3713⟩,⟨⟨Z690,(R (R (R Z5380 u26 26) u90 90) u106 106),Z690,Z690⟩,⟨Z1658,Z7021,Z1658,Z1658⟩,(R u56 (R u40 Z2894 40) 56),Z3974⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R Z6728 u68 68),Z864,Z864⟩,⟨(R u7 Z1993 7),Z7320,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3322⟩,⟨⟨(R u71 Z331 71),(R (R Z4907 u84 84) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R Z6819 u28 28) u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2382 126),(R Z7529 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3515⟩,⟨⟨Z573,(R (R Z5207 u26 26) u90 90),Z573,Z573⟩,⟨(R Z1469 u30 30),Z6926,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2647,Z7806,Z2647,Z2647⟩,Z3759⟩,⟨⟨(R u7 Z716 7),(R (R Z5521 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1744 114),(R Z7064 u44 44),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u62 (R u57 Z2971 57) 62),Z4114⟩⟩,⟨⟨⟨Z164,(R Z4602 u107 107),Z164,Z164⟩,⟨(R Z966 u84 84),(R Z6747 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7351,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3375⟩,⟨⟨(R u71 Z368 71),(R Z5002 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R Z6846 u28 28) u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2425,Z7598,Z2425,Z2425⟩,Z3609⟩,⟨⟨Z615,(R (R (R Z5333 u26 26) u90 90) u93 93),Z615,Z615⟩,⟨(R u91 Z1586 91),(R Z6955 u44 44),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2684 56),Z3858⟩,⟨⟨Z758,(R Z5692 u100 100),Z758,Z758⟩,⟨(R Z1817 u107 107),(R Z7124 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4271 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z6209,Z798,Z798⟩,⟨(R u117 Z1905 117),(R Z7217 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3209 126)⟩,⟨⟨Z291,(R (R Z4768 u26 26) u90 90),Z291,Z291⟩,⟨Z1076,(R Z6773 u68 68),Z1076,Z1076⟩,⟨Z2287,Z7431,Z2287,Z2287⟩,Z3445⟩,⟨⟨Z440,(R (R (R Z5081 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6884,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2486,Z7698,Z2486,Z2486⟩,Z3665⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1643,(R Z6995 u28 28),Z1643,Z1643⟩,(R u117 Z2864 117),Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4380 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z821 1),(R Z6713 u68 68),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7287 u44 44),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4841 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z6796 u28 28) u68 68),Z1114,Z1114⟩,⟨Z2328,(R Z7491 u28 28),Z2328,Z2328⟩,Z3491⟩,⟨⟨(R Z518 u27 27),(R Z5165 u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1388 91),Z6905,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2613,(R Z7753 u28 28),Z2613,Z2613⟩,Z3719⟩,⟨⟨Z695,(R (R (R Z5385 u26 26) u90 90) u107 107),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z7033 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2938 57),(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z909 114),(R Z6733 u68 68),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2016 71),Z7330,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3333⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z6829 u28 28) u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2394 126),(R Z7578 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨Z582,(R (R Z5248 u100 100) u106 106),Z582,Z582⟩,⟨(R u126 Z1541 126),Z6932,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2657,Z7822,Z2657,Z2657⟩,Z3764⟩,⟨⟨(R u7 Z723 7),(R (R Z5550 u93 93) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,Z7073,Z1767,Z1767⟩,(R u57 Z3029 57),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4622,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z6751 u68 68),Z976,Z976⟩,⟨(R u57 Z2086 57),(R Z7359 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384⟩,⟨⟨(R u1 Z392 1),(R Z5016 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1189 56),(R Z6854 u68 68),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2431,Z7615,Z2431,Z2431⟩,Z3615⟩,⟨⟨Z625,(R (R (R Z5340 u26 26) u90 90) u100 100),Z625,Z625⟩,⟨(R u91 Z1598 91),Z6969,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z3862⟩,⟨⟨Z775,Z5725,Z775,Z775⟩,⟨(R u40 Z1824 40),(R (R Z7133 u28 28) u44 44),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z3105,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4226,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R Z5959 u68 68),Z783,Z783⟩,⟨Z1834,(R Z7154 u44 44),Z1834,Z1834⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4670,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,(R Z6757 u68 68),Z986,Z986⟩,⟨(R u121 Z2128 121),Z7381,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u1 Z402 1),(R (R Z5063 u84 84) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 Z1200 56),(R Z6861 u68 68),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2448 u107 107),(R Z7633 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3620⟩,⟨⟨(R Z646 u93 93),(R (R Z5345 u26 26) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6978 u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4284 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z803,Z6325,Z803,Z803⟩,⟨(R u40 Z1925 40),Z7241,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R Z3233 u64 64)⟩,⟨⟨Z297,(R (R Z4788 u26 26) u90 90),Z297,Z297⟩,⟨Z1088,(R Z6782 u68 68),Z1088,Z1088⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7446 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3452⟩,⟨⟨Z477,(R (R (R Z5105 u84 84) u93 93) u106 106),Z477,Z477⟩,⟨(R u91 Z1372 91),Z6889,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2501 u104 104),(R Z7727 u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3691⟩,⟨⟨Z681,(R (R Z5368 u26 26) u90 90),Z681,Z681⟩,⟨Z1651,Z7006,Z1651,Z1651⟩,(R Z2876 u120 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4427,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z6718 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z7297 u28 28),Z1977,Z1977⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),(R Z4868 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R Z6809 u68 68),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2339,(R Z7508 u44 44),Z2339,Z2339⟩,Z3503⟩,⟨⟨Z546,(R (R Z5197 u26 26) u90 90),Z546,Z546⟩,⟨(R u91 Z1393 91),Z6916,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2629,(R Z7766 u28 28),Z2629,Z2629⟩,Z3739⟩,⟨⟨Z703,(R (R Z5396 u26 26) u90 90),Z703,Z703⟩,⟨(R u65 Z1700 65),(R Z7049 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2947 57),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4555 u106 106) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R Z6739 u68 68),Z940,Z940⟩,⟨(R u71 Z2023 71),Z7336,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z6837 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2407,(R Z7589 u28 28),Z2407,Z2407⟩,Z3550⟩,⟨⟨(R Z593 u68 68),Z5285,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1555,Z6939,Z1555,Z1555⟩,⟨(R Z2663 u113 113),(R Z7837 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3827⟩,⟨⟨(R u71 Z740 71),(R Z5656 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z7088,Z1788,Z1788⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z788,(R (R Z6015 u44 44) u68 68),Z788,Z788⟩,⟨(R Z1894 u53 53),(R Z7178 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z268,(R Z4739 u100 100),Z268,Z268⟩,⟨Z1023,(R Z6764 u68 68),Z1023,Z1023⟩,⟨(R Z2161 u46 46),Z7404,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R (R Z6870 u44 44) u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2452 u107 107),(R (R Z7648 u28 28) u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3644⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5352 u26 26) u90 90) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1634,Z6985,Z1634,Z1634⟩,Z2825,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4296 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z807,Z6507,Z807,Z807⟩,⟨(R u40 Z1937 40),(R Z7254 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3254⟩,⟨⟨(R u7 Z305 7),(R (R Z4792 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z6787 u68 68),Z1103,Z1103⟩,⟨Z2310,Z7465,Z2310,Z2310⟩,Z3469⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5122 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1377 91),Z6893,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2505 u104 104),(R Z7741 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3708⟩,⟨⟨Z686,(R (R (R Z5374 u26 26) u90 90) u106 106),Z686,Z686⟩,⟨Z1655,(R Z7018 u44 44),Z1655,Z1655⟩,(R u56 Z2885 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),(R Z6723 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7303 u44 44),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3317⟩,⟨⟨(R u71 Z328 71),Z4882,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z6815 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2346 u125 125),Z7520,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3509⟩,⟨⟨Z557,(R (R Z5201 u26 26) u90 90),Z557,Z557⟩,⟨Z1439,(R Z6922 u28 28),Z1439,Z1439⟩,⟨Z2644,Z7797,Z2644,Z2644⟩,Z3754⟩,⟨⟨(R u7 Z710 7),(R (R Z5410 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z7058 u28 28),Z1723,Z1723⟩,(R u121 Z2963 121),(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z161,(R Z4591 u107 107),Z161,Z161⟩,⟨(R u91 Z954 91),(R (R Z6744 u44 44) u68 68),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u40 Z2041 40),Z7346,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3359⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4950 u26 26) u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1171 71),(R (R Z6842 u28 28) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2415,(R Z7594 u28 28),Z2415,Z2415⟩,Z3595⟩,⟨⟨(R Z598 u68 68),(R (R (R (R Z5330 u26 26) u90 90) u93 93) u106 106),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R Z1579 u27 27),Z6945,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u56 Z2672 56),Z3833⟩,⟨⟨(R u71 Z748 71),(R (R Z5679 u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),(R Z7114 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3071,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,Z6089,Z795,Z795⟩,⟨(R u117 Z1900 117),(R Z7198 u44 44),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z288,Z4750,Z288,Z288⟩,⟨(R u117 Z1053 117),(R (R Z6769 u28 28) u68 68),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2209,(R Z7419 u44 44),Z2209,Z2209⟩,Z3439⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5078 u26 26) u84 84) u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z6879 u44 44) u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7694 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨Z657,(R (R (R Z5356 u26 26) u90 90) u100 100),Z657,Z657⟩,⟨Z1640,Z6990,Z1640,Z1640⟩,(R Z2851 u53 53),Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4312 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z6555 u28 28) u44 44),Z811,Z811⟩,⟨Z1957,(R Z7274 u44 44),Z1957,Z1957⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z314 7),(R Z4818 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z6793 u68 68),Z1108,Z1108⟩,⟨(R Z2320 u46 46),(R Z7485 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3475⟩,⟨⟨Z500,(R Z5140 u84 84),Z500,Z500⟩,⟨(R u91 Z1384 91),Z6898,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z7750 u28 28) u44 44),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3715⟩,⟨⟨Z691,(R (R (R Z5381 u26 26) u90 90) u106 106),Z691,Z691⟩,⟨Z1659,Z7024,Z1659,Z1659⟩,(R u56 (R u40 Z2897 40) 56),(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4471 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u26 26),(R Z6729 u68 68),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1995 7),(R Z7322 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R (R Z4921 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z6822 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2384 126),(R Z7548 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩,⟨⟨Z576,(R Z5238 u107 107),Z576,Z576⟩,⟨(R Z1470 u30 30),(R Z6928 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2648,(R Z7813 u44 44),Z2648,Z2648⟩,Z3760⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1757 114),Z7068,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z3019 57),(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z4614 u107 107),Z166,Z166⟩,⟨Z971,(R Z6748 u68 68),Z971,Z971⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z7355 u28 28),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3376⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5011,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1182,(R (R Z6847 u28 28) u68 68),Z1182,Z1182⟩,⟨Z2426,Z7605,Z2426,Z2426⟩,Z3610⟩,⟨⟨Z620,(R (R (R Z5335 u26 26) u90 90) u93 93),Z620,Z620⟩,⟨Z1588,Z6960,Z1588,Z1588⟩,(R u56 Z2685 56),Z3859⟩,⟨⟨Z770,(R Z5700 u100 100),Z770,Z770⟩,⟨(R u40 Z1819 40),Z7126,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z6245,Z799,Z799⟩,⟨(R u117 Z1911 117),Z7220,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z293,(R Z4772 u100 100),Z293,Z293⟩,⟨Z1077,(R (R Z6775 u44 44) u68 68),Z1077,Z1077⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z7437,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3446⟩,⟨⟨Z453,(R (R (R Z5083 u26 26) u84 84) u90 90),Z453,Z453⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6885,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2487,Z7705,Z2487,Z2487⟩,Z3670⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5363 u26 26) u90 90) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,(R (R Z6997 u28 28) u44 44),Z1644,Z1644⟩,(R u117 Z2865 117),Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4387 u93 93) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z6714 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7290,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4842 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,(R (R Z6802 u44 44) u68 68),Z1116,Z1116⟩,⟨Z2330,Z7494,Z2330,Z2330⟩,Z3495⟩,⟨⟨(R Z519 u27 27),(R Z5173 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1389 91),Z6908,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2619,(R (R Z7755 u28 28) u44 44),Z2619,Z2619⟩,Z3722⟩,⟨⟨Z699,(R (R (R Z5388 u26 26) u90 90) u107 107),Z699,Z699⟩,⟨(R u65 Z1689 65),Z7035,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2940 57),(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4519 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6734 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z7332,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335⟩,⟨⟨(R u7 Z336 7),(R (R Z4939 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z6831 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2396 u106 106),Z7581,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3528⟩,⟨⟨Z584,(R Z5251 u100 100),Z584,Z584⟩,⟨(R u126 Z1542 126),Z6933,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2658,(R Z7827 u44 44),Z2658,Z2658⟩,Z3787⟩,⟨⟨(R u7 Z725 7),(R Z5565 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,Z7074,Z1770,Z1770⟩,(R u57 Z3030 57),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,(R Z6752 u68 68),Z977,Z977⟩,⟨(R u57 Z2089 57),Z7364,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1191 56),(R Z6856 u68 68),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2435,Z7616,Z2435,Z2435⟩,Z3616⟩,⟨⟨Z626,(R (R Z5341 u26 26) u90 90),Z626,Z626⟩,⟨(R Z1603 u93 93),(R Z6972 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u117 Z2761 117),Z3863⟩,⟨⟨Z777,(R (R Z5759 u106 106) u107 107),Z777,Z777⟩,⟨(R u40 Z1825 40),Z7138,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3106,(R Z4214 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29384 ok29384)
