import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37358 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 936859781019861066) (lf 90117)) (node (lf 2885984291) (lf 136348771008632) (lf 855785095410728998) (lf 2885984291)) (node (lf 7047028807) (lf 8265123224305089069100) (lf 7047028807) (lf 7047028807)) (node (lf 109412288167125515646877738) (lf 1026940570264436826) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 9740205152083120300038) (lf 126454038847590) (lf 7674728314962298044424) (lf 9740205152083120300038)) (node (lf 783720904639398026) (lf 10201251924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 125351439925300) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 1130531058946473992) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 105562444922932) (lf 6051225691885624573972) (lf 2214731789)) (node (lf 12819308723) (lf 1035913683047989276) (lf 12819308723) (lf 12819308723)) (node (lf 52232909840411) (lf 105560230510656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 1130525562327777302) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 9060401236) (lf 855768595756744730) (lf 50031738724379)) (node (lf 12819325087) (lf 126450682986536) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 8412724216084984234060) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 1103496269055787046) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3309935) (lf 666607513789169672) (lf 1138823)) (node (lf 55528088969251) (lf 123155503644712) (lf 12349472838) (lf 55528088969251)) (node (lf 1044949476249731208) (lf 1116987273641803820) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 876647) (lf 1035953265735155812) (lf 876647) (lf 876647))) (node (node (lf 1663115) (lf 1116978478823964700) (lf 828743704692031500) (lf 1663115)) (node (lf 103915460059301) (lf 1035947771264024666) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573325) (lf 918836585679126586) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956185273) (lf 138001058463756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570224147) (lf 864793387331960843) (lf 855780696156258324) (lf 5570224147)) (node (lf 1107989973884518550) (lf 85770363551772) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224362949183415074970) (lf 8486421118188385828936) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 137999715434528) (lf 3260687) (lf 3260687))) (node (node (lf 8043618171440365453450) (lf 9060565078) (lf 936849887898239002) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 119855223881768) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 8456421460) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375425) (lf 12349472891) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 6272586614173472079880) (lf 1409392645)) (node (lf 125355399856260) (lf 10201415732) (lf 1044946176036372554) (lf 125355399856260)) (node (lf 981896882577490058) (lf 109958276907060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958563) (lf 138000118751274) (lf 958563) (lf 958563))) (node (node (lf 6346382602072256233604) (lf 125353386082344) (lf 828747003226963980) (lf 6346382602072256233604)) (node (lf 385067) (lf 1035913683047612444) (lf 385067) (lf 385067)) (node (lf 6107619411) (lf 8412724206189379584058) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 1103475377126588436) (lf 2056429) (lf 2056429))) (node (node (lf 10182981046450943836164) (lf 105562176651328) (lf 693636808134836246) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 126450682724392) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658228184424395685918) (lf 8412697192288196706376) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 134704133701664) (lf 3277083) (lf 3277083))) (node (node (lf 990895282651873420) (lf 1035951068926492768) (lf 127555160834080) (lf 990895282651873420)) (node (lf 55531042054213) (lf 900814488306352172) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963174) (lf 1117019159478976596) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342663) (lf 138003608895582) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 94568201642028) (lf 7010528434717234380808) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 1026926278358106176) (lf 999906875724578884) (lf 57727112224777)) (node (lf 112713566560397) (lf 119852807929908) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 1130496974085505032) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 864785690750451723) (lf 828755799320117260) (lf 1187975)) (node (lf 105564995960976) (lf 9150449837458353291292) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038389123694614) (lf 900825485704495168) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523604031) (lf 1103472078725873686) (lf 8523604031) (lf 8523604031))) (node (node (lf 10671562903) (lf 1008916276754251848) (lf 999895884366594070) (lf 10671562903)) (node (lf 1564735) (lf 105560230330408) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 109959619362888) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 134701180829732) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 125353386295396) (lf 855780697230000164) (lf 14966579355)) (node (lf 1026930679425286276) (lf 918828887621337132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032745) (lf 125351439925334) (lf 8121032745) (lf 8121032745)) (node (lf 3424597) (lf 1130517868430622782) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 999913474338046032) (lf 155659)) (node (lf 11208532131) (lf 981870490875019292) (lf 936849888703545382) (lf 11208532131)) (node (lf 44535120437257) (lf 9150566939844758159404) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 119855224012890) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379382255801213173892) (lf 10201579531) (lf 936823494653034504) (lf 7379382255801213173892)) (node (lf 1417261) (lf 126454038577236) (lf 1417261) (lf 1417261)) (node (lf 647239) (lf 126452293746740) (lf 647239) (lf 647239)) (node (lf 8523817079) (lf 1130488178260787212) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 119852807651339) (lf 747678904554356756) (lf 5436088337)) (node (lf 16577454265) (lf 981870487788011548) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844702937114) (lf 8486484164185122619456) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211529) (lf 1130494776270176282) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 125353386082388) (lf 792724804217389082) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 119852807929896) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 1026932872340865100) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 134701986955306) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3482023) (lf 666607516339306504) (lf 1204363)) (node (lf 29139809902597) (lf 94568200962092) (lf 127555698294888) (lf 29139809902597)) (node (lf 50032947060803) (lf 1008908577555300404) (lf 50032947060803) (lf 50032947060803)) (node (lf 843855) (lf 125352782151780) (lf 843855) (lf 843855))) (node (node (lf 42334217805837) (lf 9328558120) (lf 7453151215494289850380) (lf 42334217805837)) (node (lf 97318390243469) (lf 123155503726688) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 981886979388637242) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521933496) (lf 1130514566540247052) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 936845489449074708) (lf 10403094675)) (node (lf 136902151184537) (lf 94563771711528) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 1008916274136907848) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 16443113504) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 9060728918) (lf 999883785980395546) (lf 18143888236557)) (node (lf 6644359235) (lf 1117015860944044072) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 119853881704532) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 134703329181764) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 936823494652723208) (lf 4630683653)) (node (lf 56627600613411) (lf 102264782635066) (lf 936853188446388286) (lf 56627600613411)) (node (lf 44535388921869) (lf 1008918473160097844) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 138003608412254) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 126453166161960) (lf 8191048000041778364428) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 774704906270769180) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1008908579568877626) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 138000521658388) (lf 2105581) (lf 2105581))) (node (node (lf 702645114753925252) (lf 981890277923356683) (lf 96767089836054) (lf 702645114753925252)) (node (lf 9224227824150620029098) (lf 102260219002920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269373646) (lf 8486511190180933402696) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490077) (lf 138003608223776) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 1117015861950873696) (lf 127555697704992) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 1008900880973856812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 136347898544212) (lf 7047274597) (lf 7047274597)) (node (lf 3342667) (lf 134703329247300) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 102264782405643) (lf 855780695350951944) (lf 319495)) (node (lf 1333122667058069512) (lf 918844285347528776) (lf 1044946171204288582) (lf 1333122667058069512)) (node (lf 114912724033677) (lf 7114244148) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 138001058430984) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 94567060389932) (lf 101166882062348) (lf 1302667)) (node (lf 3959840803) (lf 918820091662532636) (lf 3959840803) (lf 3959840803)) (node (lf 6510272585) (lf 8486421113790339317824) (lf 6510272585) (lf 6510272585)) (node (lf 17248821441) (lf 134701986791446) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 109960223342664) (lf 999900282413105174) (lf 101715094462613)) (node (lf 69823350956079) (lf 1008916274136809512) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564942032) (lf 1035940071327039564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522857) (lf 1103503965503078436) (lf 3522857) (lf 3522857))) (node (node (lf 999903581552459926) (lf 1117019160485757030) (lf 936845490522816548) (lf 999903581552459926)) (node (lf 98531217785703672605851654) (lf 94563772039212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 1117019159478976598) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178841) (lf 1103496271069052996) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 5460866824533992112136) (lf 548883)) (node (lf 11476983971) (lf 85772108382236) (lf 96768432324650) (lf 11476983971)) (node (lf 5436416009) (lf 9150593961442522431532) (lf 5436416009) (lf 5436416009)) (node (lf 892973) (lf 9150612004428334268512) (lf 892973) (lf 892973))) (node (node (lf 1138699) (lf 85770967089180) (lf 8560226073697495678984) (lf 1138699)) (node (lf 1351139264859291684) (lf 119856968712278) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14966972619) (lf 8043645209526441345082) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 1130493675819008012) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 7113965579) (lf 1044916484389994516) (lf 11879456905)) (node (lf 12013854871) (lf 9150593952646429409308) (lf 12013854871) (lf 12013854871)) (node (lf 122610379350171) (lf 8412724209487914467392) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 1130507970409906202) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 136348770959444) (lf 828755800259641370) (lf 102814874558611)) (node (lf 106115557171377) (lf 7114244136) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 1117004865827848268) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 1130511270018580522) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3252619) (lf 828744803935240200) (lf 1597587)) (node (lf 55528894341157) (lf 981879286968041516) (lf 1044939578966605886) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1026926274868150324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523702375) (lf 1117019159881777254) (lf 8523702375) (lf 8523702375))) (node (node (lf 81000834017453136398098442) (lf 112159246352424) (lf 675616912067182604) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 125354526982244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 102261695627322) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007723) (lf 1103503963892465676) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 102261695397899) (lf 999900282278887444) (lf 14161207443)) (node (lf 34638576115739) (lf 94565113888808) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1117002666804412488) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 16845832224) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 119853881704459) (lf 765703198936973344) (lf 1279038238836817932)) (node (lf 14161584323) (lf 125352782102568) (lf 14161584323) (lf 14161584323)) (node (lf 6913024071) (lf 123152416637012) (lf 6913024071) (lf 6913024071)) (node (lf 3195205) (lf 11812167750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 828752500516749320) (lf 11074084997)) (node (lf 10847144907794660253702) (lf 1116994972370796602) (lf 1044942878038360132) (lf 10847144907794660253702)) (node (lf 12249124497688531386436) (lf 112158642372660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007667) (lf 1130488177992351752) (lf 1007667) (lf 1007667))) (node (node (lf 647185) (lf 136348502523944) (lf 101164465258508) (lf 647185)) (node (lf 12819226795) (lf 1116978477548339228) (lf 12819226795) (lf 12819226795)) (node (lf 5839151175) (lf 1035930177333149754) (lf 5839151175) (lf 5839151175)) (node (lf 2007261) (lf 936830094205911060) (lf 2007261) (lf 2007261))) (node (node (lf 85772108734596) (lf 1035933476740448320) (lf 792723704437309462) (lf 85772108734596)) (node (lf 9224227823600260169882) (lf 1035930175722176552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269275294) (lf 8486529204579442917448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244321) (lf 134701986906148) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 123154631475296) (lf 936856480001851424) (lf 2080595991)) (node (lf 125907840311491) (lf 94566456131628) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 1117012562409111638) (lf 7047274569) (lf 7047274569)) (node (lf 3490125) (lf 134704134553680) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 112160387686476) (lf 936845488643768328) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1008916277895102536) (lf 8560226109981379395658) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 1117012562409111604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 134699301781512) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1026915282369413164) (lf 936849886958714892) (lf 1433735)) (node (lf 1466515) (lf 1008892084881096732) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 1035933474257272896) (lf 8120967253) (lf 8120967253)) (node (lf 3219847) (lf 1130507970141470742) (lf 3219847) (lf 3219847))) (node (node (lf 84122707067016) (lf 112155958018059) (lf 7674728322658879438870) (lf 84122707067016)) (node (lf 11732417495893935505438) (lf 112155823800360) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 1008918473160179788) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 134701986922534) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293649) (lf 126453166358630) (lf 792727004045983782) (lf 53330676293649)) (node (lf 1646665) (lf 1116987273641623596) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 136347898544214) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359067) (lf 138002265882694) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 6124949611188743929864) (lf 1138821)) (node (lf 15235113123) (lf 10200973352) (lf 936849888971980842) (lf 15235113123)) (node (lf 128106595131529) (lf 9150611975841031946284) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 1035951068054077536) (lf 15906676941) (lf 15906676941))) (node (node (lf 614411) (lf 85769020735499) (lf 6051198665889813790732) (lf 614411)) (node (lf 97318390292645) (lf 136349643374678) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 8412616119798322495546) (lf 6510223437) (lf 6510223437)) (node (lf 2023655) (lf 1130496974353940492) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 136348770959412) (lf 828753600833699860) (lf 1543675923)) (node (lf 1107989974287270054) (lf 1035913683316555804) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120410684874907) (lf 1116998268758081600) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 936833392740794394) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868947) (lf 123151745466379) (lf 8560054946807259938842) (lf 120409073868947)) (node (lf 1153027620231151792) (lf 1026940568519524392) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 125909316706469) (lf 123151745466452) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 1130517867088445482) (lf 3162431) (lf 3162431)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7674521149379438624776) (lf 872488965)) (node (lf 125905692565637) (lf 10201251892) (lf 114361021104198) (lf 125905692565637)) (node (lf 120410282221763) (lf 109956800512052) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584173789402480686) (lf 137999045009434) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 95118293049477) (lf 9060401192) (lf 7453160222693544607756) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 10201579626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 8486484160886587736122) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 137998641659924) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 102263037575179) (lf 936830091722801172) (lf 1220629)) (node (lf 11585104751532957843482) (lf 5637570600) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 1026930672914841672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 16442245152) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 119855223881739) (lf 104465416306720) (lf 103914386137229)) (node (lf 1017928978064244931) (lf 136347495776296) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805324288167) (lf 125351439925332) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 134704134488144) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 85771235328007) (lf 792724803009429512) (lf 13221601413)) (node (lf 1035923583015338118) (lf 105563317502016) (lf 999913478834339920) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 125351037141044) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 1130493675550572552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647199) (lf 9329164328) (lf 6272640659568023879692) (lf 647199)) (node (lf 864788446912544912) (lf 9150422815860589019164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839052823) (lf 7527172407557188288576) (lf 5839052823) (lf 5839052823)) (node (lf 1810621) (lf 1130531059751780372) (lf 1810621) (lf 1810621))) (node (node (lf 1252047976952643590) (lf 105562176995392) (lf 855780696290476054) (lf 1252047976952643590)) (node (lf 12953559213) (lf 105558888153128) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 1035937872572366920) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 138001058660388) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 1117018059967332359) (lf 792724804888477732) (lf 6375596055)) (node (lf 125907840311429) (lf 8412580083304722071596) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258185) (lf 123152416637014) (lf 7047258185) (lf 7047258185)) (node (lf 3244369) (lf 134705745166440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061023700435124228) (lf 10201686102) (lf 936849886690279432) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 112160387268684) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 123152416636980) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 1130517864806744072) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 94565113888779) (lf 8191264172823892541452) (lf 1695919)) (node (lf 1387172460461703204) (lf 85770363371548) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248285167688) (lf 981890277923536960) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3293443) (lf 1130514567211335702) (lf 3293443) (lf 3293443))) (node (node (lf 101165338624136) (lf 112157300195339) (lf 8191291199919214952470) (lf 101165338624136)) (node (lf 12953575611) (lf 5772050472) (lf 12953575611) (lf 12953575611)) (node (lf 6913024035) (lf 112158642454604) (lf 6913024035) (lf 6913024035)) (node (lf 3440941) (lf 1130507971215212582) (lf 3440941) (lf 3440941))) (node (node (lf 10625756967207516225552) (lf 9060728938) (lf 882802295128490022) (lf 10625756967207516225552)) (node (lf 40136939708425) (lf 1026915279752052780) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 9150593986731289870426) (lf 7315742763) (lf 7315742763)) (node (lf 3539291) (lf 122053643190342) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 1130517869235929162) (lf 155653)) (node (lf 2886000675) (lf 864776900563173404) (lf 882806693175001126) (lf 2886000675)) (node (lf 4899528713) (lf 8412697176895033917484) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1035947768177016922) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 10201415691) (lf 8191237149027105013768) (lf 110511187370117)) (node (lf 837765199746654346) (lf 119856968712276) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 1117018059967332404) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1103463281961631756) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 109960223064116) (lf 6125012668180596998164) (lf 5435957261)) (node (lf 12416606375) (lf 85769021210652) (lf 12416606375) (lf 12416606375)) (node (lf 50033349713947) (lf 105561572687936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 1103509462121775126) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 5772050443) (lf 936833390257373210) (lf 50031738740763)) (node (lf 864796144299262110) (lf 7114227752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 1008918473831350348) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 1130517866820010022) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3408241) (lf 6124985639985762959368) (lf 1204359)) (node (lf 29140078370853) (lf 125354526933032) (lf 111063023878218) (lf 29140078370853)) (node (lf 127556839309448) (lf 94566456573996) (lf 127556839309448) (lf 127556839309448)) (node (lf 1040491) (lf 9150621013826612281444) (lf 1040491) (lf 1040491))) (node (node (lf 1155085) (lf 85770362912779) (lf 7010429357724455305228) (lf 1155085)) (node (lf 95119232770189) (lf 119856968843354) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 9150503897146556252218) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284712) (lf 1130507969470382092) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570256915) (lf 918836583665713163) (lf 882802293920530452) (lf 5570256915)) (node (lf 12953526425) (lf 1116978477951549468) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956382669815962) (lf 9150503904843137646664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 137999849668640) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 7114244107) (lf 855768596293861402) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 1026943867054456872) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1008926169741606996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 16845832368) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 792718205939564552) (lf 2483134469)) (node (lf 1026915284114751620) (lf 136349643374644) (lf 1044949474571255888) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 109959619084340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 16845766773) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 125351036780555) (lf 7010456379322219577356) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1116978477548240924) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 8486511182484352008250) (lf 5839151171) (lf 5839151171)) (node (lf 2056413) (lf 1130496974890811412) (lf 2056413) (lf 2056413))) (node (node (lf 10182981059645083369476) (lf 105558753935371) (lf 6272586621870053474326) (lf 10182981059645083369476)) (node (lf 105015911276699) (lf 7113965608) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 981894677043822664) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375389) (lf 138002668584992) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 123154362876000) (lf 107764488110112) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 918828887084269612) (lf 55531042086981) (lf 55531042086981)) (node (lf 135255501365414) (lf 126452293746772) (lf 135255501365414) (lf 135255501365414)) (node (lf 3162443) (lf 134705745100904) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 94568200896523) (lf 765686708141637640) (lf 1105927)) (node (lf 1333122667058085924) (lf 1035933477612863552) (lf 1044942872669372484) (lf 1333122667058085924)) (node (lf 130305886871693) (lf 123151745466420) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056439) (lf 134701986676744) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 900814492534374444) (lf 7010528436916257636364) (lf 1302673)) (node (lf 105564995944592) (lf 8412616103305648078876) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510272597) (lf 918839882737614912) (lf 6510272597) (lf 6510272597)) (node (lf 14093884496544902398014) (lf 1130493676490096662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546515) (lf 1008916274136809483) (lf 1044931880640380950) (lf 10671546515)) (node (lf 35738356244527) (lf 1116998268757737512) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345490641) (lf 1117002667207360584) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 137999715713060) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 125352782102539) (lf 882802294994272292) (lf 12819095703)) (node (lf 1026932878448541828) (lf 8265060173910305767468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047028777) (lf 1117018059967332438) (lf 7047028777) (lf 7047028777)) (node (lf 3490133) (lf 1130525565012131902) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3228003) (lf 1130525566220091472) (lf 286731)) (node (lf 11476967587) (lf 1008892088639291420) (lf 999900283486847014) (lf 11476967587)) (node (lf 7047028805) (lf 981879285223211052) (lf 7047028805) (lf 7047028805)) (node (lf 7315742765) (lf 1117012562812010586) (lf 7315742765) (lf 7315742765))) (node (node (lf 900799099506311300) (lf 85764591550475) (lf 999873890375745544) (lf 900799099506311300)) (node (lf 24741897609229) (lf 10201415764) (lf 24741897609229) (lf 24741897609229)) (node (lf 778319) (lf 136347495776308) (lf 778319) (lf 778319)) (node (lf 8121147495) (lf 134699569905676) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 125353654517812) (lf 101165002129428) (lf 9731940489)) (node (lf 12416508055) (lf 9150566931048665137180) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388194831515674) (lf 981890278997311552) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227913) (lf 1130496975293464602) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 126452897726548) (lf 828753601236353050) (lf 85232590957989897477251082)) (node (lf 21475368992) (lf 123151745466408) (lf 21475368992) (lf 21475368992)) (node (lf 57731139018789) (lf 9150611993433217990732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 138000521838634) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3506545) (lf 7674512142180183867400) (lf 1335435)) (node (lf 55528894308389) (lf 900814493675225132) (lf 104465416372286) (lf 55528894308389)) (node (lf 58829979623499) (lf 102261695397940) (lf 58829979623499) (lf 58829979623499)) (node (lf 843823) (lf 1117018060370149476) (lf 843823) (lf 843823))) (node (node (lf 80999653353768227677749252) (lf 102263909990440) (lf 7674512144379207122956) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1117015863091724384) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 1008908577555513402) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410180968632) (lf 1103496267310956556) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 1044931880506163220) (lf 12013707411)) (node (lf 136352328261784) (lf 981879282806915112) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305037) (lf 1026930672914825288) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 16845766688) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 8456421387) (lf 1044919782925189146) (lf 15944730714125)) (node (lf 5570650179) (lf 123153758814248) (lf 5570650179) (lf 5570650179)) (node (lf 7047274567) (lf 1117012562409111636) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 107763951689796) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 6125057697579801018376) (lf 4630814725)) (node (lf 10846892702916925472774) (lf 1008908581313708090) (lf 107764488126532) (lf 10846892702916925472774)) (node (lf 42336231399437) (lf 1026932871938015284) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1130480481410842632) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 9060565032) (lf 738667307118886924) (lf 139275)) (node (lf 11879702695) (lf 85767544537116) (lf 11879702695) (lf 11879702695)) (node (lf 119860928987282) (lf 1026922976736215098) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105565) (lf 1130507970007253012) (lf 2105565) (lf 2105565))) (node (node (lf 85772108734610) (lf 1008911876090232843) (lf 855766396733489174) (lf 85772108734610)) (node (lf 9224227824150620029082) (lf 102260353220648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 1008916274808094792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 134705744511008) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 1117015862219309152) (lf 104458302767136) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 1026915279751774252) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 1008926169741606998) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 16443179078) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 102264783069242) (lf 882802293115224072) (lf 581639)) (node (lf 1400875) (lf 109961364013128) (lf 999913472794427462) (lf 1400875)) (node (lf 130306155323533) (lf 136347495612468) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 1130507969201946632) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 94563771711499) (lf 855780695619387404) (lf 1433739)) (node (lf 3959840787) (lf 918820093004709916) (lf 3959840787) (lf 3959840787)) (node (lf 8120967255) (lf 918839884214009920) (lf 8120967255) (lf 8120967255)) (node (lf 141303889002688) (lf 138000521674774) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 101715094462601) (lf 1117002667811340360) (lf 1044936278686892054) (lf 101715094462601)) (node (lf 69823350956063) (lf 1026930672914726952) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668560) (lf 112157300260940) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162411) (lf 1130525563267301412) (lf 3162411) (lf 3162411))) (node (node (lf 53328528793629) (lf 1117019160754192486) (lf 1044931881579905060) (lf 53328528793629)) (node (lf 98531217821732469624815622) (lf 981879282807242796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 126452293746774) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227993) (lf 1130517868833275972) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 5534653800828964536328) (lf 548899)) (node (lf 12013854883) (lf 1116978479696379932) (lf 909823893161197610) (lf 12013854883)) (node (lf 7047028745) (lf 1008900882987483180) (lf 7047028745) (lf 7047028745)) (node (lf 7315693645) (lf 1026943868799320160) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 85765396856843) (lf 5534689831825006821388) (lf 106507)) (node (lf 1351139264859291660) (lf 123155503644758) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 122059751022794) (lf 8486367067296275890234) (lf 122059751022794) (lf 122059751022794)) (node (lf 7986798679) (lf 1103473177566429196) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 136347495333895) (lf 792723704303091732) (lf 14026940553)) (node (lf 12819161239) (lf 1008892086894460956) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066955) (lf 1008911876761583680) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 1130511268944838682) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 9060728916) (lf 7010528444612839030810) (lf 120407060603027)) (node (lf 141300197695665) (lf 136347495612456) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 112158642618444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 138000118366250) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7231799291609604079624) (lf 1597603)) (node (lf 55528894275589) (lf 1026915283241828396) (lf 107763951255620) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 105560230330420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523702351) (lf 136347898544234) (lf 8523702351) (lf 8523702351))) (node (node (lf 112709673787525) (lf 112155286634507) (lf 6272568601973985820684) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 125354527146084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 1116994970223034426) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 1130525561656688652) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 102263910383674) (lf 1044936278552674324) (lf 12013756563)) (node (lf 34638576050203) (lf 1116987273641295912) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 109959619182664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 138001460477984) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305586188) (lf 119856096428122) (lf 96768163627040) (lf 1279039888305586188)) (node (lf 15235326147) (lf 126450951569448) (lf 15235326147) (lf 15235326147)) (node (lf 7986798663) (lf 1117015860944044116) (lf 7986798663) (lf 7986798663)) (node (lf 3227973) (lf 16845766726) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 7010501413119470108680) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 102264782962746) (lf 114361557975110) (lf 10847144907794593103878)) (node (lf 12249124497688531386380) (lf 5772050484) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811091) (lf 134699301470216) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 136348770959400) (lf 936825693675978764) (lf 253963)) (node (lf 12819226791) (lf 7527109337371195686940) (lf 12819226791) (lf 12819226791)) (node (lf 6376054855) (lf 1116994970223198266) (lf 6376054855) (lf 6376054855)) (node (lf 2007229) (lf 936830094608564244) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 105560230330379) (lf 828753600967917590) (lf 1237015)) (node (lf 12953559227) (lf 102261695397928) (lf 12953559227) (lf 12953559227)) (node (lf 122610177917086) (lf 1026930673317609544) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277089) (lf 96768030105636) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 1035953267949748324) (lf 999906875724562464) (lf 4228112411)) (node (lf 125907840344261) (lf 7084387488397454164012) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274537) (lf 119855223881814) (lf 7047274537) (lf 7047274537)) (node (lf 3539277) (lf 138002669437008) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 10201653332) (lf 999895883427069960) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1026930676404617288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 119855223881780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 137997836664840) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 1035922481355735084) (lf 7453340366678639755276) (lf 1695879)) (node (lf 12550824099) (lf 1026906483659014172) (lf 12550824099) (lf 12550824099)) (node (lf 8120868937) (lf 105560230494272) (lf 8120868937) (lf 8120868937)) (node (lf 3227907) (lf 1103489670912180246) (lf 3227907) (lf 3227907))) (node (node (lf 101165338640532) (lf 1008918473160097803) (lf 936831191234428950) (lf 101165338640532)) (node (lf 96114251527134608856825886) (lf 112155958018088) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1026932871938097228) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 138000521805862) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 136348502524010) (lf 828755801064947750) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 94566456393772) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 8412724223781565628506) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 114357061681222) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 792710509358055432) (lf 1204357)) (node (lf 8338730055520019054755) (lf 109961363914792) (lf 999900283755282474) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 1026915281496997932) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 1117015860944126048) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 1116978477548142599) (lf 6124985642184786214924) (lf 1155211)) (node (lf 103915728511147) (lf 10201579606) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 8486403096093294919738) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 134701986709516) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 9060728884) (lf 7674593213570546450452) (lf 1812111379)) (node (lf 1107989974287270038) (lf 9150620974244193681436) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956933029675210) (lf 105561572851776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 1130517866014703642) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 125353386082390) (lf 96767358582810) (lf 6862900449933387776138)) (node (lf 1153027620231119024) (lf 1035947767908483112) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108474179749) (lf 125351037157460) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277119) (lf 1103503965905731626) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 8191029983444245594120) (lf 1409359877)) (node (lf 94569074278532) (lf 119856968712244) (lf 122057602613318) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 109956934729780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893009) (lf 16845283360) (lf 893009) (lf 893009))) (node (node (lf 112710479093893) (lf 9328836648) (lf 7674521151578461880332) (lf 112710479093893)) (node (lf 1433647) (lf 136349643423864) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 981886980462428218) (lf 5839167571) (lf 5839167571)) (node (lf 1007725) (lf 1103472078591655956) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 102263910547514) (lf 7674755343157132083220) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 5771788328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664186958) (lf 109958277021768) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162395) (lf 16844898336) (lf 3162395) (lf 3162395))) (node (node (lf 846763051944411276) (lf 119856096591962) (lf 107763951239200) (lf 846763051944411276)) (node (lf 1613893) (lf 8456585256) (lf 1613893) (lf 1613893)) (node (lf 135255501365474) (lf 1117018059967332436) (lf 135255501365474) (lf 135255501365474)) (node (lf 3227975) (lf 114361021456464) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 85772108619804) (lf 828753600028393480) (lf 11074183301)) (node (lf 22542605918217) (lf 105563317518400) (lf 1044949475108126800) (lf 22542605918217)) (node (lf 130306155323595) (lf 7114227764) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023669) (lf 1103473177297993736) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 94567060111404) (lf 828753600296828940) (lf 647215)) (node (lf 105564995961004) (lf 8043645193033766928412) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641470535) (lf 900825484228100160) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445858999802391134396) (lf 1130488178931875862) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1252047977422446598) (lf 105561572507659) (lf 882802294054748182) (lf 1252047977422446598)) (node (lf 12953559197) (lf 981890277923356712) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 9150620998433449492552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 1103486373316771876) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 1117018060974129252) (lf 828753601907441700) (lf 6375858207)) (node (lf 1026932878649893058) (lf 864785693569187884) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258153) (lf 1117015860944044118) (lf 7047258153) (lf 7047258153)) (node (lf 3260753) (lf 1130511271360757822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205138888510980100) (lf 123155503964256) (lf 999900281473581064) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 981896879154085964) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 1117015860944044084) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 1103503963624030216) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 8191291194421656813580) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 981870486714236956) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956272712) (lf 1008911876090413120) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3318163) (lf 936831193717538838) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1117004866834595916) (lf 738675003700281370) (lf 1269787)) (node (lf 12953575599) (lf 119852807913512) (lf 12953575599) (lf 12953575599)) (node (lf 106993846205060452603936802) (lf 8265123241897275113548) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3457325) (lf 1130511269750145062) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516209168) (lf 8456585227) (lf 96768163889190) (lf 10625756967207516209168)) (node (lf 5436416071) (lf 94565114232876) (lf 5436416071) (lf 5436416071)) (node (lf 7181459531) (lf 1008926171754922074) (lf 7181459531) (lf 7181459531)) (node (lf 3162463) (lf 138003608223814) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 999910175803162698) (lf 286725)) (node (lf 3422904355) (lf 85772108202012) (lf 101166210400294) (lf 3422904355)) (node (lf 57729259986953) (lf 8486484153190006341676) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 1035947769519194202) (lf 893035) (lf 893035))) (node (node (lf 110511187435657) (lf 136349643497592) (lf 8560172030501967134728) (lf 110511187435657)) (node (lf 837764100167843978) (lf 123155503644756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 647243) (lf 125352782102580) (lf 647243) (lf 647243)) (node (lf 2007269) (lf 1130484879725854732) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 9060384820) (lf 828747003763834900) (lf 2214731785)) (node (lf 12819308711) (lf 1116978477548617756) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844703002698) (lf 8265123235300205346880) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3383707) (lf 137999044313114) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 119852807913479) (lf 792723704705744922) (lf 50031738707987)) (node (lf 1581121) (lf 136347495596072) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 9150593979034708475980) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 1103503965637296166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3441009) (lf 792714907404632072) (lf 1335431)) (node (lf 24741763391493) (lf 10201415720) (lf 114361558761552) (lf 24741763391493)) (node (lf 127557309112456) (lf 1116987274044571692) (lf 127557309112456) (lf 127557309112456)) (node (lf 876623) (lf 1035953267077333092) (lf 876623) (lf 876623))) (node (node (lf 24740957888517) (lf 94560953106443) (lf 7231790286609372577804) (lf 24740957888517)) (node (lf 130303739125925) (lf 119856969007194) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 918836587021303866) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445854497302812360888) (lf 1130511268005314572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82814444134824463330082835) (lf 102260353220619) (lf 96766955929620) (lf 82814444134824463330082835)) (node (lf 16711688377) (lf 864785690750451752) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 109956934828104) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 134701583253536) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 136348502523990) (lf 7674701303260138422298) (lf 1286173)) (node (lf 5033746499) (lf 1035951066443415592) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1026940568519524436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 134702926528574) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 96766150311944) (lf 4630618117)) (node (lf 125355869642884) (lf 10201579572) (lf 104465953243198) (lf 125355869642884)) (node (lf 1679437) (lf 112155823800372) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 138001460928574) (lf 1007735) (lf 1007735))) (node (node (lf 7527046280383705464964) (lf 125353654517800) (lf 693631313126834188) (lf 7527046280383705464964)) (node (lf 385063) (lf 7084324429206577840156) (lf 385063) (lf 385063)) (node (lf 5839151123) (lf 1008908578226700346) (lf 5839151123) (lf 5839151123)) (node (lf 2056381) (lf 134701986775060) (lf 2056381) (lf 2056381))) (node (node (lf 86321931657349) (lf 105562176667712) (lf 7010456384819777716246) (lf 86321931657349)) (node (lf 105015911211163) (lf 136347495333928) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 981894678385999944) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 122053643190304) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651824268) (lf 123152416636939) (lf 114361557975072) (lf 990895282651824268)) (node (lf 97926090784102505085681668) (lf 94563637559340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135255434215590) (lf 136347495776340) (lf 135255434215590) (lf 135255434215590)) (node (lf 3195211) (lf 127555160989800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 10201653300) (lf 8191120055436793167880) (lf 73735)) (node (lf 10920940888539839889416) (lf 105563317682240) (lf 8191291225207982391364) (lf 10920940888539839889416)) (node (lf 121510062301381) (lf 125351037157428) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 138000521560072) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 918828887084204043) (lf 7453250294686092181516) (lf 1433745)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 8043699256020504772672) (lf 5839167561) (lf 5839167561)) (node (lf 17249018081) (lf 1130494776001740822) (lf 17249018081) (lf 17249018081))) (node (node (lf 711652314142883974) (lf 1026930675263766600) (lf 101165136658454) (lf 711652314142883974)) (node (lf 35738356244511) (lf 109956800512040) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958095056) (lf 1008918473160163404) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408169) (lf 1130514568150859812) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 125353654730852) (lf 96768029671460) (lf 14966579351)) (node (lf 1026932878649892996) (lf 918828889097732140) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500509225) (lf 125352782102614) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 134703328313412) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 1103509466014089296) (lf 548875)) (node (lf 12013838499) (lf 1026906487148806172) (lf 1044936279760633894) (lf 12013838499)) (node (lf 4899512329) (lf 8412724198492798189612) (lf 4899512329) (lf 4899512329)) (node (lf 893029) (lf 8486529217773582450784) (lf 893029) (lf 893029))) (node (node (lf 900803497552822404) (lf 774704900767711243) (lf 8191264170624869285896) (lf 900803497552822404)) (node (lf 59926403964965) (lf 136349643374676) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 8456585268) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 137998104789004) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 126452897726516) (lf 936830091722489876) (lf 11879456909)) (node (lf 16577405095) (lf 981870489130188828) (lf 16577405095) (lf 16577405095)) (node (lf 104576584825607806998102042) (lf 9150566950839874437184) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 138000521707546) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 7114227723) (lf 7453232287984164061210) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 125351037157416) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280644) (lf 1026932873683042380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 138001058709546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3359091) (lf 5682272789415183171592) (lf 1597579)) (node (lf 55528088969221) (lf 94568201224236) (lf 936853187909517374) (lf 55528088969221)) (node (lf 58829979607107) (lf 105558753935412) (lf 58829979607107) (lf 58829979607107)) (node (lf 1040463) (lf 1117019159479009382) (lf 1040463) (lf 1040463))) (node (node (lf 81000833945388945089052676) (lf 105562444922920) (lf 8191020978444014092300) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 123155503890528) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 1116994970223018042) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056315) (lf 936825696562053132) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 1035930178205564986) (lf 101165002440724) (lf 14161191059)) (node (lf 1531963) (lf 1008900880973791272) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1035937872303784008) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 16443179040) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 1008926169741606923) (lf 7674755346455666966554) (lf 18143888187405)) (node (lf 6644392003) (lf 1035953265466703912) (lf 6644392003) (lf 6644392003)) (node (lf 7047274535) (lf 119855223881812) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 138001864065092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 6272631650169745866760) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1035930179077980218) (lf 936856486981271620) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 112157300195380) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 1130484879457419272) (lf 1007715) (lf 1007715))) (node (node (lf 253969) (lf 7113867275) (lf 765688905285763084) (lf 253969)) (node (lf 12819243183) (lf 981870486713958428) (lf 12819243183) (lf 12819243183)) (node (lf 5704818709) (lf 9150611983537613340730) (lf 5704818709) (lf 5704818709)) (node (lf 2105533) (lf 137998641971220) (lf 2105533) (lf 2105533))) (node (node (lf 83572884127876) (lf 1026926277485690944) (lf 82468069965846) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 981886979388424232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269373598) (lf 9150593976835685220424) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178785) (lf 1130494776941264932) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 123154363039840) (lf 936853181466918944) (lf 4228128799)) (node (lf 112713432342723) (lf 94565113954348) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498665) (lf 1026940568519524438) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440973) (lf 16845832262) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122439) (lf 105563317338123) (lf 96766150623240) (lf 1122439)) (node (lf 58827026571307) (lf 109961364029512) (lf 1044949469739221062) (lf 58827026571307)) (node (lf 121509793800333) (lf 8456421428) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 1103489669972656136) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1008900880973791243) (lf 96766419058700) (lf 1695883)) (node (lf 1532083) (lf 9150503880653881835548) (lf 1532083) (lf 1532083)) (node (lf 8120885321) (lf 9150503900445091135552) (lf 8120885321) (lf 8120885321)) (node (lf 3187075) (lf 134702523662358) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 109960223506504) (lf 7674701301061115166742) (lf 101715094446217)) (node (lf 69823216705583) (lf 1035937872303685672) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752589652176) (lf 1117004865827668044) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195179) (lf 1103509463061299236) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777233) (lf 126452897923174) (lf 936849888569327652) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 1026915279752036396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 136347495776342) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277145) (lf 1130525565414785092) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 5682227753418909384712) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 85772108546076) (lf 1044931881982558250) (lf 15235080355)) (node (lf 128107132035269) (lf 8486529189186280128556) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 1035951066711900256) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 85767544340491) (lf 5682263784414951669772) (lf 221195)) (node (lf 11068532857727317475340) (lf 125354526933078) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 864793390150582330) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130494775330652172) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 136348502523956) (lf 7674584206371291693076) (lf 14027202705)) (node (lf 16577257623) (lf 9150611967044938924060) (lf 16577257623) (lf 16577257623)) (node (lf 122610245066907) (lf 1008911878103760960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 137999044624410) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 8456405003) (lf 7674611231267590848538) (lf 120409073885339)) (node (lf 869299194305118384) (lf 8456421416) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304034852) (lf 1117004866230616140) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 1130514568553513002) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 675614715594063880) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1035922482496585772) (lf 936856486444400708) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1116998268757737524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523702319) (lf 137998105485324) (lf 8523702319) (lf 8523702319))) (node (node (lf 95118293082253) (lf 9060384808) (lf 792716007184711692) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 126454038773862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 102263037804602) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 1103509461450686476) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 882786895523250196) (lf 14161240211)) (node (lf 32439015923739) (lf 94566456066088) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 981894675970048072) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 134703328296992) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 1117012563684425818) (lf 101166210138144) (lf 86322065875085)) (node (lf 14161633475) (lf 1117019159478976552) (lf 14161633475) (lf 14161633475)) (node (lf 6912794663) (lf 123153758814292) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 134703731834954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 738665110377365512) (lf 10000375941)) (node (lf 11745419427) (lf 900825488791502912) (lf 122058139484230) (lf 11745419427)) (node (lf 12249124496039062568972) (lf 119852807913524) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811059) (lf 137997836353544) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 9060728872) (lf 999876089398689804) (lf 385035)) (node (lf 106114751783085) (lf 8043618171436002656284) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054807) (lf 102263037968442) (lf 6376054807) (lf 6376054807)) (node (lf 1941725) (lf 1130525562193559572) (lf 1941725) (lf 1941725))) (node (node (lf 1252017190627065862) (lf 1116998269764829248) (lf 792727002972241942) (lf 1252017190627065862)) (node (lf 12685107373) (lf 1116994970222805032) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 9150611991234194735176) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 138000521789476) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 125351439925259) (lf 127550328717344) (lf 6375596059)) (node (lf 112713432342661) (lf 837764095804915756) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500754985) (lf 1026943867054456918) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178833) (lf 122058139721822) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134925950981) (lf 10201686100) (lf 1044931879700856840) (lf 40134925950981)) (node (lf 90068884532267570048622602) (lf 109961364193352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 1026943867054456884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 1130514566271811592) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 936825693676290060) (lf 1433759)) (node (lf 12550824083) (lf 85769021194268) (lf 12550824083) (lf 12550824083)) (node (lf 8120967241) (lf 1116998268757901376) (lf 8120967241) (lf 8120967241)) (node (lf 3252619) (lf 1130511268676403222) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 1026932871938015243) (lf 999881586957139990) (lf 828746454143238280)) (node (lf 11732696719620923834398) (lf 1035940071326973992) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 112157300277324) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 134702523793446) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 136347495776267) (lf 101166882275366) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 981879282807259180) (lf 4899528773) (lf 4899528773)) (node (lf 136355080077512) (lf 8486511200076538052698) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473755) (lf 134704133701702) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 630578719320277000) (lf 1335429)) (node (lf 1351717) (lf 10201235496) (lf 7674755355251759988778) (lf 1351717)) (node (lf 127557309112516) (lf 1035922479409578028) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906480301) (lf 123153758896224) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 1116978478555529244) (lf 6272559594774731063308) (lf 1269899)) (node (lf 97318390292621) (lf 1008926173499752538) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 900822187169611834) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 138000521592844) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 8456142859) (lf 792727002838024212) (lf 1812127763)) (node (lf 1107986675349635222) (lf 1035913684658733084) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029675162) (lf 1116998269160849472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 1130525562596212762) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 125353654517846) (lf 936845489851727898) (lf 8043492070650799079562)) (node (lf 1153027620096901296) (lf 119853881704488) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307497435301) (lf 7114244180) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309887) (lf 1130525563669954602) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 693629111553441800) (lf 2483101701)) (node (lf 125355869642914) (lf 125354526933044) (lf 127555160834118) (lf 125355869642914)) (node (lf 927853687049044106) (lf 981894675969933364) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 860241) (lf 137999716098084) (lf 860241) (lf 860241))) (node (node (lf 112711552835717) (lf 123154362794024) (lf 6051225687487578062860) (lf 112711552835717)) (node (lf 3154468903) (lf 85767544438812) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 9150566947541339553850) (lf 6107603027) (lf 6107603027)) (node (lf 208915397509228) (lf 1130493676355878932) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 46732801187861) (lf 900825487650652224) (lf 8191291198819703324692) (lf 46732801187861)) (node (lf 105016045559979) (lf 123151745187880) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 1117002666804428872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 138002265882656) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 1026943869403299936) (lf 11811733536) (lf 990878240020267148)) (node (lf 46734412161093) (lf 136347898544168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108013067185963174) (lf 125352782102612) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260743) (lf 138002669371472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 10200875019) (lf 7010510420318724866056) (lf 13221666949)) (node (lf 57727112241189) (lf 981890282084319296) (lf 8191291221909447508030) (lf 57727112241189)) (node (lf 114912724082829) (lf 136347495596084) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 1130494775062216712) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 837764097751072812) (lf 7453232280287582666764) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 8486367050803601473564) (lf 97318457409680) (lf 97318457409680)) (node (lf 65427317907527) (lf 8043681241621995257920) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800671) (lf 134700240994326) (lf 8523800671) (lf 8523800671))) (node (node (lf 10256777031044682629126) (lf 109960223162440) (lf 96767090147350) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 1026926274868150312) (lf 12684992669) (lf 12684992669)) (node (lf 6510223393) (lf 1035937873914544200) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 1130507971080994852) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 792727003911766052) (lf 10671579287)) (node (lf 918844288368394372) (lf 900814489111822380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 123153758814294) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342673) (lf 138001460543550) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605864921497911300) (lf 123155503997024) (lf 1044936277747367944) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 1026932875427872844) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 123153758814260) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 1130525561388253192) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 94566456066059) (lf 792716007721582612) (lf 1187857)) (node (lf 11363716796102272647188) (lf 1008892084881113116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 1026926274868330560) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 1103496267982045206) (lf 3326211) (lf 3326211))) (node (node (lf 32437539397651) (lf 112158642372619) (lf 96767358271514) (lf 32437539397651)) (node (lf 12953575583) (lf 123151745450024) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 981896876067078220) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 137999849930790) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 136348502573176) (lf 936845490657034278) (lf 1335331)) (node (lf 57729796874311) (lf 1116987273641639980) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181459499) (lf 1026940568922259546) (lf 7181459499) (lf 7181459499)) (node (lf 3211615) (lf 134705744511046) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 1130525565817438282) (lf 548869)) (node (lf 6644129827) (lf 85772108218396) (lf 909828290939273254) (lf 6644129827)) (node (lf 5436416069) (lf 981879283881033772) (lf 5436416069) (lf 5436416069)) (node (lf 7315742821) (lf 1117012562409242714) (lf 7315742821) (lf 7315742821))) (node (node (lf 684626317392527492) (lf 10201653374) (lf 909801896486158344) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 125354526933076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 126450951569460) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1130485979237498892) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 9060401204) (lf 738671705165398036) (lf 5435957257)) (node (lf 12819308695) (lf 8486484144393913319452) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002650) (lf 8412697187890150195264) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178761) (lf 1130493676758532122) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 123154362794068) (lf 6272640667264605274138) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 8456405032) (lf 21475369022) (lf 21475369022)) (node (lf 1035953273856082082) (lf 1008918475173527628) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 1130525563401519142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3457393) (lf 7231790284410349322248) (lf 1597575)) (node (lf 55528357437477) (lf 10201579560) (lf 122058140155998) (lf 55528357437477)) (node (lf 1663051) (lf 981886979388424244) (lf 1663051) (lf 1663051)) (node (lf 1040487) (lf 1117018059967381604) (lf 1040487) (lf 1040487))) (node (node (lf 42333143932933) (lf 94567328481320) (lf 666609715362562060) (lf 42333143932933)) (node (lf 130303739125901) (lf 1026943870544150624) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 102260353433658) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284664) (lf 137998105100300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 981886982677020730) (lf 909823891684802580) (lf 10134659219)) (node (lf 16711622809) (lf 94563637493800) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 981894675970031688) (lf 14832853197) (lf 14832853197)) (node (lf 3424531) (lf 138000118136864) (lf 3424531) (lf 3424531))) (node (node (lf 18143888236565) (lf 136348770959446) (lf 936833390257684506) (lf 18143888236565)) (node (lf 5570617411) (lf 123152416636968) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041038983332) (lf 1035947767908483156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473729) (lf 138001461411902) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 74771488571400) (lf 2483200005)) (node (lf 1368103) (lf 102264782618682) (lf 909831590682116158) (lf 1368103)) (node (lf 44535388921925) (lf 112155958018100) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 138002266234954) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 126452897726504) (lf 7453178237092054122508) (lf 7527046286980976582794)) (node (lf 516143) (lf 9150359765465805717532) (lf 516143) (lf 516143)) (node (lf 14698569923) (lf 9150593969139103825978) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 96766956363796) (lf 2105589) (lf 2105589))) (node (node (lf 702645114753925252) (lf 105558888153099) (lf 7674539171474529533974) (lf 702645114753925252)) (node (lf 102816351084699) (lf 8456142888) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 8412724213885960978504) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473693) (lf 134705073340448) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 123154631311456) (lf 122058139484192) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 94563771777068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8456585300) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 138001461477438) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 102264783036474) (lf 101166882029576) (lf 188423)) (node (lf 1333122667058085896) (lf 105563317846080) (lf 936859778536783942) (lf 1333122667058085896)) (node (lf 130306155323589) (lf 126450683002932) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 134702523547656) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 94567060373548) (lf 8191120057635816423436) (lf 1695889)) (node (lf 3959857203) (lf 918820091528314908) (lf 3959857203) (lf 3959857203)) (node (lf 8120885333) (lf 8412634137495366893632) (lf 8120885333) (lf 8120885333)) (node (lf 17249018049) (lf 1130496975025029142) (lf 17249018049) (lf 17249018049))) (node (node (lf 84122774184073) (lf 1035937874518523976) (lf 936849887629803542) (lf 84122774184073)) (node (lf 69823350956091) (lf 109956934729768) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668572) (lf 1026932871938080844) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457321) (lf 1103496268921569316) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 126450951569419) (lf 909823892758544420) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 9150503889449974857772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 126450951569494) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408215) (lf 138001863196740) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 1130531063778312272) (lf 286739)) (node (lf 15235063971) (lf 1035913686403563548) (lf 855780697632653354) (lf 15235063971)) (node (lf 57729259970569) (lf 1008900881645305900) (lf 57729259970569) (lf 57729259970569)) (node (lf 893005) (lf 1026943867457142880) (lf 893005) (lf 893005))) (node (node (lf 900803498022609030) (lf 774704907143184412) (lf 8191291192222633558024) (lf 900803498022609030)) (node (lf 1351104630041640972) (lf 10201579604) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 136347898544180) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 1103472078054785036) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 126453166161972) (lf 999880487445200916) (lf 14026940557)) (node (lf 12819259559) (lf 1008892085552283676) (lf 12819259559) (lf 12819259559)) (node (lf 122610379350219) (lf 981890280339488832) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 138001058578458) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 136348502523988) (lf 8191102050933888303130) (lf 102815008792731)) (node (lf 106115691389105) (lf 126450683002920) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280612) (lf 9150621000632472748108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 1130507971483648042) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539315) (lf 792716006916276232) (lf 1335443)) (node (lf 29140078338053) (lf 94568201240620) (lf 999903582692819006) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 981890277923356724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1040431) (lf 126452293779558) (lf 1040431) (lf 1040431))) (node (node (lf 81000834017446539126980612) (lf 109960223064104) (lf 8559955859918876213260) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1035953268822163556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8265082710607389065360) (lf 1008908577555529786) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040507) (lf 1130517865075179532) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 102261695397895) (lf 936849887495585812) (lf 10403111059)) (node (lf 34638576115755) (lf 1026915279751708712) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 109958277005384) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 12349038624) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 119853881704455) (lf 96768029392928) (lf 1279039888305635340)) (node (lf 13624713411) (lf 1117018059967332392) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1026943867054456916) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 16443113542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 792723703497785352) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 102264782798906) (lf 999906881764573252) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 1117004865827602484) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007699) (lf 1130485978969063432) (lf 1007699) (lf 1007699))) (node (node (lf 385041) (lf 9329000488) (lf 96766418747404) (lf 385041)) (node (lf 11745452199) (lf 85769020932124) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 1035930175990972474) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 1130514567077117972) (lf 2007277) (lf 2007277))) (node (node (lf 85771907383428) (lf 1035933476472012864) (lf 936831191234117654) (lf 85771907383428)) (node (lf 9224218816401005428890) (lf 1008908577555300392) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 1008916276150272072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 1130496975964553252) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 123153758814219) (lf 999903577189629984) (lf 6375612447)) (node (lf 125907571876035) (lf 1116987273641361452) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 119853881704534) (lf 8121032807) (lf 8121032807)) (node (lf 3457357) (lf 138002266783818) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 109961364430920) (lf 909823890879496200) (lf 1237127)) (node (lf 58827831877675) (lf 981894680130830408) (lf 8191291228506517274698) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 119853881704500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 1130511267736879112) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 1026915279751708683) (lf 909828289194442764) (lf 1302663)) (node (lf 1466531) (lf 85767679016988) (lf 1466531) (lf 1466531)) (node (lf 6510256201) (lf 1026926274868314176) (lf 6510256201) (lf 6510256201)) (node (lf 3195139) (lf 138001058545686) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 109959619084299) (lf 7453367393773962166294) (lf 828746454143238280)) (node (lf 69823216705567) (lf 1117002666804314152) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 112158642438220) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 1130496976098770982) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 126452293746699) (lf 1044936279626416164) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 94565114216492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 8456585302) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342681) (lf 1103509465208782916) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 630578716770140168) (lf 1106053)) (node (lf 12013887651) (lf 94568200896552) (lf 909828291207708714) (lf 12013887651)) (node (lf 114912455598217) (lf 1026915280154820652) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 9150621011627589025888) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 1026906486007955484) (lf 666609712812425228) (lf 352267)) (node (lf 1351139264859242508) (lf 10201415766) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5436448841) (lf 8265042167208377647162) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 1103475376589717516) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 136347495333899) (lf 792724803814735892) (lf 1204243)) (node (lf 855785096216887446) (lf 1026906485403975708) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 9150611986836148224064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 1130514567479771162) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 123154362794070) (lf 8191120065332397817882) (lf 120409073901723)) (node (lf 1153027620231151800) (lf 1008926169741606952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425509) (lf 119852807929940) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522875) (lf 1103496269324222506) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3424633) (lf 7453160220494521352200) (lf 1089541)) (node (lf 125905692565667) (lf 1116987275789402156) (lf 999906881227702340) (lf 125905692565667)) (node (lf 120410416455883) (lf 918844280247222324) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523669583) (lf 137998776573974) (lf 8523669583) (lf 8523669583))) (node (node (lf 112710479126669) (lf 9328820264) (lf 7231799293808627335180) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 136349643374698) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 8412697184591615311930) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 1130488178797658132) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 7674728321559367811092) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 105557411659816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 1008916274136924232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 138001863180320) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 119855828156506) (lf 909818389160312864) (lf 103914386186389)) (node (lf 15235375299) (lf 126452293746728) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1035953265466703956) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 138002266718282) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 6272640657369000624136) (lf 11074117765)) (node (lf 15503515811) (lf 918839887301017664) (lf 127555697705030) (lf 15503515811)) (node (lf 12249124497688531337228) (lf 123151745450036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 679987) (lf 1103472077786349576) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 8456044555) (lf 792723703766220812) (lf 385055)) (node (lf 106114751766673) (lf 837755299711893532) (lf 106114751766673) (lf 106114751766673)) (node (lf 7986667591) (lf 1116994970625966138) (lf 7986667591) (lf 7986667591)) (node (lf 1941693) (lf 1103509461987557396) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 1116998270033264704) (lf 101166882144278) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 105558753935400) (lf 12685107357) (lf 12685107357)) (node (lf 6510338129) (lf 1026930674659786824) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 134702523777060) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 125353654567012) (lf 999913472794427424) (lf 4228112407)) (node (lf 125907571875973) (lf 9150422824656682041388) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032805) (lf 1035951066443415638) (lf 8121032805) (lf 8121032805)) (node (lf 3211601) (lf 138003608961118) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926016521) (lf 10201653334) (lf 101164197134344) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 109961364357192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1035951066443415604) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1103496267042521096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 94567060553772) (lf 1044912086343794700) (lf 1695903)) (node (lf 29140480991253) (lf 1116978477548601372) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054145634376) (lf 105561572671552) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3260675) (lf 137998776188950) (lf 3260675) (lf 3260675))) (node (node (lf 101165338640520) (lf 1035940073810214988) (lf 7674755344256643710998) (lf 101165338640520)) (node (lf 11732696719070832476190) (lf 112158642372648) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913024067) (lf 1117004865827684428) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 138001058676774) (lf 3391789) (lf 3391789))) (node (node (lf 87046201075363972919820304) (lf 136348770959466) (lf 855780697364217894) (lf 87046201075363972919820304)) (node (lf 57729259987013) (lf 1008900880974135340) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 1008926170412744794) (lf 7315742795) (lf 7315742795)) (node (lf 3490139) (lf 138002668585030) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 5682263782215928414216) (lf 1597573)) (node (lf 29139809902627) (lf 10201251880) (lf 107764488994884) (lf 29139809902627)) (node (lf 114362699776136) (lf 1035922480751755308) (lf 114362699776136) (lf 114362699776136)) (node (lf 130307430383788) (lf 1117015861346893920) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1400971) (lf 1116978477548142603) (lf 792714907673067532) (lf 1400971)) (node (lf 130304007577771) (lf 1026940572009267290) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 8486421110491804434490) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956300009) (lf 134702523580428) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3422740499) (lf 9329164340) (lf 7674611227969055965204) (lf 3422740499)) (node (lf 1107989974287171734) (lf 1116978477548781596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956933029609626) (lf 8043699260418551283784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 134701180551200) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 126452897726550) (lf 909828290133966874) (lf 8043618172539944263818)) (node (lf 1597507) (lf 1117012562409111592) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 136347495612500) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 16443179184) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 6051225685288554807304) (lf 4630585349)) (node (lf 1026915284114751620) (lf 126454038577204) (lf 936859784979284042) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 1026930672914726964) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317388120144) (lf 137999850315814) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 112711552966797) (lf 123151745089547) (lf 6272586616372495335436) (lf 112711552966797)) (node (lf 4228243499) (lf 85767678656540) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 981886981804605498) (lf 5704933443) (lf 5704933443)) (node (lf 2105595) (lf 1103473178103300116) (lf 2105595) (lf 2105595))) (node (node (lf 46732801122309) (lf 918839882200645643) (lf 8560226080294565445652) (lf 46732801122309)) (node (lf 105016045559963) (lf 125351036878888) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 109959619199048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 114357061681184) (lf 3244315) (lf 3244315))) (node (node (lf 990895282651873428) (lf 1035951068658057312) (lf 122057602613280) (lf 990895282651873428)) (node (lf 55530505183301) (lf 864785690750517292) (lf 55530505183301) (lf 55530505183301)) (node (lf 127558852821158) (lf 126450951569492) (lf 127558852821158) (lf 127558852821158)) (node (lf 3293511) (lf 122057602801758) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 10201686056) (lf 792727002032717832) (lf 13221798021)) (node (lf 57727112241161) (lf 1008911879848591424) (lf 936856480001867844) (lf 57727112241161)) (node (lf 121509793849541) (lf 8456405044) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 1103475376321282056) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 837764092583575563) (lf 792727002301153292) (lf 1187979)) (node (lf 864788446912544912) (lf 864776897476165660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 8412616123096857378880) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800639) (lf 137998775877654) (lf 8523800639) (lf 8523800639))) (node (node (lf 10268893331) (lf 109960223178824) (lf 936845489583292438) (lf 10268893331)) (node (lf 864795044787617948) (lf 1035933474257109032) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457250336) (lf 1117002666804592712) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 1130511269615927332) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 101166882258980) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 900814490588217388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032777) (lf 1035953265466703958) (lf 8121032777) (lf 8121032777)) (node (lf 3375445) (lf 1130514569895690302) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205152082650513412) (lf 125354527219812) (lf 882780298453483528) (lf 9740205152082650513412)) (node (lf 6862972516324592599178) (lf 1035940074682630220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 663631) (lf 1035953265466703924) (lf 663631) (lf 663631)) (node (lf 958549) (lf 1103509461182251016) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 105557411659787) (lf 7674521155976508391444) (lf 1140957193)) (node (lf 1387172460461588500) (lf 1026906483659030556) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905947) (lf 1035933474257289280) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 1130517865746268182) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 5772050439) (lf 101165404782618) (lf 50029725442067)) (node (lf 12819325103) (lf 125351037141032) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 9150566957436944203852) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 1130514568285077542) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 136347898544139) (lf 1044931881714122790) (lf 2617548835)) (node (lf 44535120453641) (lf 94566456410156) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 9150612001129799385178) (lf 7181262891) (lf 7181262891)) (node (lf 3244383) (lf 138004279394374) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p37358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d40d04b43866e0b9c5a1485190a6214497d472b8e56210438453f59e1617fc78b529ba53639429bdc11d02b94d5e0338f9d1f264dec0ec9356a7e7121c7be53f182164eaa9f7c12926514fb6104823aa60f038c0749306a7d74fac9f68e85034e3a229f6c1ad03523ada9f5ceb91e0a06ac74653e98d724fa29e7c681279d4fa61918382a7cf3cf40e58ef8a79f0b9c9e753c7a78e3b6c0e48edea7cb071c79381c903963c2c9bf8ee6a7c7055408e81191d6d18de03487210ebe037431b8252a7c309cc9efc0dd266a1db23b5c83f0ed54f760858086a7b71adc21f93c9088a00e405653d9840616d412953d790621d729eac16b010d4f4e3a8870b90621c2a9c5c6b90122025404b8f091ede077c9c553d180ce05529b5c4891ef9057603380dd26d605729e5c117023a4f2a9e7c2f9042a0cda9e6c8530f193ffe2d685b51ffd4f2e9948f08a7931adc050843f1d4e11747fb53c78396074478253c59efe16d47f853c390821c529e0cf09277f16d478a528d8cb21af4946882c8e0b1c1437153bd8cf61c1497d53bb8c4e4ee63108e08a76f015c06053b5812e01a4101939504e61d6c9d9c8410ed94da69b4875ca76301a49ca53af839206a406e80ad275b1c6c41f8712a757026c02680c0a7531ae46688623199d4d8e03786c50d861edc0448167037d1ede36286c3009a013c0e146ed80721bec03e824d0e0e004c37687b707d14c6e246931a8eb312142448ff08dff1f0406e86ff0e491bee3ac87610dda1bec38387bf26c51bd637a93a78e3e03729d2c0dd0e361c7c37686f50e0e1eec9b1d36300f94e8e1d093a181ba0fa438f939f90621eea9cec76110061efa9cdc06900d63df29ccc1fd050d4e5e1838fd6a72b080c126531b81361adc98d5393874a137c1f753918d6e154a9c7c5b507d14e3635c8095012e3c347c5938ba5fa0b449c4c02f050d4e1e03486b904964c340fe8f8b270b0b44143530b8392072c786930b1dd54e0e2448fb2a70317fc1d2850108694dfe04e930aa6fb1ccc0aa537b822e04749948f0aa6f304749b7537780f2000c0aa52b180a24ac29bac04f010d4dce050848d01f54dc69b580dca6df4d9c06e536d90621cca513c623144d4dae399936990621c7a9b3c721259205529b2c1d103aa3c029b1c00707d14d8604a80971e154d7e02b823a845b20fc3974225844a08b41148bca8de3019c378535d80ce00f4082935b80f24d6606e9309a6121c1a9abc4df02b94d561828f8c8e83207c3a04fa3860a3e8a7afcf5f1cb20fe47b153538d7208441435351870a07ca9a7c22b1ba94d3699c874ca6974c6406e5321a6421d629a4c1d102a94d1e2f48240a68b20fc3ac534380da021a9a0c8410e794cfe15c933d84160a1a99dc4910aa54ce641f87b6a66f11ec03581d501ba1c6c38f86ed0dea1f543dd849d0a660f9a99ac8410e394cce3a681f4a6334c6439153318d720e0c07d838508ee07cc06e93090e994cbe35c86b7265b02740cf532b8cde198c037807106391bc608e80dd0e361c7438f86ed0de21bd43a6873d0e6607d40c4853302ad4ca60ef92fca64f1cd440f875ea64b055403c93238e5e4c8641f8706a63f1d3c98ec8410e55091604f8244a637117421f52bb81424aea98cc24b262f1bec3b05315809a021a989c10d05b94c463b080dd0df61c8a985c6b90d6e4c2a122c2d1050508f611e801d04894c3e04e930aa61b080c125530b825e068a984c83f0e354c1e02a80c0811b01b4046482780e20b4c10482588e071c0c41353058d8219ac32e805100a61692981c01f260300cc11d52ff80a64a7a382c8510e0a210e42186bca5fb1ae435b92e9813a068a10ad2e90f19084e10982150ced02de05b8474a5f71a2497552f9906a4bde42387828e0320dc38092f58f4a0e1a979c0f90aa1201635e855f100a2112978c6970d061b9c19286a6a5df083c01a52ed8e0a1e82402c84710094bae35786e28f0b1e141c487010f494ba64298780a5cf0bec95fc6bd257e1e123f0c8390fc11fc63f888530e854b9642987f0a5c71fc44298832a5c31ae41a5834d05e60a0296fc8390f094b7629792db816e070296cc35b0db512de1678280895b12b407384b6a5af006c01883dc841b083410592cea5ab0d2c967809f04160b4414052d380da4b4608880868d571b94355434f8d720d541a752cf8d720d3a3ccc83f0f314b361ac86daa5971ef4964c81f0e694b1e07680f300694b1630692c38cfa1654960c6bd101e4afe41c8848841f08341078676a57b028473e92bb8922110a95cc6e70d554ade34a86a8a56b00c40a747fb907e1fea959c52b08e94ac6036841b01154abe30e86daa55b1a0c35552ab80da044404552a980da106404552a7893a1edc41f87d4a54b1afc361856ca547158c2b086daa543123c25a80e30a9d4a6e73a85011cf9153605083af253515262a680f70a914a7e0368113082e022a94ec06d0226105c044529b88b2123421d52998d7a0e1c42288470f454a5e297835d0db54a5629786daa5271acc215860925231414947c6bd0fe24a364298842a517084413f52898cf61a742c79287906a2036423880ca50b0a44941c6bd0ef620a442552818c3a49fe29586daa4fb1acc215850aa4f7128c25580faa4f3214c42852778c2218fa93ac6b30a66130428244518c1e1142939c6110521) (ReplayFast.packedGroup 6 0x32545ea87a5070e0d84190878d0f020adc9fb8ec28ee32d0c1308681159e01cc090828d271a20d4423878326fe1dc23c6c6b928751e0636086c5101515ee9fb8170851b2d0c5678073024205bc35c8cd5191a0c9c719937f0cde198c1468321048e0b9c34089f9013a197433586c10af60be43c388290ece098c2e385e50baa17746b08e2f1c52095c2d0859f00be0f3c01a812902e115ee3568b43159e01cc090816f0d7233541918d1b191a15ec9bf866f0cc60a3419082e70d8a1b0410e822328121e04429878d0676202e13582b1056e043496847818d021e043b8c2fb0dc704e40b8457b85ce500a146c6ad06c20c140ef93cf27d2096c1668f7282df4dfc337866302de4fbc18d4121959e0a340f081df038e1b8c5328325070a4dfc55c8a41156e1dc409093df16c104860828ab90d121ae452782e70d022b3c04e8b430d6e1ab444181170022003c09081190342503c0d2878b03e61eb43a8883d105e20c49c68659101617742ea857a9107041435b8aa30d722ae40328acf013a0554397883f0e9a50640fc81a50a6a06840948a111da91dc655c8f330dc23d22146c6e314ca0c941c28065159e4dfc04e8b430d6e19bc33186ad0d72067c97e81a5022e04a455c8a4f1106290455b82e715be506475c92fb02aa1cd4146881f019e1dc4795838f283a0c8479082cb043e088c9a982731e4d4bee0ec81d725f60cdc3c7c85506db211c3c7428d80760b9c34080650e5e1cd441f881f0e0e1dc403d85e5271a20d442388450f061e3c35e82f9066e0cec146821f06da09caa0cc065020a072c0f981551d6f4db43a84adf8dc629945678a4111061ae45278ab926fe3b7c0828eeb159e4dfc76f809d0d6e1ae40cf81a5070a2d0c3378663071e50741908b611dc60b2c0e6836d043e088c9a981f31dce2b7c3a94a658dc62b3c9bf809d0d8a1b0c35b866f0cc61afc35c839d06364fbc0ef819f283a0714086866f0cc62b3c9bf831b26560b3418e8b43265200bc12c80310036027435b86b903be067c32e836100e61ab435f8ab9149e290417383370f1a214c4198a65156e1a942f585e714ea2ac416e822b017e0f7c7af4a658d024e341308f588dc750d453283870d72293c55c86ad0f461eac42387ad0f1e215c19b864b28321b8a662c0e305c12b3e5678f0c9553138c5544acf959e3adc3378663198a01b402781110116021c0b681671e0a3b6c18d942306fa507c78e84a38d861adc35f85490aa6128c2b6541f8d861afca0f4cc59ca23314a028cc5159e38e45a1866f0cc61ae4a17831b06460c9455c8a4f156e290417382fb0f161eb441e9438a85f33145678eb700de049ca10942f01ea0592a17ccc5159e3adca10812716861b1436194431e12096c783805b028e0704086942ea8870c2c78754418fba1e7c38c54358d7250d2662ccc528471b0c35f86b9059a3c141c181e303ce3b6c78e8567284533165678eb7168619bc3318f11198a4b4418c8f09280e096c09381691e0e50fe02d814c998b1b0c35f86b9022a3c6c782856d0aba331470e83671a2550f678393e3821a0aa416c52d185960b82567cf0f1e0a2b3c0e693c7060e3c42567cf0d0d8a1b0c09c81bf1e1e4b441918acf27d64edc783810d013650f4788943f06160b2c76d935305b2019c9f18f0b26c20a2439a82bf04022b7e40f8adea87f4b447878b431e12501c12d816b1ca150f678686c50d8604e40df8f0f25a20c8c56793eb276e3c1c0868305060e0b347848edb05b201a40ff93e305120a7439a8f0b26c2207c15e8adf8ee209ca567c6ad0d722b3c56f8b2115ae50de173836728054ede04d810d05524eda982d4170f494b46520930525a21ab435c8ab9149e29941b393cea60b4b445a186b914823c3c9828e5104b63c241828f11286b2ae4527836714c94c1609c8a1100da1b1436181c30f6e4f72968ca41286e394435686b9149e4b4478393cf06c250d2968c06d168608ac5588f0d260a4b42a1dc211059e0a1aa1ac6c50d7e50d49698398a86f3c3c19281391c722d0c35c8ab9149e220c5208ab7286e211c41a94398bc24e32a1bc2e700ca38e45a186ad0f061e3c17c83370676087c111825b06da0dbc1398f090ede0c2c4188edb0e664f8aa1ac1390d8a1b0c02b81c328672904508ca8b027a2842a18c5550a911be63b9801510061be2a17c2a905b950b634e942b8d7a20d44238844a85320a43b3530981ba4c2403d542780360134a12c1c50341508e26a85591bb14dd607180ef26e9508636286bf02d20e5a9efc6e11e014e36344869ca6174e349858f8b27063994139810527bd507604e86b70d72068c0cf86c50d8600bc00d8129283a08eaa0fc55909aa14c42b38dd8a83b0aa40e2541b90aa1fce42387f2a8331adc55c8aa30a722a5aa0bc839106d505639180dc96c33c449bf8ef096871ae45a98bbb0d8a1afc5a1836106ce2d841cb83231449504e9bf8f0e96871ae45a986b7173a2eec3568b910d2214e43718855108e1e3c5a154118d02503e17382faa81b110c7ef540b850e3e3aa04c6b917aa308c1b38bdaa80f19bc3318320a80b0e3c7875403866e4bb61c392ed0f19500634885370dc54ffe17382f8a7fb12147ef53fb813a1ae41428283005e03d497e537f83ba4dfa9fbc09d0d6e1ae49fb53f9813a1adc35c803900763a8c76593f78252)) (q (ReplayFast.packedGroup 6 0x4c0412d82e11ebf071c07a8f55057a4e0c06e4ed5870a09b436286c303823b547f580950d8a1b0c13681c100ca071c7f587712602096c39988310e7e04740d280f51ebe06240c3850126a23d547e0826b03ce3af29a8c0f5271a4f8c7b58f4f03ce50bc7ae5301820a071c16293249fd7041413681c701ea3fac99282bd1e1a4e347854feb84da03d412d93009ebf0694082826d038e019435b8f5f103e1cd43a9877102b607d42aa85491e2a137c78e4f5f820a1c347f58f5ea60350f47864feb8e421b14361826d038204140e380f701ea03a403286b70d7200fc980843f2636118405f8fe71fd60a0c23d8f91057a0372980c03d01ea4c027afc6c50d8609b40e081bf01ea0194039807900f6096c7af93019eca4f8c7db4f5f80aa03dc07486b7087e110c2308f5f017e4c0276ac6c50d8609b40e081a5020a054c0e380f701d2019435b8f09012a04743b8872f0e6620fc41887070e7e062476a8f7f087e4c6c2308f7d1f063dec1ff803f00f53b5633786630a023e1c0f3832084db19bc331937f03be0c84a2581e1193a3b54417848b04d920be36186bf012e024c04c8f271d323e547c9931b09be15a47cc855b133109b664e944b03be071c032826d1f1e3c9c08282c701ba1c7c417883100064df2417d44b193a3c9c0828ed5038e038c07a80e900ca1adc35c871b0e3e20fc41887130e9a1ccc0aa9435022e0e140d08f8b034a0b649a88289015509b6417944b03be071c032826d00064fe40aa82bf26e109b6417944b038e03a403286b70d7209b40d0811702aa1cd440f872128b520be07f882e84db09b4a2481df04da4fdc0d28ed5289605ec09081c700ca037438d871f0e424d4441f8831103e51743a687330f3609bc0ad8f2b1f4e07d429b8376a7ef0afc7d3426d834a3b540e3806504da20bca2d9351a896077c9bf81c700ca1adc33786630e361c7c390883f1062207c383874d0e6601ec0aa815b02324d44a2381f50a6e2a9418d832709ea382a9a8ce8d27ee3ae2417c17b024204140838f431d1a4c6c2ff8f3c84db069464e817b0242071c03280a301fe5174144826d0516037438d883f0e9a4d44104882f0475517607f81c700ca02ac38a88410e3a516e16080dc9dab3274a2581e103be071c07180f501d2019435b86b91fc63d247ce8105012e0afca2d80dd0e361c7c41f88310e261d34399943502aa0e1408b800302323f040d08ed505b206949fb828901563acaa2dc1e128b312247fd54578bfe401aa2ac3f907d1514e2d48258a8974dfc775937f03c23c04a1b81df1de2512c7728c9d1dce0afc76f8105038e019404b80dd0e42207c3cd9451838e038c07a86e1289f0dd4a26c38505c1512e0ef937f0cde198c1238320a8930414795537781ea03a435c930d04964e64793532580ca1c3c40187610496003c00293248e1f0194387873726ed4da69b48250a88f1d4c39a81c701d2019435b86b902aa056c08b8533034206940fa5445903e1e6aa21cf2718663c82a1ac1c701d2019435b86b902aa07cc08b9434a8770e14a1cc28905b13a1e9c68e86a86f121c77b5435834a06829a8c1c701c603d436286c1056e3c849a882d8a85f04740e880970666061c3b89425a6da1cfa99ac01501ba4cd4377477390061dca99ec06f02ca078c18c4f558d723d547c5809f2679503e093940e9867082c61954238dc20dd2a07c06f03ca05923d9c8310f65502610582b4a8070b247b747c18f3e1f029f4c2bb021a4e347b782bf1ef24eb61c782e0a71b026c35c829d05054d4e9d680dca617015c151820b04754bee38e80dc9d7b3e2c1998fa6993b027c3c64c95834a06a49db8ea098671ae404f8299050930ae182839897ab0ccc0c3483780ca03fc41b4b43807200ec75e8e85276e3b2241bc0ab00f61e0638587168ee304740aa4767866609c22f2c4c10a66141a2bdc6b9051b077c0cfc2cd070505be07a8cc4824319bc3318b43159e4dfc2bd81210642077ca0e819f04be3dca090cb430ee20a34567857b106e1e04039812102de0c8c3b3882f04821974360866b0b3e4dfc04e86ad0d72091c0388bd50bca05c40948035079e3274670943718812f565328adf84c6220ea14883a8ecf2b3c5a18771051a1e049bf866f0cc6171c532883b10521d9c0cf81df15be0c820cfcacf0af601cc441812102de0a249bf809d00ca1b1436186b70cde198c35c819f25fa507409481c505462f5419093e905763dcc7958f8b04064c2a5eacb430ee20a343c08a65107620a43b38adf848e098a532c67b271915ee567937f1106027403986c50cde198c360812102de2994190878d0af60ada532c6c50d82077c9f482d1059a0ac2441c771159e01cc441812102de0c8c53281df27d20b347aa4a65a6fe19bc33183211eaa293e04e86c50d861adc35c82cb05b2038c086819f14234bf409481c491072b3c417823b106f4dfc3378663005e08249948320905f027436286c30d6e1ae400d805b00ae50923b8c28d0f0219ec5a18261159e01cc35c938d106e20e43d281210ee205bc1918c2b1866202e1b383868f070b241434781959e01cc090878102de0c9c6454781851a0484567807302de0c9c19186ad0d723464a1b8cd28ee32d0c1118261043a0484567807302de0c8c340828d26fe0274362866f0cc61b0435c938d0ee220dc17382f71072) (q (ReplayFast.packedGroup 6 0xf49b580c31f2211141fc842f078e01f40bf8221002951b6752946706e30ccc1368075193a4d8424481c700ca0b1c06e8721103e1e6ca0680e301ea0b1ca268370a8d7038c07a82dca87709c4a1d8370a8d30e1416c546780ea32741369465a7ea0482a31c5ff08694dae07180e926d5517e1368075193a3c2c0e3806528bd518603a8c9d1e4e09b478581c700ca1b143618e99038206a4a2c8f9d28bf0794a2ec7711dcd516635b86e10a022c32752c48904da01d464e9361038e03dc07a80ef01d2019435b843f0886116498d84451d4a3e44163945501b93a96244826d00ea32749b081c701ea03bc03282bf01ba51547898ea500724ebc79b54558e3e20c43dd839f006601941fc945307d1512e7f58f48a88f0c1477754438e161f62a1bc065286d503603a940d287b3e8c7d3543789be055c96583eca81b4e0ca065435840e081430b928c885b0afc1998011002606342168276a81b09b403a8c9d26c23e2c15f81c700ca0374390881f0f361c7c418873304da3c3403a81c700ca50347e081e50ee23baaa06cc9d1f164fce15f93f2a7b71b841bb53bf89be1b8465a53a580ca4e929bbc721103e1e6c1bb535180ea32747c7826d26c203dc07480650d6e00f4100801504e60e7c2ff940ca6973f8c0f28ef09fdb1c6c06e4e87a6363f7a1d6c30b1f8d01d61d681e300ea0eae16282c71ef101d674383ad03c650d413680751f0e3f8c78e83ab1f3a0ccca2c83ab1f3a080c1368f1d012a071c07b80e900ca1adc06e871d0e3e2104418876d0f7609dc2ff900708863fec1cf83af0b6a51547f643ab84da3c7404a81c701ee03d407480650d6e1ae4143803303fa082c2218f6b200e096c2428e370b6a3fea03ace87075601d49a88f7301ea4ddc9a5825b1ea94dde07a81ff1ea94d2e24581c700ca02549a5535184da3c3203ac3ab04da01d478643ab89163a1c13681c701ee03a403286b707560484784935126c24fd406e84430e3e4f0478a839f075e20c478987bb28a94d4613681c701ea03a403286b9050e4e3461981fd1d123c1c049825b277e38da1d5c48b1d0e071c032809501ba1c7c418875d00ea0eac791944304b64dda1d5c48b1d0e071c032809501ba1c7c41887bb00ea0eac390881f10021c6c41f8713075a078c07a80e90d7250dc37093db0a023e54141938d05124d447545437812a03d407486b91f1e0a0c9c6828926a23a8a9edc1c7272b156429f538f89ba136c94646dd8d6e3e3c7ca86e10a0238121d5c0f701ea03a403286b70d72110c019839f075e0a1c7c88f6f1c8a3e4a03ac48b1d0e071c032809501ba1c8440f879b0e3e20c43ae87bb0e3a21043e2876d0e3620fc38983ad03c603dc07486b70cd6198c1d5843f08861714222839f0dba0ebc24a931b271e3dec03a8ea703524f6a7bdc0951ef63a5401f81a9015901d604a80650b6a4e541f4807507f24ebc752538f80ca3c8c79d8f371c8b16d4a2a46dd81d203dc35b83ad03c6122c0e38065012a037438e88410eda1f14390881f0f360eac221839f0e3e20c43dd86dd1e463d0c79d83ff271d1b76a1a83ad0d7e1b0c2b480e90d6e03dc0f1848b038e019404a80dd0e3a21043b687c50e42207c3cd83ab087e111438d883f0faa1c4c35c86dd0dc20ccc1b98cd1199207bc2ad93db0b6a3e0a36ecfe11fba156c1ff849c8757025424581c70d6e1ab435c93f31ef24df47228fdf0a0217fc65d82731c1210cc21a83350dba0eaa9f9c6e106660dda397c6b70d721cbc7994edb8bfe32ea743c3ad03c650d413680f50d6e1ae408280ff020e3c147998f491e563a347a1938d26363c9c397cf3d066617fc2808cba875b50d4397826d038e03d407480650d723b6c7728f01012a4fcca1b83ad1dce0a1c1058ee304b60b14a1e8e3701fe3a1c775543d8b6a3bda71bd31104990eb63978ee5057a50d4780943727e609b476d80951c6e071c03286b70d5a1ae4a1e8ef90a0217fc7048cbb0dba0cd476f810501ba1c74420876d0f8a09cc21984350757185c1d583ad251950f61368edb012a071c07b80e900ca1adc2218ef7073e0ebc2da8ef507f20fa43dd88310e3e03740828edea86b19bc33181e72817079419053f381ea03a435c81fd04060a1c77353cb89123cea397c72f28154e2e2ff8f8e8e5f1cbc07180f51e624eb47954feb83ce3cca7afc36106413b5610183331d430a24138472f9d423b54a05872f03ce3e1c9f993cb271609b47848105038e03d4032877128321cd40d4881f1d2a1c849c680dd05823dba750d40b1daa3dcc397c26d0e5e3c34787838f1fd51cbe0e3810500ca025408e877128321cbc39a81a5035220fc40f8feb0e0e1c84a178f5f071e3a82a17c06504b600f403c4ea19d424edc7ac540b82a6501a9f4c11d012a4c040c3537d81ea03a435c81fd0406502a9b5c46901854c0635b873d10821d3c7a6d43103e93b561c2810504da071c07180f500ca3b547f58f09012a1dc43978735107e207c389872126d603749be8f4d007a3dcc7bb82d927d20a249808e94a6fb09b47848095070a041407180f51ee64edc16c8e9505124d4601c93009fd709b407180f51fd60b847864feb838e3fac0828065012a1dc43978735107e207c383872102de3a747af803904b601e2980c1a901553fae08281c701c603d40328feb012a1dc439a881f0e42) (ReplayFast.packedGroup 6 0x4c629c0d38107054e5e1828fcea7033f3c1c78fb6a6cb07549f953198f1a0a1c7bf81fd04160b147b280dd04b64c629afc70b0edd4cde23c8065074a4cda9a8c065266f0ffc1f45307a72e4d92980c38f1fad048e03286b90f1a0a1c7c3820b0586048c7b54feb80ca121c37a8ef49e4303fc74e4ef580ca1eec1f483f91f593a1e21f8443088a0e7c1364e4980ca07f4009820307d2514c7bf4d0f804e03ea5eacf931f323b9c24383ff286d09b604a810707fe4cda091c0dd04b600f438f870b00f901d6136812301fe041c03a8e891e364c6ca33472f8d6e3e3c7738f9d09be1b846e946f99d664c6c80543718d724efa0c5cfe31fc23a8c2808e8682fb3e7474c8f990a024c6c7ca40758246041403a817d060a3cc20bec123020a03fc74681071e864c6c79e8075193a3c9c2ff86b70d723ccc0be8333074632ec79b842908d232820bec123020a03fc74681071e864c6c79e8075193a3c9c2ff8f2b019e09b49b08f330e5e0ccc7a481e51dbe04740be8f2104120aa49af417d80ca00f410086f904ed048e13681231e2a05f45ea812301ee062c77a8f3a8317062c03a812302fa079c7a6940d04da32749b081c700ca037438e88410eda39220f4c00700f5062e03a81231fd505f603a8c9d02fa3d34160935482fb01d4a06812306e205f41368c9d26c2071c03280dd03160c140918fcc83171c8440f88010e3a21043b6873d26c2071c0f48d0f03163a841998fdc9d431c8440f88011f1e3c9c7ce86e12729343e0e38d0f1c933f741998ea09a1f1adc7c78f271d863e74370853f03de343ca108aa48e4b1c9406e46f186661ab435c85ff0a02140c2168cd504ea09dc2188e490dbe50d20bec17d0de22f560f281e7024609b403a8c9d26c2071c79d930117a93fae64e8f929e9b0b0464e82c71f1d2f5677b8f931fba04745ea46f18de24f2c09180f71deb06a423f848527923fc2378c17d03ce01d464e86f11d9b0b1ca3846f182fa07940c08123281a09b403a8c9d26c2071c03280dd0e3a21043b686f11d43069479d81a703523b3475393b7260e3a847b146f184da01d464e9361038e019406e871f10621ccca2e417d824609b403a8c9d26c2071c0328f9306e205f416080dd0e3e20c439986f10ee23c02378cef500ea32740918f9302fa0b041b8812304da01d464e9361038e3cec3788ef69deb048c7fd826d00ea32749b0812306e2071c0328f9302fa0b0406e871f10621ccc280817f0302071c07b86c30d7e1ae479d8ef71fe23a940d493c90a6614e424a8569199105f603a812306e232747c9826d26c2071c03281e31fba0ccc15f80dd02fa1c74420873d0eda061c007827105123fec1368075193a4d840e3806501ba1c8440f879b281a038c07a86e128d20dca1b8c48b1ff505f603a8c9d02463e4c0f18fdd057e09b49b081c700ca0374390881f0f363fec7ee82bf06661b841b98f3b0d861afc35c81ef0ace3322091c26d00ea32749b081c700ca12240918f0b06e2516a091c6b702fa1ae40918ecb9976188c65f412382fa4e0409181c71d963bd40f38feb27d23bc277ad381091209b403a8c9d26c2071c0328ef501ba0b04a37811d1dcd3b2e9c0848902fe3b2c0f3946f26a105f60be9381024612241368075193a4d840e380651e9a511c06e94730d6e517aa23d381024609b403a8c9d26c2071c38e88410e7a062408e94471de13d360be9381024612241368075193a4d840e38065030a3d3406e946f28e7079ca38c2c11f1d51be03a8c9d038e03dc07480650d6e0b047738f9d09be14047528f950e6a110c40f839f075e1ef41f383f91f213d3609181c70d6e1c6c41f874d1dea3d347f54ef58e3e20c439981c700ca1dc49c0848900ea03dc07a80ef01d21adc78085011df2110ca2a83af1de94e06091848904da01d464e9361038e01940a981e326963e3c16080dd0e3a21043e2946f27023f7aa37c26d00ea32749b08489038e01940918f8f0582037407b80f501de03a435b946d888651541d78fda82fb06040be8ecb03ce3b2c0f18075193a1adc9a8945f85823b9c7ce84df1b9e18d46e953519d96078c03a8305091209b464e9361038e019406e871f10621ccc7778ea509be3f5a765c1a502461224a06826d00ea32749b081c700ca3e3c79982c1034e06a406e8ecb1d461c749db930710823d7414486ef0eda4d429efd3610d6e1ae4a2f8cbf031a04749ef545f86663b9c7ce86e109be150a091c07504da32749b08489038e019416380dd02460dc6244807504da03dc07a80ef01d21adca33844328aa0ebc7894123824609b403a8c9d26c212240e38065058e0374390881f10021c7c418873306e23e64793946d28be3e74370855b0a7d51b6091826d00ea32749b08489038e019416380dd0e3e20c4399871b107e1f5407b80e90d6e3e6479383ff28be3e74280855b1f2a1274a30c445087d3b0e79381a71d854dae222849c9d4308047504ea580ca055a110c127029d048e1368075193a4d8424481c700ca0b1c06e8721103e200438f88310e661c7442087c50e7a1adc35686b91d4a519ca368e411f2a0e9479394610442517c7ce86e10a0210d465f81890a8617ec2fb833102463d3e26e928c84430e9438e88410f8a1bbc38d883f0f5e1c1c244940d04da01d464e936101c603a403281a5034e4edc7618f4f00aa)))) (q (q (ReplayFast.packedGroup 6 0x1d416481230dea0ffc80541f782fa07dc0828f488f1b3e1c33586630d723fec3b0c5c50e4716d466746f185924e320fbc17d200e07dc7f1817d08533f0403a86b9059a4c041c1426d812a019435c809f0f1a0b447c38287058a07f41058f6b04b6092c3b088030e464c1c06e41f782fa121404a806503a60b1c06e871d10821cf43b687c503ee32743788f9c83ef05f4242809503a6019416380dd0e3a21043b68f8703ee3e742ff8333040609da0fbc17d090a02540e98065058e03747e0809f0e3a2104377871b107e1c4c0be809500ca1ae4164938d05060a1c759828903fa00e40c5d3f3015610a40bfc17f002905f603a931902fa09b472181f7020a03fc083818b05a633447d141f782fa4c641368e43287a122c04a81d502fa4c641368e430582019406e871f10621eec38d883f0faa01d416586f503ee343c03a86f50d861afc35c945b19aa332471dc62109ff0ffc05080650d6e3bd20fbc07505961bd404a81d5058213fc0c0833503ee343e7f083051fa507de165806501ba1c6c41f874d00ea4ddc03280dd0e3620fc3a687d50e3e20c43dd82cb1e4207dc2d985b10c771ab4310863b251a19fc6e341f787fe019406e871b107e1d343ea871f10621eec7908723100620843568d0f286e0fb41c2853303ee38ea790c0750dea1ae429a945b1fc20e0c668838503ed390e0ea809506663c8416593691c853c8603880a100ea390c07e8105020e03ec2468f429c870afc7214ef5a6a20fb41cf853326d61102721c48b00ca0374390881f0f364f6a687c06501ba1c7c41887bb01421adc9a8839f27d2110a136c17d263209b46878e4301fe041c0c582cd1e41390e98c817d04da343c05086b701f2110c1d7839f0576122c0ea809500ca037438f88310f76390c1668fb31fd639162da8f729c8701947ee8f791c8a3f6a687c3330cc619ac2e286b91a1d09b698c807504da04140838f2119a31bd47a1426d82fa0b0433186b7263219ac2e280a10916075404a806501ba1c6c38f883f10621c4c3ea875d26ae3ecc1368cd1277e4c6c2a6848d087e110c222839f1dea16d47bd8f2299a3122c04a81d50582019406e87231006208438f88310f7613fc35686b91ee616d466886390c0a0cd47218f4e84db1d743dd80a10d6e09b49df854d091a110c1cf86271de94d5e245809503aa05f49ab82c100ca037438f88310eba1eec38d883f0faa198c98c866b0b8a01d435c86f528a6516c9e5940c99933cec2b48cc8a79702540ea82c100ca03740c093cb2841516e03a86b904da51567ee8fcd87060e3c7e65453a77e3fda9e5c71b107e1d3403a93cb26ef4ddc2ad8f3aa84301d435c8f919ef23e441c153cb8e3e20c43ae82c100ca4f6237ac0a10d6e1bd29dfc2c100ca4f647c153778d723f741c1838503ee3cea9abc6630cd617140be86b90666343e370940c996b0ebc08684748deb123408a8d0f088509b603283ff01421adc29c853507ce12741cf8445088105f698c848b03aa025403a86b902fa09b464e8f931f1e0b4c1c1943506260e147738f27023a137ca0c815d030232c431a8cb484db05f437a826d05a20b247d3426d8dea4c6403a86b9286a09b41d582c507063dcc7c8c38f1eed09b635b80a10d720a1c0198441088a110c246820b05060a24331866b0b8a122c0ea809500ca037438d883f0e264fcc9bb8461017e09b4743c6230c4e4ea40c08b188deb05f498c848b03aa02540328f6f1f1e0b147c894350dea3a1a7c8c17d1f1e0b347c54e878e664d5c77383071f1905f6743817d193a0b2c7c5417da632028435b8e8701f2110c01982bb0d7205f416482851f224da60838f219e424c6c7de4f918512198c35b93190cd617140508443075e10fc24581d50d721b84136931b281a025403280dd0e3620fc38980a10d6e10fc222818101623a72136c6c30d821ae423a80bf28424efa0bed31901421adc74380f908860e7c21f844505763e4c136936901fe05f2743d3190142122c0ea809500ca1adca1a93cb00e232747c982c701ba3a1c2a6848d1f2251542214e87993a0b1c05086b71f32511c0738e8686e70b1ca268372a88f3274245809503aa019416380dd0e42207c3cd86e1289e3e2aa1bc6390c0a3d3aa1ac0a100ea1ae407e80ff020e05f4143802501f612347de938d1d5d4f2e1b083ab0cc61adc98c866b0b8a028424581d5012a1ae4370936905060a1c019820b0886110424693cb28430604a06ccd50c4233429f9c039015d4f2e222828900ca037438d883f0e26198c33585c501624ddc05f93bf9642188458e53779d5e3a547538e9107fe16d412d93a4a6d31b84245809503aa0d841d5806501ba1c7c41887bb0e3620fc38986630d6e4c6433585c5014213fc35686b91f2639047b785b51c5e33440c083310c0a3d3c7cc817d091a00e4a3080ac9e9f01941ff935107da0ea47a753198a024c649e5850126d23e5498c82bb0916075404a806527e61b8419981d526ed4da698c8501277d4d969b480dca633140498c8f950582122c0ea809500ca4d949f9c0dd2703041479e53658a024c647ca80750d724e04390881f0f364d929f4c0e705c14f2633586630d724f2298cc5010916075404a931901fe3edc9c68ea8a7973f7c1668fb6a79317149e28cd0a77f0b247db4cc98ab633229c0d3811fbd4c6603286b9013e) (ReplayFast.packedGroup 6 0x3d8a091c17d0d6e19ac33185c5024609c47bc412382460eac23d809500ca074c65280dc9c8b518c2248f6f0de23a52668c6e11c09329623d871f10621eec38e88410f8a1c6c41f870702fa1adc65280a108860e7c9dd9350994b0ffc23d817d012a327c9a893c50c4210d264fc06503d1048e0be86b70cd6198c0918f7916871714138c5b51c0a188c701417f9d461bc47c7412387fe11ec04a806503a60eac06e871b0e3a20fc42087070e7a09c409180f302fa05ec03a80650d8a1b0c337866302fe059418c816900f606fc01e8b42824702540e9806501ba1c8440f88010e3a210439e80f901da05f40bd86b927be048c619828709be3b8c0fe8e371dc909c638f88310f761c6c41f870707fe11ec0c5c065193d05fe0e980f901da025435c802f022e049c143818d03120ccc761417d80ea1ae40be827102fe03f408280ff020e3ccc7958e8d059a0e0c04d8f43071e123c0c5417f82fa1adc03a817f0aa5328606e871b0e3e20fc41887070f76327e03d800707cd2d4e0bd81c9278e0c4c79947d7821a3daa38ac2cd19a118ee35b83358142110a0c5d32b01f5061635c833482ff05fc7d9807501f21ae4138945502ff05f4247817f1f7a01d407c86b904e205f4247817f1fc20e0c1c78fd282ff09c40c2943d02fa06140bf82c1092211dc04a80650cd6198c35c85c51f6e17fc0c580dd03060cd69d4862719a9062e38f88310f76391499b418584e205f4248818b030a4e5c7ef4185830a05fc16080e701f2025435c85ff19aa0cd43138cce866b16a499b87b905ba2104144876d04e906160c5817d092203e413880750d7206040c283351fbe0e0c18983850b633cf4a0c8ef8866b11dc04a817f058201940c180dd0e3e20c43dd83350a064cdc2d885b30c4e18ea0c5c27102fa05fc24880f900ea1ae40c587151fbe0e0c1c78fce8e2b198c33585c504e203e403a86b90bfe333c2da8f90831709c40bf82c108ee03e404a80650306037438f88310eba4f64a10417f84e205fc0c58c9d1f463e3a0c5c17d02fe124423b866b0cc617140c581831c8a4ea20c5c18b04db0b147b9417f84e205fc64e93551f1d05fe0be8491091e11dc04a80650cd6198c2e287151e421f5c0bf86f11ede0b1413693e50dfd05fe0bf81c91d191f5e36186c10146112423886b9194232943188c9e8e2b09c40be847701f2025403a86b9030606043eb871502fe1bc47c78383071e3e320bfc17d092211dc74c817f1d291f5e0be849108ee3e547bf817f858a05fa38ac039089202b438a88410fae3bd2138c271020a2d4c79d4c9b891e3fda5a9c271020a03fc0838e8d01363cac757833301fa01d403986b70cd6198c35c8b531ed63d3c2e2931b087e3e0c23085b50806107c64d4f6b80e20b2c07d4b5382fa12445a94f4f8cd6198c35c85c51e7a3c8c2ff87228ec3400c2ff87609d5f3c9c3788e8c9c933abc3788f9896a709c408380ff01a205f403286b9091e400c7de8eaf074a1bc47cc83330bfe335410288410f722d4c31383e896a71ae403b8b52840b1cf43b687c504091d8633586630d721d847c142718d6e05f403a933b04e1390e204849c9c7f028435b8443075e009c21f86c105961bd407d810d256509c60be80750d6e09c423b85529c7b4f4c0fc42719c860afc0e9809500ca037438e88410e7a1db43e28271040a3fc271ac1d3012a4dea138c17d00ea1adc13885528dbf1db404a8013074e09dc2fc929084e3390c15f809503a6019406e871d10821cf43b687c5040a38fc038871f10621eec199817d01f2123c80183ff1c9209c41448fb701ce081e07c82dc840b0ccc15f81d3012a1ab435c8503085a17fc2188277126609d466a84450c2e003c1008207040a0a2436f8187034a02a49468e351c7a015c0644e3f9c860afc04a81d300ca037438e88410f8a1db439e83330cd6198c2e28e3f1e434f149d44e3f8cc619ac2e28333057e074c04a86ad0d72140c21685ff086209dc66782750c2e080c10382050b6638fc9464ef58d6e0ffca18849c9c8705f472186b700ea4cea721c759058e074c0be809500ca037438f87211062207c3dd879b1c8632747ca8f931d2332747598e911f153ace03a93909d230b2c64e82c701ce123c7cc93370c4e513a721c2c703a605f4664817f1f660b1c0e9818b9f6e02540c58f729a1f03e42a9418b80ca037438f88310f7601d435b85b5266e154c2478fbc82ff027c04a806501ba1ae41648c330de20a0c143828903fa05fc7f8871d10821bbc38d883f0e2602540328f631d4e00f40c5417f812a019406e871d10821bbc38d883f0e26343c01e8e371efe3a541d2817e9c6f01942da825b1c6d343e38e88410dde1c6c41f8713012a01947b28e91074a00e40bfc17f01553326163809503a6019406e871f10621eec7ca8f6f1f2609b603a86b70b6a4cdc7cc848f0aa507de1618f7282fb05f40fb826d0df210a47f146f98df202540e9833319911be607f81070df133267e08ffb09120b0403280dd0e3e20c43dd875d199201c4390881f0f361c74420876d00ea0b2c37a900b1a1e4d442d4825903fa09dc31883769a1f0b2c16080a10d6e0e7c009844304ee039c311837299930b047fd806527b23e1a136c17d03ee3fec24480951f3a343c1368fe303a63322687c17d1f3a07dca1a82c91f8133267e08ffb0142)) (q (ReplayFast.packedGroup 6 0x18d2138c47f000e3ecc003817d0d6e19ac33183ad1f4617141388f72875b0eb464e817d000e18ca1d6c007075a05f403a86b70aa61cf6331866b0b8a1adc7d38f731f821be637085b51c0918d604a8065000e4fdc06e871d10821cf438d883f0e0e09ac0be8ebd031a000c03d43ad800e05f41d68c9d1f4618ce35b86b91d7a3b2a2fbcfc109be3baa1d6c3ff000e05f435b866b0cc6171413685f703a607547d38f731f820eb42da84911c0617fc7db43ad81f201947b98f55075a16d412d86fa8bef001c136809500ca03742fb871f10621d749ec8f728bef001c07c80951ee63d540ff8e3689bb0af47b943ad81f203b47b98f5504b64e1a003c17d00ea1adc003807105960eb423b847f09161214214811501f626ec31989b288531adc80590031c7e153a1d6c00716a6001c64e8429075a0c4c04a80651f260b0406e871f10621ccc79043ad88520eb400382cb193a01c40be807509ba18d47a684db0bed18d67f081150dea26dc07d45f78d6e3e3c7cc86e1022a26ec07d44dd99363e4c7ee8ffb09b71adc35c8ef4885305f403a86b709b617dc31a84dd0aa610a22fbc4db000e0eb464e817d012a019431a84dd0852123c2488f9920060b042fb463589b6001c03a82cb06260eb464e817d012a019477f8ee70dea0b0477c85f781ba3b94652871c89bb025435b811d09be373c6e9863502b9136e1d68007059632740be809500ea019426e8ecd01ba1c7442087c50bee3d6404a8065000e327476684da89bb0eb40038c9d012a019426e8ecd01ba1be47f0848f1fc51be638e88410f8a0eb40038c9d02fa025474886f9091e1244772900289bb0eb400382cb193a05f404a807500ca3b3406e871d10821f1426e85f79f1e3f8437a8ee51fbd137604a806509b703740be86b70d723bd4390881f10020eb400382cb193a05f403a86b70d5a1ae47cc8e410dc2150c37a8cbf1c12137426d8f95066217ec2fb928c875b001c1d68b5383a62d4a1d6c3ad000e0c4c1828c9d1ddd0eb61d68f4f1e623d324dbc9b71fbd3d3603a86b70aa63fea798c09500ca001c7a78f4d01ba3cc47ee4f4f875a001c64e817d012a01d403286b71e9e3b3406e871d10821f147ac8f8f1fc63b942a78e3f1fbd3d6638e88410f8a001c64e80750d6e154c37cc17d012a3e7437c8ee5200d3d3e1d6800705963274038817d012a019435b8ecd01ba1c7442087c51e623e3c7728fdf014251b2798c721103e20040038c9d02fa1adc35c86e1197e14fc199855b1e4d0eb60038c9d075a0d841828b5306263bba790c7711ded3bbe04a80651f1a0b0406e871f10621ccc3b88eee9dcb0e94a314ee38d6e3c821d6c3ad1fba001c64e83ad02fa1adc35c8f9306663b2a1d6c0071dc6074c0e883ad1de13b8e0038c9d1d9a05f404a806501ba3b9438e88410f8a3cc47f184911fbe0e947714f31800e3274766809500ca0374390881f0f361c74420876d0e7a3b9407382cb02fa3a44199818d001e50ea748cc9d1f3a1244390881f0f361c7c41887bb193a3a447ca4ee587fe001c0be809500ca037438f88310f763b941d686b71de2137c790cdcf07da18c46e94ee581ce05f435b86b91dca3bd619986e1197d3b9600382cb288d32560e981d51fc5001e03a8007192a3b9416684891fee1bd43ac4ee588ee11ec9c88ee49dab17fc7c64c95992a001c35c82cd00ea3f32722c075059a1ae41c1838f1e6132560038075059a1ae41c1838f192a07247984c95800e1ae4166807507060e3c7bb8075000e0b3435c8383071e0e1404a8065058a16d406e93650e36096c41f8f311eb21d3464a81f296870af498649b78d6e027c9c589b282473de435b866b0cc62d0a003c0071ef205f435b866b0cc62d0c7ee400782fa01d435b800708ee154c2448ed4800f048c0038eb302fa1adc3358663091e326c5a18f828247001c0be80750d6e1ae40918e451f0e3e0c3708115197e26dc4dd80fb0666500a74ac44509653a360d494589c8b05f435b866b0cc617141388ed482470eac74a81d3012a019406e8721103e20040be866b0cc617140918f8709a6150a091c1d3012a019406e871f10621d7407c80ed02fa1adc35c85b51972381419986e11f3a4e6412940078246001c23b8eb2800f001c7bc812300ea1adc2a9817d012a12447ee8fdf0b6a0e9499b8ee319931ee4652c8410f89001e23f812300ea1adc00385528867027c16480fa885b028421f400783a6048c0be809500ca12441d580dd0e361c7441f88410faa1f140038f7d1efe0e947228ef4800f02540e9806501ba1c7442087c50eda1c6c41f8713092203e4076817d0d7210b41ff8ff1194a10cc21785ff000e3a32216c09503a6019406e871d10821f143b6873d0e3620fc38386630cd61714248817d19923fc4652842d085d33260be86b70d72332419985b51971332604a81d300ca037438f88310f7633242da8c33274a4cdc12d8f649dcb11f47fd4ed58d6e19ac3318ffb0b8a1b849dc8e048247048c76a8fdc9dc7518c2178f8f08921bc47514ed582463a52761c6211c09150e37085429d4f188c6fb4e9582fa1adc35c8ffb1efa1b8465f83331f2630cc7b1825b17413a367c986f105063a9c14480ae994b0b0c07380ed012a111422384491fce3a9c37880591f263b54062442d83a602540328007085a01f47c9825b1866) (q (ReplayFast.packedGroup 6 0xc140038f0e89bb07a4337866309ba17e49bf94490af715ec1c7831c8bf304140038f0489bb07a403a86b70cde198c35c85f905760e0c1c28625013a4dfc99781a3063a06940178117071e0a1c26e873c8c4b1ae40f4807505760e0c00394051e1917e62fc80070c4a04822fcc00702420dc40f482710bee0b4427f45f78d6e1ae404e80750346045c017932f034a4dfc0f4806507060a1c1c2873d012e037438d871f107e20c43a6873303e6055476f427184e20dc60f4800700ea19bc33186b9059a0e0c1c79413063907a60f483711f4d10fe03286ed01b90dc60f485f9087e32747d986b7014201d435c872f04e24cbc0d180310252110c220848d0922069400381211f823bac2fb8ec91f163ef437083710076025c1ff826f106e2ffc05f8e9c8e5f001c9bf8f0c8deb154c80346ed80ca4d9a2fcc1e9000e048421f8c9d09ff3edc2ff8f8a887f07a42fe8270865f4fdc7c54271800e3c320f4c007024201d403286b70d7207a47888b61013a068c9fc803104e2025c16085ff1fbe110c7ee8477091a12444dd8fe11fc60ffc0ec930884e307a43ae82c91f1d07a603a86c30d6e1b040f48271193a0b2c2d8872f08521254050843f088632d47b5427183d2001c03a86b70d7213fc13880a108863c5401881a284e313fc1d581e900ea1adc19785b10aa60b2435b86b9013a01d40d1811726fe001c090806504e217e47c98f7f1df2080c0aa8735103e1d7c31082528bf31adc35c809d00ea068c08b937f000e04840328099090a17fc77381550e6a207c39080dd020a3c9a27fc1e900ea1adc2a986630cd617141d581e9000e01d403286b704e213fc050844300620e7c1d792fd1e263c749e083f909121b841f489ef0f7620c438f80dd01fe26ec98d8e8889ff198c0f4866f0bf213fc331866b0b8a001c03a8f1b1e123c7421481150dc216d404f82c913da03ea2fcc00704e20eac337866309fe041c3ac80071e123c5c2da817c8b631b1436186b70d7226da214c00728c907a6003812100ea03e40f485f904e210a464e82c70dda03e464e872f26fe1adc35c80ed00ea068c08b932f034a17e423b85b10dea26ec8058eff1f32137c04b815c8b63039c07c800702420b841c2873d0bfe16c239ecee728323c9a397c007024201d478d86f527e910a600381e90bf203e4076812100ea1adc35c84291e2a068c01782870ddb3e4c2ff8ff10dea3fda2fcc0f901da001c09080750d6e1ae424784911e36400c0d185ff005e0a1c7cc44298cc619ac2e281e901f2001c03a84290dea3c6c7c1900b0b6a4dfc3708eff09be37aa214c00704e20eac3378663085213fe9bf8320885311dc07c80ed000e048435c8f091e2e4fd404c8c330de20a1c7838e8903fa03fc71b41e988ee03b4003807500ca1adc35c810703d217e413884ff193a0b1c197937f0346045c21444ff800e07a42fc8271075613fa2fcc0f901da001c09084910e7a17fc7f844ff820e11dc07c80ed00ea019435b86b9065e4dfc0d1802f022e0a1c214cf931dee025c9b7432f800e3c520f4c0f901e603b4003812100ea1adc35c832f26fe068c0178129050e0b1c2fe82590b5207a424885f907fe041c23b80f901da01940be84291d9e025c01d930883d30cbc9bf85fd01e61adc35c80ed00ea068c01780f904b216a414382c707fe041c23b800700ca09c427f872f012e037438d871f107e20c438387bb03d20fa227fc4950926001c13886b901da1adc03a832f03460b1c08b937f020e11dc03286ed012e037438d871f107e20c43ea87bb0e6613fc0aa8f008ddb1ae407c80ed0d6e01d419781a3005e0a1c003827126fe125408b8bd51f3917f69bf94068bf3075c77c85ff1dcd0dce2da8f6e865f041c23b80e701f2001c09080650d5a38e416386ed193a4d8478593f50bfa17e424882711e3a0374370871b0e3e1c8441f8831103e1f543dd879b100238ec1b98543065e4e3a376c007058e0ffc083847702421adc33586630b8a3c242da86ed27ea124478e8b9b19a11bb6003806518661bc47838e8904b61bb25cdc0071e1216d4331866b0b8a0b1c083849508ee019413884931e3a1b844f780dd0e361c7c41f88310faa1eec27f4b5385863dba4dbc09d265e068c0118129136e03ea4ddc105020e3d0a4dbc10d0389249e99c87068ebb001c03a86b70d723c447c783ad813a0eb239ec00700ea1adc35c8f15075a3e4a214c00700ea1adc35c8f171f2a0eb69c481a284e3075c0ed8f0126fe3c720bec06501321bfc99b4007800e0414795817d000e0414722417d800e0414795800702fa0414799417d80ea05f400380ff020e09c421482cb0dea0eb407e86b70d720ccc65d89271ed6123c26d945688530eb403a817d000e03fc083827108523a8c98d8fdf0c6b17fc319cf790d6e19ac33185c51fba16d470144298d721adc0be83ad066619ac33185c519721adc0be86b9197618c465f43ad800e0414795800701fe041475742718d6e19ac33186b91f7a3f84724833309b632ec65f900b0bfe18c48018cb9092210a42e24007800e4e0c138800702fa3ef41d68fb31f463dcc36286b70cd6198c36086b90b6a17147018cb91736096c319826b0bfe09bc7db8c0526360ad2319cf8b05a23d521d6c0071f66001c7d381d304e205f43198c9d075918ce7de873d091e3aca1d6cf8b0806) (ReplayFast.packedGroup 6 0x3cf40038e750d8a1b0c35f86c1072e17e40fb8ea903820adc7b281a905162b221d5c121059618d41d545f9822201c42fc4635822218ce17086c50d7e0e5c0fb81110596327403886c105ba0adc2fcc323262907de028832325a504860fb81211e1907de09081f71f4d16c6029929c8a0701b4028808a8887140c94641f782423edc0fb866f0cc6502c09080071cca16c47e041f782423edc09085f903ee074c04a80070d6e39947b993830b623f04319804d0216154c03480071cca01b42478fbd1f66110c1d285b50e3e20c43dd808b07e20fa2319c6b71a1e189604f86c50d821ae499f82828b631adc33786630a021b842d8832102d62a922fcc12103ee1adc35c84ff1ee63e2c75e9383125e32ec10288410eb64f647d945f78e4203722d8c66f0cc60c6226dcfbd088711e406e81091e5505fe0038e6482431ae409080e901ea071c0bf8f111e2e3c2404c80690586137461986f105060a1c2428f071d120a2400e80430886048c0808f048887001c728844b08923c4c94f8f1a8757001c36286c3253639f472a84db1cc21bc40e08e8d1c9509c628084da83d315b42a4417f812a04840e3939b0eb20eac0f48fdf1ef23f749be83a50b6a09c4778811d088617fc7c7817f18663d7402180150dde210438e87b901ba4e4c080944a8887198c7bc8fdd0b6a001c735866b0b8a1b1436186b90c66333c0c08b191f8e06fc0b6937484e33de47ee85b50cc619ac2e286c50d861adc0a9934b1e66140431985ff1f1e05fc37881a903822c1a0f4c663024219bc0f48321278a198c33585c50d8a1b0c35b81e5200e1b849e48e05066606047ca8b1d0de207020f4c6630cde0c8409080f501d219bc33186b903ca18942fb81e90b620a1a0f4c2711f3904863378663064207a40038e510d72048404f82c9050e110c78741e9824209ac0f4817f18663d740218f7900d24ff47ef809507561ae404f82c9050e07f47ee83a50bf23bc408e81d1002a1bbc420871d01ba040479945f9800e39ac090809f0d720b242fc82868887044422141e983a6025433786630642198c3ac939b0d72048404f82c9050e009414182890de230cc33786350dba07a42d8c1110b611b7608a848f01f518d635c8121013e0b2414386250bf304442fc46258cc619ac2e280070d6e3974739929b0df239f20f4c00703d239d22fcc66f0cc616c618c8443804a00749ea41e9800e397473c8e591c960b0c02184490206048e9a980ae824319ac33186b9024213740e98fdf1ef23e3c2ff85c51fba18cc2da8183199d04863378663064207a426e81210cc619ac2e285b1022201bc36286c30d7217e47ef8f791fba048c2da85ff199e060458c87b7088517e635b83330bf24f2437086f48bf31adc2a985f786661ae42ff8cd50dc21e3226ed3f5159d0dce2ff8184824307a42d8847701ce01bc09093610d6e19ac33186ad0d7217dc298848f273617141b98fdf1c8e3dfc7f884dd066616d406e8cb90e3a1c7c42088310dbe1eec1f483f11f9e05ac04743738cc619ac9b081e90b6217dc2e2939b091e11dc07381210d7217e47bc8fdd06e60e942da80dd0bfe1c7c3198ccf106206043dd8b1907d20fc49b145f98d6e1ae419986250bf23b6a312c7611fed17e619986630cd617149cd84770d7217fc1028ccf10821c7406e81091e4616d479d45f78bee3f7c80383330dc24f222fbc5f71fc60ccc2ff878c8bef140426d86348b63001c33586630d7239747358e75066617fc2e287231ce5137680181091e790dce7f081091e650dc60038e55021239e2138c66b0cc63e4c2e283730db907a67ca84851ede01a40038e6102223c2c037812126c21b1436186b70cd6198c79381e904e2037408081091d323e6404d804d06e2106c2de8fff0dba3e742a784a50186110e0df842982ce021a1b8c04d022201bc04542718d6e154c2428f9d0a023a820f4cf271f2a12147b78069024219ac33181e901ba04247cc8f93091e0dcc7ce85c50db907a62428f6f00d21c7c41887bb03d23e747c9848f074a0dcc7cc83fb07d107a6390881f10023c9c2428f8f0dc214049ca412182420afc15e8f7882432d4c7c740758a023f5a003c6b900ea07a4214800705a60e0c1c28313024209c49e384dd092216c2138c0071f4607a2090c1e9000e0c4c64e85f6800f07a403a86b70d72001c0508271034600c422180f909220e0c1c284dc800f07a403a86b70d7209c404e81a3005e4e141b8800709fe04822fbc429000e04849f285ff27cd137635b86b9013a01d40d18117265e06949bf842909ba50640ec8f4889bb3b7c0e78f00885307a421485f709ba3e8c0f484290bee137403a86b905a60c4c1c18385193a028435b85f9265e068c37681a5022e1cba2fcc42903d217dc31284dc8bef07a403a8105020e1c54a2444dd8852028403a86b70d720dc413881a30062110c07c847704da17da214c1e9000e048403a86b70d72137464e82d307060e141898429270217e404e932f0346069408b85ff0e7910a60f484dd05a60c4c64e871b0d6e1ae4214809d00ea068c08b932f034a07a41c183850e5f0b0439e471b83d2137403a86b905a60c141c186c50d7e1c6c1ce86ed8d6e1ae404e80750346045c99781a503d20b4c1898383070a327403880650b621cf40738477012e4cc406e86ed1dbd1c6e0f484dd0c4b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a72285c6b30a15141e359850686771ad419d43398d6a0ce219bc6b5066d09d604b82748b2b19f42ca458d8cfa16322c7c67d0b1d10a60378428824b20e409248099072203a3e4c8470f911dde42387768e8b211c3a246f390621bca3f5c8310fd51cb6418872c8f8720fc7f647ad907e1f0a3d5c7ad0f551e5e3d687968f171eb43c5477f8f5a1dfa3b4c7ad0ed11d2e3d6874a900f202440347f790121fda3f1c8090fc51f4640487d08e9320243a44815905220623e7c8290f9d204641488108cb3214c32c47ef90a620523cfc79f0fdd1f763cf87dc8f6b1e7c3da480390062082400c81f10011fb640f87ec8ea7207c3a946ef90821bba3d8c8410f611d5e42087568d7b213c35e482d909a1af23e4c8450d791c9e42586bc8dfb212435e4659905a1962092c7270249005637e80148def1bdc00a46f38de60052377c6ef00291f160348b428f7704740339348830f07240c347b7821601349a1479d8d024ffa2f2c6b30bc91e6e3579400896f027c25b46ab8d061aaa3c6c683256d1e0e34192b88ef7017c954443b814210ea064c09b0191031604d80c48b431a142d0443d814210f2220c0a1088109660388258850f027c143427f813e09fa140c09f05010a0e04f82828ee3027c9454285813e0a121a5c6b906951a8e34186a28a3b1adc28e451f8d6e147a290c6b70a41146e35b851a811301b4044408f80da023a061c09b0185030604d80c0818f026c063416580de05922cfc6850b3d169e34285a68b471a142d145a58d0a1692045c06d01151a9634186a48d531a0c35446a78d061a9a1a8c6b906a10d3635c834c86931ae41a4419d813a06720cdc09d0335068604e81a08a471adc2914075884e01d23b6c05125551d8608992b08ebb001c73c4759800e39d239ec0071ce51cee0038e6e8e6b001c7304733800e3972397c0071cb11c8e0038e548e43001c727471b800e392a378c0071ca115ee0038e6a89ff001c74044dd8c321b6a0c3c0950236069c0c344a38f0e06f6414877a837706f436c81ba8737187415843958dd20d64940437383a601a43b8420590061e720d1c39b0d9a0e5203ac0dd0cde198c03a937f0af506160c28ace80eb03741b086c50d86197435b866f0cc61ab435f820526560c740f18373022213fc04f86f109ba070400e84290116068c9f586a7094601d45678aeb16122c8458f85010c1e4ef203ac71b00ea3c3a38dc6b70c462c3227fc3730cc619bc102831d265619ac38d84ff0b8a1c8a0c2c6b70e3e06140c087208e472b3c36286c30382044435b842927d62c24390ce8716411c7e704871d8c4e380a38dc1110cc619bc18e932b0d8a1b0c38d93ab085206fa38dc1110136013436286c30cde19ac33682a908524f74045821b037e057c01a80c3079a0ee237cc79f0f9113fe1028ed489b701449694429809e10a21b9c3ab040b037435c82cd071e33141c14121907e1cea06ec12101ba19bc331937f0635068e36186c108e24a7c23940dd81ba3e9c06e8fb701ba0dcc64e832f00e21afc3628399024205fc10286f90e36019c0eb81a301c6078404583f1090a13fc75c8f490232135426d44ff8d7e1b0c2b386b91f8213542ac8cfb195e0d9c6ee41a3824203743628c9d065e05fc38d81d700ce0814038809d0d861adc35c932f0346071408b810b01160fc424284ff0e3a136e0ab8735103e1c843de84db253e3cdc79d83a307cd1c7626a84a31e9113fe06e817f0e3601c409082050d8a1b0c99781c50216022c06e8c9d09fe507c2518fc08e3703740908715a6fe3baa26dc09909b51be6094816d26ea4bf20aac11902a903761b9812101ba3f1c0038e6b040a021e0388111010e0b2c36f40dd82424dfc337866301ba0c6a37ac2b70ddb043417040dd86e60b2c038812101ba044410280870dbf0c8c170463580620f8a06ec373059632740388121000e39d473080dd022a17f473e86e105c217fc1918ab88bfb02740f086dc81bb001c64e8e610bfe121415f937f1c9e019c72a81cd01320b2c73c837101ba1c74420876d0f8a17f4527828904e6004c10084311cb211249f18e4a8bfb1c8440f879b0e3a210437782bf000e4dfc72780671caa073404c809d0d6e1ae41c283750dc239f40f081a3283a39cc08b81291cb20e947268201008e005226ec6b90f050eae0038e6886e717f40904205809e027436286c30d6e1ae4a1341e984564a22090c1e90242327426e41f780660f8a0f4c1f71f4e07dc7db812103ee05fc0f483ab066608141b94633841209021b9c333022601c433586630116106c2dd83728bf3082411f43ab993a3e2a0f4c12103ee07a2138c0e301ce154a0f4cc9d0d7e09c436186b703d109c67c582711f81081636186b70d821ae4027804d0f6e014c9f5847315aa2b5c2158ad283ef048400381f7075639aa0fbc121000e07dc1d58e7483ef07dc0908c9d26c208141d5c111059618ca102c1d3193a3b341658071000e1adc35c8e61090a17fc1998933197624bc10288410e3a1ee406e83710dba07947278e73090a0e9435c892f19aa189c26c83ee83ef048464e936100e2001c35b8c9503ee39ac7ef8f8f1e663f8c08884830a023b342ff89af1fba3b943e387c5106221043dd871d01ba0404751804d01160fc42698ee283ef04841658007075639d480381110dc20b840908c9d1f2a) (ReplayFast.packedGroup 6 0x4d4a228c5350a090c7e18f8450a6c70d7430e80bf05690f5e1e783d7006918d600d8634a6c30164064535d843a4cbe340932e904b2024412535793d6174c46953558dce1a92732ce6500f94d4e2f4859ea16f4d4c85d8447216d4d4e224844b22e14d4615e87c2a6970e9499a5349894a15b2885c52f08e1441688591050352428299fc09b013e0ad4157861b25711e1e4088786a6770d6c94e53338272070a998d10703524262875c28b21d54cbe95f879c921720d497b879c918b242c11182311189242e454822712154c8e33d9322a65715cc2c75323a8564c662f0869ca62b176c2c7530d88561412984c5e704814c1e2158600a603176c46952d59d460ada969c7271022163295ec2b501d6037c1704eb989023ae295cc0190056090295bc6b50f914ad62eb858ea56312d423852ab85ce4b9a954c5350a0d4a7e01c807b0f0220a294ec09b013a14b40e0529b81d6037c16e5291859e084412c528ba6464f42943c2cb22394a0602c80c4a3a7085c10c8676a24f19dc10c92cea23b082412c500b8aa2401e07184b2a00704542594fff890a0e942da83ee9ff716d41f64ff78ab215748474ff1820e47a27f6c5570aba474a7f5c10d053a03127f3c1df068a066a7f1c2c905b93f861648299041609fa7a6c60d1e99214642888329fbf12f42834fdd8bae1654943869c9fb715cc2c94fd79f3203ec04e92ce9f9f112422390a49f9b1c0c41d4fc7a24e17fc88e4e919d220f9a7e0d41b0a0d3ede01c844901592f560248bd49f33027c16880fa8e571034266872b00f53e4e08c811d21291cae3958140826704cc9744f9180be3e3e2cd82409f1b017c01a4f8b8b063e1e34c86769f07169430c861b01913dfe24485ab07d13df60e5937102b53dee1b0826b06913de61c183431c850b8e08680c485b70b8c07282da9edf4b7c3d24f6586f23d8e17683489ebb14bc05f81c49eb33d545a285db19053d562f085d7167d3d3e1ce8e410ad93d362b8858e9e931b9c36d41518252066a0a5c1510036052a79ec60d108527be33f872687cb0f944f74f3b821e12ca79bc3290d4d279e2c68809102d0f9631189e687b70f6c00f83e49e671c9c381863e9e63043c0624f278d4619942d04f238fc620b2790c6071dc9143629c850c9e3b0d9c19c4f1b8c1e3b8a78bc727102a1802789c6710b42167c02f83b107b91e463c892df28213c461b0834a9e1f14a40ca851c9e0f160401a45098a6a1422782c2d107053c0624c860f08a53bfe2c0857f00693be61aa86da9def04f40d84ef5902a1c9a778c84305ce4f3419d4eef8f9e1fd2775c2e706753b8e04c80931dc53b9604c80971db53b8e24c84529dbf025404981ef035d3b6e2b986009dab12f428547478f9e1d1a767c5270a413b360f98e3701553b2e02c80c29d93016c1204ebda7861ee275cc3a5080a3ade1f4892700f93ace16390ea9d5f019c26f88452596055a752c1ad01553a8e34282409d4314b40e24e9d807e0fe41f48e91924e01ea746c403081a48ca744c04d01853a1e0ee812f03353a0630e84728ad715ac36585649cfb02ac71b81f49cf3044473ac053255102be0818045089a02ba739c055029939be08a82dc9cd713f42a54e69891e1542732d32104993986166838f1cb10ace15682b29cbb0d7416c4b6183fe2d84a174e59822a0b8272ac47d0f852c3602d8b0d103139461c886da9c9f00e4204844d1c9b01ec725c781015939260888b9a9c8f08b49994b9b809e2e6a721c38306ae390a722c16b09b5390e17692ce9c830b340f386dc9c7f157424e4e3b87420f9a71cc1f5015a38de9e1874e95a71c2c396936d15a601ea71ac44d015938163d183869a1f4d143e24cd18aba07d2667d2c90ded33163fb850499734db43dd4cb5a79a210a64dc7b1088a0f1a64ac55909aa07d475b81569867137c0ab4c058f864cca5eac4cd02812e6e0b6934296c31c1c9a2824a96a70e841f442b388d60312157c2b30dae0aba5a1c60d0f912c763ea849c961b00bc0a74b07823a072438b936d27a12b5e087846901892b4e0a084e502ad2b3e35e87ab07110ece1d983b10ced2b260ea87c2957301e499187ba949f013c9a149bba6ea059218fc7d110590c5e18b8669063d26de9ce83e8935f007c95a41238126048a497c06926c91c1635787048c6f0b1431b485382024eba0bec48102f91bee03586fa909f072c9ae4767812e1d9a426c1071c8520be298882e9097026477245438916150a424c2c31c69211e03593d8908b120c9c948418d5e4ef241bc093106d20fe35c92d482ab072c0aa483983963a92418c47b26a120a604993f290430af49da481f8d6a4f3a40cc05b0475203e35b92bc80fb019403e407980ca01e203fc06500fd01ee032807a8103019404046018d621802286c6b30a19142635985088a0b1acc28245918cfa16422c9c67d0b25092e034824a815f024c0574273812e09ca0c4c0950311063604a818c87d701ac1f543e980d60fa2055c093015510c604c843087cf01ac1f343ef80d60fba1f6c06b07d9093e034824e84a701a4129424d80d20932128c06904a1055e033815682b3019c0ac415b80ce056a217c099085d02b604980ac8163024c05844518932114217ec68105f90bee34082fa85ff1a0417f44cf8cfe133a17cc68105f109de04b8276886b026421a469d8cf6)) (q (ReplayFast.packedGroup 6 0x1254036802521061b7c9fe8469057223a447b817f0db523de2e386a1134a26a493b8fcd14c921263668566903305440369024872305c443b415180c6054440c83911091236e2ac904887230e449e248198d9a14c41f880f301c2159c25a415180c601bc0368151103201bc036840322ca13540bb88769093236c201841124a50546031815107264f120a8c53107e203cc0708151210621242b384b508063fd42048fe482a350c429886db0ace4f141f893b900da23dc9ed83fb065250040a848f787e24ee446e941f28020ca49ed48dd8a6201bc03690471fee40d426a899682a31004201909080c7018c20181508ac71e1c2ca4151a7ea018c2b183f102a2103420888dd24bd220615e93b082a34fd4031856300de01b40a8817710ee13b444286a70d2a0d7e4408627110d05460318413081a4fd4a0e88f70ac2158c1f8815106be498a36fc0f301c250d21afcffd000e03cc07880e10046005c91e835f0962119c36d83911cba051a1afc0f101c21b7a1a0c25b16c10546031840d27ea23dc2b08563000e0fc407980f101c212c40a88fe51d1a39641c892af05b9054607083f101e612c422293f5283a018c47b85610ac6009484193fd08ce11a400386db01de01c4037834126d60e440a891fb22ba46f487691e52336041401c825b15710d0603893c523f646f487691e5020a00e4a178709278620a40568289051606940d4921106be0d048cd48f78ac60fc4206841124c249aca1b85668ac703c4374840311ee158c9ee48f7a78a239e208923880c74fd41f8806d00c6239c844840720fe237437493c520d9239e03683f107f60fd484088dd0dd24f14838485190a2299246ec56d004e005c29583dc91b701b483b83fb20f1018e037806d00c6206683b903102ee504a031c3f101e6038425893f5283a41cc0318819109301b473883f51cd9206640c85630ac2236c078806d10922374951906d0722396246ec06d01e2038430e82dd20d921261f880f101c201b41fa8401210a212436d861d05ba41aa424c06d01e2038436b940310920d741ad82df20d5212603680f101c2008c00b814706520b84835481991b6008c00b8025278e206475192a306ba053a031d3f520e6119c1f8908300c6212407880e105c20e36036838c91b703cc0779390909301b419f92a307220e3683a840120d9018e1f8908308ce11a422c93f5283a41cc2b1856101de01c4037806d00c64dac19f92a3071a0e440a8906920da4164822902f20de406c82184d909020404424433f80da50c40bf433d839607e2031c3f12106119c234845927ea41cc0788e5921164a8c46d807100de01b4031906d20b24114817906f2036072c26c8099090204049fb9069067e0cf4821905f057a4dea46dd41d07e2420c23393f520e6116484592a301e2396401293fd08d201b40118017029e0d7413f908f11ce237446d88f70cfe1ad4a088605257d423e80d904f0516417a845c0f101de1ae41c180dca107009c00b868507c141ce1f880f100da422c1fd83f5211e420ca1b85670dd239648395437804e005c23283dca86b119c258543181e601c403680270c7601d603a8758a8570654176834aa84f096c8f653f5a7ea22f44e484f3130d508632582faa83f1044209926ca83b01b4037817110ee506e2728872a8330fc49dc541389b221daa06c6990b89502e3de939f25924e9c0048156a7eb15549fa54078afa1682a02c023002e14bc0a754038bea17cc2be85a4a80303c407085f50c360b72429c09510a54ffe1619324a7fb166c76445bf8b8619942df53f5917a4fd29fcc00d07dd4fde1618f7ca7eb13d427489a4a7e7187405f8474a7cf0e94217503d83a24dea80fd2f705f1405e0d4901ea02b405480b81ab207940560d681a720293ade11886150b29001600980051d6d3af675e80aca6ab1a5c1929354a7ab09044c4c61b0db522f645e92f127aa12540368017004a26f49ed8865084a26242e385ed04824f9a4dec06f00da0c9c0bb4989892a01b421285ed137a2624271899aa7cf08ac07080f105c21254036841f07763d4c96253e58f460e2a74ec3a11d394f8e9f1896109ca265a9f1c4e309de257a45ec8bd116a138c45c53df9e9a4f663c382f8a7ab4f549ec53db90f621bc2748876a7b301bc9ed917927b201bc0788e5922c14f6619293d8a7b74f6c9ec93df065221ec2718872a7bf4f6c26c926b01e24f7672c923aa7b74f641938876a7b34f5492c869701e21a9c3738e59244d4f5607980ef0aa14f3e129932702ad4f2e2da9254a7931eac42b53c7802e009430c861d04853d761ae8f5ca78b03c407082e0a783096c8ef53bf8c36169a9dec0710afa17029dcc0f301c212d296ac6d325a9062e38687bd07fe062a9dac6fb04994ebe143828127570bb49cec35506954e6e29481c4a7330e841fa83e6a72f07fc1274089809a042c0445395859e0a7c16e539388c24e3e1d7843aa71b1454974529586ae4a529c5c1d1023a055a9c4c3b70ced4e1e15e8252a70b01741f1538183ae055a9bec10b011505460db8150a6ef109c28f47f5902a1fd27b2c3531ec94dd6037806d02e14dc642d8873027a21923f8c835101a16320d7c7f1035d4dae35c83530db54b3637492cca6d3013c04653678ae616322b4c52d0ad14d96411863ea6a71b5c36a81c1037e015406245058afa) (q (ReplayFast.packedGroup 6 0x139c2798d3aa91f139c6ec548d87a61412a45c1dd025e0672a23c6af288d52267198e070d5e51f2a43c62318bd50863e486fd106a4b7ca10869ca90b0eec26754778bce15f4a3b54838a723762a40c5710b921834969547f827a0bfa2b2c5e70ac93c8e79184cea8fb4a3ca36547b9b8e51e62718deea8ef1a542dd54758c4e36faa39d2df05fd51c609e8a14a8df49d46ce4d2589d613d4692546d897a1142a34c13d140507a62ee81e8a8cf007c12054658cb61b6aa31c02501e20a1a7a4c6831e91085677582150f3951863108dc2a8bf0d9c666545d84161692a2dc49b1ac1516627784e31a75515e253945587aa11d2a29cc8d0f3631a2a27c3d904721692a25c67b0cfe3172a24c6550675511e3e4883514c93df60338f7ca87b138c6f64f178d623c5aa1dc367103d50de0318902a86b13bc2788d5ea86313c427189a492bb018c4ae542f8cfa4f7aa12c4e91b39507e27784e318750b3e10882cf050d50762e285eea83704a40a7541989de13c42718d3c94db13bc2718a6ca82732343138c86a80b13ac5404f478aae15747a353df8d62181c9ef54018cae0bea778c6b51de14f7e2b98f16a4cb1834713510fa4ca155c2ae8fed099a443a932d3df24ca15648e853fd89e2138c63553f38d5e1ac464653df899a44f49c8c55922194df63068605190139f62e493de9c8f040473e4c95839e32520a1c04902851fc60828e468b97172c3f848198202206296ac6cf25a9062e083818aa1d743ac8f05315820a07d2805c48f20153abe0ec8eae82fb041c0be505f8c1a4c52821c6072721236e03488da9ff712247fd4e35820638d2752c0411d491436260850c9c9f040c7274767857e1d9a425c4811095150e0ed8542908f0b04423484580d6211241bc039106d3bd62948ef4a06b017c82f4fdb88f2410a7a6c1e120693c560f08e50909301044244f0b8a5e4fca784c6071fb520a62e48f4c8567043c159415580ce0552407c0ff1051001e003880e914b025478a80971e163274784866b0cc62292996c6b70d720684018932d01ee0cd40ef80dca107078484150278b6e409a3b8c04d26f9118e1678770854f118c15388f991f2031400e801f05024fde07c843ca7eb16d49da53e38ca6142a77ac1950a3d3b960ca851d0cea4b3a771c095012e3baa47cc0e501ce0a04019843c914b16d42e283e48f9b24443e688a491cb06c409e898c914b239404c88a50daa1b2430180931dc6114c9f189c4919b1abc35989b88fa702644d1927513611f363e687d30f9e20243bf88e50d02180c393864d119a180c0498097052623e2466c8e50c063b9498a88cc9dcb186c4ea48e58c06239477a8ee50c4623f430d89e29deb180c35886811de9239635886810126025c4ba48b38e4e1f3c22948a58d02180c0498097114a186c30c8979116623924bad2830525229645286810c06024c04b89750c3a23bc4ea88b385261ac494148a58c064fd4452861d12f23b942b9881710124c5445953f58c06025c0498231052a1de63bc92df0efe1a0417c86510d79229630188f91dca15cc40b8809262a22929f6c2ed06314c561159314a7c712542b6482b8fa220aa488c9110c46247240ec81d0efe0a4a0a1c4cd02854f76017801b048132866508001001a3a429edc67506394f1e02893eca7730e841f553b5800a4ed29c3c203270d4ec602d814ea7230f0c7ed538d8c0a183c3068d88a6f718445f752af8d261a343488e30a10b176484252638bb217442ef8e229abb498c6ae86211ac1498e31386231ab1498634c91658afa16ea89ac11105c142469678299107d422e8428d550bc22daa842c5e30bbe2eba6adc5c90bb2175c6ad4d519aaa173c6a85083826a4e32839c04d08364df2125c1ff0586092a744c10b1d1141be027812702ce052282fc2990b36082c11f4123820611fc09150498cee0ecc823c5850069410e1d18447085d12de10884b69c8f074472387baa06b124428b854ea063028403783150622084c33b83b70069409e332865f0cd619c41098ff7859609627f2d42503191d5e3ab875a932f184c2c647f18d1615c43f8869c930f265c4c384eb1301265e27884e7132d21ee43d84e310ed3b362da824e9d1b14bc0e248198082206272ec75b0499394628b819c9c7308ec2d24c33835a04047664b618dca15b247bc4590961239e0ec8c3291bb11641ee46df83ae4ffa207c40f1fc90e4630686bc80c7018c36f8390909306b442448db812e080c3774849820202b21c8c06d00de04e41c84819835a38e236fc06300da01bc09c8171283515962be859e87270e4c728438d86ae06720a8c78b05fd018e0a883f1004e005c031852b0a5a0f740118017029e01b41c69029081a44d21c6c40307ea409a031c3f100de01b4031817127b5018e0a883f100c603cc0709405095d018e03185310ad60e3446e83f100de4f8c208917309aa26021c6c5310ad60fc49f184d3130105460318151071a1b7c40c853100da0fec269856511b6265a40cc06d0a6201bc84490350aae13542b289968dbf100c473438d871a100c0a8806f22ba018c0a8838d1032506429883f101e603848928e8d1092104c26a923d0dbe12c2474c69d25f20bea40cc38d02a2100c910438d82a201b4833941900c620640a8838d00da41b407083f101e612c4298884900da134c1fa906b0dbf) (ReplayFast.packedGroup 6 0x157c6628df68abf3874a8584f58d2a14bc0ca8ee50a3a12dc229c6710b8906ce2ef8453075e0eec340842709ea2f949b0843d091a157c4598aeb0366308c6c984991ab106ce27881b28abf303c70e8b0f1b061abca6944f58bbe114c1dd861908be0f4c37394590d021ae49bd8dc715ea34bc357849b105a201c27a8dc529ba1abc34081ef159e1b842af46e78d0236c46078e1d161e184435794cc8bbf114c1d78b190c320f4ca7685df0dce4dec30884ef17bd1b9e3428619252a0f4c5ed8dbf0dce50d26dfc3af066a039c07c86850c324a541e986eb05be51dc6df5479a8fa308a6dfc4590d02109c6df8d6128b638bc7dd85d11e6536fe357884325ca51b42778d4299d71f249f24bdb9b8e34bc27a954c8bbf114c1d78b190d02387435785de9633110429494d91dc9177e60786111b620d5c1dd84270c32117c23094ed1bee12f437e88430fc24b94a4c84ce88a736fc340842729be177c45984f128f206ce5f28681084e1abc41687d10366114ca7c947a88a7138c58141b38d021abc41687d10e92109c58c813d09c606cc5ed845319d506ce0f781b317f602a46ba547b98423644229c4990152114a58ccb1f0c4e51dc58c48b397ca2fbc6e38d6b15ea1abc24c80a91165177ea6f85df26f61844a7045dfa9be51eca6f85df2a7a1864a1e856509c6189c6f3553d8c32371c6e2856528e95376a6e8cf2a9bf36fc34084271b62303c70e8b0f0c221abc41687d12a7a360c0548453092a125c6a594df1c3617b420e553d8c32523c70d85652a17189c70a548986c24a62a37c84325ca51ba6dfcdbf209314a477294d90c3253b26dfd0491b7e542c5f28681084e552c340954d291251dca9e554d9b8a51dca3a550ba0920d5c34286b90c3214bc36d950b2a9a1b9caa8c61118415536aa7954d0dd5553e3088c22aa9b15943088627183954ee1a58349031e064425b953aaa17109caa686e72a163712aa6c681084e1bac2b2954b2a7b1a04357884325ca51d4a36871c9b7f4124a9e8dbf085a110407c803305023d926dfc5df09e24dea2efc6810bbe13c46e345df8c32511c2e785df09e252346df553da0925534297842d17ca54f2aa6c35720921a6c34286b90dd61b6c3018619085a54f6246953caa97371c93ace09097a49d2824c681084e37dc607861119892c8635c803505e64122575caeb16421abc18f4eadaa8e303c7078e1d0462175c34495449ab30c7c0548eac8bbf171c2ef85cf0b3e15f46ac4cc5998a37622c9c6b30d0249d437e8653098220246f08bfb0462164aaa4c3af08812f96307861117c9331626086b31c3a20b429c8cc4aa8f18443068c16a4eb1acc41687f724ea11446f7553d89d654f4a6f8deeaa8b299480fd289106a195480f4fdd8462175c3088fdd1d6e550e32593d881830154060554186c25472a9fc79b1b9d54f627584f51a7554ee19093ed064e0592596c23104562cb2a9cc6990b0a19daa9bc23104562ccaa9ac5390a6a376aa99c4b7069154be33886672a5d54c6967834b05a20a02a97c2570b8954b61b0834caa57088c5d5552984462e8aa93c2ed06fe0d22a92c4eb1b39548e0bd8f10aa431a0c35c82ed0d2e19daa2ed45d0501547e9f6832106460592a8ec7010d39546e93a8d9eaa330bb41a85517905a1fdc93a8da0aa2b13046cf5513a4ea314a592c23104562c9205bc52f016d544633f87c8a6cf4b049b3547d8d5e19fc603947d181d35f6357867f1b0651f46be550f8d5e19fc6fe947d1c1d51762c0945caa1b381c2788df6aa1719fc2789488a52b1ae494a55098c1620b2a83c227251137762738ddcaa0b08c4a6155038dc24a62a80c65b0cbe16eaa7fd0a709be42b2a7ec22316fd53ee1358f64a9f30bb47b283790d2e0c9425b8318966b08ac59a54f78c0e182c5e54f078b4e16841ec8f06a9eb52746d754f38f0e0bfaa78c5dd170d53be29b8704a9db0d5c29381950a3a19c433a883f0b4a11840e054eb8ce620faa74c21d0b41539e2718d3ea9cb139c2798d36a9c731ec635879b191d50f6a1e8e1aa9c3138c5fd4c7798fa18c463b54df8d021abc3e4883514ca171c20e4ee58a520d5c7725389876a4e220a8c1510d7953761a98f48a9b7139c2788dd49787182c3048bc2a9b323e41ab94d7832a0702a6ac35305da0de41a554d3815220b43e8845495df13ac57754d183de2b3aa67c4e718c5533609e882d0c9e0bec3f18657099d532e2718de08c9f1e243c587e30d7a193c26754c98c26172aa00d401099d377e70684e31bbd531e358860925312bf62738afca98b1a4438254c38d6215cc30394c1a582163aa5fc3b5026a4b1c19a4ef98d723be2a5ec48d0969524e07280e7292552ee34885390e0952e619a848d08e94b8e971850aa96f0d647a454b58cf619f4641496b80c625aa49ec063127952ce03189689343268429b89f8a96319ec3408914a95f0b2414354ad805e00c414380f9066952ae07a80f7292552a616894a783be0e0aa52c11301153bae0bd8eeaa94700c400f814ca943129c07d549f8d061b9436d549d89d6366aa4dc68d1bc93b6e3038edaa9333b549f1c13902f6070a97cc3b706694aae35a87f58d024aaa321d41125f22992320d3e30c82190c30087f50a154f8e4218f1725ca4f8aa4bd28f1da9525610c820b0b41524e14380330669521ea438c5aa923)))) (q (q (ReplayFast.packedGroup 6 0x125c6a74c4d8c4631326dfc3571b470bb434b9531006636fa626c35719ca52544e886271c2a1a541768c4d2a61359667289d11aca368c4e68d130bce51b63108e189b47274467286231acb270c70e8d130bce542a689c52f0c320d5c58c83d307b24ac4a874ce593a253e40ca8ce502f61a046898be3105a1fdca368d650c46368a6fdc565079e132a6d1cd872a5a37ea6b2cda31aca49f42608d98a8db1a046728be3105a1fdc6d88df71c3a12f4a414d13832a339434089d12a7a344c30286bd105a1dfc3fb946d032a53ac30c817b013a27346098dfb28de3b5431085ff1c3249cc2f394e8a8db188c689c19519ca05ec3408df7181e387468984bd0c2220b43fb95030a0d31363138e150bce095c2de49d193a23134a2ecc5d27fa31ea626cc4d13a213c4a43537986ae53849a992e181ce1542626cc4d13a32f840ca94d513a24de4970543d8d5e1ac47195379a6c2138c6f886231bd94d866e293358c463722970c9d11c36188c70f5049892210f271cd2cf06960b44a2e413b82764cd24e8c35717c214a471c86850d723f7c29886eb0db62744824836109e22f9434088411b8e4de467b504986ae0654a70834d013e4bcc97049d186ae06543408be32092274468a8e1d0d624a641b092e101ca4d4a824cbe3032a14a41ab86af10820d841a582e525ce04e40df4fdf832a14a4824851e97c32f847ef8c7118aa139c6304fdf97c23f7c62e8e39189e31eca2584bd191652649494fdf9c722f84a258c4d29723f7c2788bcd188a10ac41687f72a2531460bd928f18a13f7e2788c5a989b533c62b4be78c4631e25f0ce3917c22f9c6fc8dab09c637425f3cc4d287a12f43408fdf09c64d845f3882d0fee35dc215946d1be13f7e6c28e1f2a6a4a4a6b7cd6f1fbd372e61082ed06960d84975864b05f2088c5dc4c4da6c21a045f3882d0fee36cc6e28d6d0856546a5f0cbe1189a13c46e5554b8d92169a6e5cc4d09d6365a626cda309ce372a5f0ce3917c213c462655178afa168a626c2ed0d661a045f1882d0fee523c25e83572a2e10ac93e817b259e09ac78b86470caa0d5c34086fd282e1a7497385c702723134954551789ce35c2a41d4830a0d35be2ac838a97c335bca9e8be10d661a041ab954b0856545c340835708a1552e17686b30d02371c3448535105a1c143fb8361069605ec2f28d9c9adf35bc3118d6aaa7b36d43118db097c32f8430b860917dd2f866b5860b17c154ee9478fde989b1b540df4bcd978631345e64c519b063b54628842b191954b625e927ca8bb5174140801d00660f72672c6b30d6237da66eccdd077a3392954d495107e16827c3c6850afa3e1a2afc6b10abd360e25e92a897c7360c304860b17c5360e6c18617181d547e32882f8a8df16042bf946eaa1f0d5ca4a86190b3e16841e8820d28dd4dee302937aaa1b1acc3588da8a9db167c2d38581047553ae2978619003e02ec1ec9332a9cb51d46e354958ce61604a98547b829a51ea71cc3571c720654a0c94e10a5e18642a880ed01e610dca698ecf07a20f4c1ec86670ce219d42648035259e12dca4a85c50be553860748b0ea9a7123c21b846ea8331864a768ef4a563026c05080df01da4ac271cce3907a63492437c06310dd353604e802128f134966a694191a4a534a590cdbf28de008c2658b209b7f00bc2658dbea9bf0bcc1a4421b804a086c13e80fa96431a1459080710b893536a6f94e51a99537e6cc8db309da34a2a6ec09d005654c26a6cd4d09ca376aa69cd9f09d234c271cc6191c72201c375852f0c324ccc04d80bb1eca5174078827d28dd38e6019801f0afe38e2a66cc7109d63182a5cc6b30d6231baa4cc53318d552362488550a8fb51f4639853318d951f629b853518c151ee1ab81bea6270d241cc82c92625313630b8c4ca8f30d2c1a6809f05e551be1ab82f3006a49760c89530a39f51bc92e855d239d51be2ac855723990bce17982f5006950d61618340a5cf1a0497353798d624a629b0c6b30d62381a999d4b908e549d61c38d129e23050498f81f49dcb210c972927c9d5b10ac2284dbf8d0a1ae417985810ced364e302954e9afb019c9bc4d598c0a55425f3cd590c12182c5f34d599842185c6c84cc58bce1aa25f2c60517c92f7e0bd834a97b7179c6fa4b9d86f20bb4a8f4b198b3e53ac2d34b0f81ea079c9704aeb8c462fca459c6311b4d20a630c948c900f1a1430c92948bbf0d842c944518d62210c9728727102a14d4284845102f6194c32486010e0a09aca9645938d2e0bb41ab953a8abf1abc3598e0885fb1a0437e872725be06f417e829501464cca0d9c1b30abe177c4038b19076a3c3c0d99547084e164c414950f078635f2414ce290786364a403c52f06ae201c0ca8ee5086e147433a834b2a620b4401292db07023f5a403c4270366551c2af85df0b2651e434092750d021abca8786fd108608c41e0880925ca20a4a368e032a1a350c2f586810d5e210c972946d15460c9c3c645938366551c2139479084e201c2c98e08900f1a04357950f108608c497292c328da176c5ce46e78cea3c443cd45dfaa8e1a045f78dc71b7208c437385291dca177ca6c46e78d5e109ca378da88bbf14bc5f78357032a3b9428e8d9d04d619d41a583610f3621543bb92728abf06ccaa38ead1c36157c58c83b5076e54822afc681084e) (q (ReplayFast.packedGroup 6 0x5ec0d98c0b0cfa157c60f884325ca17946c18c4d8c46367260fc67d0abe1f2442a8d610c46373a605cc1f0cfa2f8c0bd81b30abe36fc5ff8c4d181536fe33e855f10864b946df8c730bca31b26dfc67d1bbe17946df8dee9bbf19f47048dbfaa0a35e634b83270b8e1aa260fcc1f0cfa2f8c0bd81b30abe210c97289d11af2141c32485df0e0935e63118aa29ad3188c6804d0b8c46342a6b0c5df0f35307e5f1867d02f606cc2af884325ca2a942f28a9a97c706cc1ab868317c50bf611882fc97c70bb434b8be093a314d429b8a908dcf188c3108c88836706cc27ac529032a0d5c4ba86752a624b3c00e8b0f29c2154407380c503810a5635c91272a6106ce14a8529032a17441ab8d130cea131ca98801d07c22f8c0d994e10aa235e4a6941b386ae065468986750a524b3c13582950ba2147c27a81b313a21b9c27784e31a71274629481950a3e109ca1746e79b7a18c46db41b38366504a14ac2950a5206542e8835712ea199c33a84c72a624b3c373801d096e06fc1f189d1064e0c740b3841e961f14a40ca94d90a3d25d6294819506ae3c3c29094e129191b9e2948195183d0a562e8829508e31814aa34295852a0d5c0ca8d130cea0d2c1b086e70d0217442388c1b1ac22fe2238c6e717c6344c6bc829506ae065433a834b06c24b3c168826b2a62009429492db29ba199c34085d11ad22c3c7cc849f064e10dc35484710bd6028c6df8e290d5e25d26dfc4e31bbe18c46f24b0f832a0d5c6898675259e12dc13594dd0cce19c434085290ba22c3c28f85c5084e06cc78b86b10caa15d417e8da384462eb26bcc6670d9235be19386a69ad336f46cd8d618d2253ba14ac5d1052a181caa3429586ae0654689867506964b3c1688be30cce14a496d836104d654c401294dd0dce35847cc849f064e10dc35486a71dea171c2f586c90a62534c23883bb01460a543408d651846307434787049acb1ac49b3429584623adc14a877f102535860ca83571a2619d4967826b29ba1b9c3408529161e147c21393df03651b9e2e893f31ac2320462c94f70cfe1f2442a85d1190a06541ab8c650dce344a6b0c357032a14a45f185d105da1a5c19394dd2a624b3c1a586a7004a09ac168838126fa1b2496d849f01f610dc23880a31ac22f142718bc69ac34fcc33e897497c72f8c689c19506ae3b3c787843729c2154250cc2271431321e9ec932a8f4f49dc3d38386904b209431f4c519ede0bea626d28f0bc9312621b851e983f0d5ca3d953097cf12442a5449f893e52825f0c6b92a624b3c01780330996474a5e1c67d29852f06358867f2582410a38ec1bf1ce607022e8c71d0ba2521a538cbe714d5274679881c08e3b174438e8be49167307c538471d8ba21c742718c688e3b1c740ca85d10d62274445994190a6222f468985c70bce17b45e048b38e3a31344594b198d6254223d3c7030f4d240e09c94848e3b2c645f089030bda174464686270e3a321a58ccb190ba2312258ccb190ba22f9258cc9030ba22f0c1e994eb0c322f841ab85ed1632167c04e946f28fa22f25e1cbe10ba2521c33f8bc30abe31446df4c77892210b2481c90317c13106246842c979b4c743dc49039206179c2e385d1179a31dc63c4bcda90e2f342778c40979b157c5e0c4ef0cfe2f043059494920717445f285d1290e2f342af85d1120633966378c498c4631ca481c4ef0cfe17444818bc118863104689860b0a6a05eca9d4bcd979a17446728c489a374b942834ce5979a17446228bcd09de174461b4bcd8ba20d5c5e64c1f89ca2a4a5f3c4e915012f365e68be597ce31f25e6cc1f290e11145e684ef17ca310260fcc5509de30f25f2c42b0cfe11442778c4286530ca43c145d193a253e42e84be3832a14a41ab8ce494df01640e145d1983e1744459c19506ae27447ef8531117a344c17693792551174660f871d0ba22f8c34089d1116629ba590c3d70b3d29be2af8be5105a1fdc1ab8da302f629bc3118ec294df2c842288d83085618c46b448b3a9d618642e88c1f17c6274430288b307a653b2459c8b31c721a5c27786a9064e29da459c3570c320bb4954817b29d6157c3408d1b11661a5c2778a6f1a870c9c3544d1b86ae0bb4a6e8535105a22f43fb946f0a0e12e4a904b218bca35e4a968da08ba3307c5f189d10ba21c764e886950afa0d5ca90871d1b4606445908dfb0d921a942c983050b812c862be95210d2a3c4c36486a293430c141a4471d86ae0bb4a6e857d0c3253ac2cf83d1164117462af868106ae17445f28da30f9220b40bd87a30fee539438e8d1b1ade38222e8c35705da537430c94eb0ba20f4c2cf946f134222f22e8c35705da1864954817b0d2e17449bd84ef0d520c9c53a45d18abe1f2441688230fee53946a18d831ac238bc2e88d649a87380c6a18c070ba2520a60fc9d128b6179c2f685c717c61814a4c86230c42307aa4cc6b10d0252563e48823290749dc24d8d5c9c73188ca304c4d86ae0654a4a852913a20bb4a908e392a6213241938c4c9c730d5c0ca89d10bda0bb434b8e390d921a9aa3dc01d005e51eaa2dc9d10bce2f8ca7285ed28b135966b28c228e3b360c38e4d65a8b649da672c675099254c4626c01d28f52f8e1ab8ce50d0227446b28be3189a361c70e8c130d621f24411948305da368c95493791fbd520e2e385ed24ee) (ReplayFast.packedGroup 6 0xd5c0ca92cf2a6231bc13e84a88b2711c41ab82ed29ba06cc37286970b261a8c3538bdf07020dfc2e383270abe348c4ae8c7d1515257633e835712ba541461e495d8a5a257417e856c9a4706cc2968bc09a3714c4252856a945f28b42738a2e92bf1a344af4cfba92234bc2768d9c991b19f4a82821b0bb234f2637c1b306ae53842b54c438abe3234634821b18dd30f661e8cfb1886086c61d4cfb89ca28e261ecc3d09ca318263eca9709ca29d2515ca2f09ca28aa2b1c56305f1307e3118c8e981f188c7054c0b85da380c0d986e906ae3d941bc8399072e0b241918281262600740a68ea097e71a34a8e4bef8d5e1ac46e344a1878612825f4c357031e53825f1cded1c66086c7034be19a36210a40ec1b30a5a0d5c0ca834b259e09ac16884a90a8e3bd40e084270146207476d4b198d2a2c625efc357032a0d2c1bf838109512c6637285eb0d4517ee2fd86951c7117ee27e868306ae2f840bd86230d6619f45f98da1163213043fb850b0bf62f8a5e0c6e5269117463728f3689530d5ca6e81b3032a54c496e802501f610dc2a28ef489430f046914451897a545217ec4a9094203ea10dc53908a106ce17e85d1043606cc67d8e10974f0eec211421b84360bf42e894db29390bf617682fc961f1ac477249c3aa86163a420c583208d1146260882d29761fdc1b08bdf0a0d110e191839685fb110c17e8451181e08c430a821b1c3a1a24aa285dd174d205630386b10cfa2052228c2fd0886086c42086070ae61142420c6070d6219f46da8c13102b1bf496f880917dd114634481e916fa139c5c5444385fa31e417e8bc90886205434484511679205617e8c7c88870bf40d98c7a85fb0d5c10d82fd102a13ac42084430a6a2fec34486b30cfa18544e148418436205417e8357088614d442086890c0e1acc33e89c384621c1437e882d06c24b7c3fb834b05f205ec4bac6570a0d11462b9860708a1205610d81b309d64ff462942fd8436110c40a82fd09d613c46cb42fd84360d5c0ca92cf04d60bf4420c4eb09e22fa217ec2310c2a14a40ca86af0cfa0d5c17e86fd0caa202495a4815888606cca66821b102a13ac5e3481586ae0654967826b06960d8429486150d5e19f43e487271082215440a853128a64ddc76d45fb844e2e1a228c5dd2a0d110e10d84f10cf62fcc6e38c5f29e2541210dc2ed043606cc2e8943d1c5638446dd867f1c4e306430583570f9221544ba8dff08a217ec2218de292eb0d5c0ca834b06c21e6c6f1421b85da06cc4ba8c1118f608c470d8d13138619f4a1e8357043637e435e88430efe4b94717826b183e4b3a10dc1b312ea304463d82311c36344c4e1821b178236122efc6bd0efe177c7b249758366344c33e943d06ae25d45878c25184230242b9845108862ff2587c2ed0366344c33e943d1386210c97286bd0f161f2442a897506ae2c3c7198c8b1c0e14d46c1817b1b952c3e33e81b3287a344c4e1884325ca25d41ab8b0f0c6237dc6bb8d7f189e363c6c18c0b2a0a1a640bd84b70b8e16f410c95309aef0d5c0d989c31a2625d4587867d287a210c3e4885525ca1af43bf8d7702f6360c6388e2f04d60d241b0879b1ba138be11892729aef06cc4e18975161e344ca1e8d769bef19f47568bc1046231c26bbc67d06ae4b3c13587c910aa0d2c1b0879b0a5e374429a87050c960bf4a714b0f9a2619f4a1e884325ca1af43bf8357191e382c1188b0f183f05ec5f18ed4961f344c967826b183d25d60d98d130cfa50f41ab819512ea0d2c5878361184a1f2442a879b17f925d633a8974961f06cca1e867d1a261af43bf819506ae4b3c1358b0f183e322a587c19506ae4b3c135834b06c206cc689867d287a270c37e87e10a5237dc10d8b0f037e14c409c84e31aee0f0c3828649099d086e0d9943d1a260d5ca6e819506964b3c13595311bee086425b8361107e14a433e92db0702086c21b8ecf1dea14c4a978631298a37a26fbc67d191e08c49424d138c2a181c61049c3836637142b989c31b66372433e943d06ae344c6d584510886367a689c1b31b9231741ab819517e2371433e95050b8e0bb496795310c6212dc10c8dc11a231a642de4cfb9b5e139c6ea4c49a88212725f7c2311e12133417f49c38c2a181c5f747758d1a4a222efc26b052113d62738a92836753e40d985d109ea383c606860b0d62344463a86810bbe4a6227ad4f9036633ec27a8e1d1bee376434885390b260d8497588570f5649d227ac4f5036633ec6ec8529032a303c63c82310c2a270c1ab8e1d1a261a4433a92cf069609ac168836125b60a443ba927907024bac7eb853118913826176953327d933eea7c8cfa9bbf1a4426085391f824baa67dc1b31bbe164c1b08cfa9c070d5c017925c99f7181c33e8cfb0c0e1ac433e929899f7345468294bb19f537ee05d8e8c9bbf06540d9835712ea19d4a98952f1b9f188ca364b3584622cd26dfc17b037d35863c3905e966b2cd45e84c819ac2380260fc2310521110e42192e50f922154348879b0bca110c1b0817b05ca0d2a605c53506924b3c1b0817b0e0a192428341b38ba211c40d94be38cfa1af43bf85ff24e506ce60585d10366157c5f1817b183e36fc2e8855f1902188c6f04c818bca1fdc41686810c4632026dfc5d11ac3188c6fe4c1f9bca38042f287f7105a1a046424c0b97c6))) (q (ReplayFast.packedGroup 6 0x1712a4ec27b069d526602a80c8a92b08ac4e145a18c361682412c8250b29524683a91ff04b647aaa46c0330056009400e835729bd3b261048ec89e2304640e58f10a7eb1494296819ca5531b5436c82b49c4701349544df79bee0ebc06e4bb5a7ea2ed471154838c32169a9fac1ad1c45466604b8095233145fe24493f4a21313649775103839a042439250d18bae3592860d10303524422711d0d1034e43025dac1ab22fd1726a418e23175e17245da5487975e2d141188b32a90b088c1138c82939b273431f54838bc2175c2e78bac9c47176c2e98e229c6f184479941fb820206b44248e3703f551ee01e807aa8df083c764545b86b60702a29c4910a2e4e3aa28c491271d45160e69144a89f4cb4378544b807201eaa23c0e301ee12c20d1c3130616068aa20c097012a42faa18c47f091243d246dc2bd11b51ed63da8718a83f0144120823b0c36167a668c10919a150662be85e70b413b9608892d094cf04bc7724a5b809e0532503ca5b03de281a50aca67155a07bc50a501fa04e4a1c2d24e3f87f638fa72ec3af2091236e46d8e5c9387407c32389c2a03f407c34e41f780be07dc1214a378ce2147429083b7209128be248843a8ffb28bc51b453d8a7a06249a087fca8270c8c0d1540b8cf6511a9fec05f1d6d3cee22e8f3aa7e71b9435153ef80e6295652a9228a7db09e40d940158f8200529ecc09f01360abc45352758076046c0d38105031249d403d5379890e4e627e6c47b09b24e62726c481074a0f9a688c11b039206224dec40d089639324c9c559039e4c524c3c12f1e291cae01d872a93030e841fa84cd078921ee4b0806f00da26f443d81751302221445ecfcd11792606037806d02ea13ac43b487b930e25844c9887b0a6e138c45e898e90f726944c0832710f50c7e307831e937b26f44c9c99312c126f64b089bd0a6e22f49bc49bd8046005c0a6896113024f6427889bd1a214f7e037806d02ed4f664b088bd28614f069e48d8ea6fb0d5c1a55329891207fc994537b85ce0cda7e6c8870a6e21da688c9fd0a6e26924e6cfcd0d392726038806f0ce6199418e49bf80e201bc34c8d110ce60c824b0c071137e16fc03189610bd627224dfc9cd137d27264c389c8939b189c4e65379930e263c27189c8831711ec0c54a2b817e28aa5e0c52b17814dde30e944e9d4b040475249038a52240a821c61b208532fe3578cbe99ab1abc66a536f8d0252d2701c6b91c0535be34b86e51add4d9e1639450a67b019c9b7533580ce502a995c4cd07914ca62da89b71d994bbe0e58e729d23102401f807a9073062c1ff92c9107200440018e90a07b025481e42d780a24bba16ac2d705aa03ea96bd2d717f54c4e09e9410a5b709e41a64c5198a2363a6c8c6050c1e3642963c2b9056e0b5414352c180a6023295ac09b014211ca957c6670cd204da6a6c357013a027c07480eb1c863532954c10b01894a3e3398665063549d69a08708a4bb0d6c7505127897a133a875c1e70705411e78281df0381410e2c082370b413f7e0e281c1025250fa7afcf5f2a3920569578814852309bc1484f3785ce3cda114c2290f39335635a86b119a932fe35986b5197d3f7604e809f259d3f5e36681c49f8343ac9074eb781423ada79bc367066d3cc6734851e9e1f037c07582d89e13038407882d89207064c4814ef585920a0a508c6db14220702778c5510a3d09fe164827e9dcb07740b24e35808a38d276dc20b05093b3e0ef92e89d870cfc0e081c5013a380c09493ef00ba037475bc3af00693ab6220857f075e1692739c11902ad38e616882869c5f17fc1394e03806600bc35b92e9265203dc6fbc63b01b9374699e831c8f0b1e1417c4dcb8d02512a6cbc2d304b1363e1b383889b0b10e42374d838a5213240c98d83209214826c1c5290a36147421e8193258d35fe34c8c7d0ced35de01d807a842b088c10a4d3d84461e72691ccf506ce32b268fc31d026219da650c0e501c60e0a63ec2ef18f9257603880f112b92b5e02c8ad6991b07940bb4c7d85e200d23c7c36725d61e3c19c49939326138c4d44c6fa83e314c2748c38988702fc8854a718d023bc24e8c9d1153a14e45494a6d94da29c261ecaa5184714cc54d4c0fa3ea4f048334bff80d632825fdc05d02992f8e0f2831695d71a5c5754bdf8a5a527a095c12b025a19da575c2f1063129568fa825f20cd28ae2978e808a3714a428d490b9216299240ec4971039257603780ef07060c5a481c4c90a3920763078f32902b1a2c6f547758936126468f45fb951e29dc2728a9a8b27296452a84e514b512a6263843c843711c440e82ed0cfa06cc29683570952086c2c985fb19f612949a4856b0d922fa42a9849108de0eec7ee8c428437157c6118c0704362fea2fdc55f17c512a623884a90bf62bac273862317fd17ee2fd84e7102a188c63645fb8ae6175c3118c5f1b4208c43ba44a988e220742af82ed0cfa0d5c25485fb181e309410d8bfc8bf7207417681b30a5a1b9434b86a7064e17ec5e08a2a8bf717ec5f544a988e2164c254481d85da2f7a254c6b105da19f41ab84a9103a303c60f8c8d2a0a17646b1481d85da2072254d43d05da19f40d98357094a12a45f182ed03661294254943d0cfa14b41ab8c0f08a24cd437e87e1269215ac364853117d2154ca9d849102f611bc48181be8953) (q (ReplayFast.packedGroup 6 0x1494290423f847e171c5e482438d2e037c00c8d43268508fe11f80eb01d2171c12183df13d627c44969355070625441b380eb003200ac12c88c90482417412e905287bf090c11f8b910b8e16bc1ef85cd11a603ac074802b26aa0e0c12c88d91156240482e43df81d603a401589df13ca24a49aa8383129a0d9c12c905c848708fc5c880eb0032027c015809d05da0d3c12183df0b5e108447888c504b2412a210cb910b5e00640158243047e1734075802b04b222a4453823120950f7e00c802b013e0274176834f04863d9407580df13a6243c47a823105b2413a11fc23f17ee0f7c2d48b91014210842e1908d09be22ec2ed899c8b8717fc04f809d18764102210c8cf0bb6275a11fc23f014202742e384210b86147c29186cb0cce19c42e083050d4a269c4e584e31321170e4358421814202742e3842087bf03b407480a1013a171c1ef8bf70aa2108629285210cce19c42dd43e1835207d21efc3df047e171c34c83130b850f7e2d48b91014200b400c809d0b8e40b481d90370a02121c1d283df085e1f1c9cf83e907e20fdc1f0903287bf40ec0509037013a40b4280809b202600b400c84450892112c81c903312760f7c21089b49277028481b809b202603b406f802d00321114225903307be2c64259423f847e2f2248fd39f07d121ae07680e90aa108fe34a80ed01d603a406f809b0032027c015809d0b8e4d54a8c886b0d4a1b2436686e50aa20b8415a823f181a418483286e1123d21ae04e809f2a32171c9aa832718ca247c4358901803200ac120809f013a0d9c4a6890118c622b248fc0190056090404f809d13ca24ec46c891f18c708ac6314c6581d6037c170906898c740fc199904c987b027c04e8355069930ee08e8eaf20c9303604d809f055e30342ed89d711e209bc4944c0d919e4f6413788aa97934c044ef44218142027428f80ed01be00b400c85250a4e12cc1f1842097232e445e489f697ef03b407485529793027c83180a10bfe421a5c8c09b01d6037c00c809f0056171c9aa824117220b841574b919e1e41b25b9c6191e0d2cf630c859e965b1774a4a419986aa066413d94de833300d40cc94789473041c7dc49c39ed616f22b8c11902b1093e0ff825b049d050e6dd822b1709005651c8139002a05e40b88143099a15c44e186c70da21a1432f865b0d060c2c6328c6b09e630ec9a48c472992171463349c3828615c44e184f118c5270e341857118d5260659e8c75044e2f22412c60d104925fe5969529181919561158ac28ae3050c09e84cd0ae2195455f882b130119560a184cd0ae21a14341865509e22e4c6f1882b84562a5232ac6d302721b440e280a3028613342b886850d8e19544bf89c30ada12544158143099a15c433c822b16e6184c6b28b9093874d3c5c5497f8da61b440e286851eba25fc5968dd492ff1b4434286c70d06270c2b646558da61b440e280a30d0a1b1c34186550ada25fc4e1d34908d217d47f7497f8da21b1c2b684950d0a2a54415cd7329a618fc41584568cab1a143418dd51bb6270c30a861317ee3d746b843eb8caa0be20a1c5710286314c3428d9b0d0653dc6cf4015947215c436886c7002a13341f5897f1fb23fbc0b592ff1e0615b480692ef039615749b68751187a33424bfc5711472005426683eb0da21b1c3cf841908363f247f4856d02d6157477992ef0396318c9b6813d0ea233423cfc6850d0617d21f5c6d10d8e1a0c7a58f3508324bfc2b68d24802b00540a1c68516f2366c1158c52802b3ad451c8571002a050c7b68f5702d63b8408c92ef0e621ce498e879f07d61dc47478041035a05021f5c3f1083613dc2ae8f66828728e42b88ccf07e225fc7ec816b1e06046497787310e721ec498e87c10f3e13dc2ae900d25fe3fbc7fe83a102860faa4bfcccf0d0a014412081fd0ec225fa667c68500a20904105823d0da61b3c3b8876d056925fe51c83f1083225fc0b58fc91fa23f2c2ae847b09ee4e644c1d3390fd125fe4bf89831b3215747f48ff51dfa01241d08119199e442200ac6850d063cb47a58f1f02d61d840288edd1e820904033811903fa082c79280971e72349420c8f3500923f341d080149d6b15c436886c70aaa15b475a92c51e961d8478f52c5822628e4a7c85030ee2022c7ab8e8f006e05ac08081ad1e223b8275ac6d10d8e15b42aa8a390ae21a143418047258a53e43b885f51fb23ad40b58101035a3c4478154f9947215c41f8841b09ee3f643f4816b045a4bbc78152c58d0a1a0c7a5841b0be92f161138bc49b5f1a146d78b7d0456315a51cc68314722a6254ac60d0b2a204c3c5951f258928e651c8a95143e08ac2b894f78c1a270a54ac6851529249e4938e4ca96b1854a5a54f18f5e0f22a77d3c3109153b6493807ea9d3155425954e5a6721ebaa71c46107c553862348eca9d7b040c72684491d7953763428683190604f458a54d9820e3a424c0c68513023192a69c60d0c1e35ca6d9c6071ac92bfe588813d1b65260609e8afe8ae31a1434185711726175c5c645718d0a1a0c2f085db1bc5050e34184cd00920e841e489810286367c5bc85710c261a2c0f444ab8da21b1c255856ca99b01244c04c3d98c604f46cc49d193a230f455654c58d320c82a61c1291e2952e635a92988a270ed42898334825704ac01a54b58462270aa50c677061e) (ReplayFast.packedGroup 6 0x424c85083051e1d01de21f90af202216a42dc90a7091201dc8499097020a3a7485280ef01d23a14741825717220c440b183b3213101de8538489202201dc85681e71e1f3c3c84b4077a14e137c2d481c702b61ce43e08f2507de01dc00680111de24cf221fd0a106160c14849843f212d150626993790a82200640087bc9e4b137c1f64f0fa022041485190a70e1f071c16384890e1e137c85681e1212a3e4c04a933c8e1f4cd47be8097001a42741f785a9252110fe84f9011020a10fc84a81e1215a428c387826121323c3c853470fa14642b408281c70e1e08149b34f0f820a071c07180f5080a137c2438bff057e427c84e8f0785320b7221fcf072022429c244811d012a071c21f4f07a022033c16082c7213a428c84f81e303be424c84a8f07213200f41308ab89e0f0e047f04efd859a427a779c5ab080a53b41f64ef1858e3b764ef90a29d6b08444f280869d1b1244856408782220b2c12c8e8d2686021c0b94e8da126014c85285a9212e42bc20590a709b224ec96593b89ccb08247c74e43a50e2e4484c4ddb84b236be165909e9b37075c033800b274e05749eb800f04a5002e004800b279d366615d82cb2136080c1299327271535c60e58d709acb35948494d71a12607346b2c3132145350e31e90ae9a734c8403e4c75822a42ac63a90a7212e044480881cb012e019408a90ab01fa0ffca3d870705821f0a63ac47b214d31ae18390a093674bfc85290a71366319e3de92c902b5319600c80a101be008485490af0116106c8558b49214d318e036811101f5314684e8c3b85320b6a606c097057e4e9a5fbc115213d2f2624490a69723096c850830b21350ece1d98f8c96bb27ac8504b4987f6427c08483a508f239e47e78b49039a072c85190931c7e1f649cf83e90b6a0c4c84d4b499cf23f3c088810900d611e404c855d1c7e1f543ed87c30ea60aeca2681f8966f0e3c8504b0fa7324bfc85249f1820e01f24f5c30b2125279618590a093bf0c1485049d787fe45fa4e9c001001639924e5c3571d19271e2019010936f26dc857825d2132391485049b793820fc473c90a50836429ca1885b5074226dc42349c18222023c4dac16b214126ce2da83a109120fba3c8c79126f5269e1548ad6933b2ed4882499196fa2d5c8e78b8706ce2d224bbd45f1a2d1bfe37f8a8e92af3b847b0892d1d7525461d08f7e929b1a14319493b839613640ad493782324cf22e1c0970b8524b626c80149253017c1f1491981fe4a7a487c055029d236602c868511b123ee02e814e91b30ebca7141438d06050c46c84e309d6317246cc1430d0623646d741438d0a1a0c0a18daf09ce38441158ba882871a1434184e309d6050a47acb7f175e139c5c648f189ce34e246cc4e718f5234e9489287056d23260ae9335118b00441f348b7916e47bc906825b20f922de45b825f04ba414245bd1db04c2416a37fd4711489153e2a786ff01f509bea4888b704de413a45dcb37164a2d7245bd49104c2097482c48ad864e0c5a455c1110a1f014c045445f88be143ca28488f86ce52e243ec609161d008601085e1116e139c45d4879827a4b9a37fc0ed01d2028404e8ef08b870afc99e43018c3a4a5a16cc6690ce616ea121c611253108fe1738c50804308fc07580df0486223c180802105c24cfa010c021111e037c07582d904c20194050809b0122006404f802b013a08ec2e191df23ce46148f290d723ba0964185830509020e9420280ff0b5245448f083e903a20afc37f43018d2e171c36686a5064e0c0242fd33122011f1e865917b0356441a180c5c727e621f443c84e310e9008644786970042171c3e383010d4603ac07486cd1fba0e0a3e3c69701d603a435283830d9a2402010c88f115a1a5c07580df0136006404f802b013a171ca8c88ab10be1a9446c86c90d9a00841b382e104b21f1c15a94770bf1217e193885e8f8f1f1c9ec45c381d6037c00c802b05b208ec13740218b8e03b407580e90042037c050802d0032027436586cd0dca51e42a882e10a3e4fbc06f80eb05c222b446c85c31155223e2e3935484df097c13091d88487090c137835b111e240449b488f91a627dc358823f04c21814997891886c712049a5426f92ae090c46989f7047e097c03280eb01be028404d8091013e00ac04e88c52a3224dc44782d911f609bc8f892132422437c9078259080a12041d280ff06ca0d8c2d493a0911f03ac06f82e106ba223a462c24301d603a404f809d1c85223e04d809f056a186c5e4424391a627dc11f825f01d600ac2e3824304b249845e445078982141a435c1ef19d5090e45082430bfe026c04f809d230e43640d491b08487028404d809d21ba46340d491b6847f2314464823f0b8e4d5c34b93f30b8e090c075802b04b2026c0148019013e23c448792a90a5e08ec0a7886b111e23d2487c619121d23c601580eb04b203b406f84b311e227044bb849920e1243e95883d3256924061768fdc91e316b42d591fa9193231446448cf813e0274176834e919303ac06f85c705c24d549ab48c5847e229e2e39260911f026c04f809d114e23142d7906320aa223c81448c58136027c04e90572096408c447c28b202a223a454d0172041229e80e85af203121ae04d809f211d1f1e04d809f1f81170e1b38623245e271c29a89b2884342642c590a487bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274e01789d291cf150c84d802f11ce427c16589d393a616a412c48e7a146429c08b818d2126076426f880302ba1b844d54543a13e429c2da8543031a424c0ec84df1006045c4e9800b02b9150e853818d2126045c164909d0a86239a4e0d09f16d6429c4e0909b0b6a063484982c9213a13646cc4b6ba14e12244e0909b0b6a063484981d1012a200c08b933d13a7429c0c69093022e008c014807701fa071c07d90ab091e12348568eaf215127060178ddb138242bc4e981c72156427c047827693a7429c244818d212602540e88117100613640ae49c182f606342e392af05b216ec3388136936f097c4e9892e8a874c9c9c3418d831a1d6c2a1909f0596426c034812f212a0b2484e820316d602544018bc925f6429c76689b704ef10fc808418d825e42542a1909f059a428c164909d06660b2c84d820316d603e4401811700624ecc9a08277031a17fc4e04b6b825e42540e490969697398485045438a862c3e63590a2938313f419a90a8900301dc12f909f18c640422a1c12f212a279484d8023005201dc4e080fd038e03ec855848f091a429c85690a90a02134c7ff88010a8527065e490a713ca426c2da8069025e425404a880303a6505498b8361005e4e1c9d7909c93672fdc855491f805e0962401cef1100523160ab92cb1c99200e162909a83b707640ed8d648e1f0bbca9795388003075c03381c700021c3c383870b045a4f443e2c0090c6d1c3e0e3863980f60ffc853400183ae019c0e3800100064f449b6863788fe0b1c9d34541a146073484b4513891216d41f4427585921c3a102c55b039e429c23d82050c4e1502102c55b039e14c4853847b092a18f4857856b09a61504317899904e9018685290a7074211ec03580a107e2071c03b8491212e0184036811118c63dac21982cd2136427485185b5039a247c60640618142124485390a500ee3a147419011040a16a42da909b250e0b2c7b5909900c24a4412c909d005e31d428990312125081623d81c71d39023e20d808f2136429c84b8205215a073c4e0909309be26ca047c1150836023c77285b986464282245c10500f5102e20581cf212d102e1ff81c7091201ac16080970bee1f0c39292c90e0e1f04205848b0b6a426c9439099007a01f4721909309be16be46288e68917025c1608489081601ac0e39415262e1c943e083ff274a3c948498e43108e426a205c06b038e1c943e087c30e0e0ffc2d48c9f106109d60e3806b1cf2425c85281cf07e64e8a108c2cb05ba0a24170902708f63a147418491064a42a499b87b90f7e4ecc6528803081616e4108909d058217fc425817d0c7209d4196836f0306428c84a8421a1065282108c49121524cdc3e0871107fe0d640e3829904220a7c84c92c7007a0de403e90a317220b1c84981d702f9102e9488259213a07f41bac2c11c5d0c962d485b521360b2c17082dd06b2234c30d85ef064a4282102d0a706ea42bc200909f091e044c03b90af0042429c7b5909b0b6a16fc1028b6c86eb044c24790a7212e01b403b87612132427c2198e79213a31948528f6b1c820e841fa909b2146073499489b7212613644d9424da66a0f9a125c0770576318c84f420584ba42643b6909e83f34c5c9c341c78212425a03bd0a700ee071a0f1c3f31c75071e0fc90ab040a424c84b81e5215a156c2b583fb09a634da03bc1f9215611ec102909303ba425404a81c700ee426c03490970212078c85182c3274e4e7c0f290ad07e2134c7fd4205a12e13640fc90ab07f601dc84d893b0e721f047fd41f980ee426c07181f92022425c12590af213e093412e90a12132140c72282052126429c1b9c7bd259224ea126d09706e61ce412690931276429a126d09f03f24044850840b049642bc03b909b03c639148519099058607fc1ba824c88171d8c1b9c7c106e6081612590af03f2404403b909b07e2105c85390a50b5e4ee426984d9040a42b21cac4d921250dd62d790a686e707e480880e30116007c00d8503049642bc97f8421214a03bc074944716e6102c5b5424b83f240447428e83213e106c07b80e301ea0b7472c84b5072a511a102c1e5212507e60fc90a32142398484f41f980ee426c0e380f50586081484981dd03ca42548569097012a041484f824b06e61d340fc437380ee426c03481c709161f0a125c3851cb107e62ac81f8840b01dc84d81c7040a0dcc0ad909503c253fa102c07721360b0c0e380f50e6e4b2410293170496096c84c909f1cde396414c8385212e42741ba8105012e080c31b424b80ee426c07a824b0f8a426484e909f0e1f0a64737443f820a425a0b1d1d3050d01de4f28163087e021c071801d00ed10fe84980e301ea429c38785a904b2007421f808a80ef01dc9a147a98e921ea41c5407782e6424c84b8077214e136449d87390f822d2c85684870ab22c3c2b58b8a96970c0c182807701ea07845a58211275d2d2e0f09095214642741a88333169501de5ae8f0f00ed3cd639c87c107d93c3e78785a91e6a429c387c0e31cea429484b80f50e1e42ac20d808f2142427c1918e588e1f12241d0810907e61c3c1f490a30f7a077c0f392c91f26239c8564f3584ae054c043c087213d3c3e07180f504b200749a190a1213e0c8c772443fa12e39d420d90a5214e42ac49d92cb1f9901de07a901100ee447484c8b9102c7) (ReplayFast.packedGroup 6 0x18480881c72152076c85283f9214e01f485780010306071c85481db214a0e84244825100c2404403283e9273e2d2c17090a3212e0b2408281f883b7105447b41c7a14e122412883a5038e0fa43dc93b305c20b6c1648289213a080c1ba41c780c2271a0c1c001214e094403b90ab038e42a40c1909d013e10cc7b5909b046a01bc84980612022076c0be82c304ad076e0e590968307429c1288061202242ac0e390a9266e1efc98b8183270e426a0c1c1db04d6429c1288061202242ac0e390a9266e1ee4652800100ee3dac7b2809d058217fc425909502fa060c49941db838e42a485390ab03b6081e968909a83b709440309011266e1ee49d98203057a05f42a08375059a50e20e3d0a7215611ec0309011038e0004032807701423dac84d8207046a427417082cd214615040ed423580ee4f142194207800201dc0508f6b2136081c8534211981a4f5c9c3420788f6018480881c700ca0b14108825b213242841c79097214607342fe909d03b730349eb88468003429c07c800105c2081c12881db213608d412590aa84af2cdc851424b80c24044162821104b642648508299071e42742a0840b02fa092a11ac0612022425c082847701f203cc0768065005201dc36e848d058a42b485481cf01324e9c9cf8845212616e40b2421180c240440e389d683b7081c36c86d500fa094423b90af11a60014855909700c2404408286d90daa00a403b82571d3a429420a8465095a4fd4a6a83db0b364b1a002c061072a4042000c0f9000a0b7407c80612022076c170829f0556427484c825b213642841c790970002428a0edc0f905c2021e7428e830421001623b90a700c2404412880872156071c1ff86fb000a03e47428e831d9a426c0ed90a9092242b4205909d272a0b84108c3932141076e23b90a704a20184808808721560ffc0e380050df63b3484d807d215e109c1088492810f01f4128847701f203cc07690af00c2404403b8e851cb21b7424682dd215a42a41ac8087007e00f48529099082a166c1558f490be9021e1448e59010e426c0ed909904ea42742ff882083b74e5c3ab8234810f0e9413b83ef0f7a4b24a2281db010e056c849408783b6021c18982c7214508d61d282891d0a4e5c0ff93290eb608d41f893b30b1217d41ba94b7053e4272192c48b212d0b663108bba84a301f48578325214d01f6128807c84ef428426f89ea80fb0184808807d00e2426c12f8277118d093e127803d1a7109de850807d04ee03c49d642778b8e26fa03ec02100c2404401480771d0a3a0c03e825f04c2426c84c90a11ed608241868477060610fc1d990a51d3a429a03ec061202201dc03e909b136a10cc84e827711024d14383808100c2104c808407d8a8600842e380771ed611dc85382d900fa42ac246848f1de242a485680612022026420281db087e4e9203ec0612022101401080291d0a3a0c0e3807d2132082434c83b3214a170c01f87c10e2227c22a1c02100c24044401909b0a864a1c84c858300fa429a109c21304b101f60309011080a00f423b8eb900fa42a43838491267242b47928b5c9007018480882c504ee429c2448802936b0b14030901108ee160c8538803880a4ed22c1c06104ed0816029934280c30184857820504a316ac8534205840a42ac853848900c242bc97f90a507ee0e841f487bf262e160c84d82c5022601848578251270e097484e909f213217f61648f068b07160c948909f250e17f22c1c061215e008403680290b7e200c0288209006a160c473c6990b75200e03085bf0bfa3ad484f45fd80c242bc10290ab25fe42648538489214a0fdc1d083e90f724ecc089802100ee427484f82011ed60b2c24690a905ba0a241ba424b9d1a42a2102c0611a85023e23d81cb07f61364047800d11910186030909e811f0fec2fe4061a12e31941258e79214a023c8559097214e08145a490ad00c242a2125ce79214a200c849824b09b2429a125c08f2156101c84b855d08fe071c4019093039634dc2b590a716920e8412690a90922092a047c08f213d200e0148077136a05922fec1cb09b209322e1c47b07e62d4a2a1c0770a863daa000d0a1213e0b2c15f80971ae20414038830b0002424c8558bc91efa170c7c985fd29fd150e08a90ab072b4284000c30b060a424c00090a283f342740e68c0c831b428408a8e590726187416e40cd896214ac25a4087862639648518385284500a601890a7138242540148477090e120485690a90a2e0cd2014c543215a021c473839513824254853818d2126200c08b8023005201dc84f85fd2156425c0e588392022318c24890a901320572043c395010e426c853818d2126200c06685b51b363bf485140cd872a021c84d90a7031a424c08b80cd213e0b240ab909d0e6e16d40fc491f812e4c449c340879b5e0e544e990a7031a424c08b808720220ffc48f85a907da1ef496493811db90e56853818d0729021e4e09095026a0634018801b004600a40178e851d0609646bf85b7010d274e2a190ad11ce429c0c69093004600a403b90ab091e425c07d81cb0226404426c8543215a270484a90a7031a424c401811702ba2ffc04c83f92152429428b854c91cf008c014807701fa071c07d848f2155150e2a1909b11ce0b4c0c6909303b2429c26f89c1212a200c08b89d302ba025c84e8345059d)) (q (ReplayFast.packedGroup 6 0x30643058e2682770d745828af702761394572413b86ba04ec576835515b21ad45688b0504521a4c58d8829162a18346b2422986ba2c1457b84bb15a20d5456c82e70d6a1a041148b150c1a3544946422986ba2c1457b84bb15a20d5456c82e70d6a1a041148d43251908a61ae813b15da20a458d8575163d04ee1ae8b0515ee12ec568835515b20b9c35a86811136227c1ac8ae10dae2c6c349860f0d7a1c9c94687ab0f161c0c2bb857915860e2c2e9822908ce18fc97381090c5611fc1b2813a8daf0d7457b8b0506aa2b6435a8ad10c1e139457286d7162a35966a68ac28daf0d541ae8ad90d6a2b4436b935d193d158e11585db0ac5356e30788429aa30d742b98b1e9a9b176c4104d438c0a2c7a69cc67d1b65347e24c863e9a2319eca104ca58d16175434e4c9f8bd2501a645c57d0495321e1c4930514c92c863068820951b410c5904a4394861d42147c28f05a62a62521d36d271528ee541813d1475284e5468a13027a290a5b5c1ef1b1d212e339884a95830b9c1158b6a8feb2d44560813d0fe931e63028d6a98eb19cc1788b2098d7385c70d86311c3d31a63068a7c98cb069c6c74c638cd21984337867502c50f860e483e098b7072493a4639807e18e2628c4871e49023e084808e9887072c0ad42918c160a4200dc02f00352d4e35c8b528437162410d4c3b89024f9a4e9c6e913a5116e193845a83c711ec0f147d781361f5a5ffc0ff28952fde2468f3a97c3134c9bc4b4b834e3442016c02d1695205634d88149793024ca204b9183ba4c3a087c10f29c10b5e03682d68c831acc3204ad382322b4a5b6c2f11a3d2dae3038c868c9f19fc3274b5d8d2a171200dc01b1b052d4e3628ec2969700646a64b498a4e361240ac68910292cde295934896531464a5f40b38166515a1f0c10107c12c3e12c82bb26792b7e03381d728292ae60ef8f989557145c95d495187ee254254cc66727b52a26544840307f60fd48404a899512103420390889513497c208907e950b106c20c8f0a94db23dc19d4a41836628fe30e9294937f316c63489bf09c631e2507c5890bdd110e1ad844293e3171c9f949eb8d220d9c40593c925d527966b78164937f26fc6458d6f148109de374852d06b63d3c13b49df83022f824ebc1391b7d274e2968566938f187477c49c18c221bf24c4c685131126fe62d84e718d126de2f5878c936b179c9aa49b38c46189c71649979c62188471949758a4e186421c83d108e524ce33e867f1a5516162c28286916729b44598a8491ef025c9f048db8f46202a469c52d0ad9220e11594f320bd212e18d831d05a6084a423d1f306664802422c20311b520e633d942c904308ac2c747b5808a0f143da80ac8b1f1a0439386bd10221e2c1f5858e900708ac594480183ca15423f9c3670f351efe23d88388eaf072c0fa456385ce158a395c3d329050cde1b687f312ea0cda37dd0b722dd13de5078a89027a28fa06cc6e926d5034627b87e90fd64ce43a883e701b203440fa46dd890e156426983e7130613da31cc40d13264f4c24545fd99a24c7c5ea45b982361caa2c8c0f7200d16360e08055037d0d8e04c83628b071bf4326858c8a87184c3048e288a8304a40ce44f580aa030a030d26300c10f6e11583db05fd124e8d7904504b646ca046c05101190ede1db844088ef183ca0544678d024a62232c5e115be4c6222dc6970d5109962f093191106099221fc3c3132d10c6326928888170d740df43db8f0e16420bac05b00a205d21ccc60d16590e361c68348872b123422e842c8683129495943258c1a384a14fc353072d0a6e14d8aab151a138c54c429b853613d4542429b89e25012147c6670cea0c6a13bc6e906b60e5a13aca670635095e30e84b084a30a3c25182f88497186c2d2423584562eaa108c1e70aa1081e30e81b283b71acc33f953a838f1874621418d88c255220c1c35b073103363658fd680ef042472a40619ab63542014c10d053a3f8a002c461250100060e390a1019a424c0309011000203f40c69099007a060c16190a3213e0e3c15e909d000a00a403b82db05362ae484a83451fce4e6c974418d83060b0c851909f071e0af4628400583060184808800521360b0c15e825b213e428c84e909921420e3c61d41839792060c84d89df0319060e0c180cd2126000407e80612022425c0e5932483070334849800101fa039c07280df00c24044032880104b6427c8579099022a42ac84b81cb03061f0c38381db00064cf20c1c0cd2126425c0e5818283b7000407e80612022104403d418d831a071e84d8005800a26cc000418d819a424c85181d7000203f4030901100ca4ffc1a0825f213242bc84f81152156060c3e1933d0e0e000c31c41838002045485580cd212603f40309011012e002484e93d1206a4b24852870d1d21033684f8b0f214e2f244f2909b0b6a000407e806120220b0c1a09099212e073408a90ab07fe019474e89b7214a42bc81a82112139021e24681da80fb08247c84001a13e094403e90af1d0a3a0c85380010306071c10384b1019a08d40c684450912018480882c9213a021c22d8467215242942ff83f9086233241f44235874a0e8485481db2149081e20a90a5074201848088415214a00fc1f8848907d21f04388832483f312c406684b50c3a4b320e3c20700fa42bc0c18001214e) (q (ReplayFast.packedGroup 6 0x54c058820915d2365c2cb42d98f822f82132ce111bc6138c6dd424789120fb209bc1090c6d04b6104830d00a209042c48d971fee057c1f8813709b2122409683a11c761ee43de87b12592350c0ad81d7224104b618680510412090409685ed026e057c4738ff701620fc40398579102a08246cb821d0476487c24482470dba074408e8265160d04b60af88e704120c34028825901ca4d0c12080eb1b2e054c058821d048e01cc036812c826f0c341048ff7016248cc473830d00a2082412c80e5268609040af815300e604dc3dd82d90bda08242bc88151b2e087411d81730dbb4a44123830304ca1b741e5c35506910b6618680510412096412080eb1b2e057c058806d283e3bfc08b815927a2075c8e5413791ce0824186805104b203949a1824101d6365c0af815301620874123807300da0f2c3b0812d825a116c2cb8303283e19c477f813702f60b621e5c209061a4a440288259048203e46cb8ff702be48ac39887b10b120fc45a09139099a01246a183cb073e0e8c222843d24cd2d060eb8731263a1ec49b6806708fe44949088119099a01246068bd50796040c0d284451d1243b24c8c4450879239e104830d00a2096407293431b2e3fdca0946fba46e3f3491d446589b248aa1e4c3a106a10c361048051268e2ba20d1c4d909aa48ea0afc0b104120f5c0d1830d11ce0824028806d04b2057c12080eb1dfe507a186c1a307ae02c410484651b2e0c340b68596861b068c23282091fee458c87e80b108ca08247fb8051048216241f8915b099a01248ae830d07421ee43d883c885b315e440a86dd04cb099431382d88dbb09945af8b51168250ec5db4597a51e507a232c1a315d10d46035848927410c5626686dc8347082437d825901f2165c07a81a31fee106c2aa855122c2155c8af41a38b2e082437d825901f203d40758d9725223fdc1eb841b016201444a6821d048e01b40b383150622068c0af82411dfe17b4576855306a2473c2aa910f132211946918dc88b2f082437d825901f203d40758d9725223fdc1eb841b00a2253410e824700da09042f6859719920c5418881a302be2bb41a885530ad631ac4c88b8b09ce2ea2635cc6b08cb20542324d518c0a502a664c6fb00a2082466482410b12096415d8d9725223fdc20d80b107e235448af857122ba456487e915522b611fc08481cd0092025c1d084cd0f8653c26a8c6fb04123fdc8a44d43899a01241e44d1380920e849954cc984121bec7fb83d702ce05b48ab46fb80a21bea5e8d15f0aba45225a3c2cf05691f6e3ed8103021242c23edc49d0fb21f6c9cf875307d22f42576c6b70cee13245764b1b8a5a102a576c4c700692ba6058820911cf0144120857d283d1bee10493468c6742dc37d863321710f5e028934301ca447410483d68c6711348bb43d793660902186d15d12a2456a058c0b100a24d0c072911d04120c3420c805101624d0c07288e722390c362be824082b3072c9e8412d8412365c9488051163608ea058c20900da106405880210c66116c97f8ff70b920f5c08b80511b2e096407c8159061a0fc409681d30c7a48e491f8b4722bd04b6094812c8c6710643194ae795ce2bb42738ae8960f2c1c9e84bd1a37a466c876855d07c12e6e27384f1171516761049261048115c6033806b22b90c3620c80b100420824028806d06190f7e2b583df0aa50c36120815f07ad04b64a68209048205cc2cc859d07a631d41eb830d026a19dc35b954901b902c609680b100a20824036863304b203ac072934304820f5c0af916282b30ebc1e9843c825b18cc943410b89123cd2058c0b125fe0fc40288209021644fc93684d90ae2090439c83cf07a61f04726927124c24fdc12c410b87e20824028806d02163fdc12c80eb01f209041e783d307ae10f408b923d02b21ce43e084d91c9a4902085c3f10b522e6c08587390f8204b2085c10b0162444408c815989b205625cdc10b23a92c1e26c8f348217042c319911c825b11ec583410ba5fe0aec1658d1281634bfc058810b025a05b492d412da01e04b4178820900a24d0c0728d432239042e0588129022e33246a881cb07e2082402893d126da1d445cd91ab0aba33441f081a521ee042c27a83d304812e6e08b81cb27a21ce43e081090252082423d8b9b0b522c1a5cdd29123322c3a058c06d04124ff46a88cc925fe0fc40288d6517a203ac88e85a9016249b493884811ae102c60588b9b1aa233240479256816303ac88e85a9013602746a88cc925fe0fc406d8d7124da02c414493c69ae30dcc583c4d907d902c606790f724d246ac22481a9160e02c2689cd1324793596028820900da35926a8c051041201b46a88429024e359606f8bd09aa3458c724916a9a873e1c12049bb82ce049c4dd4d13811e490a664ccc902da4722664c4db23812f461eb82408c6749843194b4789b22312319c0510c652cd600883c896370d547b14ae59cb203e4305446d88da3b2a570c05704812b2635786b519ad074e0e981d10396075c8c041d3959207240e9914a959345148a0438d8d0204f40a84351871a0d424d9c5e924c1265e04a8ac8913f13549c5412b80da013c095489b966a2d1c113822b17a11b5e63684e718bd1a4e965938a8c770b6c912460b822a12d22bcc9b3132d15d661d8cc91c990d960f0849125fa00c431d42299a26) (ReplayFast.packedGroup 6 0xc44463868b00c601b4211842507a6125445885cf0c1e2732172c07100de0cd4172832106c20fac10e83de87d709c4150832700c652c4395897b298e27ca1efc06300da005c012823b07be166421143df8c360cd417282a1064e1a1419f86770b3e0eec25c898f122a009c01184cb07be1f943c5879d05fe24d409c813d113a21ec0ca8b1a87bf263c037806d07bd0b961508327122a263c037806d002e0094172867307d6269410e823b09760be430d87890b3e1f8c1dd83df8dc6133a19ac07100de0cd41b0832105ca19cc1d883eb043a0be43c5883d194a0f7a1f5c07100da09bc2d08f0887bf0c444c584e7133d0ec648284e7120d0cd61388311066a24343808ca4866b09c41c387a325ee09c407880e100e201b42f082e120ea47fc187825b05f10c460318699062217a49de431185420c441938271066a276c46085e12a3a1a344cd4335866a0a84188832704e20ec448a822b070e1e8c1ebc80d25ee0fac82f43b180e201b407880e105c2009400b8241066a09bc2e38271066a0c443068b2d17e6241a19ac8d50c46232a188c69900e201bc1b094c50ce61712031c06300e222bca1b83110456259419a86990afa171219ac2a1064e25ac03188af286e0c442f980630456259411188e30c360874138807100de1684a0386730cca259c19085d50d165502188c2a1064e25ac03188af06220cd44b3896d0c6225a219ac0630d324ef44b294b30bba2f0a188c5c704e20a84a1b832712d6018c2f98699061e0be43c5883d12be1a72187c07100de0b943258f5e861b0d7405f861d05710b661ae861b17bd0a8615093df10e50a960e781f485430a849ef84e710ed0a86150806f00da05dc44242a180e201bc54c89c92a422572147c241181d09c64ac887b051e09c44aa428f928a139c4a04271927a2c64313894e849b017453741d98cfa52020e9c3d3167906de32782fb0ca2195c79141a38bda552c2f686a30cca168a096c04f0115036e4bf898081af217c3e381ad034e42f203ec07d0bae422a03ed0852116176c5b7400d84120144006808b01ca44742d4808d022603f407380e30eda1dc44a6806d0b3a16dc03e8e65049a036c06b812d22b6068c85a412d88f60fec04784d9025a0fb49cf87d9036e15542a890d503463fb20dbc49d2376113486740d78d3216a407e80e701c606dc8a791d121a63d0c26c83a107ea024c244812d06a240f48eb86fb23061544a508d6f01ae420a0dbc6990b5203f407380e303a606dc2a88d6f254a035c0ec84d912761ce43e0848927f23df20ecc5a9217645c404983f5079207340e4916d0842451a0dbc56b036e134c2438d3713320fd47be917083a715542ac8551036f45e487d84d90912024c7be40db80a20034045811301b61db491c40db801a1dc43b690ed00a2003404580e5223a02342ce824d0eda39940db914d01b615748ae923302ce113440c912481b706dc028800d04121db404580e5223a167412085e701b607348ae83132455036e028800d0116039488e806d01be08242ce85b70d32044c07380e3129a453418880da836f00343b691bd001a014404580fd00fa1db40db81cb00ce024c23f87c30e264494028800d011a022c072911d0b3a39940b693c7051202bc92541b78396024c08c847f2679068e2e1810b0f7216249e185f9051202ba095c3f30791042e226804507e60e842e194e5078d01f6028800d0116039488e82090b3a4c24006876d00fa068c028808b01ca447403682090b3a16dc9e382a505421a640898771129a035c5a340db95da076206bc0df05da2bb469282710ad501f69e380db00a2003404580e5223a167406b85a902261db426c810b07f60fd403e923481b70b1c028800d0116039488e808d01be08242ce81b7054a0a8464e828901b616dc34c85a902261db43b8894d03a645648af8bd1060a0c3ca5083fb02e604ac147839f07622d1c31983450fb5074e16380d7001a0234028808b02261db43b8831302ce3acc91691b92242157402081ad1c8d06de028800d0116039488e85b704121a642d4811301ce037c4a6806d036e074a126c051001a022c072911d0b6e082434c811301ce038c06f894d00da0c441208aed0bce07662a9856b1a49074e006876d058e0b048aa8313241d06de06d80d709b2056c39c87c107de0fb41cf83a507f631f4576833505824872006c05104120c3400682bb268e44720d1c2c12421057e26c810b8216056a096c1d909be319c62840b1a1ea499c225925e801b0c341048051001a4d1c948400d861a0144104934707ae0c340af81a303b2106c096816d01620fc4104805100da3fdc12c80eb036e489423e81d309be00340ad81090e720b648dd41d383a611f40ec83b907bd06de36e81b7036a08ec120861b05690036464800d04991bee0e581d723991b7609489af0069165e0498099218d0ee604a8d7c851f028433b83b50255068e186805104124d1c0d141d3821246f20d1c12d07ae05b40af8153061a082412c828f01f203d40758d971fee106c058805103460ee42b585530a2e48946cb815303a611fc1ef8095023a1eec587873902121f048de8fcd23750f7e8cd808f22f90ee62a892592476023c8df41a382da054c94783f100da0ee401a81170252074c1ef93d10aa21ce40d187c10df649ac462926e861b04b41eb816d02be)))) (q (q (ReplayFast.packedGroup 6 0x39e415c487390e6314c2758c5691e310ac22a48e78c0a1f22471c6051071235630c94032905234630c83d11691232e15b94af0571232604493690389231ea348a58867f3c2c19f81c6916b2c9445d8227177d1aee33e88b483d303fc35d40d58a5e07a2069c64501a5002e06a800a915f042445747bf820a1efa16ec85b05b923162968b60803700c400d48c18d862d4a42dc57f10b5165e04a85968e2b072478681cb0e29160e33e8582917b01949ad436380d60d8a45cc4891de522d630390d08d7701144de453d83aa14f2218c03b15a5034e35d84308017034c0054077839e01da458c2c31b35093e12d824e915f11ec71f48a98d6a4cba0cccc3d03311cae39584f115dd229e52384e71491114e3338452817b007c05e805d266522761e083bf14f101b603684ed09e6368214dc56d0535225e3588bef09ce37ba448c52d24ba04a4a2d4887855e0d22442c6c90d9a0ac2171c2a905c521fe260853913bd21ee374856c90ef1ba459b487389e2533a438c6231c4921be27895248e631cc42788ddc90cf536ca7a4865897a4c32430c4ed16f1217e1ae898890b70f4459e4259a5220962428c131063521063078c78903314b437492d88fe3186c96645d78c0a184460e45cf8bc2175c2e78b8109ce2e3a3f2c3970ace0aac2b645d7914e175a00bc61b002d096612c82cb05611f6e07280f909651b762f0831797361b720b0c16107020c5a1bec32306fa058418b47c7994e13ac65547319b6a13ac6d0472b95fa2bc2380c5250db51bee0b98177009e529237ac0e325c11b8e03a817e8dbb2de42758b7c8c9f0dfc1c080fa87ab11041ea80bd266517761588ae10569175e2eb85dc8c970a842b6429f86f20a7a321c79d0c673dbc4054631874a0d422fcc32304ed17762f08b8d0bc2139c5bf45d594ce0c822e5c0bd08e916de35786b11c51168e09481488b3b23c469545998a5615b22bec35d0adf02fc29781c083071ba40c1454f8c1a502a13bd33b04ee274a28dd1d30509142ea458320835f06bc28544bba5d2516a077c35d01dd128637a82b0893f1a3441c4493821a031a00bc017151910ce00b8c748843005c55c4277802e09da1f7c01710810fb600b93728767005c1d943eb802e4ff20ccc01703310f7e00b8d7e8763005c77f435f802e153a16ac01705a90cfe00b8eb685fb005c17e4335802e31f218ec017093d0bce00b82f28623005ca3c42dd802e2dca157c01708650ab600b8f988557005c72040fb802e03ea150c01724f500d600b8034851f07bc1c5423b878629a20f4c9c7043505362ed8b20828f511c2b440f38c3a52da078c361048503be30e80bf056d0386345883881af183453840718a0234d2037c6af00de1abc0388d631ade29da038c6af00d901be6a794e71a6501b669f84e71a65018e69884a11aa9009e37c8434804b04547b54017802e4bc403140238dd20e5a00bc33510f6018c374855501e20384038806f00da005c01280d7028e0c8c188802305ba08ec430886510b6088c0c19151209e124c1b083790fe2207c433402380c6051c374833f00e201bc036828f00464b34330865b0cbe1a14190838f283a09ba011c063028e0c8c06b8023002e180c30d8027055a03bc0a6925c81df227444b8b2d1121009e013861d01e610f430d860300c61ba40a3828f06b20c8c077807100da008c13785c70bde1a64150818306c20de42e286710ade1c74974851b0a6207a44fe862313e507a642889a91236278434681e88543186c038806d04de17bc34c861d00c603bc0708023002e030c1578b9d28c50a3e0318359067e005c0128ea327a9051e03186e9067e01c40368017004a0a841558359063a1b6c30d8147051d0c769ef80d7062314b442d42ab81e20384038806d002e009416e823b181d0a86038806f0cc2196c18e4147939201c403682ab116e50342f740d786220a84031832306be035c43f88850732219206bc017004606940a38063067e03bc070807100da1a1430d92cd26e24fd429580c301ae00021afc0170622018c191802305420cfc0778025043a3a8c120861b259a4fd429594d510ce219443988710d6a183c1c6431180c601c403793df0622087418b8379110a219c44385e112162192188c1a500da01c445b85c727be018c037831706f222144338865110e4dc432142a1834a008c00b814f26ea4dc415040d79152430412d80d6854303c407082dd00e201b40118017004a08ec0a39117204a096c88940638542018c18883b127e6018c43782a10bd60d7a1d8c69705410c4645e8960861f0d5ca15430988f60f9a172c4fd03110a86031832b054109c634b93f280c70a84036832700c60c4413882e511a22304463860d0bde2e9c2e542e5804a005c150827104820c4419380f101c201c403682e10bde09ba138c31104e2231c31388d484e309c418889ed0c4227e2138c30f05ca1a1c1389319107a1eac41a92f7054203c407082e1061219a4188806f00da005c313880b121a24ac0b8813905fe087411188f30c364e741aa941b036a0ae2172c2e5061f0c44150832713d2189c4fe42e585ca171c188827100de01b41d8890d061e0f7c41a92f707d50f7e34e868d133d0ec61d8827107be329441a92f705ca171c037806d061e0fae37182fa87bf0a84193833591a222d427388b885cb0b94150832711a2) (q (ReplayFast.packedGroup 6 0x4d8c22181f907de524a221c6b929564bf20a2c2d50c16077c374844281e72bbc25a852f0d0a02fc1ae861b1eba15bc0948581028a0ec42d283d307a2230401a80f30e1e17ca2c0cf5d06ba15bc09480bf0a5e186c49588e90b0206545784aef95de12d605080df01da4cec25a4aef90b60d745778f5d025215ba25ac1c714560f4c25a4ba784f6086a5d1cf5d0272504497b8e04866f14d40c083368c6718cca08493586ce02fc40587a325ee0db4a0893e326f506de33f81b6863b187418e8935067d241e18e81c68fc71f8c4834b9d844649ca5c6cba3171a138c5bf4b9b820a3012360c6850b4a1b0433b4b8f89a60fd45f087bd0fda13ea517c517145d2ade33e8ab696fb06245bcc4fd0a91286650c8bce96ef521c5bb94852a6e2f3a288c5110a912dde5d7948518312dce34a8cc496e309e413d94eb05fa0cfa5b3c4e309452d7e9e087f28bab0bb44d085d496a708ac3214b518d024ada5a4c2431ef64a12251cd3b0c4634fa148c2230522128c69e491b8f561e2c3cb891a968f08e411b803494b71a5c19549eb92aa01ea4bbc53713d51cae3958976941f2d8c5aa836717790f1e22683f30e2e1ecc9cf83a10b860f1c2d48a0e9177296c0e248b5916a22ec618822317b1296e0e0812914b52d0e1649134968310649604b318d9a1b2416d816f055e0ada480cbed29fa31621f7c6b912020fba141c1b305052cb60d98eda961f1a1458741518d020542592c29904792c8622692a70b852c7623c844710990d0e1a181329637025c9a845af845a4ce426f84870b5d281e5038a92962f03e49f44b11859a0f2a587c61924fd25ae34b896a960f4814243920a95fb39649b14a1186ba187405f852f14212bc630d88ca95df410c01a823905b92bb62f693548b03186c2c082370b492ba635b852701e521464288676951b4fc45464ad38bda116a13ac2ed04ea0d2a563c52f0c32284226ec52f09b92ae658b8ab919092aee3138e28957304f46de4ab78cfe1a0462c4a8da93205e203ec2db00fa17d48f54a6f8bb62b0a534cb1f027a3712514c13d170928665f8813d158d285e1158bc4904f138c2778b6682cb3744413911d063603d40b2497f92fe12b24fec9bf04622cc24ebc9d7142e08ac51449f9a71211020a2c35b0289275e1188a188943128427384f316cd0fbe17683ee916b162445a49b38c4626fa4d7c27b2919259e5e189be925702fc1ae852f1eba24ac0e049358a5e02eca2a486f83224b3a253c86f135d02de25380b6925704a45fd48e9a9462fec999489d8cc651920a2c1451bf500ce01994668d7750444eb937a828f07840a3467b8cfa183437e46478f5a2c72309c67d1685153e30988410a9e24aa309c6470b9e183c24f86128c8f153c42085b68c27173c307940b0a9e21046f245638786133a2a7c54f0b9e1a6c3098ae70c8e2cb42b1813d16e1191e3038d6b09ce35d2309cc4509ce311a2c1c4cd0ac5153e2e7854f0c262cb430985cf0b060f0ca058b868a9f184ca05854f0b0719ec2c186470c8a4b4a344c6af0df9185e53e8a87077a29ca11dc89d0475158e68886450ca223a20c2d32d03090f5600f83d4877307441dc44338c1a158a177c2ef0865150e30b88a888ef20e43468b8c8733173c2a1868907322ddc5c38bbb07861aea1ccc4770732150e3448841176221046c685430b6e526c991468990821a24357938d107111de23b86d68a9f0f0c62f429f86460a7a23bc8410d363d642a788411eaa210423b8c4a81a7034c4b3883891230d7449a484180da26cc44845d585da17541a54259912e139c420425584aa09624a7c94f0ad927ce2a8821117c527b635786b11bdd22462e788150d3a20d44f68841112127b640a85cf0d3a20d42738891112f18143078d74912319ec3e4940b112d212e338866b109501b6036862319f5218675680dc897714b444884ba8bd317a48b244a190c22d92091c2c50245095694882550941142e285939c93434a444d047018dd21c024f4ce590a32071a4f0c5db1831277e6638cad09c632ca1d4c3a906a10b8e02b82e293b7183c6c049d396aa176c66649c997e22ff42718c10937b18443068b2e935f523c6d849a99bda386c4d2c4e31b890c5e18b8ba91726138c5c2497796222bdc2718b04877f18149324063877e018a320c9771c5510ae2158640933f37a46e084e31c2d266e5f88d6d01522bda4ccd4a721d614724c7cdef09ce371a4b3c64712cd1f1e3e384e709e232ba4c5cab70c462aea4c0c4e515ed08ee535823b14e525fea5e847292f725ec311947492f751846e343bf877e36ec1de83c11b150efe1df83c11ad925b6307860d1b1525ae37286a692d3183c63447018d6e1c024b3c67d298121c6310887092bb1b0c35b86c101ba37dc4ae49658392072c378937f0e41258624784b0804f009c392495f92be416a2d6c5ad0b5648124afd20507fe4822145d1db21b60a2c8f9495d88ea10b24acc44d1231255601d80390001253e2478566928b188c3108dea9283532c6dc493d927a34ec69784e31a9524f649e945909ca376249ed4251b6124d635b8529131124ae6b984e71acd0fbe7c583ef07bd246e79b8c652821245630888388b071a7441a9417101a160a486c09f01364af2485c7710571241e32984ce920b36f42738de4868318641e984a506824fc420f48f38ee2) (ReplayFast.packedGroup 6 0x2df203bd209028a01dc0d2823922a610a482d91b5031609b626992048317264c3a9818b240908e603b81a5241204b41f8920509ae46d203bd1b52412155c0ad9203025a01dc8a984d51526454c26a855707e205dc20c9205241a16bc5c587e90bc213ea0c6c5a304da282a03bc1cf2412042423e855702b6480c09683f1028a10a482d8065047212742228ecb21b6024c01c8bff031a1c1c1c283df00ed08e608487d90e162ffca3d90db033b476c9db91f482b7482409683f1028a0674905855708fa46d40ad91530852416ca6c86390e2206943ee84cf1099056e0e7810908fa155c26a815b2316047444f8c950e7206943ee84cf0939056e11c84cf093a1f649b6815a847306940da823921b506768da83bb025a05140ce91530852107a0ced2090aba042409683f10a7e133c2b7918b0252078478a82dd033915be904855d021214fc267812d07e232e43ec847f093914fe0e59209034a33443a8874f26da4f0c71a90db036a1eec8c545138d26078a26bc1090ab616bc3a68756899f0514222844d09ea436a1efc2bb05c247d2096cd2507be480c0a284cf1166144c904812d0a9213f482d94d90e0e1eb47ed9207092232342a844cfa4161a6c8da83df240615645c7920487bf051402e9205099e482c26983de899f22cc90283bb027214c4289920907f6128c0b384d909ae134482d9153020e07948da85510aba124469489631a9e481c26783a50fbe49e4313862f25d607341a845139cd2079437d44ff88d2116486d837d240d13e69a68e4c87bf128c20183de89bb2d944138b6882cf136426e816722a5137626984d92416503c8a944b58aba46d2239c14507fb123425943f3930613e21efc08b20b50e6e0b385b086fb100c1a34371a716462a1a3c92717fd0cbe26c84a285f311343da424b8892127211cc44d189238d211bc06b240907e608e9152838713643df418d8aba38f42454145849605148da416388f2481a0a2c23720b600e40b181f9028a48242ae848b0e121c3438893c30ea61f741f0918b0386480c0c68445089208e20c6c1f9028a482407e80e3109202b424e911908f206320e1c23720b600e40fc848b0e221f7438493c3028a48242ae816301c6113471a8b1d1092070a16ed20709fa11e43238fda85ab06a427e854123150a8e8c58239a8a6481a0b1c1452412482c2ab920b240a08e486d8145241211f40fc80fd23ea044482d8163240e112424e82a30fb1058e8fa811100d6058c8fa91b5039e044482d8145241211f40fc80fd01ce18ac3178b2124060a8c3ec87ff093a14fc22284fd271d0a8e0fc870b17fd058e8da8093028a48240fc80770e0e058a136c1a92315092e86d8239821a47d211bc11123e907e60a2920903ab0fec90241c3a23206369038185834a06a48c581291ca1058e5ff905a828b04548fa41338cfa3cf2095ced91dae1b6a091c68509b903ce0e1826b1dd502ee6b082f8808702ec1ec8472800f19ac9bb80b70c36001c2d0859f07a6010c9db877102fd010e3628043011622ac07280758c4a0ad2021c66b0cc613fc02184590e7a1d741fe85bb1ab9010e06e86e3060a0eaa003c6c30c3603cc00382990b360a8c0a28474800f1ae407982cf016e1b14337866b0cc619b4222861b05121b041e983d111e6513c397873300d204ac15c871b00ea010c22c80070eba0754091412b853a05fa079c66b26ee1b1435b80b70c360a2407982b71f060e6c0c684691cf2037403a87350eb21cbc1b881630626080424287210bfe0b0403388f681e71b14361866b0cc602dc30d859b256a03cc09582b51d0211d424681150ec21cf407d8025289e1cd416687330b8a15ec2da8333275104ae05b813302564edc197859b265a22940bf8fb31f7a3cac7d693831f4e003403583a107e6440c7b987c10a2504ae2cd93b7265a22947d1826d1f663ef479587151f5a3dcc2da81090255058e4b2872282674edc0a240f38cd64ddc05b813301e505163b0817e82674edc07185c70d5a05fc3b8934315a620a42bc881511c60612079c59b0d8602dc222861b08ea1d8438d873d0e76513c39a806b0912011416088530e4502de342835d017e02dc7ae856f025203cc51f830111222b1c7678e0301ea03dc4ae828715f903ce7ae835d0ade04a404e80b7017e03cc0779363047208dc5a3833f02de25d472c952725d103ce07986bf1eba0d742b78129013a02fc3428145168e0f444ba8a2b27120d1ca558132828b3d741ae856f0252027405b830d02c653ac1d8824b07a200d413d814482c70c34164835d0ade03cc35f80b70d0a06544f4816281e71afc7ae835d0ade04a404e86850cce19949bb80f305ba092c34f83d307a20f7c2f9414582de4ba2079c0f31eba0d742b78129013a02fc5a383d112ea28ac0a294ab25d105167ae835d0ade04a404e8b4710b61a7c05f897501e602dc0c78b710dd503ce33293770cd23d741ae856f0252027405b80bf01de4d8c11b8b4702de0cfc4ba8e5916224ba205bc0f306ba3d742b78129287e03cc25a835d0ade2bbc2cd8f0b0ec228ac246852f0c3602dc2f694b7028a05fa05bc0bf01e612d47ae835d0ade04a45a38975047208dc577859b14563c2c24686850c3607e441480b70b02407c1be82d48b030d742b793630842504a0fcca2b06ba15bc5948f5d02523c2c24685f3028a))) (q (ReplayFast.packedGroup 6 0xfd403b855509b238ec3de87ed0a9e13ea038c08f24060fd400180770aaa051423d84cf020601c424e905b0fb210a49cf8fcd22a5023e03b808f0a4a48140ab8149240e153422f856a82af48141fd840302c648220a4c14509020e940a4905b0852454c26c91b506e60f9a0a4c48100060514047846d21b601dc5ff837d0e22134c3ee920b031a15849044127865e454a047c08f2412481497f905b0806023c90492ff20b6000c08790db240a01745ff8707045a053c093812922a6462c26c938a811f4814001814508f60fec04787d90faa1c2c0b392070292436c5ff905b0852454c8da84d90396056a0a4c46109e9023e902818507f611ec00180770aaa023c82d81070292063424e90db240e11145ff870d0ea61fb42a784fb09a6482c5178156811f481424a8077028a10a48a9887b236a023c15d8176830b0fec23d8003028a0ebc90381670fb2063482d850f079a46d47658185115d063603b8555020e05240c2849c82cf0fec00180770aaa4e7c3858e4d02ce416c5ff91b5033a436a0abc18d23150526001810f2412051427a80770aaa041c208812c80e3000c03b8555099e5364a21884c800701dc00190db0292480c0389209236a06d48c581c90aaa069408481f50ea21c2ca6c905b273e48140b381e280e30524901800321b646d40da918b039201dc0d2855500e2416c01f810503ea1d44385840d00f501c60a492030006436c0da918b037201dc2968f751eee48141fa815708ba129423592072546482c28f84d300e1055e0a49203074201ac00190db036a462c04a81b900aa01dc0a28f751eee03148fa82b305523fac95191db23e6482c025820117c21ee4377842903f1052600190db236a06d48c581c9034a01dc0a4815702c74bfc82d4157a40a155408281f50ea21c2c0ab91db080651ea0abc9a723e9052600190db236a06d48c581c9034a01dc2aa9209021207d43a887550e161f740a4905b12be51ec09691db05c647d20a4d209240a11ec8da80770aaa0694084814507f60522096c44508c2058c24e400380ee06942aa812d2406000c82d91b502ae48244af823981fe2ffc11c870d24161d4c152415782ae462c8da800320b601dc04e80ff034a1554902840317fe1c343a981f513260734905920103170aac8fa4157a36a000c82d803901fe028c03b852d034a15540a2817b07c207043a8874f0d9a1c2c9e18bff015a0fc422288d312c2159a001d1b50006482403b83df028a06942aa920507f611ec0a4c1490852454a0a4c1cb0eae13640ad874c8007481409692030736454c0d280770aaa0f7c20b91b50eae1d3c9e1875126da072c0a2827709b2055c0018e47015a0a2422284b101f20b7c8fa412d87be0514096915303160524151d18b00ee15542068bff0e1a1d4c0c6c3e12369062e0969153034a05148da920507ea062c222844d08964824903842920b618e490585171881062e022814506e20526214905a825b06340a487bd025a48120a4c1a500ee15543a98757236904b61d083f509120f9a03bc145025a0fc403b81492406062c15181a5067a111422e90db008a0dc482d8429240a454c26c83fd015a1c5c389936d0b5e4e2c9058f4d23150ff603b833d0316117486d83df820246d21b8cbff01fe392a19ec07708e6062a16ec87328b90a8e0c58077028a0a8c22e84f485470a8c82d8145236a04b403b92050852454c26c841b241a062c246814909660b7436e833d0bb6174c6f18829133d0cf64db87830d52199459e833d0ba6375c0f78b00867b33fc2e68cfc85bb2afc18b8b8b0f0607bc5ac42a3825a436c03b818b091a0a8c09683f100ee062c24681450966111448c828916190a8e1f890db028a12cc222891905120a2c8fa946b055d0886093890e831705140c5842920b605249019207074601dc09683f1240a120411090db17fe112c1a3870709a61eb4905842f091e07947354221a40e04b403b9205090205249018145031610a482d803f00ca02641f8809b044206940da91b523160414245863903921c1c90587c3091e0794125c2bb01f5088602a82210317454c0c5818d89b248120c5d153240e04b41f892051c9a1ef4964893b2369052603b812d07e2105c82d92050292454c26c818b240e0d1c72690db0f7a043c96481b506e1062e82d920522a6136427f8472829301dc0a2814908b20ff20a4c145025a01dc8da9205082e416c1f89207029207740c681a5036a062c86d920b17fe123c383854b0f5a13f474a8c3a831b077408790db068e134c734920a829304b403b8415236a049c02e918b031a043c0a490db0352116c395418d825a01dc8da9205240e105c82d83f1034a062c905848f1001062e26984f9132501de90484b500ed061622490da80ef482409683f1028a46d40848077085248148a984d908f6023c0e582bb02b61d3419e838502ef44d48fa415ba67208b41f3801102ad01de90491b5021201dc905815b2406017409683f120b6062c0ce90db031a2ffc11c81770e2207943ee8185240e11e4125419d8212051427a844508c2481c23c849d0fb21c2ca3d819c8317416c90491b500ee482c0ad9203025a0fc40d282390316436a11cc10900722ffc384870d27861d4c0568fb707c21114151418b834a416c03b920b241204b41f881b52316072466887510e9e1c2c9a0848b0006) (q (ReplayFast.packedGroup 6 0x4ecc1e284450896436c0268e891c4606941448bd523ea003c7f5837523e5023e032840d020a4d6403840798006446403c92030092482c0f3814500b2123c15691f300ee481c16091f50556027404d918b0376267486d88590896214a03cc05902c601e4043c403240901e60828003223200ec905805909161c249e1807921b606b4055828923ea0b3473740798136062a02cc077240e000c88c814524120044084855d21b601e482d803b011e104424592030e0e1c4402c876b0fba47d409680c51fd60b8c14491f323b608041ba4079a41201dc90380032232481403c9203088e04a40434079a41218f4906841900f1021e22394cc80f300443b890da8023000c88c81ad002101de08190db00f20134043920b000644640a2920509a601dc061844508ba1184904920303c65394a664077810e482c90284d300f2000c88c80772316046c0d280c12406059c90481d50aae128c20c920d0b5a16fc2b58dd680f3021c90580772316040c86d8427028a416c03c9209091a1174902840301a20694a74812681a3134c0019119021e153c90184cd07e62f82043c0870206436c230920308ba4824222800322324814a6687b30fb20632043c087003e4122043ce5d2406040c86d8145018606948da8003223201dc8c5811b17aa1cb40e485fd241205dc0f2815680ef040c86d8077241646d428b84912726480c0689209010e11145558407000644642668049073e0f1490281298f661f64457408780ee482c28b8c7680ef034490484270aae01dc8da81cf021207d43a8874d0fd6075411b808680ef040c86d842701a2482403c855708fa0694744844508c2480c2038129093a01dc3ec412981a2482408491b480f3416c083807881a3040c86d8145091a117406881a50186007c21e40d18206436c094920b08ba12348da843d0ab2000c88c839f075e480c90284cd07ea134c06841298a2e0e52081c003223205140518041236a04040d681030022482c094918b0a2e07842a683ed240613340a091531e2215547a641418a2e261c0c28b9106ae3a843ed4129a36a040c9058003223206b4008811b0392055c0f281770e5a2f540b092030e9e15349a082e48207109c0818003223204040e781ad0ab200440fa81670ea2480c03bd39f00ed040e82d80ff00f3481c001911920b600ec03280792412104403d87070e1a1fb4043c7fb267211f42ab920509a618f412385b30c4e0c2427d862b0d3a14ec1d3899725c501e682d8145091a01e42598003223200ec222845d08b2436c901840d06e206b48da40798006446482d8079094a1164901840d099a05e453540798006446482d803b020601e43839339010e01dc9014087a0b6000c88c803b028a021c906920509a622e2081d05b028a040c0438a55116e0b8c90290db029204a48c541038006446401d9203081a01ec383933900ef2f8490240538006446401d848d240e481420184d3124e01ea008c01112be004482d8189000644640a0811b231648240208371088a112490383af145e482c0c391b4802306240089209028a1dec03b40118146051400882890341004690481030006446402080ab0e2e4e7c0dc920d0312067402981410022051404583f1240a11ec2d683e8837306740c481451ce906760da905b2412104441b4141831248240019119008205041d781d5033a416c1b88837088a0a240da805f03ee0f742cd8424836b0a240518145034347d47f1828a833b48240a08189075e0674222805307ba106403b419da412481408180032232010405687190fba063645791b4828306249048103000644640208145240e112405687170e5a05040c6905b033a0fc4287419d800644640209209240e112408180ad0e321f7423c849d09c63af4902418d88220dc20c4d2092406101c90492030006446471a87170e5a040c2668bd500220be20c3c003223206b42ad8238830b522c4e58b9082c3000c88c81a7023605845ea905b02ce480a0bbc14507da123400191190e7e061c8fa82af059a211a0b3c3af00a6105c46e4161800644640e48cd1241204142dc92030a9a481427e840318b5055e0e480032232046c8a9815720b6041421885b90e7e480c0c484fd0a99055e001817322a6446408d85b124062f54394822d221248120a4c555236a024c243806b000644640a281cf020206b460281f505761d441f6936d03ba454c26f8e728253000c88c85550356049e00191190236121c269853d09fa153490180c197c22f345ea408fa9b2510c58e40038006481203bc63d241901c601f848a8007000c03890db00ee08848a9407782920514001807121b6030430e80770a56023c90183f509b2128c252920908de144c8c581291e2a15aa038c149011e480c1fa807700e248242528127029201dc0389209094a023c90183f5000641bc0ab905b240e03fc2408e9d02b716a46ae4149811e480c1fa8003028a13d486d8149240e112c0ad915320de416c0f48bff06fa1c1c26987ad241630ec8da81e505a9056e0a492070902051400184f521b6023c901844b07ea136471d83470aea1ef482d84fd2592293c9c5918b025215040b081a08293051400184f521b601dc2aa815722a613640a48b07236a056ca61918a82b7290c1f04157811e480c1fa800320de416c5ff870726722f84905898705450526001808f2406) (ReplayFast.packedGroup 6 0x191467586111835004e11e82db00260cac8ef803b946628f41118a228027011c2fa83f10bde16a4026823d05b601cc0438055209e00ec24587070e124ce49a287b100f245441858169060e476488991e10586094c0098d4323c610548f4883123c901e61f8848b0e0e08b449d91e4807700fc01d91e3222610540b491e923ca070c8a84055916a01541128b2f045e2cfa02ac3f1010e16a402a817106160c1c03c81050916093c384870d0e22445c8fb87b10ea61f740e6807d23fa10548fc8d1323f501f61f880a480f30fc4812905920d207fc0e682c304a61d6c3af87630f621d4c3ee807900fa41c4052c55d19a206942a78445157218b424e407d87e210548358d1320d901e6812810920e2105403c906a80ab01f407e8109020204140f890712036036c02a84a5018901f61f8808702d216a403e902f0396057c836407d82d20fc42d4848b0e0e1c2c116807d014a122449d8e9d22b5029624587090f621c1c116923322ba310c0ac84e7166901f611685a907e2093c0328169082a01f48fd923922ba0c140e58c4302b21f14232407da67216a403e40878b5208f48ef9067007a122c3839339244201f6060824680e7011c2fa83f10bde16a411e82db0832106c03991df243e4894910804b0216170c1d090e90f72326c7114073808e17d420c823d05b605b40b5807322a243f48ad8079899a2402039c2db008e17d40b5857102da106c20c85ef0b5208f403c81550e721f0403e808700e622d2043d1e323d2170c8f2407382aa4db40e580470bde013403b936f00e62cbc46189bd048604dc799407d9f563eec2e18fb080f3448c892912906e6170a023c077009a4dbc11e82db23d648a47e288b50656011c03c807d010e458c052816d00e644aa052c23d2452021c8b191eb044a41d4082823d23d6029403d8707045a310c060c4e712010296201923c810f0c2c0b5826e80e716a49b7815302aa05c439b8073262e021c34e891510762f2ca14821f2a3a099c1618252810f16a434680870c222fe2043c6bd25323ccc3b4847f021222c4133407d9f8a26f423b407985b601dc8e04047847a47ac023838b0f4a505c34e868b182a368c63f40479f8a01e40238bad137a0382023c23d23d6011c60a822318fd011e914907502da44ac0b5916302aa4b2408c8067047a47ac0238fc50d16329441d88332852099c1248915179623bc17b86f70aee196425f890080f348a411e91eb00ca00f4082807922c6072c03e8305252248c490a8097057e021c0528bcb18fe184434589cd0c52104406040a58402088c60a86210c5223da043cbad0c52213a03ec07304de47fc5d686df0d16547203cc30b060e47fca1a923080ef173c026c04d00ee2784599407785b608f45bb804d1ea608a47ac936f0d7a4a1445480530f561dfc3c5826b13a6090c1c5829705fe0bb41b081ad06920d5c5378b14809b08f45bb807d04524dbc026807905b63d4c04380770b1e2d1203bc55507e23d4c2c78c351226245c03b4087979e35345994079847a2ddc16d807d009a15541f8822926de30645d789dd13b2345c03bcf530d7a4a1494c8f330f561da43bf82bf08fe12541c58269052e3fc40e68b9b014a0302026c2db047a2ddc03e83f11ea608a49b786bd0e4e014c03b87ab0ed21dfc3c587031832320c5d78e11071609a414b82ff1a3e07bc026407785b608f45bb8f5304524dbc35e87272586163c02987ab0ed21dfc3818b45179e31ec1c58269052e49dc0f78e4e80b3163c4b3405396c630d40a68d16809b00ec1b840498c4e188c5d9404181ca270a001c003236900461a28e3880070164001826d0021000e03b92070082480c1d180110006446402483f1062a4812024c041240648141fa84a2808300440e7800322320104029915300f24bbc9b6875100920aec067804c80930044029915300f2000c88c811900920fc403b92070906073c04c815d020a47d4455905a80f3137c902405380824bfc82d8079231602740ee810500ca01dc90380110906073c04c81450ab2014c1258b9a80f3416c0828003223201940208077240e004424181cf013214045a58741024217dc3a682bb009b07cc1c28e5923e901260208011039e000c88c855902c600ec24593d3262901060019119034a06b408790da802301dc903848500f248040e68077240e02640019119058e0124901804d21b601040808011010e058c060c0650185021e060808720b5030602690db0022000c88c810100f2480416381cd00ee481c04c920500d6100497d920d27861d840da8ea4809b0124901920b028a3dd47bb804d07e20754904848f15ae043c23480c0809b01e490082c7039a01dc903809900064464026905b00ca00ec08280c3a6b2122a026c049240601e490082c7241605147ba8f77240a01ac0269209091e2b5c0878469082e03061ae8257254612ba026c1cd00ee481c04c8145021215748818c050fba06940968eca809308dc03b9207013201e490081cd058e023c82d80032232012402690db0202112ca7792fa809b0fc43b8404980ee481c04c807924020734163808f20b6013408481012412436c8fa9073241a01243d7933912a24812024c077240e0e8c0019119099a01246a183c50b16111417191da809b01dc9038099039a0b1c047905b0746000c88c84cd00924e9c97d872d0f66))))) (q (q (q (ReplayFast.packedGroup 6 0x6a605f897f1e15066e08a84ad0c3a25fa0c6d409057105de01a82f32939058e35e92e70f160b9c17f8b5504462f5a0aac05f00a2107a092c3bf1b2202dc6ac411f98560e72057c3c7015d045e1048ae08163174c2ed8aae814f052c3db88ba80db10fc329856280d74f74a1f404d80da139c5f7806b0c1a0132035c06d09ce2fbc0358db90c0a0132036c06b0b9e01b46f0860d016101b66a886d7120a368430385831a7101ae036854f00d6139c27680a71a5e20a44bd40a780d61814358804c80d701b40358da100da3134035c61900d6173c27984a3094a21dc1e9882906824acc40a89ed01461a7441a883d0e8a4bdc3d588e3137e2c0c68083871dee4c4c1b0817b275632c2036c0a700da096405b88290bae189c6c940a780da173c05380b18b9e502c4c740a78d6220e434385e9102901ae25385cf1aa21cc2033d42720f1009e1e18a94801f14dc34886af0aaa055430784990c46189c316862f004e063438292b7108620b440284e309d20dbc3f393cd0e921f440f68f1b00ce003c0bd833103520ee408b8f010972130c213806b0869003e29b81550c1e12642aa86910c4618b431786af004e1c14402836f10864f3441687d103da3c6c31384e90e92019c95b87e709c606340d2832d001e3c0422b81b1084e0f241d1893709c245d421a84b91d0e01ae37c8523130a1c92007c53702aa183c24c85550d22188c316862f0d5e009c382880506de210c9e6882d0fa207b478d862709d21d2403392b70fce0d9c37e81a5065a029c0548c33001e01ac058811709a245d474391a8822f13841d4865881631abc29b84e90c5e189c348865705d213841e48363063d01ae26282eb0249003e56f933d0ee6003c08f82730675019e22281a5065a402c37a80670aa2124403581a908ae0eec04783c901623a24844406b80d6045c74391ad0c62469a08bd1770c6245ca035c4d9267a469c08b819a80cf11140f081e500d6451c0338937267a06c4007811f015229b2035c1a5034e06a41dc90ff09ea42ea013c155088a1264317862d0aaa188c0b18549201613f40bb81ed03d6009c2a881e103ca3c641dc8efa804f12448008ff3013201ac1d2802682ef15540b18155088a402c24c8f3e82c7055422284990c5e189c29b90091e8a155425683f103da07ac0b1848d1ff240141d2809906a1058e8018fbe82ab188c0aa816302ee18344a04177956e06340bb41558c4613ac4d286af044e19f430686bd0f1614dc34886230e0a0d9c0aa89bf09c633cc574814d13fa1e72113c1630c462502112c14d02cd058e0aa816310520886271897a82ef138c6d4416389d205540b1836709d6188c6708d5f136a35720b1c79b10ae1eac42a833709d6138c2748b6b19b630e46938d3116a22ba43088bdc82ab05dc0b1815482ef089497881770c4e089411087f319d217ac22d8a5684431abc42a88570c261eac5b58ce682ef05dc0b1822682ef1abc2748c3702ee05340ab4155844a0554110822789d23362110c9b50441055611284e30b12089c3cd88570f5605545b58ce2844f0d9c5768ce2844b13ac2718d6c82ab359c0aa8a78844313a43138d20843f373c70a41f98d5e05340e441f5949207d40fc810e83ef05bc58b855083eb07d40fb8b19149a189c52941ff8dca17b43518a5b255907de0fb81de83f3138c52341f79492139452341f5914e29420f9c6b111cd07c609e81e984560bfc1ed87e30f1107560ea80f283c7088c45441df94ea188c53b41d5845607265138a24838714b442f41bb944228742718a1e808714bc02141b98d6e110a0dac0691635062e332818a80e3103403841a183be0d0a0cec7e507390636359887e8317197c4254189860626820c3c611052506162f3951682cf13740b38d6f143505de978816789422dba0b1c1ef16bd058609e838d036e08741dd948282b31a044e0822328e5055e0ab8cdf0b3a4bc46aa415782b2055a0aec16f033d055e0ab8d47126601bc0b082ed105a05743fb816303de2b8c187937d1a8205ec2f284a282c724cc0378cea82c332646ab8933111d05761b0806f08ce30fa0acc59d1aaa35bc53941578c0a354a0aac5ed065105262d486e7137d0516304930682830f3c28241378c1a276a096c12d0c2a08c414b8681257e0bfc0d68cea825b08c430a87788253193c4434121962e05bc08a8e59055e549a087c7c7198e043c5258ad302423302093c8830c9a0532090c7c7198e30a4087845b0bd62d3c0238cc2821f54f464b84e5195d042e115826907ae1d92081ce7f1ffa0fe47f740f393662912070cf33092a2d8206dc52b138d034e09e81b681a30bb428540cf8afe1692061c27d2a4d030644d8bb11836088c64240a596ee3d5a01dc9d70075021e36d8661069101f634287f080f30d849d540778a5e0d7405f80f301dd01ce25389a880ab1abc0a6404d8b9e127a023c60d045635343288e7c8027011c0098077009a18340694047808e004c026807700aa52d44014047809a1a34009804713ad015659d8227178d011e03b804d0d3a004c306941726de0b6c02385ef00e5011e30689cd047a015402340739f8a1bf202ac4e7142e2c9ca5a8b38808f1a7441a880d23be1654023904f02d6479426c9150808f16a423f81071d3a4792009c23d05b6004c8d7936f009a01dc00988b507161e94a0b8a650d3a) (ReplayFast.packedGroup 6 0x32c04888a2819707b402e80950132024c06589b912b607bc0d784c11355032e02e88cd012a02640658edf0e861d2c972850912121a0435e86051361032e02e81ed012a026404988ff129214243fc874b0195017602e80cd139e265427189aa819b037402e893906aa078400481eb0199037602e80091146017404a8093132a03743ca874901df3bdc48e40dd80ba079206bc67d0721032e77b89428123188c44c405d8c4607b402e8009012a024c04b88991262254c78e87950e9223944df405d83c200240f5835500ba02440658623138a033629287cd293d032e311889912f23b7c3a38f1a812307b4048405d83da0174048c62312a501760f08527001207ac1aa861d293e188c44c89c5003707bc3d48ede802303ec13c9526801719fc6ad400983c207b406e800b001206ca005c0110012025404b800b0036025404b80d711f9002e34b800b0012026404b805d06c2024490b84630632085c13f922280bb025404c805d0122467a02ec099012e017414694a92425017604c8091248d002e02e85310012004400580cc802300244708921012a025c008401b9e3a0db446d400b80360024005846300ba124407787a310160e1c1b080cb10d103be04980970eee061a00dc0090016118c02e849112b624e400d83611112032e40088ac8037025404b92ed0671002e00480cb0012025404b801b00ba3d340058095012e4644048c32703e9002e2988095012e1e3c1b3868f0d22464c0f3838305a646448c383070016450a02ec0090196025c02e809101de21a4193921a81df00240488097019a025407786910f1e0042077c94700120244066836701dd033604a809711c2237c47e878f0d2223aa048c0090122033407b88ed0a6e23aa07bc0090122033407b810f0a6e249207bc09101df025404b83390f2606f40498186819b0254049809711fa033449c40918012091c06585370121035e48e821511ad033611383388197024c04b88fd127208a448e405d80ba002434193fb0372146434b851a80bb002402e8463012a0a0c596828501ca08645ae83e501963bd42318095019a16d48c440cd850a086412280950132024c04b90c523460a9c00286e10b4a08e2065d18f0b6a46a202ec009012a024c04b8bc9232e2fdc8ca855700b9024604a8093012e01764a589cf021e23b41138f1c80372384490801191fe184453840098196006c04885970126026404b90e5001200448798ca10841004604c80910126006c06b80090022017487c40cb81ae002400d80910b2e0264049809721ca03e407b83ac8123024400d8bc90126025c74c800901ae1a0c065828d03424d8c34b89f88197024c00d80970022439c00480d700ba438a048c00901ae024478281b90022002406b801b012a024c864805d2185024600480d7295501763708247139e14cc4dc401181ae1522004c0d7003608b4008805d17ce002202ec18f0af90026116857d0036069406580090126025c02e834521ce438418390cd192a42ca02ec9af0322006c06b822d002202dc297820700ba03949f680ef07d609041ea81a880bb064400d80d7045a1a0c52080911e160cfc02e80cc812302440c8831d002214bc22c848d1eba066c186805b25f22ca4a904011816e081c04880990126025c515910b21ca165c1dd827b04f2063c008890721e64a8487c86e113f625bc4f186051e4215cc2ec89e6845b006c04c8093045a08dc19390ee846f035c11b422d81ae08b411bc3b708820ed4a90422d8036024c11b80d706ba026404b90e50b2e0d1487981c5045a1b8428890f8846f08dc00d80d70132024c2a489d121f108de06b94a30881035e00d835d0a52535c11b80b7049208dc05b8623012a025c4ea893101ae26fa124c099012e08e64f1942f13f508de294801b06ba025404980970496092411c90bf208e430c11b82688473092c11c8249812a025c4b989cf021e54f430786af1e3a19fc65a4247928e26ac1b38924845b233404a8099137225f44ca867f1daa4b94421860913f50796771891c803702fc00d81e5139e09244be41e5803602fc12b824703c9006e11680bf0a52095c12c8529017202fc04a8099012e006c125826704da46b48ca91a505a23c144cc80f7095109b604a8097093225f44918f1d0f2e215c3f9897084cf02fc133849904d325f41b3892284cf025404b9195053a467212ccbf70b223cc2125c095012e24fc490860f14e223fa00dc5290122006c51b8177098e5482116c24b04ae065405f82370459092e1258257938a188c4e7424b817e08b41238249812a026404989b913563c0477785e4848f02640498f010c461f2c97287d2847308b40ca8237812a026404980971e021f2c9e682371262254c78e89fa846f02640498f010f961fbc9e6860f012a025c3118601289224e2116c97d03cb188c4bc40dd845a03741ae81e4837352aca5692e881bb026404980970d721adc45280dd1d3206e475440dd914a380c35b86b9017e08dc008828701ba03e42164237914a4dfc04c80971dce3e5441783651f3908b637280990126025c11688a527f63a647ca931b06ca15a2116c91103ca35bc1ab822c845f024c04b81870c224a0a116c093012e218c43482299dc6089e3c981bd030d07b697881e0837352b40dc41eba65a22920f2c7cd17bd07864ff862313e906c6079941103e9)) (q (ReplayFast.packedGroup 6 0x23d2035c4cd2555006e00c8087003601ac0828f2880d7014c04f80190d0a1a0c7d78f5104c200f40358eb88037006400d84591f69006e00c801b016723647da401b8d0a18d402980190da61a0c36782b9016623ec2a78f511d363b144cd801b04622862059c0191f6a1b4434286d3075e4e140e2409f80a600647a880191cc600647d780b30032027c20a8fc2813f027c05980191f520e8401e83f10b5203f4383933909120fa207ec3f10032122c79440b38032398c037801908063eba04fc0191f861a1434185ee80c300647e1405380c2014a038c01904be398a035c5a90b91014e02980870846010400c86850cbe196c36986c70d0617bc03580710656047c2e2407182a605c4342865f0cb63b242e2406b80820064038806b1dd101c6038809b80323b12038c6830d0a01042f785a900323ba400c8fa906161a1411e828900323ca47b880710e0e1c249a293c3270e3a947c4930b1d35021e00c8e6280d71a140b4806a80a701bc3cf805280c3017c00c86850da61b3c11e80331d460f8c234818c80833e7c00cc087003201bc3428683008217c40308e7f11563fbc1fa8ffc80830104a80408780321e7c00c806f010e100c7fe40878032104c03740538206014c2078e7080a70fdc2028e6c808300643cf402b87ea01ba00cc0410032027c015809b25aa4a6a020c053022a0c8c79680870da61b1c1cb83131dda072c02083f10d0a06842d4815f1f95021e043805300821a140d040878cbe196c2e2405990ce0992029c6d10d8e05bc02982cb0c96010402982cb1cb21a0c2e383f10da21a14369865d0d8e1b3c89a82e100261bb407e8289028606d40ef894d00be02cc9c681e5060a021c026805883cb3a7c7e88e6712b23f220dacf1f1eae395c7b38e8f06160c140328bff1dc23d6c38581cb03c9016634286830cf22b2435e80590f16320c3ce8ccc80a701040298e5907e21a1434182db051244d42f782e10dda16a407e84ab0dea095c0ef81b51ca6396c73d8e771cbe073c034847d057a247a0dac68527ba085c0da8f851f36085475842179f023e5c755821584060af410b8bfe836b3d1c23e8be52a7a06d47458919089e08920dac065039e06d410a88371d260af474b41b5834a04f49d88ebf1d8227ac0da870684af014c16d82e109561bd43769135051239641f882571e3e395c7b48f671d1e156c48c883717ca54f4226844f01a5095e02982e10956050a029c0410b8e013416686830da61984164834919aa1a1433c83bf00a64a643208a0f00b208ac60f80dc82871a1434182dd062e050c11588671bc5094e0268a12822b1a0c1254041809a0104341898a8083045402082530d0a1a0ca8085c880830134020411582220454212425386463f62128ccd70c46334a112c837123211340694041962e05bc32f865b01f60104112423184625372125c04d131502963428683047a0292112c6830af1077e3428b248387188455d415b90e238820abcb771d75023e1b38ace80df077c0478d6f00de056c0ab81c3044a2f920e1c15b03862d9c61c41c38386055a0adc15b011e179c22d88b282b7056c6a48b671a59070e03782248337176c560408f809a023a0c1c0070dd222440e1818305c6066a124c35d1269091e16d91de848b08aca8f8820847316d492942378bda4fca117c9451bcd08b60268578845308a4113c22719e208b42f5845b14b108b611683270b2508b61168cf70d5e30b45ab8cdb0bc608bc1138b7319e108be4108cee845b18146794229809a33d2113c62119e5078e30881e28353417c3c381a884331db445585a6842f4c8412940078a56001c03e408f9ac6188c6af40098012023a10ac0091735081e0048c0483db00241e441eb801222f20f2c0090c6d078600486ee8373002437941af801224ba0d4c14d0456547a0d0d2f10bdd066e30d800710c1061e34085e3093638da089c11325fe12c428188d482cf29740f78a9c828f35bc54f41339bf221ac68640f989e232a2013c22b004d02ee05d81331c1603e46a28ad3154904ce6d684e71ba502ee05d8e0081f336b42728dd2817731cc5d0814d0c9a19445d0822b017503de308886a81df0e4c16d408b81160444914408ba4ae140c287808b009e44cc92891ef099a0fd40b38c39044608ac5ee93bf02ad03764df822b1c4d03365148b44819731545bd80cb15a62a0a065cda52a1a053204ccb1f0c462c8a04bc52d0dd2516c0a384ba812b02fc92e4077827201da049c68129120c3a048c681111d017633f86bc8037313c56880a9179d002e5c882cf050e318c0178ecf0641002602681ed001221b40f6800903c235bc4a5894309c6251a004c0090016024402e801b11d90176048800b00ba218a048c00903c2024c04b81870efa1d2476f80990196024404a40cb83c2088c04a4099917e35bc42e40918d02024c04b8090812b2f946b780f28013002c0048093012e223444a867f1126222c111809184a21944117405d9ade0782005c05d0012025404c8093001626e445189951daa1fe43a580ee8017032c005809100ba54f44d680950132024c76a87f90e963bdc5f2400b80ba233402e800b0c46025404c89b10a1a268a005d2e50016188c09989d480171fe43cb92e503c21b9400481eb03da025404b862312a63c744988355161e25e4005898c8123002404840cb8012) (q (ReplayFast.packedGroup 6 0x163c11981eb0a92489c772907a811b1834043c5db00b24d9200fc5db0215007605d81f9003300fc046801d1ade28c400e8087007e006416c86b91ade1a5c11b80bb00de023c00f809109ca32a2047c087003202dc44b801d003200fc05d86af0d2e1b9429686810d46171c0704087810e00760468c81011e007404f809b00dd027e01f8ad31539026e00c80b7003a35ec05d86af0d022e5c2f1881c803b02ec04d806f003202dc25687750d5e1a0401f809f064e29ec0dd860f0039027e05d803f013e179c311871e813f496c2f18b7b09ca2e2204dc03f15a6026c541408f98022fac2718bf4811b0234047861101761abc00c8b990446190c65b835705da014a047c08f00de00fc56980cb153a026e2718a90811f023c2f18b9709d22e22047c0bb0d5e1a04078808f01761abc144838500320b6c91883670366027a047c0bb0d5e0a2401f85c70bda179c037808f01360d9c04fc10f030e2d3204dc1b30031023e3d3849b0c4e37d2046c03f1ade02ec043808d0bce189c550408d84e200fa043c147007d014e1118681169100762f18f328037125c037401981761abc0268053161600640438b9f1b56006c09e80d3071a37fc0ac83bb043a302464585788033007402680191ade31c2043c053009a18147034053803a35bc00c401d803a007e3028aa2803b2a0c02980f30032023454f804d1316007451881ff00de1b94504813d01a64aac1de8086803b28240478a7b01520a240a58a3b0002124c06380c901ca039c551801d003e0a0421d8fc6811f282400c804d1316023454f82891476052c30c852b0c2203cc34086e50136023c79385c70abe038204dc04d003225ac4c5408f802a08740a886ad01de3b1a046c0bb0d5e1624020c04101e5021e0fa806114f5010602081c881030f0403740718bda09c200cc0bb01020064029807119222b6c0078cf8803302040388019159a309c630800f01750066038808100322b5405d897715f5006604380bb03de1a04357808d01360064047409b81f232f200cc60506ce08fc04d8c870031026e2e78e06811b07bc04686030c0a32ec5af82e706ce189c11f8785027a08746e694191b4d023634086af10d5021e0f786810c1a02ec65f808f029a2d32040c07100a634145f2810f010237cc05d8b53172d020605d86271bea013454e86991bf20c9c662407180e22c2431180ba80e302ec03880531a1501c605d8ea701021a04026807101761abc0298087011a026c1b0809f1c0e1814099409f802a0bb41e5827b273a522c30d88cf06aa1ae434b80d106360624a0c8f870aca04d41d9409b83de1abc1c494d10f42181493c953e811b07bc1c587a303e6301a043c0bb0d5e021c601814d1655021e0f7868101761abc17680870c1a2b3c1b0939d2916188c7038aa30d2e0c9c18d40878d0237f40f987a3051d02060298c2f17ca07bc05d86af137e18146758be50a9251f47a2407181761abc029807117ca30bc07b867f18a901c602986af0d02021c0388081011a341468385ed00de061c5ad408d8d5e03dc3138bdb1be5021e68680f71bf1020630886810f921e8c02980810716116c0b3408180a6341c1138161071a034c10e83bb03463372038c053029a04b45ad4061802a036a02cc22b07ad014e978803f809a00fa020c14d153d00fe05d86231c0d006e5858c711b5604f40938b9e803304f46d540158036006436886d3014e005436386830535006600c801b0da21a1432f865b0d8e1a0c020816d002a15b401f85ef0b8a050c0068956807f006c02086d10d8e05b400a856d0d0a1a0c03083170bb6016200ac019002a006c36886850da61b1c34186cf083654042e48ffd1e0624b409540198036014c00d865f002a01c432d86830d0a0064367841b0bde1714006803f0da21b4c3db847505720e6418580a480e300643428683010e1b4c00d80710f6e006436786850cbe196c2de800d06163d5c15c803a80e3006c029c16b008100fe00a801b00321a1434184192a02021a00ac01b00321b4c367803f1216005201fcccf0035005600d87710036010401f816d00de013436886d30d06071404d809f1e3e3a3c0d68981002900fe02680410036006436886850da61a0c367808d0112232415c8a1302ae006c0b6814a8037014c00d80190d0a1a0c05785a901fa00fc7318f891ee228e444093450e0e02041f890850bea3f0a01fc0fd0d9e0064369868500a602cc11e85dd003a0ad401993dd015e16a400d86831f72398c7c48f71147201c47e185f507e200fc7d48faf11b224a47da80bf266e053c3e08ec50e2235da01fc03f07e216a403d8707268a4e1a07ec01b00321a1407e823d04164c2c1448ea300be3ee47318e9b1f521134204891881fb02bc029865f0cb6170400c8f5100a63dc4731801b14721a0c05785a90d0a17d41f8824e816700647318f5104b63dc204fc6850d06027a057c0190d0a1a0c057405380321a143418053015f17bc043c5c91f85014e04385a9003600647dc8e63020e3ebc1ff80531d363e7c182830b1f4a3ba416381d703da05f40598fa880a700647e18fb900a63d4434286d30d061b3c05182b9013f01345bb405380321a143418053129a045c11e8fa9006e3a6c14480ae810f006400d863d1f71014e02f894c80370064731809f0036014c00c8f511f5209842c586850d06) (ReplayFast.packedGroup 6 0x22c978824b0dd2041410e801d0082186c64f822c820b094c3ce829f02bd022e125826d25e203340e58139025e085419192f10dd205e404585f5020a1b644a781130ad90416374839d020a1db445586d5280504be125826d0272073c0b981790ee2267404e812f1d0e07741a993f50209073e191826c8117022c0bc40cd819a07aa0d3c24b039e069c125932d0cc604e42e893eb013109b6978824b04a5069e12586e904da069c59b8e88834f092c99686f125e2069a136c24b265a198c3b886f1039e17440d3c723034e02620e7d2f104a506860e781a104460222125c5f925e2092a134c6230305086e10d81710a6605f203fc3f100fd01ee1f8807a80df0fec0374267880601ba132c40500dd093e200806e8493126c037423b882201ba112c4e900dd0796277806e8397178c03741bb89fa154a0dac4fd0995006628e8018835f147c00c419d8a4200620ccc4370031065e21c8018832b151400c41938a8e00620c6c515003106060ca801882d7131c00c41438992006209dc529003104ae2978248824b0bb409240438c32010a039c35700e504a62ea8274824b3f7409441058dd20672065c2f1019503be2c4823a81271764037407385ea21ba026c1930031001e039822500e6013400c80070396050c049812d042e042c375852701de02ec1b3816a812701cc0858073025a013400c85250c0606d4049816b05da085c077836127560f2c0cb827905fa23440cc83d90b9503be0dd813b25be1f844df824f28020bfc06ec3bb043a03ba049c9bf0286001c0e5836703ca01cc09681bb1236215c0d7869109ca4bac68d806e80e7024c0c681bb00e607944df812b01a608741dd812501ba03be645822c812701cc4df812b04460492039c073137e050c00381cb02d60d9c0824073800e013400c89bf0396089c049404d80e6013411289bf044e050c00381cb037601340c680ef06ce05ac1768181049e0564092418186c24df40bd86e103b503be00381cb037619fc1138243031901360dd804d025a03bc10b413b800e4bd40e540ef835e08b441480f6809b01340b582ed06aa06ec33f8143044e26fc07892e5035e14e4a5d95230a0d01360dd867f000e072c0a1822706ce01340f2813b0a5a03bc42186bd279a1e2c35d89be81df050c00381cb06ce04b45d189be809b06ec0a1800703960d9c0c080ef137d0076026801c84bf013457f425b809a4d82020c04d00810946026825084b301344e440dd809a037204cc04d0131033602680cc82c701340b14257809a2862127c04d14d108fe02689de80c701340314237809a25b2119c04d159104ee026813a846301342284227809a50f2112c04d1ab1086e0269534842f01341df4215809a2282109c04d1401083e0268d9e83ff01346b641f9809a313a0f6c04d19d907ae0268ac283cb013458f41df809a30d20e7c04d18b9072e0268d18837701346e241b5809a27da0d7c04d1bd906b60268ba8834701345de41a1809a2fc20c6c04d184106260268c24830f013468e4183809a36520bfc04d19ad05f60268df082e3013470f416d809a37220b5c04d19a505a60268ca282cf01346564161809a323a0afc04d15b1055e0268b5482a701345914147809a2e4a0a1c04d1c6504ce0268ad0822f01345b14115809a2c12044c04d1709008e0268af6800f01346e2804d022a045c70d80070046334c0998b1f1c6619fc34492df0111045e0268117026704540058072800f01340968007077d045e58f802319a6045c719412d809a3642011c04d13160de408a83590646008c039412b809a371458f943d071901de37e884325be4f3403b4117801e37b208ac04d137e308408b811519a504960268bb8823f013410d88070081045e026835306f2092c1918e090d3215e207dd2db01f504560f18bb8821701340924105809a2b240928466820701346108623184903f602689b3191d033e30c83d1019d03e6481801881b7070c0ad40af8d720bb40474097889a0002044d313137d01f61bc83530045007632a8ad0801714b437485f9003a186c03e80b7112202bc06d8097011203e4296801d00fa19ac30d85a5016e036c2fc80af0dd2224404b808903060d6c44e83ab071e0ac41bd800b25ae06fa06dc01d016e186c97880db193e21042bc40db803a14b403e85f901b61edc07cc2a902fd0076978801d0bf20e644c540918122090207bc4e500dd03c6340884281df04f43c840958c3a14ac04a40e79512107c03740db86ba3f7a06ccd691a0501de3ce9411043a01da06acb19045d005600a83ee81a3005450840cb802a2142064c0150425031e00a8818817b005406a40bb802a271a059c015147d02be00a80d881530054a3740a7802a0c02052c01505ad027e00a8b6c8137005414a4095802a4b32048c015041d023e00a8676808338ac3118e26807f073c103401d802a14b437483590c3a018404a8301017e15f438080bd1c0609044654019807e4bc400c803f003a34146b78a5c803b0074037803f003213bc113401d807e0074576803f003233e4113804109c63412020c03f25e2006458c93bb1a11007605d8019007e00749788327136e189c684401d81761abc020401999ca007401f8d79007e007400c80bb0d5e184c3578d6f064e053430683850f46208c1c583870c7e04241b4836b0dc2189c31681af0006)))) (q (q (ReplayFast.packedGroup 6 0x1600280cf000e007412c4007844e001c14481a10026059c3408005018e177a003c0070d62008c00e800b0d0200140638727037a00b4066822329f649ca016c151044603ba011c2890026002c34080c70086058a00ec005004608b400e80130016031c067815f02ce055c069812704660eec0208151043a322a011c227000a008c03e8f65064609ac06287fc8047001400e802c80271a0406386b505ce004c35e878b05f6002c002801d04bd004e063800b0d6a0b9c0a9801309c621e408a40138046003c107400b800a004c0058132802b031c955823e80270014063804d002a004c04d8227003a018c11182ff0f16017412d4063811203dc0a3404d800e188c0c481a303c605fa016cdcb018e058a008c6810d7a1e2c3ce80a0800b031c002825b002203f433f80070d621af43c580990c464c4c0bf4011800e1ac400280110c46040c0458160800b031c0028079030e05b40c1867f005a0624003822704860d84026817f06ae0bb4031404d805a062405681a2805b00440bf8161255604e4454821d06ba00b4119867f1ab64b944f787cf042607140df80a3017205ec53880072a5a013403b80410c360ec42d283bb0bfe115203bc19b034500166e58005018e030c03b80fc8187001c00280c3015a188c0c440ad800e0a4407e4005800a0942050c1cd0e4e06f40a89285052e04fc15f8101015a0ddc3cc871280ef1ad403b40058142001206fc1350369037630d86710286005c78940d98bba082444240cfa5e200460088227008201e433d8809000e15cc07e905f0345004607e80110132089c12d80c7071a037406940c78c0a001a045c1a301160562062c6110d02089c39381bd000e2e74061c6230345022e045816c816b40ac89f8265227101ce87891a1035644ba029c05324a608ec83b405380de099c83c404382be04f40b3402d8a5e04b4029813b0d66372c42192e5008601cc0298dcb00861b54002813b02ce08a40b68367005901ce432800680a704ec3598dcb0d7a1eac36a80050a5e05a40f6880b030500b638286490059010e296821b027500b694980068027004c0c08005002206cc05080c50daa1b2405a401386ae004400281b3253a028406286c905da54c406182a111a500161ab82ed00264b3c135834b06c25354002825b0cfe1acc04d82430d66184439381bd019d004e0bd8053005a00440398012805b06440c7817b04b619fc00286b3002200b400983570d72031c0918c0b0dd6042c0ed94970a62109c021803501860bf42b540cf83be2e7408b40c782f6014e00886b90366031c003800504b612f433f809b06ae21f40f6805303f1004e0098014818b038c0c79352816b02d42b3401380260284008861e80271ae40638012816b253c0dd40a18d92004408f409b8022040a039d303019d018e1a5834902f60604135842a80a70bb433f86b30c22090c0298361069605ec0ed86e1034500160c08004805b1ae401680c70365001635c813b000a028406f80e901d603b40168105018e0d7a002c01106ae001433886730cca026a002c13b000a067400881130459001600a80630d72031c1ab813b0022001400c8be90382163403992cf025e0bcc0728197018901ce1ab88f925ba065c1568310800b0054031813b00220d5c33a816b259e20fca98843d174e4b7402081c1000a1692031c357027600440ca8019020a19d40cc92cf11f20702009c011002500560d98011800e03f4039806306c200540c0817b0266002c0088ddf030d004603180110082181c00a836103021acc233407380220104303806306c200540c086b30266002c23380d880c70bb41e5826b04f200440208133001600540c082170462001c0c7817b005a19f443e85730cfa3c5c213826905fa071a00ad3ab0afa018c0088041000e15cc29880b5002a19d41a7826b01f2206c12d87f710ca09a200ac13301f6004402080070ae6085c05a801500e603f413580f90fde1acc07840fb8a5a0d5c2c6401586ae005411640638afa04cc29683570382102c09c80630146004411b80b500820bb41a7800704d615cc07c881710361f843e8912711e207fa07cc14504d1018e0998381001600b4008806306fe0a842b540b5826614b41ab81c10266002c016852d06ae02e405a80f9032a05c40c980fa82e304cc296800b005a02e407c8195016a193a07cc0f9003205ac0bb413382e201e631180068023001c31180070d62004405b810b04d203f4340882d0fee01e40bd927d098205f203cc10b000e04cc35880fd0d021af43d5818700f20e1a097c357259e0d340f38f78802304cc01683570d72060409d812f13121bac0c98195038202d4008413382660604a6a41339eca535405b8007021604cc134417182e2054e0b684e302f904ce135817b085504be09d818106ae041407c8019014219c41da861b02ee2d1c12685a482270d5c0c08675259e12dc2294105830204ec0d740ef835a138c0a3409581de185a045c161027a054a00ec24b25e2094c04586e9166e4bc400e824b004604e4191829f02e605e47438e891769007612592f104a61ba414f824b01164bc43748253166e007404a8323049604e40b98a8d1d0e267204ac24b01164bc406686e9166e007412b813315ce057c1118542803b4bc407e801d25e2092c0d38095027a2b9c307867f0d12054a00ec13d25be) (q (ReplayFast.packedGroup 6 0x1c3138023174a138c117402396ea3d7403087f48037010416d912880170104002804d00462c6400d800b227e01b4894910d006e05bc2a8913d0ab2014202bc2710009008e005913f00da44a401b91390b56176c712401b80822c5c894400b800a09c400d913f001e002c89e8537225200dc02b85db0045015e02b80048017010400586f505c244a200dc0050082003c00d8a5b27e644a402d81f72279016e89f804d00be44a401b93910bb637542e9805a80bf001402b800e80b7035400240518bb6384a026c005001e013489f913904ce40ac02883271681015e19381c880a344dc0159138809b093c89c4037809a109401b404d800a00dc0078111083a0c9c1024037808202d410c861b05b500d601b803500ba181457a4035806a012e025953c806f00d4a9e8037009723140024037800a012c01a953d13661a04357805d006e2bcc03881cb1e65012e01e89b2808b27c4002403d810e013201cc05d15e500de02e8abc806b00144d986af001e0c9c01a8361039200dc02082290d0205341218467150e28b430780b714f100d6002800f064e26cc01a803780ba281201ac041000a0c9c34b82290d5e072443a814d006a2a1c2f68a810d4625dc36486bf0d9a07d4177834b02523e1c0c0814101bd00d634081cb002a053471b8a79150e02dc516401b800a0c9c00740198c1a18fca88882280270174565400f800a006c00985ed0bd6003c8f68035003200be11580da8033001400d8013003217ac0a48c888033003c8f68035003208ac4d94019800a006c00980178bda17ac06d4013800a496c009845b0391004e020800f23da098412e922520f23b94001400f800a006c4db80050036004c92d85ed27ba003c7e9801703ba279434b801924b22de40aa818d0121006600c84d324a500661179225250e08e40014017800a006c009925b0bda00148b38fd30d2e005c0ba80910482082454c4017800a1a5c01993dd043a003c0bd809d00363f4c07981650cea0bb419a80a5015207d401b805720f244bc40f90f101fe04640eb928b00f5004e002800f013a006c7e985c70d561a5c22d92ad039201e453380b100261b240c581d301ba0bbc047400f800a003c22d80410c76001400b801b136e006490c9291000600bc01ac005003601b44db8048805f01040338b43244900660208289002e47b400d800f2342080400c8035000601a40339225010a106489a802f249a494c166804b074249240dc876f0ecd00d60028017003626dc01a4019800a005c00d89b70032000c01ac0310d4e1b24366804104a900c634b80048033006c007806d002e47b48d08d0f0e0e006483c8085083200bc926925300960e843138844803300f403f4017800a006c2f692b900664f7411e801702ee00d40fe820b243200640208005003617b495c93dd0066005c01a8209000601a4105921903fa08f40bb8289001e46840428419249a494c1d0802f006206e40f0876f0f721d9c5f0924924b243ac6b7800a8063011487882a9244900be08e811b22ce10a4897401980820a2400d91a120f248940b782a9033e43c492480ff00721d9c9af807a802f006c00791a10106017c02b805b20f249348788073225e03fc2dc400f800a006c07981c9001e006403c828906aa005c2f6802f045647b4106824100a200dc02b805b20f243c403980ff01561e0403d402f956600863138aae802f00bc00c801724b6003c0e48355069e4a44001825d244a42448f64017a4b600840e4801b0ce601e400b80b08033003c17680050d2a006c2f586a50d962c648d0801300f2003c196939d003219c42de831322ce04740e88fe527a100be002800f00360bd40178695163217ac352807900261b2c9ce8143003300640ce8491042100be002800f05ea00c4017801b1fa61a5c03e80130286023c2c385ed0d51003e8d081f5001e489402080050d2e0bc47e9816f033e492418d80cb15d60ccc09882cb24321614064400f80fa004c020807d00f207d48e28089140e28540078367244a0574924400f8082280c0078a5e81130d7409d871c8037494c127826720f200ac92d924d1cf24892009c01b002501f64b5800480f3010431d40778082091a036cb87172a01b42718baa80db00146b781c880c7018c036953d17ca1a0403c8d8700ee00545d5407980ee010468a80b71826111403c81a50d021af412187ab071654ac00840798c22183c60980b71b0d01b6a9e8be51c26020404982351529018e5f28b1300ba04f403183251c2602040db4063827a018c0db8079077608740364079871a01de3588e1c80db00140c2946d1c39018e3028e1c80bb01040028063045201b403b8d6f064e54f40f7805d1e5e05341128ad3136e36f43138db680bb001402082291ade54f40f78225000a0c9c56989b716fe2e04313805c80ef2a3c3118a8a802b072c307801480db03cc0208005045235bc193953d03de0e2c3d58f2f01ae31645698c6e80c70014629806d00c654f2036c0410d0208a414787a303e63672031cd6f15010176020822918be2e1c02c93e4809b188c5c14043810207a2020d2f1000900b631186fe8047188c707401b8036308c556401b8a72006a00ec4d9045d006e29a8a92802b006c799401396f24962005c0f525e5001600280fc800f1c9c37e88110fc201b2002c013000a002c021801d0029) (ReplayFast.packedGroup 6 0x94000864d035216da000c00d0036009400b8001034a00a40058681002a003c11e802f0026030460d91af0c22004412140138c46000c558400f82723d740018a7c801b006c01280010052002c340801502b200741ae800f1b1a0034009861d017e03d40498074801f188c6c4800f0256332a00ecc1b0c46305a00dc029029a009200bc0010052009400b801b0c4636e200dc02900aa009200bcdbd0c1a021c24a82490095004e00e80d0801f0074059400d803a029a000c001001e0092000c003000200a4340802514fa006c5594001800200340018a0c8003003401c81e5000600e4014813d00160004553400d803a003401480250b32125400b860d0025005e11580210b8e0204412400d8042171c014802504560034a9e82490119003e014801700aa003a00bc029045600842e3800c8017009400e802100621834013805f005a00a400b8081006600ec05e806b001500ee010803100be005c0408033005a00a4033813d024d005e00e8029006208ac01085c70c1a009c02f802d08661654409878b002e00cc00580bd28fe019a00bc0290062009c30680210b8e08ac2ca88130f16005c11582ff02723d74001808a802f0074018860d0042171c014822b0b2a204c3c5877f0866009c222805f005e08f417f813d0076005c05e80508077017c14b91af03ca07ea013c0310042171c02f8027010200a44158024804f00842e3805f005a00a40198025004e016a018c003009900b60018031005a070a018c0230c4e17ea00ec01d004100b60148047004900ae01980208047008c0104029800603ca012c00303910086001805700422ab454784e3153500863118a8b15522a5a003c07100c1000e0038002803b01cc0014013801e004c01e803880371abc00a400180ba052c00e800301260264017809b039203cc00d896901a64aac0fa812706aa01040928a7d0002043404b401d800601740a5809b1d8e00740e480f3003625a41c680d303aa025455980830041006e07980710a5602ec04281f50362006c97b88db156500760a5823d0076444a00cc0f3051200640e4814b005e3b1c0ac401b808a010a00cc02d2865003e02e8af8801b020454a40038006003403c8033005e00aa006c025000600c400d802308e2171c03186af156e1bf402480db13664b7c12240038006026403b4003804a01bc03e800d000601ec00793cb0159003e00c800d001e014c03f82cd004a018c0378003011202aa00cd221001a000c012806f00f60224913400f80f60094018801b0836003c0128031003601bc00c86bf00fa0034001802903162a6404f80af007e4f2c92a801d22d100fe20c80230aae2f94a9e810f007e1334035808f026e013c542814e807f02249254029804a00c400d841900de0034001806900fa26ec0148be52a7a023c266813d2496470c9278487058a042401f408fa26244b4044c4d30b6a08ba03dc07d001a27ca029c05300ef0094037807d001a02c4056405380fa024c2a8806301ce0eec02986270062006c012802300de01f411780771c1a138c6db407780c601b602a89b280a700c400d8025004601bc03e80630d5e2e3402981d9045d014e03e802500de0034001806300a614dc27193cb1701014e3138ba4804b00c400c807d004a00aa014c55d0aae471a012c09100da014a006c00d004a024c04c87d6804b0034012803100321b34364801b01720362012c03100364a44014807a801b00c400c801b0d921b34047800d252200cc0158093013202240128052801b023c15b82b5001a024c04c8025250e003c01980a280db026404e4063814a01dc0318099012601bc036802300fa154405a8c891c4a3864306814d010e155c7ea40b580fa01b405a804717ca31b42718c5e816b01f403180230169018e03e806300ee0244124800e80ef01dc03c807b806600aa03bc02b00f6171c03b8c8900da008c712860d1f42208203dc07700f6386411784e31b8501de05280b1252200c400c802b0d9a1b2401180d900ed02e6011802a816b384c6f284e31b7902c600185b5244101de11e80c100ed02b61178221043d01be0198078805702b403792210056487a037d2ff00dd02a6054822f0c4224f2056d22104ce419a04ec1110eda1dc404e40ab8dc24912037c8ab001e01bc91040a981ee0894a9e40a58062006a051c23b00de41da050c681002901060208120800b0384002409d80822cc204dc04114b502660208b16812701040b7409180822b92047c0411219022e02088c681130104772408597820012041cb19000901fe0208e5880f71aac00240798f1a0012039c6a1000901c6372800480cf010456e405f808208a202dc04119d101460208ac4809b010453040378082298a01ac5e7000900ce2f58004805f010416d40238bda001200dc6a9000900663538004802f01045e9400b8082324a003c327000900068948005000e003c000902b064e136a000c00700360aa4000804d12aa03fc03d8041000a013400585ed000e00cc2f592872236006c14c911f04060aa40008b1705121c1c384876b27860dd440789912275001e88a80070046002c2e38ed3002e08ac00c8c5e802f001402680170015008e002804d001617ac2f6802f1365001e002804d001617ac2f6806d000e189c5d64007800a013400580351366006c2f5800f0d42171c7688ed30c1a))) (q (ReplayFast.packedGroup 2 0x157423f800903e2081a002c001005200b401580250006007c0ad400380460006001800d0002008401a8029005a00dc55a8005001e29fc00380b703ea13dc319400f805a00040108035156a1abc01480a1004900160168ab50d5e00a401085c70d0228d430880190a5a0012006c001004200d405440018052) (q (ReplayFast.packedGroup 1 0xac0018005005a0094036815a800b00b40018e25000a009400180290456370c00580650042171c3068059010e1d943d1810704c60e1c1c582c5039a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37358 : (runProg 6 (evenMask 217) (s37358,get4 s37358 0) p37358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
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
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h99 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37358 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z6653,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4732 u127 127),(R Z7588 u28 28),(R u1 Z817 1)⟩,⟨(R u44 Z1826 44),Z5285,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2744,(R Z5827 u127 127),Z2744,Z2744⟩⟩,⟨⟨(R Z166 u12 12),(R Z4030 u12 12),Z6858,(R Z166 u12 12)⟩,⟨(R Z1072 u117 117),(R (R (R Z4859 u12 12) u106 106) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6024,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4264 u90 90),Z7054,(R u7 Z336 7)⟩,⟨(R u91 Z1368 91),(R Z5024 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2310,(R (R Z5621 u107 107) u117 117),Z2310,Z2310⟩,⟨Z3333,Z6224,Z3333,Z3333⟩⟩,⟨⟨Z609,(R (R Z4554 u106 106) u107 107),(R Z7298 u80 80),Z609⟩,⟨(R u91 Z1591 91),(R (R Z5152 u84 84) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2542 121),Z5732,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z6430,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R Z6733 u80 80),(R u65 Z24 65)⟩,⟨Z868,(R (R Z4761 u12 12) u84 84),(R (R (R Z7690 u24 24) u28 28) u99 99),Z868⟩,⟨(R Z1867 u99 99),(R Z5308 u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 (R u55 Z2826 55) 56),(R Z5853 u117 117),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,(R Z6891 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z4878 u12 12),Z1107,Z1107⟩,⟨Z2058,(R Z5538 u117 117),Z2058,Z2058⟩,⟨Z3115,(R Z6064 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z402 1),Z4371,(R Z7119 u24 24),(R u1 Z402 1)⟩,⟨(R u91 Z1393 91),(R (R Z5053 u117 117) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2346,Z5658,Z2346,Z2346⟩,⟨Z3386,(R Z6296 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z650,(R (R Z4606 u107 107) u117 117),(R Z7357 u28 28),Z650⟩,⟨(R u1 Z1663 1),(R (R Z5171 u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2608,Z2608⟩,⟨Z3614,(R (R Z6495 u24 24) u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z6767,(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4795 u12 12) u90 90) u117 117),(R Z7721 u24 24),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5359 u90 90) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2935 57),Z5906,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z294,(R Z4166 u84 84),(R Z6922 u28 28),Z294⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z4916 u84 84),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u57 Z2095 57),Z5566,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z6122,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4430 u106 106),(R Z7173 u80 80),(R Z462 u12 12)⟩,⟨Z1481,(R (R Z5083 u84 84) u90 90),Z1481,Z1481⟩,⟨Z2426,Z5681,Z2426,Z2426⟩,⟨Z3446,(R Z6330 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z702 u80 80),Z4656,(R (R Z7442 u24 24) u80 80),(R Z702 u80 80)⟩,⟨Z1726,(R Z5196 u90 90),Z1726,Z1726⟩,⟨(R Z2663 u99 99),(R Z5781 u106 106),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3651,(R Z6524 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R Z3982 u12 12),Z6820,Z87⟩,⟨Z986,(R Z4832 u12 12),(R Z7800 u99 99),Z986⟩,⟨Z1957,(R (R Z5382 u90 90) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z5984,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4203,(R Z6972 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4989,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2215,(R Z5594 u117 117),Z2215,Z2215⟩,⟨(R u55 Z3231 55),Z6178,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u91 Z525 91),Z4486,(R Z7245 u24 24),(R u91 Z525 91)⟩,⟨Z1553,(R (R Z5123 u84 84) u117 117),Z1553,Z1553⟩,⟨Z2482,(R (R Z5704 u117 117) u127 127),Z2482,Z2482⟩,⟨Z3505,(R Z6374 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R Z4690 u127 127),(R Z7513 u24 24),(R u71 Z746 71)⟩,⟨(R Z1762 u106 106),(R Z5258 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2684 56),(R (R Z5803 u107 107) u117 117),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3710,Z6584,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z6677,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4743 u12 12),(R Z7592 u28 28),(R u65 Z840 65)⟩,⟨Z1831,Z5290,Z1831,Z1831⟩,⟨(R u62 Z2780 62),(R (R Z5834 u117 117) u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z189,(R (R Z4047 u12 12) u127 127),(R Z6864 u99 99),Z189⟩,⟨Z1076,(R (R Z4863 u12 12) u106 106),Z1076,Z1076⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z5411 u90 90) u127 127),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z3019 57),Z6040,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4283 u90 90),(R Z7069 u80 80),(R u7 Z343 7)⟩,⟨(R u91 Z1374 91),(R Z5032 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2319 u46 46),Z5627,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3352,Z6244,Z3352,Z3352⟩⟩,⟨⟨Z621,(R Z4566 u106 106),(R Z7321 u24 24),Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5157 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5739 u117 117),Z2560,Z2560⟩,⟨Z3569,(R Z6450 u24 24),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z6741 u99 99),(R u65 Z28 65)⟩,⟨Z878,(R (R Z4768 u12 12) u90 90),(R (R Z7695 u24 24) u28 28),Z878⟩,⟨Z1876,(R Z5333 u90 90),Z1876,Z1876⟩,⟨(R u56 (R u55 Z2831 55) 56),(R (R Z5859 u117 117) u127 127),(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩⟩,⟨⟨Z267,(R (R Z4128 u84 84) u90 90),Z6895,Z267⟩,⟨Z1114,(R (R Z4885 u12 12) u117 117),Z1114,Z1114⟩,⟨Z2071,(R Z5543 u106 106),Z2071,Z2071⟩,⟨(R Z3121 u108 108),Z6080,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R Z7123 u24 24),(R u65 Z418 65)⟩,⟨Z1439,(R (R Z5064 u84 84) u107 107),Z1439,Z1439⟩,⟨(R u126 Z2384 126),(R Z5665 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,(R (R Z6306 u24 24) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z654,(R (R Z4618 u107 107) u127 127),(R Z7380 u99 99),Z654⟩,⟨(R u1 Z1675 1),(R Z5176 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R (R Z5764 u106 106) u117 117),Z2613,Z2613⟩,⟨Z3618,(R Z6502 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z6788 u80 80),(R u1 Z44 1)⟩,⟨Z921,(R (R Z4817 u12 12) u107 107),(R Z7736 u28 28),Z921⟩,⟨Z1928,(R Z5366 u90 90),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z5942,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,(R Z4172 u84 84),Z6929,Z298⟩,⟨(R u71 Z1158 71),(R Z4936 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5571 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z6128 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4439,(R (R Z7191 u24 24) u80 80),(R Z488 u106 106)⟩,⟨Z1495,(R (R Z5105 u84 84) u106 106),Z1495,Z1495⟩,⟨(R (R Z2448 u107 107) u127 127),Z5688,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3456,(R Z6340 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),Z4666,(R (R Z7451 u28 28) u80 80),(R u7 Z707 7)⟩,⟨Z1736,(R Z5201 u90 90),Z1736,Z1736⟩,⟨(R u56 Z2667 56),(R (R Z5788 u106 106) u127 127),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3670,(R Z6538 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3995 u12 12),(R Z6830 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4838 u12 12),(R Z7821 u99 99),(R (R Z996 u24 24) u28 28)⟩,⟨Z1963,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z5992 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4218 u107 107),(R (R Z6982 u24 24) u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1253 57),(R Z5003 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2247 44),Z5603,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3306 126),(R Z6190 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z575,(R Z4498 u117 117),(R Z7254 u28 28),Z575⟩,⟨Z1562,(R Z5131 u84 84),Z1562,Z1562⟩,⟨(R Z2504 u80 80),(R Z5712 u106 106),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3515,Z6390,Z3515,Z3515⟩⟩,⟨⟨(R Z754 u80 80),Z4702,(R Z7517 u24 24),(R Z754 u80 80)⟩,⟨Z1788,(R (R Z5268 u106 106) u107 107),Z1788,Z1788⟩,⟨Z2695,(R Z5809 u107 107),Z2695,Z2695⟩,⟨Z3725,Z6610,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z6713,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4747 u12 12) u117 117),(R (R Z7636 u24 24) u99 99),(R u65 Z849 65)⟩,⟨(R u44 Z1836 44),Z5296,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z5841,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z194,(R Z4058 u90 90),Z6876,Z194⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4868 u12 12) u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u71 Z2018 71),Z5513,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),Z6048,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4299 u90 90) u117 117),(R Z7080 u80 80),(R u71 Z366 71)⟩,⟨(R u91 Z1381 91),Z5040,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z5632,Z2325,Z2325⟩,⟨Z3359,Z6260,Z3359,Z3359⟩⟩,⟨⟨Z631,(R Z4584 u106 106),(R Z7333 u28 28),Z631⟩,⟨Z1643,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1643,Z1643⟩,⟨Z2584,(R Z5748 u117 117),Z2584,Z2584⟩,⟨Z3593,Z6464,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z6754 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R Z4776 u12 12),(R Z7703 u24 24),Z882⟩,⟨Z1894,(R Z5346 u90 90),Z1894,Z1894⟩,⟨(R u55 Z2836 55),(R Z5868 u127 127),(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨Z271,(R Z4146 u84 84),(R Z6902 u80 80),Z271⟩,⟨Z1124,(R (R Z4890 u12 12) u117 117),Z1124,Z1124⟩,⟨(R Z2079 u120 120),(R (R Z5555 u107 107) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6090,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u117 117),(R Z7134 u28 28),(R u65 Z428 65)⟩,⟨Z1459,(R (R Z5069 u84 84) u117 117),Z1459,Z1459⟩,⟨Z2401,(R Z5670 u106 106),Z2401,Z2401⟩,⟨Z3424,(R (R Z6312 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4635 u117 117),(R Z7411 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5182 u84 84) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u55 Z2625 55),(R (R Z5770 u106 106) u117 117),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3633,(R (R Z6507 u24 24) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z6796 u28 28),(R u65 Z64 65)⟩,⟨(R Z942 u27 27),(R Z4824 u12 12),(R Z7746 u28 28),(R Z942 u27 27)⟩,⟨(R Z1945 u46 46),(R (R Z5372 u90 90) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2944 57),Z5968,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4182 u84 84),(R (R Z6936 u28 28) u80 80),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z4950 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2191 44),(R Z5580 u127 127),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3205 126),Z6149,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4452,(R Z7204 u24 24),(R (R Z492 u90 90) u106 106)⟩,⟨Z1499,(R Z5110 u84 84),Z1499,Z1499⟩,⟨(R (R Z2452 u107 107) u127 127),Z5693,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3471,(R Z6358 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4672 u127 127),(R Z7463 u80 80),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5207 u90 90) u127 127),Z1744,Z1744⟩,⟨(R u56 Z2672 56),(R Z5794 u107 107),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3677,(R Z6550 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4006 u12 12),(R Z6834 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4842 u12 12),Z7835,Z1044⟩,⟨Z1974,(R Z5395 u90 90),Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z6002 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4232,(R Z6996 u28 28),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5014 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2254 44),(R Z5612 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3320,Z6200,Z3320,Z3320⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4519 u107 107),Z7267,(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1574 u27 27),(R (R Z5138 u84 84) u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2509 57),(R Z5718 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z6406 u24 24),Z3522,Z3522⟩⟩,⟨⟨Z778,(R Z4708 u127 127),(R Z7567 u24 24),Z778⟩,⟨Z1818,(R Z5275 u106 106),Z1818,Z1818⟩,⟨(R Z2716 u84 84),(R (R Z5816 u107 107) u127 127),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3733,(R Z6632 u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,Z6718,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4752 u12 12) u84 84) u90 90),(R Z7647 u28 28),(R u65 Z856 65)⟩,⟨Z1860,Z5301,Z1860,Z1860⟩,⟨(R u126 Z2815 126),(R Z5846 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),Z6887,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z4874 u12 12) u107 107),Z1103,Z1103⟩,⟨(R u56 Z2044 56),Z5526,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6056,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),(R Z7097 u28 28),(R u1 Z389 1)⟩,⟨(R u91 Z1389 91),(R Z5047 u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,(R Z5648 u117 117),Z2339,Z2339⟩,⟨Z3380,Z6273,Z3380,Z3380⟩⟩,⟨⟨Z644,(R Z4595 u107 107),Z7341,Z644⟩,⟨(R Z1656 u80 80),(R Z5166 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2596,(R (R Z5754 u106 106) u107 107),Z2596,Z2596⟩,⟨Z3606,Z6476,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z6759,(R u1 Z36 1)⟩,⟨Z909,(R (R (R Z4790 u12 12) u90 90) u107 107),(R (R Z7713 u24 24) u99 99),Z909⟩,⟨Z1902,(R (R Z5353 u90 90) u106 106),Z1902,Z1902⟩,⟨(R u55 Z2851 55),Z5890,(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨Z290,(R (R Z4154 u84 84) u107 107),Z6911,Z290⟩,⟨Z1128,(R (R (R Z4900 u12 12) u117 117) u127 127),Z1128,Z1128⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6112 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,(R Z4419 u127 127),(R Z7153 u99 99),Z440⟩,⟨(R Z1471 u30 30),(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,(R Z5674 u107 107),Z2413,Z2413⟩,⟨Z3430,(R (R Z6322 u80 80) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z695,(R Z4647 u127 127),(R (R Z7435 u24 24) u80 80),Z695⟩,⟨(R Z1706 u99 99),(R (R Z5188 u84 84) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2648,(R (R Z5775 u106 106) u117 117),Z2648,Z2648⟩,⟨Z3644,(R Z6514 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R Z6807 u24 24),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z4828 u12 12) u106 106),(R Z7760 u28 28),(R Z966 u84 84)⟩,⟨Z1951,(R (R Z5376 u90 90) u106 106),Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z5976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4188 u84 84) u127 127),Z6959,(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),Z4977,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2198 44),Z5587,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3209 126),Z6164,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4466 u127 127),(R Z7239 u24 24),(R (R Z517 u12 12) u27 27)⟩,⟨(R u126 Z1541 126),(R (R Z5118 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2461 44),(R Z5698 u117 117),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3498,(R Z6364 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z4685,(R Z7490 u24 24),(R u7 Z723 7)⟩,⟨Z1757,Z5241,Z1757,Z1757⟩,⟨(R u56 Z2678 56),(R (R Z5798 u107 107) u117 117),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3691,(R Z6562 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4016 u12 12) u107 107),(R Z6843 u28 28),(R Z162 u12 12)⟩,⟨Z1051,(R (R Z4849 u12 12) u106 106),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2965,Z6012,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),(R Z4239 u117 117),Z7024,(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5020 u106 106) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5617 u107 107),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3325,Z6212,Z3325,Z3325⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4539 u117 117),Z7284,(R (R Z598 u80 80) u108 108)⟩,⟨(R u91 Z1580 91),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2522 57),(R (R Z5724 u107 107) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3530,Z6416,Z3530,Z3530⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4718 u117 117) u127 127),(R Z7580 u24 24),(R Z783 u12 12)⟩,⟨Z1822,(R Z5279 u107 107),Z1822,Z1822⟩,⟨(R u55 Z2723 55),Z5821,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3741,(R Z6641 u99 99),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z6656,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4738 u12 12),(R Z7589 u28 28),(R u1 Z823 1)⟩,⟨(R u44 Z1827 44),Z5286,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2772,(R Z5828 u117 117),Z2772,Z2772⟩⟩,⟨⟨Z182,(R (R Z4035 u12 12) u117 117),Z6860,Z182⟩,⟨(R Z1073 u117 117),(R (R Z4860 u12 12) u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5406 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6030,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4266 u90 90),Z7055,(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R (R Z5025 u107 107) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2313,(R (R Z5624 u107 107) u127 127),Z2313,Z2313⟩,⟨Z3335,Z6226,Z3335,Z3335⟩⟩,⟨⟨Z615,(R (R Z4555 u106 106) u107 107),(R Z7302 u80 80),Z615⟩,⟨(R Z1603 u127 127),(R (R (R Z5153 u84 84) u106 106) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2547 121),(R Z5734 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z6432,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,Z6735,(R u65 Z25 65)⟩,⟨Z875,(R (R Z4762 u12 12) u84 84),(R (R Z7691 u24 24) u28 28),Z875⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5309 u117 117) u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u56 (R u55 Z2827 55) 56),Z5855,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩⟩,⟨⟨Z247,(R Z4119 u127 127),Z6892,Z247⟩,⟨Z1108,(R (R Z4879 u12 12) u117 117),Z1108,Z1108⟩,⟨Z2061,Z5540,Z2061,Z2061⟩,⟨(R Z3118 u108 108),Z6068,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z405 1),Z4379,(R Z7120 u24 24),(R u1 Z405 1)⟩,⟨(R u91 Z1426 91),(R Z5056 u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2347,Z5661,Z2347,Z2347⟩,⟨Z3388,(R Z6300 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z651,(R (R Z4607 u107 107) u117 117),(R Z7363 u99 99),Z651⟩,⟨(R u1 Z1666 1),(R Z5172 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z5761 u106 106),Z2610,Z2610⟩,⟨Z3615,(R (R Z6496 u24 24) u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z6768 u24 24),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R (R Z4797 u12 12) u90 90),(R Z7725 u24 24),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z5362 u90 90) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),(R Z5910 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,(R Z4167 u84 84),Z6923,Z295⟩,⟨(R u7 Z1146 7),(R Z4919 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z5567,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3198 126),Z6124,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4431 u106 106),Z7176,(R Z464 u12 12)⟩,⟨Z1485,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1485,Z1485⟩,⟨Z2427,(R Z5683 u117 117),Z2427,Z2427⟩,⟨Z3451,(R Z6332 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z703,(R Z4658 u117 117),(R (R Z7445 u28 28) u80 80),Z703⟩,⟨Z1729,(R Z5197 u90 90),Z1729,Z1729⟩,⟨(R (R Z2664 u99 99) u119 119),(R (R Z5782 u106 106) u127 127),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3661,(R Z6526 u24 24),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z3983 u12 12),(R Z6822 u99 99),Z88⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4833 u12 12),(R Z7801 u99 99),(R (R Z992 u24 24) u28 28)⟩,⟨Z1960,(R (R Z5383 u90 90) u107 107),Z1960,Z1960⟩,⟨(R u121 Z2954 121),(R Z5986 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4206,Z6973,(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4996,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2243 44),(R Z5598 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3234 u64 64),Z6180,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z531 91),Z4487,(R Z7246 u24 24),(R u91 Z531 91)⟩,⟨Z1555,(R Z5125 u84 84),Z1555,Z1555⟩,⟨Z2488,(R Z5707 u127 127),Z2488,Z2488⟩,⟨Z3506,(R Z6376 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R Z4691 u127 127),(R Z7514 u24 24),(R u71 Z748 71)⟩,⟨(R Z1763 u106 106),Z5261,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2685 56),(R Z5805 u107 107),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3713,Z6592,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3769,Z6680,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4744 u12 12),(R Z7594 u28 28),(R u65 Z843 65)⟩,⟨(R u44 Z1832 44),(R Z5291 u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2781 62),(R Z5837 u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4051 u84 84),(R Z6866 u99 99),(R Z190 u84 84)⟩,⟨Z1082,(R (R (R Z4864 u12 12) u106 106) u117 117),Z1082,Z1082⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R Z5413 u90 90) u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u57 Z3020 57),(R Z6042 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u90 90),(R (R Z7072 u28 28) u80 80),(R u71 Z361 71)⟩,⟨(R u91 Z1375 91),Z5034,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2320 u46 46),(R Z5628 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3353,Z6248,Z3353,Z3353⟩⟩,⟨⟨Z623,(R Z4570 u106 106),(R Z7322 u28 28),Z623⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5158 u84 84) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z5741,Z2576,Z2576⟩,⟨Z3570,(R Z6452 u24 24),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z6743,(R u65 Z29 65)⟩,⟨Z879,(R Z4772 u12 12),(R (R Z7698 u24 24) u99 99),Z879⟩,⟨Z1879,(R (R Z5336 u90 90) u117 117),Z1879,Z1879⟩,⟨(R u56 (R u55 Z2832 55) 56),(R Z5862 u127 127),(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩⟩,⟨⟨Z268,(R Z4136 u84 84),Z6896,Z268⟩,⟨Z1115,(R Z4887 u12 12),Z1115,Z1115⟩,⟨Z2074,(R Z5544 u106 106),Z2074,Z2074⟩,⟨(R Z3123 u108 108),Z6082,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R Z7126 u24 24),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5065 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z5666 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R (R Z6308 u24 24) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z657,(R (R Z4619 u107 107) u127 127),(R Z7381 u99 99),Z657⟩,⟨(R u1 Z1677 1),(R (R Z5177 u84 84) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u55 Z2619 55),(R Z5766 u106 106),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3619,(R Z6503 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z6793,(R u1 Z45 1)⟩,⟨(R Z938 u27 27),(R Z4819 u12 12),(R (R Z7741 u28 28) u99 99),(R Z938 u27 27)⟩,⟨Z1931,(R Z5367 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z5956,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4174 u84 84) u117 117),(R Z6932 u80 80),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R Z4942 u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5573 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3202 126),Z6136,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4443,(R Z7193 u80 80),(R (R Z489 u90 90) u106 106)⟩,⟨Z1496,(R (R Z5106 u84 84) u107 107),Z1496,Z1496⟩,⟨(R Z2449 u107 107),(R Z5689 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,(R Z6342 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),Z4668,(R (R Z7454 u80 80) u99 99),(R u7 Z710 7)⟩,⟨Z1738,(R Z5202 u90 90),Z1738,Z1738⟩,⟨Z2668,(R Z5789 u107 107),Z2668,Z2668⟩,⟨Z3671,(R (R Z6542 u28 28) u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u12 12),(R Z6831 u24 24),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4839 u12 12) u106 106),(R Z7824 u99 99),Z1023⟩,⟨Z1966,(R (R Z5388 u90 90) u107 107),Z1966,Z1966⟩,⟨(R u121 Z2958 121),Z5996,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4219 u107 107),(R Z6983 u24 24),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),(R Z5008 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2248 44),(R Z5604 u117 117),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6192 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z580,Z4506,(R Z7255 u28 28),Z580⟩,⟨Z1563,(R Z5132 u84 84),Z1563,Z1563⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z5713 u106 106) u117 117),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3517,Z6392,Z3517,Z3517⟩⟩,⟨⟨Z762,Z4704,(R Z7520 u24 24),Z762⟩,⟨Z1789,(R Z5269 u106 106),Z1789,Z1789⟩,⟨Z2700,(R (R Z5810 u107 107) u127 127),Z2700,Z2700⟩,⟨Z3727,Z6612,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z6714,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4749 u12 12),(R Z7637 u24 24),(R u65 Z851 65)⟩,⟨(R u44 Z1838 44),(R Z5297 u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2789 62),(R Z5842 u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4059 u90 90),Z6884,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4869 u12 12) u107 107),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5516,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u57 Z3032 57),Z6050,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4305 u90 90),(R Z7084 u24 24),(R u71 Z367 71)⟩,⟨(R u91 Z1384 91),(R Z5041 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2332,(R Z5634 u117 117),Z2332,Z2332⟩,⟨Z3372,Z6264,Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R Z4586 u106 106) u127 127),Z7334,Z632⟩,⟨Z1650,(R (R Z5163 u84 84) u107 107),Z1650,Z1650⟩,⟨Z2585,(R (R Z5749 u117 117) u127 127),Z2585,Z2585⟩,⟨Z3594,(R Z6468 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z6756,(R u65 Z33 65)⟩,⟨Z884,(R Z4778 u12 12),(R (R Z7705 u24 24) u99 99),Z884⟩,⟨Z1895,(R (R Z5348 u90 90) u117 117),Z1895,Z1895⟩,⟨(R u55 Z2839 55),(R (R Z5871 u117 117) u127 127),(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨Z286,(R Z4147 u84 84),Z6905,Z286⟩,⟨Z1125,(R (R Z4893 u12 12) u127 127),Z1125,Z1125⟩,⟨(R Z2080 u120 120),(R Z5557 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6092,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4408 u117 117),(R Z7135 u28 28),(R u65 Z430 65)⟩,⟨Z1461,(R Z5071 u84 84),Z1461,Z1461⟩,⟨Z2402,(R (R Z5671 u106 106) u127 127),Z2402,Z2402⟩,⟨Z3425,(R Z6316 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4636 u117 117),(R (R Z7412 u24 24) u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5183 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2630 55),(R Z5772 u106 106),(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3635,(R (R Z6508 u24 24) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z6797,(R u65 Z65 65)⟩,⟨(R Z943 u27 27),(R (R Z4825 u12 12) u127 127),(R (R Z7749 u28 28) u99 99),(R Z943 u27 27)⟩,⟨(R Z1948 u46 46),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2945 57),(R Z5970 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4184 u84 84),(R Z6941 u80 80),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z4968,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2194 44),(R Z5582 u117 117),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3206 126),Z6151,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,(R Z4455 u117 117),(R Z7217 u28 28),Z493⟩,⟨(R u126 Z1530 126),(R (R Z5111 u84 84) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5694 u117 117),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3472,(R Z6359 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),Z4676,(R Z7465 u80 80),(R u7 Z719 7)⟩,⟨Z1750,Z5222,Z1750,Z1750⟩,⟨(R u56 Z2673 56),(R (R Z5795 u107 107) u127 127),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3679,(R Z6552 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4010 u12 12) u106 106),(R Z6836 u24 24),Z141⟩,⟨Z1046,(R Z4843 u12 12),Z1046,Z1046⟩,⟨Z1975,(R (R Z5396 u90 90) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z6004 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4234,Z7003,(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5015 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2256 44),(R (R Z5613 u106 106) u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3321,Z6202,Z3321,Z3321⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4527,(R Z7273 u99 99),(R (R Z595 u80 80) u108 108)⟩,⟨Z1577,(R (R Z5139 u84 84) u107 107),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z5719 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z6408 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R Z4714 u117 117),(R Z7568 u28 28),(R Z779 u12 12)⟩,⟨Z1819,(R (R Z5276 u106 106) u127 127),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),Z5817,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,(R Z6633 u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R Z6720 u24 24),(R u65 Z21 65)⟩,⟨Z859,(R (R Z4756 u12 12) u84 84),(R Z7649 u28 28),Z859⟩,⟨Z1863,(R Z5302 u127 127),Z1863,Z1863⟩,⟨(R u126 Z2816 126),(R Z5848 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4113,Z6888,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1104,(R (R (R Z4875 u12 12) u107 107) u127 127),Z1104,Z1104⟩,⟨(R u56 Z2047 56),Z5527,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3071,(R Z6058 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4310 u90 90) u127 127),Z7102,(R u1 Z392 1)⟩,⟨(R u91 Z1390 91),Z5049,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R (R Z5649 u117 117) u127 127),Z2342,Z2342⟩,⟨Z3382,Z6276,Z3382,Z3382⟩⟩,⟨⟨Z646,(R Z4598 u107 107),(R (R Z7346 u24 24) u99 99),Z646⟩,⟨(R Z1657 u80 80),(R Z5167 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2602,(R (R Z5755 u106 106) u107 107),Z2602,Z2602⟩,⟨Z3610,Z6482,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z6761,(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4791 u12 12) u90 90),(R (R Z7715 u24 24) u99 99),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5354 u90 90) u107 107),Z1919,Z1919⟩,⟨(R u56 (R u55 Z2881 55) 56),(R Z5894 u80 80),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩⟩,⟨⟨Z291,(R (R Z4156 u84 84) u107 107),Z6912,Z291⟩,⟨Z1129,(R (R Z4903 u12 12) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z5562 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3181 62),Z6114,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z450,(R Z4420 u127 127),Z7158,Z450⟩,⟨(R Z1472 u30 30),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2422,(R (R Z5676 u107 107) u117 117),Z2422,Z2422⟩,⟨Z3441,(R (R Z6324 u80 80) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z699 u80 80),(R Z4648 u127 127),(R (R Z7436 u24 24) u80 80),(R Z699 u80 80)⟩,⟨Z1712,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1712,Z1712⟩,⟨(R (R Z2660 u99 99) u119 119),(R Z5777 u106 106),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3645,(R Z6515 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3974 u12 12),(R Z6808 u28 28),(R u65 Z69 65)⟩,⟨Z973,(R (R Z4829 u12 12) u107 107),(R Z7761 u28 28),Z973⟩,⟨Z1953,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1953,Z1953⟩,⟨(R u121 Z2949 121),Z5978,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4190 u90 90),(R Z6961 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4983,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2200,(R Z5588 u106 106),Z2200,Z2200⟩,⟨(R u126 Z3210 126),Z6172,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4467 u127 127),(R Z7240 u24 24),(R (R Z518 u12 12) u27 27)⟩,⟨(R u126 Z1542 126),(R Z5119 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z5700,Z2463,Z2463⟩,⟨Z3500,Z6366,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z4686,(R Z7491 u28 28),(R u7 Z725 7)⟩,⟨(R Z1759 u106 106),(R Z5243 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2679 56),(R Z5800 u107 107),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3692,Z6572,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4022 u12 12),(R Z6845 u28 28),(R Z163 u12 12)⟩,⟨Z1054,(R Z4851 u12 12),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z5401 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6018,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4248,Z7028,(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5021 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5618 u107 107),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3326,Z6213,Z3326,Z3326⟩⟩,⟨⟨Z599,Z4546,(R Z7293 u80 80),Z599⟩,⟨(R u91 Z1584 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2530,Z5725,Z2530,Z2530⟩,⟨Z3531,Z6420,Z3531,Z3531⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4719 u117 117) u127 127),(R (R Z7581 u24 24) u99 99),(R Z784 u12 12)⟩,⟨(R u44 Z1823 44),(R (R Z5281 u107 107) u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u55 Z2731 55),(R Z5822 u127 127),(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3750,(R Z6644 u99 99),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z6661,(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R (R Z4741 u12 12) u106 106),(R (R Z7590 u28 28) u99 99),(R u1 Z828 1)⟩,⟨Z1828,Z5287,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5831 u127 127),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z185,(R Z4042 u12 12),Z6861,Z185⟩,⟨(R Z1074 u117 117),(R (R Z4861 u12 12) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z5407 u90 90) u127 127),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6032,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4274 u90 90) u106 106),(R Z7058 u28 28),(R u7 Z339 7)⟩,⟨(R u91 Z1372 91),(R Z5027 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u46 46),Z5625,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3341,(R Z6236 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z4557 u106 106),(R Z7309 u24 24),Z618⟩,⟨Z1606,(R (R Z5155 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z5736,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z6438,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R Z6737 u24 24),(R u65 Z26 65)⟩,⟨Z876,(R (R (R Z4764 u12 12) u84 84) u117 117),(R (R Z7692 u24 24) u28 28),Z876⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5312 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u56 (R u55 Z2828 55) 56),(R Z5856 u127 127),(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩⟩,⟨⟨Z264,(R Z4123 u84 84),Z6893,Z264⟩,⟨Z1109,(R (R Z4882 u12 12) u127 127),Z1109,Z1109⟩,⟨Z2067,(R Z5541 u127 127),Z2067,Z2067⟩,⟨Z3119,Z6072,Z3119,Z3119⟩⟩,⟨⟨Z410,(R Z4387 u107 107),(R (R Z7121 u24 24) u99 99),Z410⟩,⟨(R u91 Z1427 91),(R Z5060 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2377 126),(R (R Z5663 u106 106) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z6302 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z4614 u107 107),Z7365,Z652⟩,⟨(R u1 Z1672 1),(R Z5173 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z5762 u106 106),Z2611,Z2611⟩,⟨Z3616,(R Z6498 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R (R Z6782 u24 24) u80 80),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4798 u12 12) u90 90) u127 127),(R (R Z7734 u28 28) u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5363 u90 90) u106 106),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z5918,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z296,(R Z4168 u84 84),(R Z6925 u99 99),Z296⟩,⟨(R u55 (R u7 Z1148 7) 55),Z4924,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u57 Z2099 57),(R Z5568 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3199 126),(R Z6126 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z477,(R Z4434 u107 107),Z7179,Z477⟩,⟨Z1487,(R (R Z5086 u84 84) u90 90),Z1487,Z1487⟩,⟨Z2429,(R Z5686 u127 127),Z2429,Z2429⟩,⟨Z3452,(R Z6337 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z704 u80 80),(R Z4659 u117 117),(R (R Z7448 u28 28) u80 80),(R Z704 u80 80)⟩,⟨Z1734,(R (R Z5198 u90 90) u106 106),Z1734,Z1734⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z5784 u106 106) u117 117),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3663,(R Z6527 u24 24),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3986 u12 12) u90 90),Z6826,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z4834 u12 12) u117 117),Z7809,(R Z994 u28 28)⟩,⟨Z1961,(R (R Z5384 u90 90) u107 107),Z1961,Z1961⟩,⟨(R u121 Z2955 121),(R Z5988 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4211,Z6976,(R u71 Z321 71)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨(R u44 Z2244 44),Z5600,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3302 126),Z6184,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4490,(R (R Z7250 u28 28) u99 99),(R Z541 u107 107)⟩,⟨Z1556,(R (R Z5128 u84 84) u106 106),Z1556,Z1556⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5710 u106 106),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3509,Z6380,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z4692 u127 127),(R (R Z7515 u24 24) u99 99),(R u71 Z749 71)⟩,⟨(R Z1764 u106 106),(R Z5264 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2686,(R (R Z5806 u107 107) u127 127),Z2686,Z2686⟩,⟨Z3715,(R Z6602 u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z6682,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4745 u12 12),(R Z7595 u28 28),(R u65 Z845 65)⟩,⟨(R u44 Z1833 44),Z5292,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z5838,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R Z191 u84 84),Z4055,Z6871,(R Z191 u84 84)⟩,⟨Z1083,(R (R Z4866 u12 12) u106 106),Z1083,Z1083⟩,⟨(R u71 Z2007 71),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z6044 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4294 u90 90),(R Z7077 u80 80),(R u71 Z363 71)⟩,⟨(R u91 Z1376 91),(R Z5035 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2321,Z5630,Z2321,Z2321⟩,⟨Z3355,(R Z6252 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z4575 u106 106) u117 117),Z7326,Z625⟩,⟨Z1633,(R (R Z5159 u84 84) u107 107),Z1633,Z1633⟩,⟨Z2581,(R Z5742 u127 127),Z2581,Z2581⟩,⟨Z3589,(R Z6456 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z6748,(R u65 Z30 65)⟩,⟨Z880,(R (R Z4774 u12 12) u106 106),(R Z7700 u24 24),Z880⟩,⟨Z1888,(R (R Z5342 u90 90) u106 106),Z1888,Z1888⟩,⟨(R u56 (R u55 Z2833 55) 56),(R Z5864 u117 117),(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩⟩,⟨⟨Z269,(R Z4140 u84 84),Z6898,Z269⟩,⟨Z1118,(R (R Z4888 u12 12) u127 127),Z1118,Z1118⟩,⟨(R Z2077 u120 120),(R Z5549 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3124,Z6083,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),Z4404,(R (R Z7130 u28 28) u99 99),(R u65 Z422 65)⟩,⟨Z1447,(R Z5066 u84 84),Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R Z5667 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R (R Z6310 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z663,Z4623,Z7383,Z663⟩,⟨(R u1 Z1678 1),(R Z5178 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u55 Z2620 55),(R (R Z5767 u106 106) u127 127),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3620,(R Z6504 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z6794,(R u65 Z62 65)⟩,⟨Z940,(R Z4821 u12 12),(R Z7743 u28 28),Z940⟩,⟨Z1937,(R (R Z5369 u90 90) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z5960,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4175 u84 84) u117 117),(R Z6934 u80 80),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z4944 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2151 44),Z5575,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3203 126),(R Z6144 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4448,(R (R Z7195 u80 80) u99 99),(R (R Z490 u90 90) u106 106)⟩,⟨Z1497,(R Z5107 u84 84),Z1497,Z1497⟩,⟨(R (R Z2450 u107 107) u127 127),Z5691,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3469,Z6352,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R Z4670 u127 127),(R Z7456 u80 80),(R u7 Z713 7)⟩,⟨Z1739,(R (R Z5204 u90 90) u117 117),Z1739,Z1739⟩,⟨Z2670,(R Z5790 u107 107),Z2670,Z2670⟩,⟨Z3674,(R (R Z6544 u28 28) u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3999 u12 12),(R (R Z6832 u24 24) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R (R Z4840 u12 12) u107 107),(R Z7825 u99 99),Z1027⟩,⟨Z1968,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2959 121),Z5998,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4227,(R (R Z6985 u24 24) u99 99),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5010,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2250 44),Z5606,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3318,(R Z6194 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z586,(R Z4510 u127 127),Z7260,Z586⟩,⟨Z1568,(R Z5133 u84 84),Z1568,Z1568⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z5715 u106 106),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3519,Z6394,Z3519,Z3519⟩⟩,⟨⟨Z773,(R Z4706 u127 127),(R Z7526 u28 28),Z773⟩,⟨Z1790,(R Z5271 u106 106),Z1790,Z1790⟩,⟨Z2706,(R (R Z5812 u107 107) u117 117),Z2706,Z2706⟩,⟨Z3729,Z6620,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z6715,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4750 u12 12) u127 127),(R Z7641 u24 24),(R u65 Z853 65)⟩,⟨Z1856,Z5298,Z1856,Z1856⟩,⟨(R u62 Z2790 62),(R Z5843 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4083 u106 106),Z6885,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4870 u12 12) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,(R Z5517 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6052,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4306 u90 90),Z7090,(R u71 Z370 71)⟩,⟨(R u91 Z1387 91),Z5045,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2334,(R Z5637 u127 127),Z2334,Z2334⟩,⟨Z3373,(R Z6268 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z635,(R (R Z4587 u106 106) u127 127),Z7338,Z635⟩,⟨(R Z1653 u80 80),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2586,(R Z5752 u127 127),Z2586,Z2586⟩,⟨Z3595,Z6472,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z6757 u99 99),(R u65 Z34 65)⟩,⟨Z887,(R Z4779 u12 12),(R Z7707 u24 24),Z887⟩,⟨Z1897,(R Z5350 u90 90),Z1897,Z1897⟩,⟨(R u55 Z2840 55),Z5878,(R u55 Z2840 55),(R u55 Z2840 55)⟩⟩,⟨⟨Z287,(R (R Z4150 u84 84) u106 106),(R Z6906 u24 24),Z287⟩,⟨Z1126,(R (R Z4897 u12 12) u127 127),Z1126,Z1126⟩,⟨(R Z2081 u120 120),(R (R Z5558 u107 107) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6094,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R Z7145 u99 99),(R u65 Z431 65)⟩,⟨Z1464,(R (R Z5072 u84 84) u127 127),Z1464,Z1464⟩,⟨Z2404,(R Z5672 u107 107),Z2404,Z2404⟩,⟨Z3427,(R Z6318 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z683,Z4644,(R (R Z7413 u28 28) u80 80),Z683⟩,⟨(R u65 Z1703 65),(R Z5185 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u55 Z2632 55),(R (R Z5773 u106 106) u127 127),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3641,(R Z6510 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z6799 u99 99),(R u65 Z66 65)⟩,⟨(R u91 Z954 91),(R Z4826 u12 12),(R (R Z7751 u28 28) u99 99),(R u91 Z954 91)⟩,⟨(R Z1949 u46 46),(R (R Z5374 u90 90) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2946 57),(R Z5972 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4186 u84 84) u127 127),(R Z6943 u80 80),(R u7 Z309 7)⟩,⟨Z1210,Z4971,Z1210,Z1210⟩,⟨(R u44 Z2196 44),(R (R Z5583 u117 117) u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3207 126),Z6160,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4462,(R Z7227 u24 24),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 Z1535 126),(R Z5113 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z5696,Z2454,Z2454⟩,⟨Z3475,(R Z6360 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R Z4679 u117 117),(R (R Z7472 u80 80) u99 99),(R u7 Z720 7)⟩,⟨Z1751,(R Z5231 u117 117),Z1751,Z1751⟩,⟨Z2675,(R Z5796 u107 107),Z2675,Z2675⟩,⟨Z3689,(R Z6559 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4012 u12 12) u106 106),(R Z6837 u24 24),Z157⟩,⟨Z1047,(R (R Z4845 u12 12) u117 117),Z1047,Z1047⟩,⟨Z1976,(R Z5397 u90 90),Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z6008,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4236,(R Z7017 u99 99),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R (R Z5017 u106 106) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2259 44),(R Z5615 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3322,Z6204,Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),Z4531,(R Z7275 u99 99),(R Z596 u108 108)⟩,⟨(R Z1578 u27 27),(R Z5143 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2518 57),(R (R Z5721 u107 107) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,(R Z6410 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z780 u12 12),(R Z4715 u117 117),(R (R Z7578 u24 24) u28 28),(R Z780 u12 12)⟩,⟨(R u44 Z1820 44),(R Z5277 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5818,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3738,(R Z6634 u99 99),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R Z6724 u99 99),(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z4758 u12 12) u84 84) u106 106),Z7673,Z864⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5303 u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u126 Z2818 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4114,Z6889,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z4876 u12 12),Z1105,Z1105⟩,⟨Z2052,(R Z5528 u117 117),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6060 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4311 u90 90) u127 127),(R Z7107 u24 24),(R u1 Z398 1)⟩,⟨(R u91 Z1391 91),(R Z5050 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2344,(R Z5652 u127 127),Z2344,Z2344⟩,⟨Z3384,Z6284,Z3384,Z3384⟩⟩,⟨⟨Z647,(R Z4600 u107 107),(R Z7348 u24 24),Z647⟩,⟨(R Z1658 u80 80),(R (R Z5168 u84 84) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2605,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2605,Z2605⟩,⟨Z3611,Z6484,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z6764 u80 80),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4793 u12 12) u90 90),(R (R Z7716 u24 24) u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5355 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z5898,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨Z292,(R Z4162 u84 84),Z6918,Z292⟩,⟨(R u7 Z1141 7),(R (R Z4911 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5564,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6116,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z459,Z4422,Z7164,Z459⟩,⟨Z1475,(R (R Z5081 u84 84) u90 90),Z1475,Z1475⟩,⟨Z2423,(R Z5678 u107 107),Z2423,Z2423⟩,⟨Z3443,(R Z6328 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z700 u80 80),Z4650,(R (R (R Z7437 u24 24) u80 80) u99 99),(R Z700 u80 80)⟩,⟨Z1723,(R (R Z5192 u84 84) u127 127),Z1723,Z1723⟩,⟨(R Z2661 u119 119),(R (R Z5778 u106 106) u127 127),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3647,(R Z6516 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3979 u12 12) u84 84),Z6809,(R u65 Z70 65)⟩,⟨Z974,(R Z4830 u12 12),Z7788,Z974⟩,⟨Z1954,(R (R Z5380 u90 90) u106 106),Z1954,Z1954⟩,⟨(R u121 Z2950 121),Z5980,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4198,Z6965,(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4986,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2206,Z5590,Z2206,Z2206⟩,⟨(R u55 Z3228 55),(R Z6174 u80 80),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4474 u106 106),(R (R Z7241 u24 24) u99 99),(R Z519 u27 27)⟩,⟨(R u126 Z1546 126),(R Z5121 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2472 44),(R Z5701 u127 127),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3501,Z6368,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4687,(R Z7501 u24 24),(R u71 Z742 71)⟩,⟨(R Z1760 u106 106),(R Z5248 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,(R (R Z5801 u107 107) u127 127),Z2681,Z2681⟩,⟨Z3696,(R Z6576 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z164,(R Z4024 u12 12),(R Z6846 u28 28),Z164⟩,⟨Z1060,(R Z4853 u12 12),Z1060,Z1060⟩,⟨(R u7 Z1986 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6020,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4251 u127 127),(R Z7042 u24 24),Z334⟩,⟨(R Z1312 u28 28),(R Z5022 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R Z5619 u107 107),Z2295,Z2295⟩,⟨Z3327,Z6214,Z3327,Z3327⟩⟩,⟨⟨Z605,(R Z4551 u127 127),(R (R Z7296 u24 24) u80 80),Z605⟩,⟨(R u91 Z1585 91),(R (R Z5150 u84 84) u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2535 121),(R Z5728 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,(R Z6424 u99 99),Z3533,Z3533⟩⟩,⟨⟨Z811,(R Z4730 u127 127),(R Z7583 u24 24),Z811⟩,⟨Z1824,(R Z5283 u107 107),Z1824,Z1824⟩,⟨(R u55 Z2732 55),(R Z5824 u117 117),(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3752,(R Z6646 u99 99),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z6664,(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R (R Z4742 u12 12) u107 107),(R Z7591 u28 28),(R u1 Z830 1)⟩,⟨(R u44 Z1829 44),(R Z5288 u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2777 62),(R Z5833 u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4046 u12 12) u127 127),(R Z6863 u99 99),(R Z188 u84 84)⟩,⟨(R Z1075 u117 117),(R (R Z4862 u12 12) u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6036,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4278 u90 90) u107 107),(R Z7068 u80 80),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),Z5031,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u46 46),Z5626,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3351,Z6240,Z3351,Z3351⟩⟩,⟨⟨Z620,(R Z4562 u106 106),Z7320,Z620⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5156 u84 84) u106 106) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z5737 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,Z6440,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z6740,(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z4767 u12 12) u84 84) u127 127),(R (R Z7694 u24 24) u28 28),Z877⟩,⟨Z1871,(R Z5332 u90 90),Z1871,Z1871⟩,⟨(R u56 (R u55 Z2830 55) 56),(R Z5858 u117 117),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩⟩,⟨⟨Z265,(R Z4124 u84 84),(R Z6894 u99 99),Z265⟩,⟨Z1112,(R Z4883 u12 12),Z1112,Z1112⟩,⟨Z2069,(R (R Z5542 u106 106) u107 107),Z2069,Z2069⟩,⟨(R Z3120 u108 108),(R Z6076 u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R Z7122 u24 24),(R u65 Z415 65)⟩,⟨(R u91 Z1430 91),(R (R Z5063 u84 84) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2382 126),(R Z5664 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3405,(R Z6304 u80 80),Z3405,Z3405⟩⟩,⟨⟨Z653,(R Z4616 u107 107),(R Z7378 u99 99),Z653⟩,⟨(R u1 Z1674 1),(R (R Z5174 u84 84) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2612,(R Z5763 u106 106),Z2612,Z2612⟩,⟨Z3617,(R Z6500 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R (R Z6786 u80 80) u99 99),(R u1 Z43 1)⟩,⟨Z917,(R (R Z4816 u12 12) u106 106),(R Z7735 u28 28),Z917⟩,⟨Z1925,(R (R Z5364 u90 90) u107 107),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z5930,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,(R Z4170 u84 84),Z6926,Z297⟩,⟨(R u55 (R u7 Z1149 7) 55),Z4935,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u121 Z2126 121),Z5570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z6127 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4435 u107 107),Z7183,(R Z487 u90 90)⟩,⟨Z1490,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1490,Z1490⟩,⟨Z2431,Z5687,Z2431,Z2431⟩,⟨Z3455,(R Z6338 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z705,(R Z4660 u117 117),(R (R Z7450 u28 28) u80 80),Z705⟩,⟨Z1735,(R (R Z5199 u90 90) u107 107),Z1735,Z1735⟩,⟨Z2666,(R (R (R Z5785 u106 106) u117 117) u127 127),Z2666,Z2666⟩,⟨Z3665,(R Z6536 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u12 12),(R (R Z6829 u24 24) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4837 u12 12) u127 127),(R Z7818 u99 99),(R (R Z995 u24 24) u28 28)⟩,⟨Z1962,(R (R Z5385 u90 90) u107 107),Z1962,Z1962⟩,⟨(R u121 Z2956 121),(R Z5990 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4214 u106 106),Z6979,(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5002 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2245 44),Z5602,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3303 126),Z6188,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z574,Z4494,(R Z7252 u28 28),Z574⟩,⟨Z1557,(R (R Z5129 u84 84) u107 107),Z1557,Z1557⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5711 u106 106),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3512,Z6382,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R Z4695 u117 117),(R Z7516 u24 24),(R u71 Z751 71)⟩,⟨Z1787,Z5266,Z1787,Z1787⟩,⟨Z2694,(R (R Z5807 u107 107) u117 117),Z2694,Z2694⟩,⟨Z3718,(R Z6604 u99 99),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z6684,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4746 u12 12),(R Z7634 u24 24),(R u65 Z847 65)⟩,⟨Z1834,(R Z5294 u117 117),Z1834,Z1834⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5839 u117 117),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4056,Z6875,(R Z192 u84 84)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4867 u12 12) u106 106) u127 127),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z5417 u90 90) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z6046,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4296 u90 90),(R Z7079 u80 80),(R u71 Z364 71)⟩,⟨(R u91 Z1378 91),(R Z5038 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2323,(R Z5631 u127 127),Z2323,Z2323⟩,⟨Z3357,(R Z6256 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z628,(R Z4582 u106 106),Z7329,Z628⟩,⟨Z1637,(R (R Z5160 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2582,Z5745,Z2582,Z2582⟩,⟨Z3591,Z6460,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R Z6753 u24 24),(R u65 Z31 65)⟩,⟨Z881,(R (R Z4775 u12 12) u107 107),(R Z7702 u24 24),Z881⟩,⟨Z1893,(R Z5344 u90 90),Z1893,Z1893⟩,⟨(R u56 (R u55 Z2834 55) 56),(R (R Z5865 u117 117) u127 127),(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩⟩,⟨⟨Z270,(R Z4142 u84 84),Z6899,Z270⟩,⟨Z1123,(R Z4889 u12 12),Z1123,Z1123⟩,⟨Z2078,(R Z5552 u107 107),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6084,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4405 u117 117),(R Z7132 u28 28),(R u65 Z424 65)⟩,⟨Z1458,(R Z5067 u84 84),Z1458,Z1458⟩,⟨(R u126 Z2394 126),(R (R Z5668 u106 106) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R (R Z6311 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4633 u117 117),(R (R Z7400 u24 24) u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5181 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z5768 u106 106),Z2623,Z2623⟩,⟨Z3632,(R (R Z6506 u24 24) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R Z6795 u24 24),(R u65 Z63 65)⟩,⟨(R Z941 u27 27),(R (R Z4822 u12 12) u117 117),(R Z7745 u28 28),(R Z941 u27 27)⟩,⟨Z1940,(R Z5371 u90 90),Z1940,Z1940⟩,⟨(R u57 Z2943 57),Z5964,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4176 u84 84) u117 117),(R (R Z6935 u24 24) u80 80),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z4948 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),(R Z5577 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3204 126),Z6148,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4450,(R Z7197 u80 80),(R (R Z491 u90 90) u106 106)⟩,⟨Z1498,(R Z5108 u84 84),Z1498,Z1498⟩,⟨(R Z2451 u127 127),(R Z5692 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,Z6356,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R Z4671 u127 127),(R Z7458 u80 80),(R u7 Z714 7)⟩,⟨Z1741,(R Z5206 u90 90),Z1741,Z1741⟩,⟨(R u56 Z2671 56),(R (R Z5792 u107 107) u117 117),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3675,(R Z6548 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4002 u12 12),(R Z6833 u24 24),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4841 u12 12),Z7834,Z1032⟩,⟨Z1971,(R (R Z5393 u90 90) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2960 121),Z6000,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4231,(R Z6995 u28 28),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5012 u106 106) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2253 44),(R Z5611 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3319,(R Z6196 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z593 u80 80),(R Z4511 u127 127),Z7266,(R Z593 u80 80)⟩,⟨Z1569,(R Z5136 u84 84),Z1569,Z1569⟩,⟨Z2507,(R (R Z5716 u106 106) u127 127),Z2507,Z2507⟩,⟨Z3521,Z6404,Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z4707 u127 127),(R Z7529 u28 28),Z774⟩,⟨Z1791,(R (R Z5273 u106 106) u117 117),Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3732,Z6622,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R Z6716 u80 80),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z4751 u12 12) u84 84),(R Z7646 u28 28),(R u65 Z854 65)⟩,⟨Z1857,(R Z5299 u117 117),Z1857,Z1857⟩,⟨(R u62 Z2792 62),Z5845,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,(R Z6886 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z4872 u12 12) u107 107) u117 117),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u56 Z2042 56),Z5525,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6054,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),(R Z7096 u24 24),Z387⟩,⟨(R u91 Z1388 91),(R Z5046 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z5641,Z2336,Z2336⟩,⟨Z3375,Z6272,Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z4594 u107 107),Z7340,Z641⟩,⟨(R Z1655 u80 80),(R Z5165 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2590,(R (R Z5753 u106 106) u107 107),Z2590,Z2590⟩,⟨Z3596,Z6474,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z6758,Z35⟩,⟨Z897,(R Z4782 u12 12),(R Z7709 u24 24),Z897⟩,⟨Z1899,(R Z5352 u90 90),Z1899,Z1899⟩,⟨(R u55 Z2842 55),Z5886,(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨Z288,(R (R Z4152 u84 84) u106 106),Z6909,Z288⟩,⟨Z1127,(R (R Z4899 u12 12) u117 117),Z1127,Z1127⟩,⟨(R Z2082 u120 120),Z5560,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6108,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z4416,Z7147,Z436⟩,⟨(R Z1470 u30 30),(R (R Z5075 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,(R Z5673 u107 107),Z2407,Z2407⟩,⟨Z3428,(R Z6320 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z684,(R Z4646 u127 127),(R Z7417 u80 80),Z684⟩,⟨(R u65 Z1704 65),(R (R Z5186 u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R Z5774 u106 106),Z2643,Z2643⟩,⟨Z3642,(R Z6512 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z6806,(R u65 Z67 65)⟩,⟨(R u91 Z958 91),(R Z4827 u12 12),(R (R Z7752 u28 28) u99 99),(R u91 Z958 91)⟩,⟨(R Z1950 u46 46),(R (R Z5375 u90 90) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2947 57),Z5974,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4187 u84 84) u127 127),(R Z6948 u24 24),(R u7 Z314 7)⟩,⟨Z1222,(R Z4975 u117 117),Z1222,Z1222⟩,⟨(R u44 Z2197 44),(R Z5586 u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z3208 126),Z6162,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4464,(R (R Z7238 u24 24) u28 28),(R Z515 u12 12)⟩,⟨(R u126 Z1536 126),(R (R Z5117 u84 84) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2459 44),(R Z5697 u127 127),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3489,(R Z6362 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4680 u117 117),(R Z7480 u80 80),(R u7 Z722 7)⟩,⟨Z1754,Z5233,Z1754,Z1754⟩,⟨(R u56 Z2677 56),(R Z5797 u107 107),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3690,(R Z6560 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4014 u12 12) u107 107),(R (R Z6841 u28 28) u99 99),Z160⟩,⟨Z1049,(R (R Z4848 u12 12) u127 127),Z1049,Z1049⟩,⟨Z1977,(R Z5398 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6010,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4238 u117 117),(R Z7020 u99 99),(R u71 Z331 71)⟩,⟨Z1296,(R Z5019 u106 106),Z1296,Z1296⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5616 u106 106) u127 127),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3323,(R Z6208 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4536,Z7278,(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1579 u27 27),(R (R Z5147 u84 84) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 Z2521 57),(R Z5723 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,(R Z6412 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z782,(R Z4716 u117 117),(R Z7579 u24 24),Z782⟩,⟨Z1821,(R Z5278 u107 107),Z1821,Z1821⟩,⟨(R u55 Z2722 55),(R Z5819 u117 117),(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3739,(R Z6636 u99 99),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z6732,(R u65 Z23 65)⟩,⟨Z866,(R (R (R Z4759 u12 12) u84 84) u107 107),(R (R Z7689 u24 24) u28 28),Z866⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5306 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5852 u127 127),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4115,(R Z6890 u24 24),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z4877 u12 12),Z1106,Z1106⟩,⟨Z2057,Z5537,Z2057,Z2057⟩,⟨Z3102,(R Z6062 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4312 u90 90) u127 127),Z7113,(R u1 Z401 1)⟩,⟨(R u91 Z1392 91),(R Z5052 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z5655,Z2345,Z2345⟩,⟨Z3385,(R Z6294 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z649,(R Z4602 u107 107),(R Z7356 u28 28),Z649⟩,⟨Z1659,(R Z5170 u84 84),Z1659,Z1659⟩,⟨Z2607,(R (R Z5759 u106 106) u107 107),Z2607,Z2607⟩,⟨Z3613,(R (R Z6494 u24 24) u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z6765,(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R Z4794 u12 12) u90 90),(R Z7718 u24 24),(R Z913 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5357 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z5902,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4163 u84 84),Z6920,Z293⟩,⟨(R u7 Z1143 7),(R (R Z4912 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R Z5565 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3195 126),Z6118,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z460,Z4427,Z7165,Z460⟩,⟨Z1476,(R (R Z5082 u84 84) u90 90),Z1476,Z1476⟩,⟨Z2425,(R (R Z5679 u107 107) u127 127),Z2425,Z2425⟩,⟨Z3445,(R Z6329 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z701 u80 80),Z4654,(R (R Z7441 u24 24) u80 80),(R Z701 u80 80)⟩,⟨Z1724,(R Z5195 u90 90),Z1724,Z1724⟩,⟨(R (R Z2662 u99 99) u119 119),(R (R Z5779 u106 106) u117 117),(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3649,(R Z6521 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3980 u12 12) u84 84),(R Z6818 u24 24),(R u65 Z71 65)⟩,⟨Z980,(R Z4831 u12 12),(R Z7798 u99 99),Z980⟩,⟨Z1955,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1955,Z1955⟩,⟨(R u121 Z2951 121),Z5982,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4199,(R Z6971 u24 24),(R u71 Z318 71)⟩,⟨(R Z1232 u120 120),(R Z4987 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,Z5592,Z2207,Z2207⟩,⟨(R u55 Z3229 55),(R Z6176 u80 80),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4478 u107 107),(R Z7243 u24 24),(R u91 Z522 91)⟩,⟨(R Z1547 u90 90),(R Z5122 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5703 u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z6372,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z4688,(R (R Z7512 u24 24) u28 28),(R u71 Z745 71)⟩,⟨Z1761,(R Z5254 u117 117),Z1761,Z1761⟩,⟨(R u56 Z2683 56),(R Z5802 u107 107),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3707,Z6580,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4026 u12 12),(R Z6856 u99 99),(R Z165 u12 12)⟩,⟨Z1070,(R Z4854 u12 12),Z1070,Z1070⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5403 u90 90),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6022,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4263 u90 90),Z7048,(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5023 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2308,(R Z5620 u107 107),Z2308,Z2308⟩,⟨Z3328,Z6216,Z3328,Z3328⟩⟩,⟨⟨Z606,(R (R Z4553 u106 106) u107 107),(R (R Z7297 u28 28) u80 80),Z606⟩,⟨(R u91 Z1590 91),(R (R Z5151 u84 84) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2541 121),Z5730,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6428,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R Z4731 u127 127),(R Z7586 u24 24),(R u1 Z814 1)⟩,⟨Z1825,(R (R Z5284 u107 107) u127 127),Z1825,Z1825⟩,⟨(R u55 Z2735 55),Z5826,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3753,(R Z6648 u99 99),Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37358 ok37358)
