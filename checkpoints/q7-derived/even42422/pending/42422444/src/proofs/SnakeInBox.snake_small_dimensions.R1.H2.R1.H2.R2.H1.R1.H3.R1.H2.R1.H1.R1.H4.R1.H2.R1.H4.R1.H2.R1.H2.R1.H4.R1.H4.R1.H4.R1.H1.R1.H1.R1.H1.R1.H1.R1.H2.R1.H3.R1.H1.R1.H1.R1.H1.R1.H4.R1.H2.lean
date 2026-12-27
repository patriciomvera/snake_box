import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s39057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 7010501423015074758682) (lf 90117)) (node (lf 819750800901554310) (lf 8264916049926136627228) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 13422477384) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503516619794991923246) (lf 972854491231649800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 1026915282100977708) (lf 891813892429758502) (lf 1155085)) (node (lf 7449468967) (lf 7527136367765052981292) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 125351439925338) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 127554757672968) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 112159246434380) (lf 127556906319946) (lf 1220629)) (node (lf 135802505322663) (lf 13422362676) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825607806998102042) (lf 1130488178797658132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 8781343810401557757964) (lf 3277083) (lf 3277083))) (node (node (lf 1302683) (lf 112155286732824) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 864793389076840506) (lf 106115691421873) (lf 106115691421873)) (node (lf 65428391780423) (lf 138001058709546) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408215) (lf 999900282278887444) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597573) (lf 109960491499544) (lf 6272640672762163413028) (lf 1597573)) (node (lf 58827831894059) (lf 7527172387765978988572) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 13422641224) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007667) (lf 693636807732150280) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 9328869428) (lf 8191327237512327004198) (lf 385041)) (node (lf 4362477613) (lf 8412634126500250615852) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 126459138850916) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 15570763784) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 123154631229530) (lf 7969903275824812474438) (lf 86871553228934)) (node (lf 34638576115755) (lf 1026943867054456884) (lf 34638576115755) (lf 34638576115755)) (node (lf 15034212510) (lf 1130494776001740822) (lf 15034212510) (lf 15034212510)) (node (lf 3195179) (lf 936849886958714892) (lf 3195179) (lf 3195179))) (node (node (lf 15101075601) (lf 102261695397912) (lf 15101075601) (lf 15101075601)) (node (lf 5033746499) (lf 1026922976333479994) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1130525564072607792) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 6125012669280108625942) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 85770967089180) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 26941055082509) (lf 1026906483659063324) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 9150593979034708475980) (lf 13758980237) (lf 13758980237)) (node (lf 991349) (lf 855768595756695560) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 1008906381418037302) (lf 909828291610361904) (lf 1695879)) (node (lf 3691421747) (lf 8486511174787770613804) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 137999044263944) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 999913472794427400) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 15033171979) (lf 8191327260602071187536) (lf 85232590957989897477251082)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321425) (lf 1130507970409906202) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 6272568606372032331796) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1008918473160097816) (lf 11476967587) (lf 11476967587)) (node (lf 1679561) (lf 900825485704495168) (lf 1679561) (lf 1679561)) (node (lf 128108541542600) (lf 1130517868430622782) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391851) (lf 7674593214670058078230) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 1035913685531148316) (lf 8191246171619522560036) (lf 1630343)) (node (lf 130303739076749) (lf 94565113954348) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1035951066443415638) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 1071946878649925640) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1712273) (lf 12483387450) (lf 1044953872617635888) (lf 1712273)) (node (lf 30239992635415) (lf 1116992771199516724) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987383320) (lf 666609718919331852) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 7305577262904345001996) (lf 3293455) (lf 3293455))) (node (node (lf 10537361557) (lf 864776894657298456) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405487) (lf 1116992771199778870) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 1130517866685792292) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7969732111551181389844) (lf 3260743) (lf 3260743))) (node (node (lf 125905692565637) (lf 1035951066443415576) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 126456722931776) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 1130525566220091472) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 7305766419586253045782) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 9060401163) (lf 8191102050933888303130) (lf 548871)) (node (lf 8486322024707295297670) (lf 85767947190300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077641) (lf 1117002666804461640) (lf 15638077641) (lf 15638077641)) (node (lf 16040706222) (lf 747678904554258440) (lf 16040706222) (lf 16040706222))) (node (node (lf 81000834017446539126980612) (lf 11543085067) (lf 999900283486847014) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 9150449846254446313516) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 136347495776346) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007725) (lf 909823886718533640) (lf 1007725) (lf 1007725))) (node (node (lf 10182728842672787832836) (lf 112157300195339) (lf 1071971072872398928) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 1026932871938015284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1130500273425743892) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 828753600296828940) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 125351036878872) (lf 10671579287) (lf 10671579287)) (node (lf 12953575601) (lf 8265042167208377647162) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 1130517867088445482) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227993) (lf 8191246162823429537812) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597575) (lf 6039994379) (lf 7453232293481722200100) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 900805694495195164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263322349706) (lf 1026932871938097228) (lf 113263322349706) (lf 113263322349706)) (node (lf 111830139851395718072385586) (lf 792716001010696200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385031) (lf 126453166161972) (lf 1071984265803972646) (lf 385031)) (node (lf 4362477585) (lf 1008900880974135340) (lf 4362477585) (lf 4362477585)) (node (lf 1728661) (lf 15435907174) (lf 1728661) (lf 1728661)) (node (lf 3195139) (lf 999903577189629960) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 9329000538) (lf 7969930297422576746566) (lf 13745439023113)) (node (lf 11585104751532957909034) (lf 125351439925300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 7453376395475658784780) (lf 3440941) (lf 3440941))) (node (node (lf 1008911880251736208) (lf 1026926274868150296) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1663171) (lf 123157785346106) (lf 1663171) (lf 1663171)) (node (lf 135805189808295) (lf 138001998348358) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539297) (lf 6125057705276382412822) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 819740903416971292) (lf 1044931881579446308) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 123155772080156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15906480269) (lf 9150611993433217990732) (lf 15906480269) (lf 15906480269)) (node (lf 8121147495) (lf 127553683800072) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 900822189384204346) (lf 127555698294832) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1026915280154820652) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 138000118136840) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 1071975465952673800) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 15435874315) (lf 1044957173836922968) (lf 102814874558611)) (node (lf 12953559213) (lf 8265042165009354391606) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 1130522264061280282) (lf 17248821465) (lf 17248821465)) (node (lf 3277119) (lf 7305586274501646270484) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 6040502296) (lf 12013854883) (lf 12013854883)) (node (lf 1679493) (lf 112163071557696) (lf 1679493) (lf 1679493)) (node (lf 61030211084363) (lf 1130534361105285182) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 6494019608349008805910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899086345) (lf 94567060111404) (lf 8191327236412815376420) (lf 4899086345)) (node (lf 8707709976289488486540) (lf 7527091331768779194412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 1035953265466703958) (lf 16040730831) (lf 16040730831)) (node (lf 136905775456441) (lf 855775192826560520) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 105562176667712) (lf 1071984266475061296) (lf 1812111379)) (node (lf 65424633159703) (lf 102260621656116) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 8191020978444014092300) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 85769020735512) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084410014100092207262) (lf 12214550582) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604257418382426148) (lf 1130496976098770982) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162443) (lf 7453232284685629177876) (lf 3162443) (lf 3162443))) (node (node (lf 125355399856260) (lf 1035953265466703896) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177416278150) (lf 918844281186779208) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 892973) (lf 1130534362850115672) (lf 892973) (lf 892973)) (node (lf 3473785) (lf 1044943975268007958) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 9060122648) (lf 891813891624452122) (lf 286739)) (node (lf 3288637449) (lf 819740899860201500) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 1008916274808094792) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 855765297221763080) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552835717) (lf 109960223064116) (lf 7674737338654227218470) (lf 112711552835717)) (node (lf 16040452267) (lf 900814489514475564) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 1026943867457142880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 127555160375304) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 9328869462) (lf 1071978769453793374) (lf 1237015)) (node (lf 136902151184567) (lf 123151745466420) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1130514567077117972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 7969759128750899150860) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 100061329932312) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 8412634134196832010298) (lf 12953559225) (lf 12953559225)) (node (lf 135805726957799) (lf 1130534359763107882) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440987) (lf 8191291198819703324692) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 126452897726488) (lf 6494019616045590200356) (lf 1335443)) (node (lf 783720904639398026) (lf 8412634117704157593628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140365) (lf 1008918473160212556) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023603) (lf 936831191234035720) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 837769590141796363) (lf 1044931881982099498) (lf 1302673)) (node (lf 106114751766673) (lf 1116987273641639980) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 137999850315814) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 972886377069330440) (lf 3260675) (lf 3260675))) (node (node (lf 1261056275853262868) (lf 1106010) (lf 1044953874094030918) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 868404) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 1130525562327777302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391797) (lf 8191264172823892541452) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 918844280247222296) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 126456320278586) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 138002669437008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 7010501420816051503126) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1351813) (lf 85770967367708) (lf 936849888569327652) (lf 1351813)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 13691076684) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 101166075904008) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 102263641817146) (lf 7969885249331675054128) (lf 5435957261)) (node (lf 837769598262853778) (lf 1116987273641803820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106505241) (lf 138001997414408) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 837755303000948874) (lf 1106026) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130494776941264932) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 8781325800401094754324) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 7114244120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 1026926274868363328) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 1130534361642156102) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 7674638250666331865110) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 837764098019508268) (lf 828759099599880230) (lf 106507)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 15435874390) (lf 14966972615) (lf 14966972615)) (node (lf 141303956054201) (lf 972868784883023880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013707411) (lf 109960491614280) (lf 972881985465417790) (lf 12013707411)) (node (lf 105015777091763) (lf 1026926274868150324) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398212635) (lf 138001058463756) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 6272568601973985820684) (lf 3277079) (lf 3277079))) (node (node (lf 846763051944411276) (lf 918828887084204056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 123157516910646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789605) (lf 1130512369261789222) (lf 15369789605) (lf 15369789605)) (node (lf 3391821) (lf 828759098391920660) (lf 3391821) (lf 3391821))) (node (node (lf 3691307043) (lf 15435874328) (lf 3691307043) (lf 3691307043)) (node (lf 44535120453641) (lf 918844282260521032) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 693631310173929480) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 1044949472826228758) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 102258473893899) (lf 8191210137324945391642) (lf 1106053)) (node (lf 162730942431240) (lf 7379535384781250838556) (lf 162730942431240) (lf 162730942431240)) (node (lf 99739700883462732043010058) (lf 125357748158536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 972858889278226440) (lf 1007735) (lf 1007735))) (node (node (lf 7527046280383705464964) (lf 9060401204) (lf 8781559997477323096102) (lf 7527046280383705464964)) (node (lf 1450033) (lf 109962706092076) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 1117015860944126048) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 111063023042568) (lf 2105533) (lf 2105533))) (node (node (lf 84023517438318590189256710) (lf 126450683002891) (lf 1044943977952362558) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 704564) (lf 16644513974) (lf 16644513974)) (node (lf 12913153249393488019486) (lf 1130525562193559572) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408169) (lf 7969786150348663422988) (lf 3408169) (lf 3408169))) (node (node (lf 15101075615) (lf 12214255640) (lf 15101075615) (lf 15101075615)) (node (lf 17248559289) (lf 112162668904506) (lf 17248559289) (lf 17248559289)) (node (lf 135805324288167) (lf 1130514568956166192) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277151) (lf 8781623037976501747732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 7969759141945038684196) (lf 1089541)) (node (lf 1417261) (lf 85767947468828) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802504204) (lf 1117004865827717196) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1859795) (lf 1071939182068416520) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 100064618528822) (lf 1071957877793341482) (lf 1433739)) (node (lf 864788446912544912) (lf 94565114265644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 138002266234954) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 972888576092618760) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 1035951068658057312) (lf 8191291228506517274698) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 837769592289312822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401323098192) (lf 1130494776270176282) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522869) (lf 1071984264059142156) (lf 3522869) (lf 3522869))) (node (node (lf 6644097059) (lf 109958276907032) (lf 6644097059) (lf 6644097059)) (node (lf 1646787) (lf 900825484362317888) (lf 1646787) (lf 1646787)) (node (lf 128108608659657) (lf 16846225592) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408231) (lf 1044925283570057238) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 85771235835932) (lf 1071957877390688292) (lf 319495)) (node (lf 97318390243469) (lf 918828887084269612) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 126450683035734) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 936838887815544840) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 1035930177937129530) (lf 7969930285327948841008) (lf 1187981)) (node (lf 1387172460461588500) (lf 918834384642424884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769369) (lf 138003608223752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383))) (node (node (lf 51129237020685) (lf 16643981323) (lf 51129237020685) (lf 51129237020685)) (node (lf 11732417495893935505438) (lf 1008906378532274230) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 138001058660388) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 828752501322055700) (lf 3547567) (lf 3547567))) (node (node (lf 6778363941) (lf 125351037190168) (lf 6778363941) (lf 6778363941)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 138004280197194) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359091) (lf 909828289865531414) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 94564040146955) (lf 7969786164642314584102) (lf 1155211)) (node (lf 3154468903) (lf 7527109346167288709164) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1035951066443415642) (lf 1712209) (lf 1712209)) (node (lf 1153058410315055288) (lf 101166478606344) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161207443) (lf 1035937874518523976) (lf 999907981276201030) (lf 14161207443)) (node (lf 101717107859607) (lf 109956934729780) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 1130517865075179532) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 6272586616372495335436) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1116987273641295896) (lf 6375596059) (lf 6375596059)) (node (lf 21475369022) (lf 126456051843126) (lf 21475369022) (lf 21475369022)) (node (lf 15906676901) (lf 1130525563401519142) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 8191147083631627206676) (lf 3211601) (lf 3211601))) (node (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477229061658451976) (lf 1008916274136924232) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1957999) (lf 792710503452475400) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 8781650060673777647638) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 7969732114849716273178) (lf 155653)) (node (lf 1035923583015338118) (lf 900805692213329948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 1026930672914874440) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 127552744161288) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 1026915279751708683) (lf 909828290939273254) (lf 42334217805837)) (node (lf 7449600047) (lf 864785692227010604) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 15301640282) (lf 6510223433) (lf 6510223433)) (node (lf 1007707) (lf 101166881308680) (lf 1007707) (lf 1007707))) (node (node (lf 29138736029715) (lf 112156226453515) (lf 972891881070067792) (lf 29138736029715)) (node (lf 135802505322647) (lf 112155958018100) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 1130493676355878932) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 7674584201973245181964) (lf 3293467) (lf 3293467))) (node (node (lf 1302679) (lf 5771788312) (lf 1302679) (lf 1302679)) (node (lf 12953575613) (lf 864793390150582330) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 1130507971483648042) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7969849205141493235732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138823) (lf 9060401176) (lf 828753601907441700) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 900805693153017884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 136352864600136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 738672804676943880) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 123154362794036) (lf 1044953871946547238) (lf 647185)) (node (lf 3288702993) (lf 918828889097732140) (lf 3288702993) (lf 3288702993)) (node (lf 1728659) (lf 1117018059967381604) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 130854232637448) (lf 17248821441) (lf 17248821441))) (node (node (lf 100065692762246) (lf 125351037190155) (lf 8191264204709729747014) (lf 100065692762246)) (node (lf 34638576115739) (lf 123152416636980) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 1130496975025029142) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 972878683977744396) (lf 3309867) (lf 3309867))) (node (node (lf 105563720745104) (lf 12482723864) (lf 105563720745104) (lf 105563720745104)) (node (lf 5570617411) (lf 1035930175722438714) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 138004279984176) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 7010456384819777716246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 85771235524636) (lf 7453277329477995986980) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 1035913683048022044) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15906513101) (lf 123158993305676) (lf 15906513101) (lf 15906513101)) (node (lf 958565) (lf 891797393312530440) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 12214919222) (lf 936849889374634032) (lf 1433759)) (node (lf 3959857203) (lf 1008900881645305900) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 90168208162824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 127557308121096) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 125351439925259) (lf 1044953874765119568) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 7527172402059630149686) (lf 12953559227) (lf 12953559227)) (node (lf 17248821471) (lf 1130512368456482842) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 6493929535256949604372) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 1026932871938015256) (lf 12013838499) (lf 12013838499)) (node (lf 1876169) (lf 109964048269376) (lf 1876169) (lf 1876169)) (node (lf 1117020816129425608) (lf 1130522266477199422) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441003) (lf 7969741119849947774998) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1677795333) (lf 1116978478555529244) (lf 7969930278730879074340) (lf 1677795333)) (node (lf 6936768500368374268044) (lf 1116987273641361452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 123152416637014) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144792) (lf 765703198936973320) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14027202705) (lf 900825487650652224) (lf 8781623053369664536624) (lf 14027202705)) (node (lf 34638307581975) (lf 12214255668) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1130484879725854732) (lf 15101272265) (lf 15101272265)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 10537361549) (lf 900805692213133336) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405471) (lf 12214517814) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 1130525563267301412) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 6494001592850987663380) (lf 3293511) (lf 3293511))) (node (node (lf 94569074278532) (lf 123152416636952) (lf 94569074278532) (lf 94569074278532)) (node (lf 927851487757353094) (lf 12885770304) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 138004280246352) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 7969849206241004863510) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 85771235328024) (lf 7453250302382673575962) (lf 155659)) (node (lf 3288653861) (lf 1008892084880834588) (lf 3288653861) (lf 3288653861)) (node (lf 15638143177) (lf 13422510152) (lf 15638143177) (lf 15638143177)) (node (lf 131407076245678) (lf 765693303332175880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017453136398098442) (lf 11543863340) (lf 127555698212902) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 105564659515436) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 868442) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007709) (lf 936845484885409800) (lf 1007709) (lf 1007709))) (node (node (lf 10537312403) (lf 13690830859) (lf 999917876880851032) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 112157300195380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 138001058529300) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 1044926382410612748) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 136347495333912) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 9150485882748046737466) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 1130522265135022122) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277145) (lf 1044943975133790228) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 9328869400) (lf 7674593222366639472676) (lf 1204363)) (node (lf 102816082665643) (lf 109961632350236) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1035940071327055948) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 101165136265224) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 9329000500) (lf 828759099868315690) (lf 81605370723245044590002182)) (node (lf 532529) (lf 1026915279752052780) (lf 532529) (lf 532529)) (node (lf 1777813) (lf 136354877866086) (lf 1777813) (lf 1777813)) (node (lf 3219847) (lf 127556100014088) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 136348502523994) (lf 8191291226307494019142) (lf 48929945346069)) (node (lf 11585104751532957909018) (lf 1117018059967332404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051153) (lf 1130512368188047382) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457325) (lf 7969885229540465754124) (lf 3457325) (lf 3457325))) (node (node (lf 123158188507280) (lf 1035933474257109016) (lf 123158188507280) (lf 123158188507280)) (node (lf 1728707) (lf 1026922976736215098) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 138002266783818) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 6272631657866327261206) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155205) (lf 837755296490422283) (lf 855785095276511268) (lf 1155205)) (node (lf 97318390292645) (lf 125354795368476) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 125358016593996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147479) (lf 747687700647411720) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 918836587893719098) (lf 1071957878195994672) (lf 1187857)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 138000520839176) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 127558247759880) (lf 3326217) (lf 3326217))) (node (node (lf 6862900449933387776138) (lf 136348502524010) (lf 8781650096957661364312) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 109963377180726) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 1130525562596212762) (lf 17248821457) (lf 17248821457)) (node (lf 3309887) (lf 7453160227091591118868) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 123151745466392) (lf 15235080355) (lf 15235080355)) (node (lf 1876101) (lf 105559156768832) (lf 1876101) (lf 1876101)) (node (lf 61030211084331) (lf 1130514570432561222) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309935) (lf 7969759134248457289750) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899151881) (lf 94561490010123) (lf 8781623046772594769956) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 819749695953223724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 125351439925334) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 891803990382395400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 12886007872) (lf 891817192172601406) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1035930175722176564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007624) (lf 1130494775330652172) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 1044916486805815308) (lf 3162391) (lf 3162391))) (node (node (lf 10537312397) (lf 94561490010136) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299327662) (lf 8486511180285328752694) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603345245797105700) (lf 1130500274633703462) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3195211) (lf 7674593213570546450452) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 125351439925272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 8265060189303468556360) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 1130534363252768862) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 7969903249436533407766) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 9328558104) (lf 909828290133966874) (lf 548883)) (node (lf 162730942447652) (lf 819740900128636956) (lf 162730942447652) (lf 162730942447652)) (node (lf 50032947060803) (lf 9150593976835685220424) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317522370640) (lf 891794094777597960) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 112711552966797) (lf 109955995041803) (lf 7969885243834116915238) (lf 112711552966797)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 125359358771296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056429) (lf 1071953475719790600) (lf 2056429) (lf 2056429))) (node (node (lf 47830836387863) (lf 123154362794070) (lf 130857454469230) (lf 47830836387863)) (node (lf 12886417590) (lf 125351037157428) (lf 12886417590) (lf 12886417590)) (node (lf 53332690001951) (lf 936830094205911060) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 1044928581433901068) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 1008906378532012056) (lf 14966841503) (lf 14966841503)) (node (lf 12953559217) (lf 8486421110491804434490) (lf 12953559217) (lf 12953559217)) (node (lf 131407277777095) (lf 138001058758704) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 1044949472692011028) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 126453166161944) (lf 828755800930730020) (lf 1597587)) (node (lf 837765199746654346) (lf 8486421093999130017820) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124504285802504266) (lf 1026932871938129996) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2056419) (lf 972859988789870600) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 837769595577647158) (lf 8781442906086034505770) (lf 1433745)) (node (lf 864788446912544912) (lf 11543429164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 138000118751274) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 999907975236206600) (lf 3285391) (lf 3285391))) (node (node (lf 1261056275853246472) (lf 737291) (lf 1044957172628963398) (lf 1261056275853246472)) (node (lf 105015911276699) (lf 16643981364) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348696) (lf 138004279771158) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 1044946173620207628) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 109957203165208) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 12483117114) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266164902) (lf 118759604838488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506533) (lf 7674584207470803320854) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 85767678558219) (lf 972878685588357156) (lf 1105927)) (node (lf 130303739125925) (lf 819749693805723692) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 136353133035596) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 855774093314916360) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 102260621656075) (lf 8191246178216592326704) (lf 3288473609)) (node (lf 1387172460461703204) (lf 11543593004) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882073) (lf 138002265882632) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 837756402512576650) (lf 868363) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 918834386655871030) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1130496975964553252) (lf 6778806339) (lf 6778806339)) (node (lf 3473729) (lf 6125012668180596998164) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 136347495612440) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 105560230543424) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609034) (lf 1130517869235929162) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457393) (lf 7969786155846221561878) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 900814492534374444) (lf 7305703377987562766374) (lf 221195)) (node (lf 3288719399) (lf 819749697295401004) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 136347495776342) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 999890383049900040) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 109957203165195) (lf 909835988728627270) (lf 14161191059)) (node (lf 101717107957927) (lf 105560230330420) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 1130507969470382092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 6493929530858903093260) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 94563771711512) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 8486529194683838267446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906709733) (lf 1130514568285077542) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 7453277320681902964756) (lf 3457357) (lf 3457357))) (node (node (lf 6912532515) (lf 136347495776280) (lf 6912532515) (lf 6912532515)) (node (lf 48933166964745) (lf 9150503904843137646664) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 738667307118723080) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 8191327228716233981974) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 102263909990424) (lf 7969885237237047148570) (lf 1138821)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1035937872572366920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 999880487445102600) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 5771788299) (lf 7969930279830390702118) (lf 7527046286980976582794)) (node (lf 3288719405) (lf 918828887755554860) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229187940496) (lf 15033253984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941693) (lf 114361557975048) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279848181766) (lf 136348502523990) (lf 8191327250706466537534) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 123151745499188) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913148743045081579550) (lf 1130534358286712852) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424553) (lf 1044931879968833548) (lf 3424553) (lf 3424553))) (node (node (lf 12953297041) (lf 918836583665713176) (lf 12953297041) (lf 12953297041)) (node (lf 17248559281) (lf 102260621885498) (lf 17248559281) (lf 17248559281)) (node (lf 128108608413863) (lf 936845487771353136) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 1044957169273520148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 1105944) (lf 1044928583044513828) (lf 872488965)) (node (lf 26941055131685) (lf 1026906483659030556) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 13690945612) (lf 14027432139) (lf 14027432139)) (node (lf 1859763) (lf 747682203089190920) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 100061598367755) (lf 1044957170749915178) (lf 1695883)) (node (lf 105564995960976) (lf 1116987273641672748) (lf 105564995960976) (lf 105564995960976)) (node (lf 65427317907527) (lf 137998104625160) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 127556905418760) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 123154631311456) (lf 1044953874362466378) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 8486340043499488362550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025179345) (lf 1130496975293464602) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 5682272796012252938260) (lf 3359031) (lf 3359031))) (node (node (lf 3422904355) (lf 1117002666804314136) (lf 3422904355) (lf 3422904355)) (node (lf 1679555) (lf 900825484630753344) (lf 1679555) (lf 1679555)) (node (lf 136904835915977) (lf 138004682702958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 6494001593950499291158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 1008892087766876188) (lf 7969849213937586257956) (lf 581639)) (node (lf 130304007577765) (lf 94563771777068) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 7114276950) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 972867685371379720) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 102263910383674) (lf 8191291214212866113584) (lf 11879456909)) (node (lf 1499191) (lf 100061329932340) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 16846225416) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 6493920523659648335884) (lf 3211535) (lf 3211535))) (node (node (lf 1279072873654468628) (lf 16644137080) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11732417495893667069982) (lf 1026920777310191670) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 1130507971080994852) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7010501419716539875348) (lf 3162439) (lf 3162439))) (node (node (lf 6778429477) (lf 7114276888) (lf 6778429477) (lf 6778429477)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1130534361910591562) (lf 1941613) (lf 1941613)) (node (lf 3391859) (lf 936849887629803542) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1269899) (lf 94567328858156) (lf 1044931881713664038) (lf 1269899)) (node (lf 4228243499) (lf 837764094462738476) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 1117015860944044122) (lf 5436465225) (lf 5436465225)) (node (lf 1121531562716496056) (lf 891806189405683720) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013756563) (lf 109960223342664) (lf 127556637884486) (lf 12013756563)) (node (lf 135802102669479) (lf 1008916274136809524) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1130525561656688652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 6493947545257412608012) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 11543085080) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 12214681654) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070778040484) (lf 138004279902246) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244369) (lf 891813891221798932) (lf 3244369) (lf 3244369))) (node (node (lf 127005338427555) (lf 7527046286976412385308) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1026930672914841672) (lf 14027399367) (lf 14027399367)) (node (lf 7449960551) (lf 101164465094664) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 6272631660065350516762) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 94567060045835) (lf 828753601236353050) (lf 286725)) (node (lf 1035927981061849222) (lf 918820090991247388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 1035937872303833160) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040902830) (lf 675621309442588680) (lf 16040902830) (lf 16040902830))) (node (node (lf 80999653353768227677749252) (lf 94565113888779) (lf 936849888703545382) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 864785692495446060) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 126450951569498) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007675) (lf 855780690384781320) (lf 1007675) (lf 1007675))) (node (node (lf 29139004497941) (lf 112159514902604) (lf 999913478834339920) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 112156226453556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 1130494775867523092) (lf 6241869901) (lf 6241869901)) (node (lf 3326235) (lf 7969732107153134878732) (lf 3326235) (lf 3326235))) (node (node (lf 1564831) (lf 6040223768) (lf 1564831) (lf 1564831)) (node (lf 106115691389105) (lf 7527172404258653405242) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 1130512369530224682) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 7674737328758622568468) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 5771558923) (lf 7010510435711887654948) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 900805693421453340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263389532298) (lf 112156226535500) (lf 113263389532298) (lf 113263389532298)) (node (lf 811059) (lf 747680004065902600) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 123154631229492) (lf 8781623047872106397734) (lf 385035)) (node (lf 401453) (lf 9150503889449974857772) (lf 401453) (lf 401453)) (node (lf 1777875) (lf 15301689444) (lf 1777875) (lf 1777875)) (node (lf 141303889002688) (lf 891817184522125320) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 100066162565254) (lf 125353654517850) (lf 1044946177512521798) (lf 100066162565254)) (node (lf 34638576050203) (lf 1117015860944044084) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 1130500273559961622) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375405) (lf 127555697999884) (lf 3375405) (lf 3375405))) (node (node (lf 123155906789520) (lf 918839882200645656) (lf 123155906789520) (lf 123155906789520)) (node (lf 6644359235) (lf 102261695660090) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 1130534360165761072) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 8191048005539336503318) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 819740903148535836) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 85769021243420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027432077) (lf 8486529206778466173004) (lf 14027432077) (lf 14027432077)) (node (lf 958517) (lf 909811792090447880) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 864793387331960843) (lf 972878686393663536) (lf 1695903)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 137999715434504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 999917870841004040) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 15301640203) (lf 1044957173300052048) (lf 87421711769747)) (node (lf 12685107373) (lf 900819986804178998) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 1130514567479771162) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211583) (lf 828744804740546580) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 112157300195352) (lf 15235063971) (lf 15235063971)) (node (lf 1646725) (lf 918839884214009920) (lf 1646725) (lf 1646725)) (node (lf 136355080093896) (lf 1130525565012131902) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457387) (lf 8191102048734865047574) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1677860873) (lf 10469212171) (lf 8191291207615796346916) (lf 1677860873)) (node (lf 8707709976289488486564) (lf 11543150636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 1117015860944044118) (lf 14027448519) (lf 14027448519)) (node (lf 141303956299961) (lf 792724797103849480) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1204243) (lf 900825487919087680) (lf 1044957171152568368) (lf 1204243)) (node (lf 65425170161703) (lf 900822184887795764) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1130485979237498892) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 7674512144379207122956) (lf 3178773) (lf 3178773))) (node (node (lf 12684861595) (lf 85767678558232) (lf 12684861595) (lf 12684861595)) (node (lf 105015911309487) (lf 1008906378532306998) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 127554355683364) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 828753600833699860) (lf 3342663) (lf 3342663))) (node (node (lf 125355869642914) (lf 1117015860944044056) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893029) (lf 1130534362313244752) (lf 893029) (lf 893029)) (node (lf 3424633) (lf 8191210135125922136086) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 94567060045848) (lf 7010555466210603302938) (lf 286731)) (node (lf 2617548809) (lf 10469408796) (lf 2617548809) (lf 2617548809)) (node (lf 128107668971721) (lf 8412724213885960978504) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407076245678) (lf 792714901499052040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 100064886702132) (lf 1071957877524906022) (lf 95118293082253)) (node (lf 11745452199) (lf 7527172396562072010796) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 16643981402) (lf 123709085556937) (lf 123709085556937)) (node (lf 893021) (lf 972874282441244680) (lf 893021) (lf 893021))) (node (node (lf 10537312389) (lf 9060434006) (lf 127557845844056) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 13690830900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1130507970007253012) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 426008) (lf 14966579355) (lf 14966579355)) (node (lf 17248559295) (lf 109963645616186) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643271) (lf 1130525563669954602) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 7969903248337021779988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 123154362794008) (lf 7969741127546529169444) (lf 1335435)) (node (lf 102815948431523) (lf 918820091662532636) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132727140427) (lf 112157300277324) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023651) (lf 855766396733407240) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 136348502523956) (lf 7674638261661448142890) (lf 1187979)) (node (lf 401425) (lf 1035922479141011500) (lf 401425) (lf 401425)) (node (lf 14497235092) (lf 16643981418) (lf 14497235092) (lf 14497235092)) (node (lf 3227907) (lf 1071961172301299720) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 136348770959450) (lf 1044949476047454278) (lf 48929945346057)) (node (lf 11585104749883086422042) (lf 15301640244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018385) (lf 1130514567211335702) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7674755338759085572108) (lf 3522861) (lf 3522861))) (node (node (lf 123158188490896) (lf 105560230330392) (lf 123158188490896) (lf 123158188490896)) (node (lf 1859779) (lf 125356808634426) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 114361558278224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 6493992586751244533782) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 837755301926486044) (lf 891813892295540772) (lf 11074183301)) (node (lf 97318390292621) (lf 126454307012636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 126457528238156) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 765702099425329160) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 102260353220619) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 12550824099) (lf 125355869110316) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 16845832200) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1071978764487606280) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 1071984269159415896) (lf 711654513434574986)) (node (lf 12684992669) (lf 918834385313693750) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 138004279803930) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 125351037157400) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878649868420) (lf 1026926274868330560) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61030076801099) (lf 1130517868967493702) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342703) (lf 828759098526138390) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328546860) (lf 1071984265669754916) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 8264961094718503436332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 15301640278) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185305) (lf 909818389160312840) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659219) (lf 12885426187) (lf 909831590682116158) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 12482723892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189259) (lf 1130496974353940492) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211543) (lf 8781316788803793485836) (lf 3211543) (lf 3211543))) (node (node (lf 12684861589) (lf 864785690750451736) (lf 12684861589) (lf 12684861589)) (node (lf 864796144299327646) (lf 1008906379203444790) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603345246266892324) (lf 138001058676774) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3260747) (lf 7969741118750436147220) (lf 3260747) (lf 3260747))) (node (node (lf 125355869642884) (lf 15301640216) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 8412634141893413404744) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 138004683096174) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 7969930271034297679894) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 100064618266648) (lf 936849887898239002) (lf 548899)) (node (lf 162730271342600) (lf 8264961085922410414108) (lf 162730271342600) (lf 162730271342600)) (node (lf 58829979623499) (lf 123158724870216) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317522370608) (lf 909808493555515400) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 6346382602072256233604) (lf 109960491499572) (lf 8191246172719034187814) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8412616112101741101100) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 9150621011627589025888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056381) (lf 104465953177608) (lf 2056381) (lf 2056381))) (node (node (lf 47832447000599) (lf 125353386082390) (lf 7969885257028256448574) (lf 47832447000599)) (node (lf 136352328261814) (lf 126450683002932) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909938767) (lf 936830094608564244) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 828759097855049740) (lf 3309863) (lf 3309863))) (node (node (lf 12953313437) (lf 1026920777309929496) (lf 12953313437) (lf 12953313437)) (node (lf 12953526449) (lf 918836585679126586) (lf 12953526449) (lf 12953526449)) (node (lf 131407277777063) (lf 1130507971886301232) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 8191327227616722354196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 9060565016) (lf 7010528450110397169700) (lf 1597603)) (node (lf 837764100167843978) (lf 918820093004709916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249052440094493458444) (lf 1035940071327088716) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056403) (lf 999881586956746760) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 864791188308672523) (lf 936849888971980842) (lf 1695889)) (node (lf 105564995961004) (lf 1008900880974168108) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106488855) (lf 138000521404464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 127556636950536) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1138778) (lf 8781650087062056714310) (lf 1269787)) (node (lf 105015911211163) (lf 7379535399074901999670) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348688) (lf 1130534358420930582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473717) (lf 8781559983183671934988) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 1008916274136809496) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 138003206307928) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 7969732112650693017622) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 85771235803164) (lf 999900283352629284) (lf 73735)) (node (lf 130303739125901) (lf 864785690750517292) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 123151745499222) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 891802890870751240) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 102263910252602) (lf 1044943977012838448) (lf 5435957257)) (node (lf 1387172460461703188) (lf 136350985551916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 138002668584968) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1138794) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 112162400469046) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806307) (lf 1130500274499485732) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 6125057704176870785044) (lf 3506497) (lf 3506497))) (node (node (lf 3557072931) (lf 704536) (lf 3557072931) (lf 3557072931)) (node (lf 56630687899719) (lf 1116998268757950528) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 1130522267282505802) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3482023) (lf 8191147084731138834454) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 7453277330577507614758) (lf 352267)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 868438) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315186392) (lf 127554489204744) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 936857586492899398) (lf 10403111059)) (node (lf 105015777091751) (lf 12885426228) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130512367516958732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 6051225687487578062860) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1008900880973791256) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 125356540198966) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 1130517866820010022) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490125) (lf 7674638249566820237332) (lf 3490125) (lf 3490125))) (node (node (lf 3691372583) (lf 868376) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852041) (lf 112163608428616) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 747674506507681800) (lf 15906480301) (lf 15906480301)) (node (lf 3391869) (lf 1044953870872805398) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 105557411430411) (lf 1044943975536443418) (lf 1204357)) (node (lf 58827026571307) (lf 837755298638151708) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 126457259802696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 127553281097736) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 9328836660) (lf 8191291208715307974694) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 918828888023990316) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 140754267504828) (lf 118759604551688) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 84023517546408279781031942) (lf 1106006) (lf 1071984267414585406) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 136347495645236) (lf 16644571321) (lf 16644571321)) (node (lf 15034212558) (lf 1130488178931875862) (lf 15034212558) (lf 15034212558)) (node (lf 3457321) (lf 8781442889593360089100) (lf 3457321) (lf 3457321))) (node (node (lf 15100780689) (lf 102260621656088) (lf 15100780689) (lf 15100780689)) (node (lf 9445602264933595545776) (lf 1026922976333447226) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526599) (lf 1130517867491098672) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342687) (lf 8781650059574266019860) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 1138712) (lf 828759099465662500) (lf 1409359877)) (node (lf 26941055131661) (lf 1035913683047989276) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 8486511192379956658252) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 792718200033984520) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 100064886997046) (lf 855785096081817648) (lf 1302663)) (node (lf 105564995944592) (lf 11543461932) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641372183) (lf 137998641561608) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 1071967769371164680) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 1044957172897398858) (lf 85231410240267290920763402)) (node (lf 9224227824150619963546) (lf 837769593363054646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321433) (lf 1130500273828397082) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 6051207677487115059220) (lf 3359035) (lf 3359035))) (node (node (lf 6644129827) (lf 13422362648) (lf 6644129827) (lf 6644129827)) (node (lf 15369609411) (lf 8265042170506912530496) (lf 15369609411) (lf 15369609411)) (node (lf 136904835899593) (lf 1130512370872401982) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506535) (lf 828753600967917590) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1237127) (lf 1026906486007955484) (lf 7674737337554715590692) (lf 1237127)) (node (lf 130304007577741) (lf 94564040212524) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 737366) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 999889283538255880) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940557) (lf 12483354682) (lf 8781587024572645507120) (lf 14026940557)) (node (lf 34638307680295) (lf 1008906378532012084) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900407449987498056) (lf 138004682096648) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244303) (lf 828743704692031500) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654468620) (lf 85765396856856) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11732412989545260630046) (lf 1035927976699150390) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 1130512369127571492) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7305649324896429572116) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 737304) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1026926275271098432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893035) (lf 972891876573773904) (lf 893035) (lf 893035)) (node (lf 3424627) (lf 972878684648833046) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1400971) (lf 1008900883591462956) (lf 8781442903887011250214) (lf 1400971)) (node (lf 7449468971) (lf 837764094731173932) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 15033172058) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058409375531192) (lf 909820588183601160) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 936859785516154954) (lf 14161240211)) (node (lf 105015642841255) (lf 1026930672914726964) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357895706) (lf 1130534357749841932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 7305604284502109274124) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 105557411659800) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 136351656640566) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 936849887495585812) (lf 3342673) (lf 3342673))) (node (node (lf 127005875298467) (lf 774704903586414620) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 109958277021768) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 891789696731021320) (lf 7449927759) (lf 7449927759)) (node (lf 3506557) (lf 6493992588950267789338) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 112159246352395) (lf 7969741122048971030554) (lf 548869)) (node (lf 1035927981531652230) (lf 85767678754844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564335817) (lf 109958277054536) (lf 14564335817) (lf 14564335817)) (node (lf 131407076245678) (lf 738671705165299720) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 94567328989228) (lf 972878685722574886) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 15435874394) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 891809487940616200) (lf 2056379) (lf 2056379))) (node (node (lf 29138736029701) (lf 1008918476045942860) (lf 127557308973136) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 1008918473160097844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1130496974890811412) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 1044925282898968588) (lf 3375389) (lf 3375389))) (node (node (lf 1826975) (lf 123151745187864) (lf 1826975) (lf 1826975)) (node (lf 12953575609) (lf 900822186095870010) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219110) (lf 1130514568553513002) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 7969885233938512265236) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 9328836632) (lf 7305658340891777351716) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 8265042150715703230492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112163810721930) (lf 1008918473160179788) (lf 112163810721930) (lf 112163810721930)) (node (lf 679987) (lf 765694402843820040) (lf 679987) (lf 679987))) (node (node (lf 647179) (lf 125353654517812) (lf 1044957170481479718) (lf 647179)) (node (lf 4362477613) (lf 112161729380396) (lf 4362477613) (lf 4362477613)) (node (lf 14564352149) (lf 136354743648356) (lf 14564352149) (lf 14564352149)) (node (lf 3187075) (lf 972881979022753800) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 7114276875) (lf 8781560015069509140550) (lf 819742003734659206)) (node (lf 32439015923739) (lf 15033172020) (lf 32439015923739) (lf 32439015923739)) (node (lf 14966964382) (lf 138001058545686) (lf 14966964382) (lf 14966964382)) (node (lf 3391789) (lf 1071957875780075532) (lf 3391789) (lf 3391789))) (node (node (lf 123158188507292) (lf 105559156588568) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630403) (lf 12482986042) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 138001461477438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 1044919786011836438) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 819740897712504843) (lf 7969786163542802956324) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 10469720092) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 1026932872340865100) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 972862187813158920) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 900822184887795723) (lf 999900284157935664) (lf 1695919)) (node (lf 12550856883) (lf 8486529189186280128556) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 137999849668616) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 127557845057544) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 15436144742) (lf 8781650092559614853200) (lf 102815008792731)) (node (lf 12685107357) (lf 900819987072614454) (lf 12685107357) (lf 12685107357)) (node (lf 15101272273) (lf 1130517866014703642) (lf 15101272273) (lf 15101272273)) (node (lf 3244351) (lf 7010438369321756573716) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 13690830872) (lf 11476983971) (lf 11476983971)) (node (lf 1876173) (lf 9150503900445091135552) (lf 1876173) (lf 1876173)) (node (lf 136355080077512) (lf 138004280098878) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506539) (lf 1044926383081701398) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40133852274697) (lf 10470121500) (lf 1044949473765752868) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 7379517379178834346028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 15033172054) (lf 14966989007) (lf 14966989007)) (node (lf 136905775456473) (lf 101166210138120) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 918839882200645643) (lf 8781650074967428808752) (lf 1543675923)) (node (lf 65425170161687) (lf 918836583665713204) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 1130488178260787212) (lf 16711885001) (lf 16711885001)) (node (lf 3195157) (lf 7969660049559096819724) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 1026906483658555416) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 100062672404534) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603345246266892386) (lf 1130534359360454692) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3457353) (lf 7305658332095684329492) (lf 3457353) (lf 3457353))) (node (node (lf 1026915284114751620) (lf 15033171992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 918844280918343752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893005) (lf 1130525566756962392) (lf 893005) (lf 893005)) (node (lf 3449251) (lf 7969885235038023893014) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 94560952975371) (lf 8781442897289941483546) (lf 548875)) (node (lf 3288653833) (lf 7527091322972686172188) (lf 3288653833) (lf 3288653833)) (node (lf 1044953874766045382) (lf 8486511190180933402696) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449976913) (lf 101165002031112) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049477) (lf 102263909990452) (lf 1044939578295173158) (lf 95118293049477)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8486529217773582450784) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711434936395595868) (lf 999895880608120840) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 85771907383428) (lf 6040502283) (lf 1071975470918910040) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 6040502324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7453250294686092181516) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 900819985864507416) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 918836584605384762) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 138004279935018) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 7969930269934786052116) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 125353386082328) (lf 1044926384021225508) (lf 1597579)) (node (lf 6862972516324592599178) (lf 8265060165114212745244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 13690912844) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 891795194289242120) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 425995) (lf 7969786166841337839658) (lf 1187975)) (node (lf 106114751783085) (lf 94565114232876) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106587159) (lf 137999045009434) (lf 48934106587159) (lf 48934106587159)) (node (lf 3252619) (lf 936857579513495560) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 737287) (lf 8191327255104513048646) (lf 48929945329673)) (node (lf 105016045559979) (lf 15435874356) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555800657) (lf 1130517865746268182) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375413) (lf 7969903243938975268876) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 12885426200) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1035930175990972474) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 114361558327376) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 828752501456273430) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1220741) (lf 900805696709787676) (lf 909828290805055524) (lf 1220741)) (node (lf 130304007577771) (lf 10469851164) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 1117004865827848268) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 792723697592205320) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 102263910219834) (lf 7674737344151785357360) (lf 3288473613)) (node (lf 12550824083) (lf 126455380754476) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 138001460477960) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 130857453862920) (lf 3195149) (lf 3195149))) (node (node (lf 837756402579759242) (lf 868359) (lf 1071984269562069086) (lf 837756402579759242)) (node (lf 864795044787617948) (lf 918834385582129206) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7969669061156398088212) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 126450683002904) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 12885606464) (lf 1630279) (lf 1630279)) (node (lf 61030076801067) (lf 1130525565549002822) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408241) (lf 7305703369191469744150) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 819749693805658123) (lf 828755801064947750) (lf 1138699)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 126450951569494) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 936839987327189000) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403094675) (lf 109960223178824) (lf 936853188446388286) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1008911876090232884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189211) (lf 1130500272888872972) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 6051207673089068548108) (lf 3227927) (lf 3227927))) (node (node (lf 12684861581) (lf 900814488306286616) (lf 12684861581) (lf 12684861581)) (node (lf 864796144299262110) (lf 9150593966940080570422) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15638241507) (lf 1130507971215212582) (lf 15638241507) (lf 15638241507)) (node (lf 3342667) (lf 7969759133148945661972) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 126450951569432) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 8486421118188385828936) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 666609712007053320) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 8191291199919214952470) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886702104) (lf 972878684917268506) (lf 77978150488493595035746308)) (node (lf 162730942447624) (lf 100066027552796) (lf 162730942447624) (lf 162730942447624)) (node (lf 58829979607107) (lf 9150611991234194735176) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317387923504) (lf 936830091722391560) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 7526974222789667537028) (lf 112159514787892) (lf 1044943976341749798) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 8486403088396713525292) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 126458870415456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105581) (lf 108863999754248) (lf 2105581) (lf 2105581))) (node (node (lf 84022336846697872777953286) (lf 126452897726550) (lf 8191246185913173721150) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 136347495612468) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 1130517865612050452) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375401) (lf 7453277316283856453644) (lf 3375401) (lf 3375401))) (node (node (lf 15100797085) (lf 100062672109592) (lf 15100797085) (lf 15100797085)) (node (lf 141300197695665) (lf 9150503897146556252218) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288199) (lf 1130512369932877872) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 1044953870738587668) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 9329000472) (lf 7453250307880231714852) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 112160655638556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939109294114947084) (lf 112157300310092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056371) (lf 127553415331848) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 900819990092513334) (lf 972878685991010346) (lf 1302667)) (node (lf 97318457409680) (lf 1035922479141044268) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470535) (lf 138001460928574) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 1071965570347876360) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 1026943869403299936) (lf 1071984267951456326) (lf 50029725442067)) (node (lf 102816351084699) (lf 7527109351664846848054) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315920) (lf 1130493676758532122) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506485) (lf 8781650055176219508748) (lf 3506485) (lf 3506485))) (node (node (lf 3422871587) (lf 1026930672914726936) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 7527172407557188288576) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 138003608961118) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 8191093041535610290198) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 85767946993675) (lf 127555698196516) (lf 188423)) (node (lf 103915728511141) (lf 900814488306352172) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 125351037190230) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 909817289648668680) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 1008908580441292858) (lf 8781560002974881234992) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 900819985864507444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287234073) (lf 138003205521416) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 6124985642184786214924) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 16644104312) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 100061598629942) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 101166076616740) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 6493992585651732906004) (lf 3522881) (lf 3522881))) (node (node (lf 3557138469) (lf 123151745499160) (lf 3557138469) (lf 3557138469)) (node (lf 56630687883331) (lf 12885639232) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261412394) (lf 1130525565817438282) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539313) (lf 891813891356016662) (lf 3539313) (lf 3539313)))) (node (node (node (lf 614411) (lf 94567060389932) (lf 7674638259462424887334) (lf 614411)) (node (lf 7449485359) (lf 100067101294636) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 16643981398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315186360) (lf 792726996127137800) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 972886383511928902) (lf 12013723795)) (node (lf 105015777091735) (lf 918844280247222324) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1130514566540247052) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 6125012663782550487052) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 1026915279751708696) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1035927976967716918) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1130522264866586662) (lf 15638241445) (lf 15638241445)) (node (lf 3178833) (lf 7969786154746709934100) (lf 3178833) (lf 3178833))) (node (node (lf 6912663591) (lf 16643981336) (lf 6912663591) (lf 6912663591)) (node (lf 1477229061658452038) (lf 109957203279944) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 130307430383788) (lf 765688905285599240) (lf 130307430383788) (lf 130307430383788)) (node (lf 3416479) (lf 8781623039076013375510) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 109960223064088) (lf 1044953871141240858) (lf 1335429)) (node (lf 58827831877675) (lf 8486340029205837201436) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1117002666804592712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 1071938082556772360) (lf 1007715) (lf 1007715))) (node (node (lf 253969) (lf 6040223755) (lf 1044949473899970598) (lf 253969)) (node (lf 401455) (lf 8265060173910305767468) (lf 401455) (lf 401455)) (node (lf 6107619411) (lf 1035953265735155812) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 122058139484168) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 704523) (lf 7674755370644922777670) (lf 819742003734659206)) (node (lf 1531963) (lf 737332) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 1130493676490096662) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522857) (lf 891813890684928012) (lf 3522857) (lf 3522857))) (node (node (lf 15101075613) (lf 1035930175722176536) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 12482953274) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 1130522265537675312) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375457) (lf 6051225692985136201750) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 774704906874748956) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 24741897609229) (lf 10469687324) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480331) (lf 1008918473831350348) (lf 15906480331) (lf 15906480331)) (node (lf 1126035161941164210) (lf 101165404733448) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 891813893100847152) (lf 1433735)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 137998775795720) (lf 65427317907479) (lf 65427317907479)) (node (lf 3514795) (lf 972891874627551240) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 15033491552) (lf 8781650089261079969866) (lf 85232590831888008332066826)) (node (lf 9224218816401005428890) (lf 102266795671606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490641) (lf 138001058578458) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 6124994653782087483412) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 112155958018072) (lf 11208532131) (lf 11208532131)) (node (lf 1876163) (lf 8412616123096857378880) (lf 1876163) (lf 1876163)) (node (lf 136355080093924) (lf 1130514569895690302) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 7305658333195195957270) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 7969885242734605287460) (lf 1368199)) (node (lf 103915460010125) (lf 1008900880973856812) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1026943867054456918) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 127554354970632) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1450129) (lf 12482723851) (lf 8191327243009885143088) (lf 1450129)) (node (lf 34638307680279) (lf 1026920777309929524) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210438467608) (lf 666609718516678668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260687) (lf 7010429357724455305228) (lf 3260687) (lf 3260687))) (node (node (lf 10478164980977407000588) (lf 819740897712504856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405495) (lf 100062672371766) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7674584206371291693076) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565667) (lf 1026943867054456856) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 125357211287616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 972891876976427088) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 999900282413105174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1663115) (lf 1008900883859898412) (lf 855785095410728998) (lf 1663115)) (node (lf 4228243495) (lf 837764095804915756) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 1035953265466703962) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 972870983906312200) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 13422878792) (lf 972888582535184458) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1117002666804314164) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 1130485979774369812) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 109955995041816) (lf 6375858207) (lf 6375858207)) (node (lf 21475369008) (lf 7527136375461634375738) (lf 21475369008) (lf 21475369008)) (node (lf 61029808365639) (lf 1130500274902138922) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 972878684514615316) (lf 3359063) (lf 3359063))) (node (node (lf 127005875364007) (lf 774704903854850076) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 1117002666804428872) (lf 15638012103) (lf 15638012103)) (node (lf 61030076833839) (lf 909804095508938760) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539325) (lf 828752501724708890) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p39057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c067925d234e32ea955d2231a714aa60628372a54f01fc8e3842519ea10f46e652a58c8a0b4c8f0865ea4b701dc92d8d3b01561b6c35586fd027e13d42938d8ca54748740698cc8a54312cc62d529f82aa04fa94ec23b19d14a6e34386370c560614912830b06e54a666b985831b954a5e3f886cea2f318a434791790fb14a566e691f31bc14a4e2fd8c8aa5230374947c04901294a363f88720a51702ac04392898db21fbc36652878d0e2ec28d3c463234d4a1622d845f1b951aee3b280ab0d761b8a941c6af25031b74055527f8fbe1d7a93ec05900b635c28d3c079234d49ee1d084bd07bd49e68fb828f24ef00c411b527588b6117c939cd99238e365a928c5d1074213d420f521180f64842926d1c71b9d221e9269239243a49444438d80a4df1bbc08b525388aa11846c4918d1b19493e07280eb244634ea678c0eb24cd221e9299205249a494491c82930d0e06141b982db05fe33c4693805f249e05d40758057019e08f413e8075110e49bc064844d01561b7435786ef023a18446d8846708ca36dc938c4bd1b5149be07086111b61221e03f88870ba236aa927cd3f23ee007401881e3249d494e6c9925185264892926c29300be49440df9253030a4932933d267015549b63ef86eea4d71bbc3ef86dca4cf1b7c2cb8116a49b0a4c06c9251037e01e4926805f240a1a1c1b980c905b60bfc91f925f0406499c69f8d931b7209dc226859b1a4e015c075926b01a602ac6d486dd0d5e1bbc08e8611097a36c42338db6a4d73344664926908c6119c0d68cd319b2174425e8c5aa4d3184466a52679a4e05d469f52658c22351a931c17502f234c2930c5d11a59497e03980751a75497606b80d319a949460c29250a4b734ec0ba8d22a4b301e40b5920ca4af1fbc375520fa41e1b0a92ac4bd0239494e17a82008e031f24380525185261a1c1b982f5249f35646c982111999493634381c7046d492e2be83dea493076c62f52478d0e0e14922c2f506d5490e0ba8116a483083c6be523f82c648a291ed22d247148ee3f886fca4731a54349868704d209b403e828f246948de1369235838208da919c46d0a4d1d6e3f7875aa463114402d817901561b6436e86a70d5e1ddc3af84870a220f62917c6fd0d671fc436d4009827e1bf438086ab0d661b6c3b680ab00121062916c1850d0e0a24915c38906dd48169028dbaa4531a1c913c07b029d481e31b862b00ba017c1859206a40b4814912c687030a0e1c1b75223831647da910c6f10f921c4a90fc7f10dcd4876343921980fa48628d3c43d08491c5603f91a68d6f1adc38a47c18fee1f0290dc71501561adc37052118d0e484290cc28f046507b68c68dea83cb079400f81eca42f1a1c17b9215870e0daa909c5271bd5484607a8152a41f1fbc36c520d808e0252905c45d08b248266e891c71bb5481e34380bd017e0dca902c293051235f46d2820f19b9480e3e98d66a4031a1c05880b306e547fe02f82930fa706fc10046bd8d7a1f4a8fec061074e0f9a8fdc021006a078a3f9c7f30d1d47e64b984cf12dd47de34391f580f6054a8f9c4710a4d0db6238854c86d70db4061836aa3e303141b746c186561cf436087e10cbd477e8ef873ca3df07240e5863ea3db139c8f5c5bb0ce947a609c815aa3c31f8c398c7f70e6114d6347853523c21fd23aac6570d420c4433c46bf8f4a1afc3aa8378a3cf46ac01b51e5838201240f3473b90021cea8f1c0c70a4947863fb87a0a3bf200439751ad85aa1cce34791ad0e651f7608a82ec8f1b1f7431447078f1a200438346f98d7e1be28eec06b09a238ca8edc8010f191dfe400877ea3b31a1c19d833d059a08c28ebc70923ab1f9c39951d3806200cc2b144c58ca6133408a84c4a3a30a3411851cf89ca1a7c33a51cd8cba14c424dc7e50fce1e8a248c491016a126a8e5c1c3038246fa8e4c33b237e01f40e0828f0461471e03f846b075e10a28e2c0ed021d470e34f867ca383043c01881e8867f1a1c1a2833ea37f1a1c19f51bd86921a728ddc0b5018a06928dcc3ef1d6946de03083e2a36b1d842cbc7c90de116362c685970c7d46ce05d80c1006d46c62f286430ada46be34787af235b1f9c3fc51ab8386071431f51a980c211ac1f151a788da10a28d2c0610cea19541f551a388ea03228d0c1870a3d467e32a867a835b46348c741a7835a02c40d3519d8a82119c24c519b8d0e2eca8ccc5c70b82195433c86910c7d465e06f9195872a0aea8c9c28b0c1546462a5869ca31f334c27a8cd8884301fc1d484208a43119403083fb074e0f9228ec521018a14728c6c187231715048c4c4670a45108621d84630841461e34783770fea1fdc3a746618c9a136433051858bea18d48c1c34d0d39460631a917f86961a728bec5050d0610542f084f922f71a3c3c6917990021fca8bbc291046545d60e3822ea2e71a0c2f084150bad45c6320865f0ad245be3f187ad8fee1eb28b6c6830a0a17bc121916b8d1e1cac3ea87faa2d317d434e51678d06141420a84fea2cb03f40a651638c82135433151618c821934330515f8942128c01b515d8bd20a9c30b43298d0a0b141a98328a2b7071c1468208a2b3140c3418511093e13e28abc5e70a1210ca8aad155168a13545ac51558996133c5a45153854e17a4121465d8c8219728a8c47f090631021fbc3d507ed) (ReplayFast.packedGroup 6 0x311663f84151889488e06192e09a0701d4111414f8b7234040a7921100f61a5431b862b0d26060491f923d265a0c220a7cd0124224ca49118d1f00f61a1c0c0814f02c24c3c68152239a0216e499781e3242218dc3158031037e488c187533185420dfa997c07b0d0e00740c08152a65b0c3c986826901be4cae1ca9314a653340403d81d3030247dc91f803126522cc40eb8ad2a6531a54349868704da09ac990c285046d4c36343930ca617099413580db26291cfe3fb873e8dd71bac3f786e502114b8605882ba9a0333049708d3d042234dc6a6930b1a0201341078d39037e4b8e2bb81e8a5c3330497192e125c616e431b862b26424c9e1ca8308a6434b8c2dc86370c564c84992c395060d4c8e339831ca64316e417c8d3ea63f037c15d531d8efa1b5e3a686d6a5c748b4971531b80c211941d383e2a5c735349858d011a82037c98a8d3925c6083413f80ed1a6e013408781550aee07940f4823904b2092c0d78ce71a76497c066803b044a021436ac7230f361b5298ccd37262f036c12c82b2a62b0a1c15d528f80f2036c12c928ea62748b469e53118fca1d42985cd3f19824c2c18e89f5025e35243398d4ca61f04a44fa530ba6163302986c1c7051a08da985c5b91a7e27d40948d1d05f20e54984cd39041e34f2981c5290a391ad639180170f361ad2972c287040134ce32f89518d1e1f8c3fb87f48e3b1cd4360c7d50e3916e65bd93030d82254496f92e50d2a1a4c2dc8d01242206048fb923f19fe00c467182e31a1634141ca8201051a34249858d068b731b044a892df25ca4c24908818123ee48fc018801d13ea16e41ca8ccd02524baa2dcc6950d264c3465f8d25041e08440358d211a3e34cc6108201051a08142dc826903cd4c3634a869302520b8c65d8ccb198e08041468cc9261709a411e8ad2a61327d463a9309022a060c68e530993ea25440928c75022a3472983c3f1241f02ac907806ca6071a1c981930580f603bc0b08150a6074c0468e89f5198204b469f8d491a9a19cc18c530180ba03b409152ff85164b1297ec6091a694bee14387d2a5f3084469b46c18d82466a97bc687070a0daa360c6c116f54bd60c2922d244648fc018801d2472078a93cd2791ad51e3e3fb878ea5e716dc2bd473d88061252360c2c50cfe1cf465686410c9a1b0239ec2c51662191433f868706561cf4400872f25e6369c69f818b06e60a4c1448b311ada364c10582d2a5e718cc349863516620b4c16a81d303b60404652857b0ce612b2978c2ab06ed1f963f387e4a5df1b8405552ed9a82484469452eb9a4e4ba69088d3ea5cf191416182d4a5bf0dd496f919aa5cb1a1c96f8b82a5c734e46a086370c561a1c68e830f05c64b7c59e52e1870a34fa96fcb7b06a62f8a96ec2c305a54b6e6df845b1b914b5e03d868725ad4b660c58372a5af08d41198031018647da96ac181247d48460c4921082cf01ec3438166a5a701ec343803b007a33cc686816781de059c0a8525981b24962963c297258b11a430452719a7617446a240a7853249c444380a7258949c60539271258b35b41078ccca31f463c66052718d0e0a5c0c28373014e0bfc30285a7257e349c6db927115654afe23a8608a4ab09c41398d68a49f11d429146af80ae36346c2924f02fa4952053c299014e1abc93c529da53a0dca95cc45d08b24afa959c687031e0bdc1b952ad84223542955c2970c114a8e0779222a41b02c405b920c8d571914355529d818a182292ec44d0c11029e05386af852e4892355c2c32565029e56980a7240a487490b92250172031c355820f19911aae2e8820f02e632fc66981750852330401991f6814f0a6405346a781561acc39042a3a58e4a7467641ad9b0e471c6c240a7a4f248149628277030a48941c380b30172031c14781a302aa029c1519239012648fc21286a70d56034c92e8cc9198206b42e882a917a51aae92f92a28d4f497c6a28d2d19a603ac06986aa814f028c053845508b6118422f92ab25721a9c36686af1ba646346eb46af884a4a9c215803b010d0a8e343838706d60b6c912828f018e02e402c82770546104421492ad0066488c92f80ab0dba1abc388820f19924aac968c1b50b0607e2151c2a3041e334a92dc7df0e210a8e0aa8687070e0dac16d9225051e031c0c292c500b209dc03b92d1247e496c2e882a32547083c65f8cc101d61aaa151c0d324ba33040d682a315711aae02c80ab0db6083c3558cc10a4e1bf48c7813ea4b7348c92792a324b54b4603b8155030a016413b92cb01561b6c36e86ab0d5e1c8437792d11a46493c92d8161259d4b4603b8277036a17441078225047a32ea967cd231a0e3324966c129022d4b2e06980cf19754b26105820f19894b1e120823d1aa54b160c782f725851b1e3ef86c6a587017409252b980b209dc36c80ab08b6117c10792ab99a6471c6685279a42e221c93c92b9240a3484955817d1af2463496152798d0e01bc03980751a7235a40c59278a557221c69092ab240a4af413b8687030a48941c380b3018e0dac16d92bb0a4e06ac6bc84b31aee151c961c6111ae94b062e88d72a57f35cc8e38d70a57b11542308d75231a35e295dc057015649ac08e52b981a6331a955c0e501d64aaa95bc4bd0a4e35e295ac0d701554ace16991df06554ac6400873ca55f03842a381aaa55b)) (q (ReplayFast.packedGroup 6 0x1d241ae83bd03060b9c075813d0a0e0b7c24f8b9e85cf4c1469642df85ce0b7c8bc43bd818a02dc343864319722eb421283bd085112fe92f81730cfe1a1c69d8cb324a6060c0c380ab1a46363436d86dd0dbe03ac3f887df0f921bf43778799097206b425e811d06a62e7a25cc0eb09ea17342e48143027e145c28d83230a1612fc25c9178a5bf497c0b98d0125be0b6c9c092530306061c6918d8d01d64aec25e8c8b09ea06b29c0c32523354dfe22f81871a914bf68e38dd6a4974ce492f8b35830e35046e48d831b8a060c69480eb166a05cc97e80ab0dba1f7c3af8dbf2496471c16d8dbd26fb12f495d526f8fbe49ba942d2851ba2115c6ed53799b8a064469453778db202aa9b8d1a71b7d4db69b082751b054c666d185931b2d4bf622c845d1b7e471c6de524da49a0a041418d6ea49b35f413f8dc89a9349346eb42e58cfe1a1c1928ba706ba2ecc27a84f309de173c2e58d7319720b7617282dd22f134762e88ba484b3060c12c80c3016e1a1c6908d1d1a4608dc0e0820d1a3d347612c80c501864bf412c81871a62060468e93051a5a2cd627a88b58ba2322a12cd36d1a924ddc08886370c560d4418782588e8f2cd4055425985c609fc0c08173018a0154107820d26e24c6469f8d3d1a6e0e5499b8259116a1d1c69d5371841a083c17180c326e20c946aa8d59072a2d026accd81266e35629bbd36d26ee083c6d38d95072a4de29bdc5d11b0535266a4837526da0444061820f25364de605880c3057636523edc7f70fb618a29bbc11101864a6a6a4c37526da044431b862b06a20c3c6a481870162030c10782bb1b414dce0da83250472088a98cc1871a95352696f82e316d20dd49b981810d262d8c25984bd0a2235246a18b71238e151c6a2841516aa4c6422553758a8e100424c537396d24dc409c8a17032e2dc42888b62a6e31a1c59f536d8222060406280c3016e18dc31586871a724a6c0c3830f1ade35e49b6936f09ea35cc8e384291ae200d425e82371ad20c945cf536f8d0e2da41a98ba6a6db030c088929b1ade18dc315830f030234e4343936d1ad20c9459f89a3022a2e7a9b6c1871af2030c0c08d39018a02dc3438237006a07042148d511ae613d45eb8d6d072a08446b5536b809a043a9b4c0c5018618229b3c35313454d962be860ca6c7364499b8d66a6330604061820f041a4c6469e536184f609c46ca535f818a030c22b845b1b9e37ac2d3c5a70c19059e01d803d19d6059c682535d850636429adc0c5016e36ec6af4d53a6721f4c6a9524b818a030c05e80b71b7e471c2148dbd006a0e7c25e924b04114d3625e8b9e8fa7030c05e87d2a4070b6c06180bd24054c1606280b71b770ea42144db98afa080a6c9c35b1a4f0dd415d4d0b818a030c2ca860c970711849054b358dbe1f243a44ae584720aca501cd9505c6349212cc0cb019a339c1ca82590579047e31b862b0d0e01ac0328a03041e08345728d591b2636e499b8d81260a02e405f80c3018e0a241458da7060e36ec59a8d2725d6047c1928031003a00cc2148dab03c6174415792df17052cd61718129025a342c6da8b3526b634fa982d3371b0209e40da80550c6e18ac91680df1b4e0c1c9a68d2705c604a40968d0b1b6a2cd49828d3ea6b705849144b358d0e0c942058b348d67005c05586b30d514d3603a811100ba060c975811f02ee0c94018802b003a032422681e3015608e437082230e471e6c3914ae5940608341078ae504de09fc13c8d55269a48b46ad534da66e48d69168d829aab1a1c6aa8d7f00fa48d2572ca030cb62b929a3c0ed267d1d1e0da835b0e8e1d2c3ef879b0e221b840fc80ab0afa11848c9920a9b3f367c6a7533783824cda9a1c2850c11048e02e8122a67f01740c8812095cb0834107806300ca01ac99f8ae49b3f0c946c84ae59aaa2b946ca838706392b9602a93471a1204bc0948d9f1a4a48440c18d3d01d20d44343831d06320dd416d934319de03649a2933b269a055408281a509c62b929a1c17701d201cc1a8868702ae4d3499d807d038208d411b8239052202146d286cf24ea4d0a9a6c17700e64d329a3c351268d4d660e08268a6af0a146b44a039ada280c9169225052e49e2501ca031ada196c9a3d34726ab03b49a85353864a0d729a8c05d030604829a7c74d0ec94d1e31b862b061e0c62982c68726094cf603c8687049a08ca90bc28b0c11280e6b68d7b00d6196c682933d025e04a46bb8d212422485c69c8d6f00e605dc5018105063a0c641ba839505b635ac10882751aa24d1c9a28d69064a4d361ab813d26971d2c3cd8702a68f35ec34a8171081628aa501cd05025234849088d39025e35dc0358695268e33ac0b8815714054d2694480aa9407102c50153479a0a04a469092111a72485c6b7817700e604bc6bb806500d60154343933f1ad6084413a8d51063a0c641ba82db268a35a41928ae506ae1034202874b1aea35c43cd845125dd4d1602482510382078a9a1c7f126831b6c055522f864a02ac917813ca67f0e5418e533d81d2039c69c92111a414cee6bf83251b2949163439244a67301f498653378d0e01f41258234a66701540669332a66b04a46855333810a01b4997c6c70da14cb61928222a653140c24f851109f54c3e2888c9298ff037c63f523d80be4bea63fd2110c6e18ac9169315061d) (q (ReplayFast.packedGroup 6 0x96499c86872496354c67283251342375c9af8dd509662e7a9afc0a1018a044406680d5254e26846e993691b95268605081870186031412c8111019a0354304935f2672354c0c2924b064a060c672868709ea17446e793751bce04b44d05375822203540c38de1018a4da6058937485cf151c24c40a1830e06140c1811101aa033412c93390d0e4da40508d1923360b9a9d1cdeb097a34d2173cdc51a5237246e08cf3097a469c1738c5a8143061c0c181850222035406680d304b24ce49288ce526b60c949d181b309ea02846d053a3a69a4dc667d91a71bc14d36343934ca62f33f48d38de483674e0c6eb40a184b24ce408880cd01aa061c928818526b60c940c18ce501d64da4050818124be030c1d084f51bd633ec2e881b31ac64a3c0ca9316a6b737146e08cf309ea4dc2672d37919ca469c69752519b1a33b46c484f5234e361a25fc4bd173506ce02a803f03661ad4114411184b2060406280c3022212fc6a191c70b4e4dfa25fc1110302096499c925f02e603140618055097e060c0c2818726b6494405586db0dbe1fc43e486fd0e421dac3cc93a90b4e4ea48e393ab274e4e8c0758143064a4eb645a8dbea74f34d49d38dc8a75719fc6598d83035a348c6c68d910972322a9d4cd2b1b0a36f49d3c0eb064a050a9d1cd291a5a4e7e3e9841ea73b491c6c053918d0e466e1928ba68dc71b8c05544bf8222060412c933924be05cc06280c3017a02dc02a8183030a061c925935b1aa6494419280ab0db61b7c3f887c90dfa1d249b484bf238e4d7c9bc919b01d604f28cdc3250cfe141c9cc8dd7197213cc8cd939106b94e66192938b8d0e2cd29bccd3109ea34b29afcdeb09ea482225fd3391aa60c946e784f51b960d7421482db097d4d6e9ad827b04fa36f42d38dc8a6b74ce46c18d850b4e494a982c7df0d59480e9299202a5bf166c6c75251818a030c3048b831b9e4d7c97e524b9b7a37148e384f51b7d354e0d684f51b190446088939885cf17446df411182220b9c9b48259267206146a98d831b924c1469484bd1b7e174427a8c5aa407360c13e8dc882230b9c90193690302096499c925f02e60154088818f26f2360c6e4827d01561b6c3f8876b260a49446df4d199a46363467fc4bd18b90b9e901936905ce060412c933924be05cc06180bd00aa0d4492980ab0db61b7436f87f10fbe1f2437e87210ebe1e6492593990306061c9068d1925be04f49cf801101d203ac1118cff04724e7492c8d1f047e339296fc1870306096499c80c5016e015419292df1b12348c6c68d8707e212f4214839f07b148363438ba7064a348c6c684bd0a3534660aa818104b24ce492f920302e601549b4925301564e640c381830dbe1f243a486db0fe21c8437e82e7017a04e49cf920d27164e8c68c93a704724d6a9d3c0b1016e4e9602580949a331a1c68c934d19c94e8e99c925325f64e8616d835ca7171a1c04081571a324d3467f520d817a030c0b9825903024ce492f82e724064da4929805501564e640c18187273e492c36d87f10e420d4406280b70d264e749d0804f27164d6c11c920d1b76112a9adc18104b24ce492f8223044e06cc6b385d126b54e8605e80c304b20b9c1a8933903064e7405886950d26020413593a103320aca9d0c18104b24ce492f920302e601549b4925301561b7c3e48749034e0dd41ac539f8d0e348c9a68d8ca73b18dc31592fb2737465c1845399a6d2031405b8dbb26fd4e5e2158424a72b0fc4094806ca72710ac24353918b96173c16f538f825204629c5c0c5016202dc212809719ee13d467d524b8302096499c925f240605cc02a936924a602ac36f87c90f32492c9bf938b25be361a9c6c4bb22f14e2e9b4924b26fe060412c933924be480c0b9805524a602ac36d87f10e420c949c6822304724e2a9c6d36924964dfc192818104b24ce492f920302e6015492980ab0dbe1f243a482e70162030c05e81af2672494c10082db1a4e0d5a9c5c2e7271302c406182b6a70f081c15982db06ea0d5a9c2c01f040534666988d1919f603ac0ab813ca7071a1c5d38b9f09ea4e0625e8d2ca6ff096499c818126bb053c97cd2711a9d107e2e8841ea5bf05cc0c181871a46363425e84f50a35494e13d935ca497031405b843b0849482e16d8200a4074da422f845d030e37aa6a9c187030a37121ded2471b6d0b9e12c82e7077a36544438d0b1b450ef612c933905ce35fc0c08d3d064a03140618687077a365c8e38d990b4e369459ac5d117651f4e13d8325002600540a1841704510ef60c082e71a7a096499c8d7f064a0ef225fc03504010ef63438183030e34949a68da085cf031406186090302096499c925f00aa221c9b68b3505ce096499c888726da12fc3e9845b07791f4e0c082592672497c443936d02e6015405586df0f921d24173835b05b60d643e982111aa51f4e0c08259064a1f4c97c44bf8302096499c925f02e601546cf81871bd6482c05586df0f921d241ab821124050b9e12c9339110e4db40c0925f02e6031405b805524960b9c6a78d9f0306061c69a8deb01d6482c05586db0fe21bf40a184f51b76376a173c05503020964443933926da492c06280b725be12fc2e585d10b9e0ef41738dbb1a890ef6230937e85cf0c943438ba70302096499c925f02e6015433f80ab0db61b7c3f887c90dfa) (ReplayFast.packedGroup 6 0x4ace37780a10d0e0dcc16d86af1a464acc6c04259836601fc12c937f818e36ea200d383234e367212cc1b325420b7c12c93391aa6108499c925300fe13bc2798d891b2602d42004d93a67236245c1807302f2015492980ab0dbe1f243a48d911b264944693d33924a6349c1ac4d93a67236245c1807302f2015492980ab0dc21e6c3e586df0f921d2436e87df0ebe3644659867f064623842be8d9324a318446bf4d9380be359e10382db1b25238630085dd05b90b7e03f80a10d0e032c06980cd01aa494411b80270192118c6ce933d19f109669508351249a18ac0d991c70c6616d403f8b8302f201cc02a868701561b643f786cd04b20b7c1198237006a070421388e1027232e65d985fb1761293601d808891c310ac11c805501561b643f786cd0c5618cc2da808b11ba024c52785fb14992376675820d19d10b7e9508b8300e605e41a8924d00aa02ac36e87df0ebe1b643f786cd0c5606cc8e386330b6a01fc27784f30cfe1a1c6a98cb31ad2160c6548bb102720c8c2ee82dd1b124944231803b272e021a16ec05507e24ecc1ee83a52719096603f80730d0e36441198237047200d40e084271ace10ac220803f011233f20d9c4f503664f0427a82591b0e06cc13780bf2542376c65c84ef09e62e0c0bc80730142015433f8687064a2ecc2e585cf05ba0a1c6cc80d301561b7c3e4874906ba0b6c16f88dc85bb4a8427a8ddb04b2361c19281b304de2e0c0bc807300aa0b7417280aa91bb04949bc42e58d0e01944d142dd89ea35cc34383251766173c2e58cb909de13cc0bc867f0dbe1f243a482dd06b909660d984f5050a366405c930d254d06ce12c92a109ea376c27784f3170605e403980a100aa0b946c3827d036623746df88e101561b6c36f87f10f921c843a493bf274d2386069937e91bb361c343832511c223749e1c0e1019106ce95084f51bb60b946c3827d170605e40398055016a06cc05580d31b320aec1ca8daa83674a8427a82e51b0e09640508687036636fc1b793bb277e35ca0d9c6df0f921d242328dcb0182376c13e8179064a0d740d982db02494ef605a82ba85cb13d49254259a54213d45c1817900e601546e980d504b209bc05586df0f921d249de8d8705ca4f066df829305124da2172c4f51ba6376c172828727510b9627a82e51bb54ef66e98ddb050a4ea212cc4f51ba603549508ddb09de13cc5c1817900e6028402a82592496361c13e80ab0db61b7c3f887c90e421d249d3805f277a36fc9dfd22d110d4ef66e98ddb0d0e0c9447080c901be4ea63088d98a74f02843438d73274e36fc9dd836ea74f35cc0da827d197205e4039867f064a088c114835d0bc6173c16e524b8d0e4e9a12cc4f51ba603549508ddb170605e403980a100aa1a1c05a8477079e09646c3827d01561b7c3e487492752492c1b9836f277635cc17a8daaa777083c6d583851b314ea627a8ddb04fa374c0bc832506b20dd430882bb1b310b960bc827d05c9096605d84f50d0e0962950d23125424eec96292a127524eee1458295277336849dac20f1af14ea69d48608a757113c02a83a127554ece02a93ab87e20f6a9d4d2a11bae378405d84731b9e4ed46e28d631b1a4ea49d59262a7530fc49508dd70742113c02a93a927654ede1c28db6a753375c22780d500e601543af87df0dba02ac13893a8a76b4a842398dcf07e20e8405d844f01aa01cc02a81771ac6363413d80ab0dba1f7c3af93b387b64e962be86049ac71a1c9868d62a707034c0668cee88031094214842b073e1002950d2a1052a0a2c06380b909ea36ec9b4cd99254f083c6b952a18c124a9c95084f508e611bc6e5936927054dfe9168d98a5434b14950535f8d0e01f411b802726bd4a869bf92a104f64ecc27a8179254e01cc02a93791ba603ac06a845301561b6c36e87f10fbe1bf4390875f027a18246e984530176030405a84731b960fc46dc93a504454ece96293b2a6bf1a54349868700fa08cc11b80c903824d7a9d9d2a7254209ec9bf860900e613d46e980d502f2015422980ab0dba1f7c3af86db0fe21c8437e805d014202ec05a84731b960fc46dc8223274a04f407281209b7301540d78015036a0f6c6dc8d72a74b055411c93a50d261a1c2258cf701062e629d3c07d04b34c3412c52a7a54e4ecc14b93a71b894ece9d38dc5244a36da9d8c02901914a9e91892a6a75f08ec05352a7a54e13d46df8297244a36aa9d5d2b31b6d4ea69168da0a74f1a1c1928d8d00fa4c341488d63846e35e40e0820d1ac54dfe2378608a6d336fc14b9368a6eb03640645369a56636aa9afc0dd04d94b7e343807d052208dc01a846f08514a9e19292a189ea370c918c07f08de36ea6e1c6871b0e01f4986829104b1339623489a185221822200c07301aa0fc49184259846e35cc0e08111841a357a050c0c3018a060408880cd01aa02846738d47234e18249bf40a18222035406680c501861a1c0c2818701424a9c4d0860904b210046e28dd71bd60c9468e440193421a1c5d382590186031408880d5014218244d080cd254e06140c183251a5237246df85d108024a846e14401830a031408880d5014209641928dc126d236f212cc0c504b2044406a80a11342061c0c19339017a36146918d8d1b1231742598d8b08024b7c1f449a18222033406a80c501424a9c0c381850306)))) (q (q (ReplayFast.packedGroup 6 0x1b743ef875f0db61fc439086d90fde1ddc19281b301421a1c9b193ab260615f42158415085e4e1446d82270a4e08e405a8475013233f29d0c1b32726376c9cbc475242d4e4e950827b00e605dc02a80ab0db61fc439086d90fde1ddc19281b326c6028498184150452149c0da84751af94d8e0508527262f119c23a8de4a6070fc49818486a54306cc98b92a0a67b10440d68451231a362298bc0a124654a860d980a111b24c5c950828302ee06cc03980a100aa02ac36e86df0fbe1f243af874926c64ce46c3933d1acf4ce49b884671ace49469288d88a6e302842934d67850e4ce402f8283016a119c6c493ab0afa359a9b1d2a1050605dc0d9918b026e4d8c9b8538da3e6372a9b8c1b326e24dfe05091f31ae14dc605091f327614d8e141817726d233a603980a119d235ac6af935b818e149a6afc07d0d0e08dc0e092ac99d3015405586dd0fbe1d7c05085832756149c2338259841e367209bc07d00e6015405581b301421a1c14293370afe08cc11b8239035e04dc8f98dcb0db61fc435486d90fde1b3403980551aba33d401f8258826f01cc02a80ab0db61fc435486d90fde1b34674803f041a35cc67583a1026d33a636d87f10d521b643f786cd00e601546af8ce9074200ec09bc1370109462e141807302ee015405586dd0fbe1d7c0508d871ad2462c99ed1f31b09462e05085832756462c6c452a1836623649505317a3e64a12950cd9100fa4c346be9283041e3692941cd9100fa4c346be820d26c532e665b8dcb1b0a113c6728dcc996f115c2288d8719ca374a65ac27504fe35aa46cc0a1082711d429342df81d60b7617192ba83674a840d982dd05be0b946e283bd88260ef2172c8d900e605dc19282e491b3033406a937085cb37ac13e91c71b9e117c03f805501561b643f786cd05ca36843088de1234e118c2008cfa85cb471c6f58dcf08be09f402a80ab0dba1f7c3af871105ca017c36f87c90e92028414388dd1bc223649d9857d2742081a46cc28700fe0e7c21480b51a4d0b966f5827d1b9e028402a86330c561a1c6bc85b5036a160c0fc88d905b60b8c0928d3085bf06cc16e8d8d00fe4c346bc82df00fe0a146b142dda54206cc6f58dd705ba034c0668da119f648b46e2857f05c923862da86e18b062eba2bfc28526790b7695081b31bae0b746e2857f077b35e41de88868aff06cc209c2df01421a1c14493b706dd0b7695081b31bd60b7499c82e5a732363216ed2a1036637ac22d807302ee015414180ab0db61fc43908d7905ba36342e88325036a08a216ec1b31af24a846f5845b00e605dc02a828301560b7416fc20f1b410b7603e86db0fe21aa436c87ef0d9a06cc03980550d0e0a1499e8233046e33ec11c81af007609665268085082604de09b801683674a840d9825905ba0b7c17280cd01aa4efc9ad42e584b24a840d982dd05be372413e807f170605e4039805501561b643f786cd05ca221c6ca86111b8232d49ad4401847a1002172d2a1170601cc0bc825903660b7416f8dc904fa015405586dd0fbe1d7c36c87ef0eee028414388dd05ca15fc8e3868717664a0c307c5fb09e70fc403f8055262d0b96050828711ba01cc0bc827d09de13cc19382e50aff37049238db085cb471c94183f105ca0d662c0857f0c5619fc34885fb0c1e30848bc8641196e32b492384e70cf10b9602a80ab0dba1f7c3af86e10f361f2c33f88e1245a32da16fc17900e60c9403f937f05ca09ec10d8b8300aa02ac36c86dd0dbe1fbc3ef87c90eee1d7c3a482df19720d649c68421055636729c6c6871766471c03f8b8300aa17ec3088d9707e24c5e9d983dd073e144497dd393084d32e65c1827b00aa02ac36f87c90e9236941558358996b08f42318401a72e293216fcb8300aa02ac36f87c90e920d741ac82db06ea017c34a86930576036c97d826b05690b760d9938d03660b7c16e80d3019a03549ad922d08010b7612c92a105be372413e862b0366471c31985b500fe2e0c0bc80730142015405586dd0fbe1c4465c93c505ba4c5c231842900524f0a16ecb8300e605e46e4827d00aa02ac370879b0f961b743ef875f09de13cc33f86872792160c5d88601041e17741938cb505b94f266b79279a4f235b29e2cd712763083c6cb4cb9a5422e0c039817904b20b7c6e4827d00aa02ac36e87df0e2218ac0d991c70c6616d4050868711ba4f1465c807302f209f402a80ab09de13cc19393b127814f1e6de836f070a36a29e2d3171b994ec69d89282a783028434392b39ade4acc1b753b18dc21e6c3e586dd0fbe1c443af827d0142015433f8687036a160c47081f9196e4e9e16d837291bb01fc46e531784fa028402a86871aea37040da858306e60b6c0fc5283a45a36f216fd2a10c5606cc8e386330b6a09640bc80730d0e0c9465c82df019a035498b42df9afa09ec31591c70c6616d45c1805501561b7c3e4874905bd237623180e3276210a216fc687176207dc1ae4259a542096416f9339277e360a16fc1b300fe4dfc94192a104b237240d980a10d0e0b7c46e924d04ee0a041b78d6b25670e146b648dd80fe1a1c11b8035084e10ac0e0823304722e0c0bc807300aa02ac36c87ef0d9a293422088dc9b9348146e4528384b206cc8e392a1170605e403980551b2235a46c18281274e0b7c94192b2a74f06cc9c6c07f26fd) (q (ReplayFast.packedGroup 6 0x4a0c3e9938c8ecb05dc22680730cfe32c46bc8d731afa322c28b852909721d9469043e1826e4e2c9c68c8b18160f842fd8c86a71b1b6c3f8876b0dfa05dc22680b5017604dc039920925061064192842b085e050467e81550096025a9c5c6db0fe21bf40bb80b5026e01cc0508013028604fc106832502aa35649b9c39503452e1e09b86871ae22e9c1928b8699eb05dc22680c7017601cc343846f08e6372c6b8827f01561b6436d87ef0fe21b3437e87210ed64c9420c80070fa636142bf823319ea08e4044532584fe02d405d8073085610bc67a857f009636149b980989abb05dc03987d3170f361410693371ab906ee09b86330c560f3c0dd92170b6a2e1c6b78d631b912e1e0dd9217249a0fc4228813700e6028402a817701561b7436f87df0f921d7c3cc86d701be2e1c03f8429005200cc0648285024248325c3c6dd0fbe1d7c36d87f10ed618ac1e786330b6a114409b8073264a4ecc5c392990b0610646f4c41f085e35a42bf8cea970f04dc1f886871bd64a0c25883251bd237b42058b86a64b0f5c64346d7879e0f641ee839f074236ac94c8dda83770f3c09b86330c5606ec6e28d6f02f21b5c97dcdc91b8716d46b1c583190d1b5e0638451026e01cc02a846f1b7e0e8436b8d1fa74a4eaa36bc75d0ebe1fc43ef876b0dba1064055842f04f233cc2bf8d8283770fc422883cf08f201cc050805502ee06ec926847701561b643f787770dae347c06080bb02421d94019852925f5347e039817700aa02ac36f87c90f32031c05d8137241a358c99b84bd1a3e083469046d78dba1f7c3af86db0fe21bf436c87ef0eee05dc05a80bb07e2114409b8073014201541ec839f0026109c09f842b02aa121c29481a4837705dc06380c10176114403980a100aa1a1c36b81bb015609ec13f8d791ad212f411b8d21006204823b2c0b5018218dc3158125264a06aa36bc46f02ee031c05d83f108a201cc02a8687271602ac13d827f1b8635a41d0857f04660f6467582390eca10bc36b8a4ca717015436d86dd0fe21f7c37e875f03660f620ddc46f018e114436d86dd0fe21f7c37e875f03664e949d941b382ee04dc03980130742050c1928dc2826f06cc0dd813701a60354923922d27194ace9558dc8a50f02ac9358118826f06cc05081370a4d491e8c68dc0a46b0bfc1b95207a31a48b46e04dab80fe10a2193d207019104de0dd81b308e211d46e48137166a0c9c27bc6111b2d0c9e05080c70d0e06ec0d98471278e04de0dd81b308ea119c09b8dc1064e36744438359841e35d2193c0a1018e1a1c0dd81b308ce04dc6e0836f070a36c209bc1bb036611d46e48327026e221c3088d94826f06cc23a83270376372409b827d08da113403980550d0e4da42e88359015604ec5d943598dba1f7c3af923527550c9e0dd81b308da4a1c1938dbf248e36aa193c327037606cc23a8dc9271604da193c1b308da06ec193922d1b7d0c9e2268073037606cc23a8dc9026e09f402a813b01561b743ef875f064e4a1c1f884f709e20d649d55287837606cc09b846d018e02843439287256636fc1b783851b554ace0d984750c5611c431985b50376372406380a10d0e17445d7858325654a1e0dd81b308ea372409b827d08da1134063807301420154343813b01561b743ef875f0e224f040da8583275607e49d38dbe826f06cc23a81bb026e4a1c99c88871b054a1e0d9847508ce04dc0dd8dc908da11c422686330c5616d49288ce902764a1c91ac5830c2235aa674c1bd19d24ea20dec277050235aa09bc1bb026e4ce49ce8d82826f06ec0d984751b9211b423884670c6618ac2da8137037a4ec49db857f24694ede0dd922d19e54ec63498081085e112c3438b98826f06ec0d9844d018e01cc0508687027604e49d888e1026e15fc6c1836f070a360209bc1bb036611d46e4846d089a33b409b8ceaa76306ec0d984751b9211b42268d871ae604de140813691c300ec21780870d9e1fc43bc9302837706cc05081bb01aa23849c2d18d27094e6617185d116794e162879294966b119c2388dcc91c306cc0dd80cd01aa4e6403c80d3271a4e1419280cb01422cd49d088e1088210929d0c05f050e032259ac1b308da2cd29ccd18d19f1238690b918d1ba637942e888e0a71b46346ce5385a31a4d6e67c857f1b112cd60dd80d5019a034c0d9868708ce4c5c6e98d9d19f215fc6c48325166923861e786330c561a1c4708d749b7701fc2368dba837706cc050923303754a8603f8dba837706cc05081bb089a149a2d3c2950b4d06ee95081b3014206ec9ad939927194d6e0dd81b301424c666dc85269bab083c98c42df82ee01cc16f4db988e211d46e841bb836602840dd85268b030fcc1f88dd50a76374a0ddd2a104f601cc0bb805501561b6c3f8872126b64e640dd805f0dba1f7c3af83250366031c2338dd307e236e411182392752089e05a80c7056d06ee9ad85f9079e4a8413d807302ee015405586db0fe21dac39086fd064a18cc31585b5037606f694c9286837717e431583cf0c6616d4192827b02ee01cc33f868709ee13c43e985d1083608a45d782270bde06d40de81bb0b0232c48bc535b83664e149ad8ddb272711d49b1c2950c114d6e0d980a126b64d8a9c2d38527264da29c2c1b327420a1c9b192bf1bb54d8e02f92a104f601cc0bb80550156) (ReplayFast.packedGroup 6 0x4441439339026e01cc05080551b52480c05586db0fe21dac6e78de99b0637046e488dd196236fa6e7c07300aa172605581370d0e466c36f87c90f321b6c3f8876b073e04441439339026e01cc050867f0d0e4a0c6c48cb30a3623745d38c8b0a2e12ec25b8d87064617342e483a10832370e28491789b531a1c2348dc1233636226d3c5271169364e67d8dbe9a3b1a1c6e78d8d1bd6471c1928d1d1bad357636d87f10ed6044499c80a10a4e0b9609b80731bd636341728cb11bad0e7e1cf8111050e017c09b80a101be356e49a80c8873f48b41cf4d2988e636a2658c3a1083d1f4e1ec80130742047469644b98d0e2e9a1cfccb1073e05dc45a84711b790e7e658811126720e7c09b84b91b0636f46e491c7275912e60889339073e480c039805501561b7c3e487990db61fc437e8cb1016a04dc05086870fa612e48cd8d8d08e2361225cd33900be01cc33f8687174e322c28b83250a5206b465984b91a4604840d280e5253d32c608880a1196205dc0ba8d5b1a5132c60889339073e480c09b807300aa02ac6ae86db0fe21dac6c98dc51b9211b46df83a11961364e0889339073e480c039805501561b7c3e487490dba1f7c3af86db0fe21c8437e8d5d016a0a1c02f81371ace0c940a1801300224ecc111857d04724e1a6b3d3391b1a11b436f87c90e921b743ef875f26724a0c6b38d869abb0e7c0888137014235746c98d5b9ab6369a6c9ccff1a5135760398055015602d409b868723361b7c3e4879908f2044414381370a36145c25b852b1b25356e02f82f925ca00c4093439f82224ce409b868708ea11cc45a839f170f36f48cd8d84916b05dc0bc8dc4873f01cc02a839f015622d45c3827b1b4d2e1e0889339116a36021cfc46f073d22d605a932b02210e7e088828703774e940d9c6dd0fbe1d7c36d87f10dfa4eac9d981b31b7d0446916811103763704071813701420e7c90b8dc9170e36f403091c71b7e33ec0648285116933ee03e937b12512e1e6e48d6f0c6618ac1e78dc2873f04440dd8dc11ade04dc319862b08ca11a497d8dbc837704dc05081bb089a149c1cf4b35a31a37321cfc39f170637ac22f845b25fa356a1cfc44d242d06ee0dd811126e204dc319862b08ce11c423a9317166a370c6ba41bb822204dc050868703760e7c6ba80e3174e24c449a80c9064a4d5a1cfc17700e6015408881bb242e493405586df0f921e6436d87f10ed61b643f786c3026e1a1c5c3919b238e0f3c03080a119f60e7c0d68285249533ee6f08d8d01c61b5a1cfc06102ee485c09b80a1126a145c29480df01920a146c4839f07da12621cfc529026e01cc08f84190856125a08fcc0b00c20154319862b073e001c1f5806d0b5a16ec08f8c8c970f04dc319862b0b6a33ec6ad41bb822204dc34381bb249a35745c384651aea2e9c1928d89266e08346b04d5d82ee01cc02a80ab0dbe1f243cc81370c6618ac1e785b51aba35e46ba8d778a36321c25883d51aee302c2068d7a9abb04dc67dcd63026e1a1c8cd92828377031c0608177022201cc05080550c6e18ac237846908e6374c6f08d751b9a09fc05586dd0fbe1d7c9d2927b1a5e465c1838124822306ec088844d26e104460888d6f03760284293813700e611c423a846d1b7a37246df858307424eac658875d0ecb1fc43b54111822211342288455089e485c90441118376028408885268daf01f414280c8884b01fc21243e180aa0fc436b411182ee06ec09b807300aa11c423a846d249a02ac36c86db0fde1fc43bb876b022235c46b98d7d074237a4981411180e605dc02a80ab0db61fc43b587210dfa18ac23a863308e216d423680c1026e04446e593251aba1062088c07302ee015405586db0fe21bf409b80a10d0e04441928143174603940758583024234d2088c07302ee015405586dd0fbe1d7c941918b0b064cdc9d58110837711e409b807300aa06ec1f08d8b19f637146b78dbd02f2471c6df9217249a372405586db0fe21bf43b587651961362e229844f1a9133ee1f081bb026e02843439217249a356c0308cfb174e24d41928d69050a356606f80c899f7471c039817700aa02ac09b868719f635648cd86df0f921e6436d87f10ed605dc09b8073271535661f68061073e0f8a67dc1370d0e35648cd91c70dbe1f243cc86db0fe21dac0bb813700e633ec28b8c0b0a5a362c142924b090210626c5c3fd1b15356636d87f10dfa05dc09b80730142004c0a1813f041a0c940aa8d5901be4dca6adc6330c5637442da9293190d33d606f81a487c306ec09b807300aa02ec063844d07c237146de8179238e11cc6df924d1b9202ac36c86db0fde1fc4366876b1962001c67a88b5916a360a67ac6870afe08cc6798239085e0222658c41f0832360c217857f19e51d968e3813700e61a4c1cf8013027e08340aa8dc71ab60ffc2bb8051251e112c1e643e1889a06ec09b807301420154343817719ea493405586db0dbe1fc43e486fd0ed61e645c391c70eca0f84658919b271711e43498cfb0a2e11f420c8c3b035a15fc2254cfb9bae363420c857f085e33ea658c1bb00aa04dc67a844d00e605dc92680ab170e028436d87f10dfa1b7c3e48799238e1d941f083ed0dba1f7c38880c1073e004c00a8143064a0f9c2be81f9041a0d4c6ac839517ad1f4e36d87f10e421bf40bb80732412))) (q (ReplayFast.packedGroup 6 0x1a1c05586db0fe21bf4390820f1ade0c9446a8143028200440aa8223047208f411d8ceb252235421cfc22109ee33941cf44f78442047c1ac4221823e044409b80a11b3a088427b8da50e22365c9398465156e35fc2e88da30806301c03589da956f0a3c9af4711910e35ac6d286950c6618ac3498687079e160c2da8c8517460834388821b0ba2087c6cc8ab7234e09a2388cd7f051e355227bc22106a2047c0888d9d0bf211a49594221823e04446ce813700e601546ca817709ee369414180ab0db61b7c3f887c90dfa1c843b587990442365c939871126724e7c6bf471188ca36546d28177026e02849b88da1249635fc357c51726be14a40598c8b08ca18cc31584990bf6100c2d68c86844304446ca817709ee04dc68f9339044113de0888d9502ee047c6ce8ce504431c446bf411f823e114422a844f1b16236490441b3864a0b8c59c411f8442047c9028611036506f61079278836706cc0888221023e221c90284f7037a01cc05080551ad61abc05581790fa747cc6d046af8db61fc43b586af1afe0a3c90346afa38e366409b80730ba2107423f8da307fe301a08fc11f0c2208843e99339240601cc02a811f173605dc05586db0fe21c8437e81350d5d1f4e08f82211ab51abe6c88d9f0fa5047e0888221036604dc6ca8d971b4a1abc8e3807d261a366469493711b4205dc0398055050602ac36f87c90f321b6c3f8876b0db21fbc3618221026e145c2418481023e1062694c11100fa4c346b5821b018e481a110c1b301421a1c110829706e6369c9b182f51a51369e0888b871b6e4aaa5c3cd9708e64aaa110c1b3026e1a1c110933926c611cc5c34221836608840508db71b4e06cc1108db70222462c0dd8d6ea31701cc02a81b3044209d405586db0fe21c8437e918b064a1f4a8c5c1b3044236dc3018609052204449e285931b1d36de2398d93841e35c2110c1111b2e11cc2d38d6b0377375430141b3822204dc319862b079e06cc0dd8887240a16d43088d631ad506ee0dd80a11b4e06cc6c99339026e04441104d93822206cc09b8d1f1ab718449204d1f879e18ac31985b51ad6358c6d241b383764aac0dd93630142369c088807300aa06cc9b080ab0db61fc437e87210e221f4c468c325041e35ba388c07300aa04449b080ab0db61fc437e821b026e0284343933b11a2050c07280eb253d06ce0888711036632d41398d6e83671c440dd807300aa02ac1cf92df05224d940d94711822236546bf92df0522364a0ddc111026e1c4499c81bb110e1abc68f81771735347e09b81110e224ce40dd888704431abc901807300aa02ac36d87f10dfa1c8411087d3064a2e6e3088dc88fa704dc039814300220a9411146af8d0e4cec5d342219afe18446c841bb8e22031c050868708ea06ec45a923524c506ee23784750e224ce406383f1022204dc05080550d0e06ec1b982db05ea0bfc35787d304e233a462d822117351f4e1f8807300aa02ac36e87df0ebe1bbc3e98db71a3e4e02674cda1097a3492357c3cf1b1a361c69183a10d5e12f437a934f07b106ee23780c7022201cc02a8d5b08de1c4499c80c7022201cc02a8d831afe09d40dd4711879e044409b86330c56462c2da871102ee05e46e486111ad63684941858308da32142e893688e2304448c581bd018e01cc05080550d0e02ac67486dd0fbe1c449288373240a0b6c9689278a4a333a408881372496083c9c88d6ea4974e446ca41bda49a06f49024ce98d261a5408880c701761a1c23c918b24a208cc11b81c104da00d41e7924b24aa11dc6749240a4ab11042135251a4a236428c5c11108ea462c0bc93b8a3170444949821b2316495413c8d6aa3170284063868723160dbc2378d1f277635ca68fc07300aa02ac36e87df0ebe347a949c687018e02ec08880731a3a08dc0e0929325f609cc95652fb818e0444925529f82423492949c0c708de015405586dd0fbe1d7c94186050afa083c9d58d72a507031c925cd6b240f08346aa518b88de031c0888d931ade37a61078d949b2704440398055196a06ea6add361037706ec0554d1d9afe0e7e1078d68822304dc050811100be4ce4143839f089a0ef46f486091a3a372422d8d5b1b2534765c1813701424e1468e4de9877a113414383cf08ae364c46e92172509364e9508dd2877b11342288455089e48242d392a11b950e7e1cf83bd02ee48b490388b4877b48b41de839f02220a1c99c805f026e02846d486091b264e446f44d939b82372407188dd1b2603226f4cd891ab7038c6ad4da99aba4e446e084651b79359e2e48de508ca37426aecd8908ca36122e4c46908e637321dec137014217246ae9217240a36a467f8527077935762e4811101420a1c343837305fe0b6c1cf9339026e01cc02a8d5d240a36a467f83bd08ce11b46c48dd304fa359a6d4c5c902220284143868706e60bfc1cf9339026e01cc02a8d2f1a46237413e8d2d1acf02ac65887650db5357603984691b9e362469784b901d612f462d8221257517261cf8111050e4ce409b8073014201546b38609240602ac36d87f10ed637a46ae807300aa044499c82871ace182490185c89acf0e7c088933900e601546d48dcf240602ac6b38dc108ce37126b3c6db0fe21dac1cf8dcf02224ce409b80731ace0b94233846d262e32c46e94dcf88ea11a46f04da9873e) (q (ReplayFast.packedGroup 6 0x4442e6d337041a34da279c1111a9e34e42c183cf0c5618cc2da828301aa11e42268055064e11dc6a58949083f02ac36c86dd0fde1f7c3bb875f09e50ef608880a10d0e0a2c97f8417077a35046e0807b02a600946ac811125da3504343807b0142054c0778d0d02524b4c02a844d08de11d42398dbf1b8a36f41d086ba877b0a2c30483bd25fe04442e6841f1a8e373c9088cff1a5d17360888475064e11cc22680c101764bfc20b828b0142015434384f71a8601d413d921102a602ac69580e501de1b7468787df02521bbc08b85cd05c635c220fc11108ea11bc1de841f1a8a375c9088cff1a59107e20f9339022211d4193844d018202ec97f84170516028402a86870ed648440a9803101ca03bc101857d27560b943b0827b0f9236346918d070de2234625e938e8ed7107c99c811108ea0c9c22692ff082e0a2c69d827b0645107e0888475064e11bc22680bb25fe105c14580a10d0e1dac6b9841d1a8a375c13f8075083d1dae0888475064e113405d828b01421a1c3b58153006208dc468827b04fe35a2468d2ff082e0a2c191476b822211d4193844d25fe105c1458d3904fe0c8a1ded2ff082e0a2c08880a10d0e0ef46a08dc100f6054c0128d5902224bb46a0868700f602840a980ef1a1a04a4969814f00aa1134237847508e636fc6e2876b1b79172603d8153004a35621dec28b25fe105c1de8608882f044405080cd01aa33e491f8d46877b044423a832708e611bc22680c101760ef413d807525fe0a2c05080550d0e02ac36e87df0dde105c2e685c91a8e373c90881531a5e039407787d3897a4e3c68b45cd8222028402a86871a8648440a98d2b006203940778d0f0252045c16d92e48b93044405080550d0e0c8c6a28dd72422054c69680e501de12f49c78d10882f0ef403a827b022211d4193844d00aa02ac36d87f10d5211cc23780bb25fe0a2c20b85cd0b92374a20bc0750222053c05080550d0e350c6b88dcb02a606d420b80e501de005c01e8d0e8b9b044423a832708de113405d80a10d0e0c8c6a28dd71ae6107e90881531a5a0394171937c877b4bfc14581110142173420f93391b1234ec1de807b0fa6037c9d047d3822234ec9088d230d0e01ec050815301de341c094803d029e0154237847508e610746c684f70ed7105c35dc3f1097a01b41ec86af8eb61b0a1cfc11101421a1c6a08d8300f60e7a20fd2170b9a0a2c08880bb08de11d4239841f09ee1074193827f0b91173606680d526b5172603b844d0516044402a80ab0dba1f7c3af83231a8e373c9d2921124f634ba27bc11101421a1c6a1839f1b09107e08880a10d0e34e41cf8d68883b044405086871a8a361c1cfd27702a50c9e0bd817f1a6248446a54323a74a0b9602a80770d764eaa110c29708d2489419341bd8fae04de3ac875706fd044609b811100ca277208fd23b0eb9044608881bd023e0c8c902888705ca083c95e411f826e1a1c110919b037a0c8c5c1811f25b637246e291c708be2cd2191c1bd06460a5492e4323873e463420e93b5064510760de8323041e4ae2200c23d14f90e7e0de811f01420e7c6e691c71ba6116494a439f837a047c22b845d1ba636ec6f04323822206f405083231b2e49cc22c87d286b34dbc5eb4323837a044422b845d1b3236ec6d04221837a047c050822117060c8c0f6845f08b64e146a44323837a2e0c08f8de51bc2117c22d8b35238e374a172d2751b4908860de822105ca06b422c88d91b190b9622e8cb7267a3632110c44d134106f6088822105ca0c8c44381bc86470b9414b811f01421a1c1b98221064609c455b92c505b601cc6ba82ff26c634bc2e48dcf01d605d49be43238442047c17292c71b1201f4986835885cb088408f8111026e01cc02a84f7073e4ce49b680ab0db61fc437e87210ed623441728323272237046e48dbd238e36fc67d85d1083e10740098015085604fc1128155047208f467980dd01350c8e17288d1023e13dc0398055044204441cf933926da02ac36d87f10ed61b643f786cd026e0c8c6e08dc9196236fc03f91a708c6100467943238d5e0b9608f839f267204dc6c48d8105ca36a46c28d8f00be100c2cd83e885cb0b941cf9339023e36246c184f700e60154110811126da02ac36f87c90f32017c09b80a106464634092920c86474ce417c85271a310b961cf93391966047c6c48d8311a2364427b807300aa0884088936d01561b7c3e487990db61fc43b581370cfe1a1c233846305ca361c28d83a1083212ec25b8ba71916145c2f083230b9a370a468c11f09ee01cc02a822102220e7c99c936d01561b6c3f887210dfa0a544688b9b1b8211a430685951b8d2e6e14a811f026e01cc343832511aa050c0a0801101d205541118239047a08ec9628d1719f235849b1804d016a0252468c29526723624234860d0b2a363a1cfc22111a20e7a388d2c11af91abe09b9390873f1c4408f84f700e601541cf924d01561b7c3e48799022204dc0508ab71afa35c46b4937f1aea11943578d788e23088438888d191a204dc25c4711826e047c1cf87110c5618cc1e785b509ee01cc02a924d01561b7c3e4879904422adc6b48b9b26e235dc6bc4b9b818e357a55bc20f04411c463158633079e16d46ba8d631bc90e7e08f839f09ef05dc92388b4873f0e7c27b811126c2088409b807300aa) (ReplayFast.packedGroup 6 0x2843438153004a00cc20b8d7107d6164c6bd4417835a09641de81bb00f602843438153004a00cc10781ad1b2e37541f541bb822206ec69c43bd84b24d8c12c83bd0d7606b42e486090522105c9b446bb8222028429383268b93028491f9382882f0e8422b8077196a1a1c03d80a102a603bc072921100aa02ac36d86dd0fe21f7c35486ef1a3a105c27bcd211a0a4adc9c744178d0e01ec050815301de039402a81b5002e00f41078d08877b09649b181ad064304449844259835a044405080550d0e02ec06080c7089a11a423a8473082e0c9c190921102a600c407280ef046e0f8412c8d971b9634ac6878077025202ac36e87df0dde083c08b920b1ae109660d68687018e02ec050832102a600c411b83e101de48440888475064e11a40608259040615f42ca83bc87c34d849b68d7e877b1aec6f14323882e01546838d231b1200f49ca4259835a11a412c832326d1096612c8d74864711340d68cb5022211d41938469082e031c1914321822211d41938469082e11cc22680c71a7a35146a38d4304ea0c8a0d6c111029e028402a8687077a06b46a092ed1b9201ec0a992d3006603bc6868129064201d413e85d11b7e471c2148dbd089a118c23684171b8237141f8817d241d0c860d6839f050a360a0d6c3bd01420c840d69339050e172495084b6835b0c8408880a10d0e0f840d6807f238e10a46a1803302a506b61f083bd249a0c8405084f70b92149c142868700f602840a980ef01ca4844088814f00aa0c9c20f85cd035a35cc6968d11036a0b8c09481170de21f2438985fb03f11736343807b0142054c07780e5242204440a7805500ee116c2e88d691a0e348c09482e3022e1bc43e486df0156033425dd23f19d9107e08883270d0e01ec050815301de039490880551b2237ac46c807517061bc43e486df0b9a02aa1f0c3210142149c19092a10c560ef431983cf0b6a49341908111029e028431b928507c2107c90885c9061e0a1425d80750ebe174494c8dd70e2234b23afc68700f602840a980e5242204441938d35274635f417192bb0b9b033428d441f8c5618cc1e785b5022202846a38d4f1a7212dc071858300fa0a144a380c887c30ef41e7928502220c9c9268321029e028402a86370c561a1c06a85cd00f648440a985c9061e039407782850976107c03a80ab0dba1f7c3af86ef07c2236425e92608b9b03541e792850222353c69c8d450b060b922e4c6870b9112de088935c86430c842e680c701820ef499c88dd24221a1c05d80a102a600c431b862b096d2cd603a92ba91bb04440a780a11a8e353c46e92708b9b04441908ab7064e031c05d83bd029e0284343924d0b9a359c59a921102a600c407280ef046e35742e88b9b238e23746e64b9b8ed6105c2328dca966b351c2328d42956f031c05d8111029e02843438467262e11b46a38dd302a6174401882371b11173631583bd0c660f3c2da8321018e044405085cd11ba37946a38d751bc2160c9088d2f0e2312f463845cd82220c9c1de924d018e02ec0a780a10c6e18ac34384f72422054c187803101ca03bc11b876b019a12ec28d85d1247e33da25dc62b0c660f3c2da84f3097513de088814f1a9e34e42e692708643113406380c101760ef408880a100aa1a1c06a832109ee0c9c55b933924a61c449088153006203940778203166a10448e381ad1a56343c03a812901564b9436e82db24dd2cd699c811108f2053c23b859b1b1e37b42e88dd8956f044419084f7064e0ef49268ab689ef031c05d8111029e02846dc91f308da13dc2e88dca956f035422680c70176028402a86870e2248440a9803101ca03bc11b876b0822471c0d68d711a56343c03a82e30252499a3b5c44d0222053c02a876b00ea02ac36e87df0dde23642e88d731a5a172c68848d980aa34d468d85cb1af91dae22680c70176015420e8d691a4601dc17180ab24d64b3a388c0d5089a031c05d8111029e01543438d431a9e471c9388d45266e15fc11980771a6e339c11c80ab007e10bc94480888d770fc406a844d018e02ec02a82e5083a34b46888075007a04a490743218c6e18ac1de832124220b740608687017602840a98031096f031c9cd92e485bb1a1c06380bb0142054c018823701de03949088111029e18dc315830f05ba11b425b860f82f634d469685cf8ba2348a25bd25301aa1134088814f00aa12dc279807501561b743ef86ef0e2201542c18d351a36172e17192cc896f0f3c31586330b6a035422682e51ae612dc69642dda42218dc315830f079e18cc2da8687018e02ec0508153006208dc92980e5006648a40aa80d508f21134088814f00aa0c9c23b84270856107c16e8d1900ea02ac36c87ef0d9a12e410f808b190e17ec28dd23f19f9107e1e7862b0c6616d46f58d791a62160c25b42dda4a60fc406a8111029e015420f84f300ea02ac36c86dd0fde1f7c3bb875f090e183c2888d3505ba35f2279cd910b0635a220fc3cf0c5618cc2da925301aa015425d8075083d12ee6b48d23096f0b8c5bc432181aa113405a80c70222053c02a867f195e353c14184f32672497c69d92710b9e172c23683271a9602ac36c86dd0dbe1fbc3ef87c90eee1d7c3a487990c1e349c28b851b064214ac25d84b722f113ce0888d4f079e053c319862b0b6a34e42c186bb24e211b42798c868d77))))) (q (q (q (ReplayFast.packedGroup 6 0x17441718d7c85ff0f3c16e852705fd0c86238939105ff13d49bc82e31af10b76192868716722cf427a85d1263237aa151c0a1199e18ac11086330b6a096410e863703760c3c3438325054635cc6968ddb25320b8c59d42a384b2088410e86370c5606ec187832501421a1c6638cbf2732337212cc221043a18dc31581bb061e360c6b48d2305c609641e791f31aa62da212cc6330c5636142da84f316f108860508cc10376059c9cb81b38c6e18ac18780a10d0e331c65f8ccf231e06ca0ddc167037607b410ed2f91a0107b605086330c561a1c6638ccf19a6337419285d1174a463c8f985b50dc233420ddc0df0516017431b862b024a465418341ad89ea0284343919b199d059e0508cc8829f0324015812082230a2c15d40a182ce48b4050814f03da059a050c167029e028499c8321064648fc91c8111014e4bd41514111829e059c191888701420c8403d829300be48a4343836f06e6066c064847505fe0444692817d1b41053e0b380a10d0e06b403f81bb2422054c0198429018e4a6a088c1670222053c19181ed84b2221a0a7c11100fe028434381bb02a600cc21480c703d904460b3811105ba48b42e4411182ce06b4050868705260dcc17f836f26720e7c1de807b24524a8c0aa8323110e48fc0cd923904420f84088829b014d044605281670222053c6848d7f19de2e1c6ce803d025208741f8933287c334941388d22877b059c0888d3b04e24c4a1cfc167035a0284343829306de017c02a832100f648a40a992a301ca066c064844d073e02ac03a807708390e7e0b380a10d0e0a4c1b982f505b6015436e87df0dde0e7c99a8116873f059c050868705260dcc17a811125d50c8e91681668643059c0d680a10d0e0a4c1b982f5022234fa16ec0d302ce044498941ad8222053c0d68167037607b41478297082e481468e85d1254d07b6908929b02cd06ee19081ad82ce044405086370c561a1c144836f06e60e14974830a82cf044405080550d0e06b40b38d411b2a4bb403d921102a61724018803301ca03bc0dd8dbf238e10a46de80c7089a11bc231846d073e08dc9018dc91b8a01d40be841f015506ee088816725da3504343807b0142054c0778d0d025203940128031035a17240a78077037635bc99c8d8307c217446e4829505ba07b40be93931b8907b602a81ed01550b7622684570b4e36f20f6c0550dba1f7c377920b022d06ee0d68de902cf06b408880a102ce06ec02f933907c209640f691c700fe104408880a10d0e0b7490492731a86054c019842908c618446e642dd80fe028402a868706460b7491481530b9200cc07280ef0852109c226846308da0ef41f1841f015601d403884ba883f015436e87df0dde184469787d31bc10f8e02a8d911a6a346c6f28075007a04a498343bd82aa04440a78da11a4a33a46848d7f1b3a4d3401e812900ea0fc410f93331566024c67742dd85ba4a82191c0a124220b746d5803302410b760888d4f1a7a118c932425988de4d8a0f6d233064d06ee0d68167238e10440dd8d9324e506ee0d68167246201fc05086370c561a1c190921102a60c3c019842905ba118c2368d2f1aea378417184bd16c5059e088814f0376059c99c84b72422183c0dd8167267212dc343807b0142054c07780e5006600c40d685c92422494c191805503da372c6968d111b0e00f4094807504b202ac2268b830a4e375a12cc05f00aa1b6436e87ef0fbe1b0c377806d022e0fb416d825883db06ec0b39339096e1a1c03d80a102a603bc0728033006206b42e4921124a60c8c02a807703da02ac226845908b6484a0f6c111029e4ce42e7805f00aa1b6436e87ef0fbe1b0c37781ed0ba2361468392cf007a04a416d806d07da096610080c707c507b636c87ef0d86017c02a8d1b1ba200f4094806d07da37b42cd83e682cf0c8c0d6811101420c84908816702f60c9c8f98d2a82cf06b41918167254e49ca0b3c1bb249a06b4190807b2422172434380a102a600c407280ef04b20ef40b3845908b6113c0f68de482cf4b5c11c80770d0e01ec050815301de039491481550b92484402a80ab0db21b743f787df0d9a1bbc20f820f02ce021467582512559107e02a8d251a12172c6b543bd8b9a4dc420f4323837606b4088814f077a4ce425b92110b92183c25b868700f602840a980ef2422494c1e7928500aa13dc1918d871a5a344403a803d025202ac36c87ef0d8601b41f88581156e148a191c0a10a4e494c02a807701561b643f786c30222053c908868700f602840a980ef245205542338ab7064623842e8851a89ef12dc343807b0142054c07780e524220f3c9428111029e015427b807701561b743ef86ef0b9e1aec2e893a3271e346a35dc0551a0e23446c645cf8b9e34d227bc0551b0e34b46888dd700ea04a425e9286882f36646bf85d11b490ef60dd81ad02220c841de83270d760b7455b43bd835a06ec92683210d0e01ec050815301de039401892110b92096429381bb249a06b4190807b2422172434380a102a600c407280ef04b20f3c9428055082e02ac36e87df0dde13dc0dd81ad249a0c84908868700f602840a980e50b920f3c942820f0779105e31583cf0c6616d403b8ddb1a5a375c94c84bd12310ef66cc8a031a4a33a403b92ba84b31a1c06382370ed506ee12c9363035a09641de81bb00f6) (q (ReplayFast.packedGroup 6 0x15a632185688f1b1f9c3c647838fce1e0a38dc7e70e351ebe3f387ae8f4f1fdc3e947718fee1dc2393c7f70e4d1ab63ef86ac8f131f7c3c446e98fbe1ba23b4c7ef26ed1d663f787688eaf1d643ab47438eb21d0a39cc7590e711cb63ac872c8e3f1d6438f470d8eb21c323d2c7a70f491e563d387948f0b1e9c3c247758f4e1dd2385c7a70e151f163ea87c48f771f543dd47738faa1dca3b3c7d50ecd1ec63ea87b08c53200431447bf90021efa3dbc8010f6d1d363a687cc8f3b1d343ce477d8e9a1df23cdc79b0f951e663e487988f171f243c546a98fe21aa2347c7ff0d1d1f663fe868e8fa71fd4347476f8ff61a3a35cc7f90d1d18a63ec8628802f1ae400b46b18d62005a356c6ad002d1aa635480168ed70c940bb827b06ad1d7e075805724851d2e02f92e48e93191496e47478d064ca2395c65523d91c8603e91d08e2703848ce409d80f2027204cc0790131080602f8200884701fc211442780fe109a104c05f0411081602f82048407017c101420780be081a11bc07d046d08be03e822e846301f4118423380fa08ca388c07d22e908d603e823486771a1c19d43e580c20f92093c05d024d025e03c8096812b01e404a409b80f2026a090c05d02410d063438340867b1a1c19e43398d0e0ce237ec07b22c9053603d814c829701ec0a5415180f605421f3c06107cd0fa603083e88df710440dd422380fa088a378c3af23511bbe02f915a8dcf028466c46e18142335a36fc0a119a91b760508cd08db7028466346d981423312367c0a1197d1aee0508cbc8d4f028465d460f8d8a1fc437381088b9f17c434e45cd9c2a055c6ff45cb888a12522e4c7350b4f1f54395458187321a742f881e68aff060c961451b8bea099228ac6a309ef0d248b444f38166182a1aec5150e8e0d7225fc1870a7a069225dc53d034d0fae03083ea896f061c29344298a7a468220fd1bb0a49105e070849487c31e6c3a5439fa1060b8c7ec435b8e9a1dba0ddc21d01561a1c144838525c20dba0a9c7ef0df5049603880cf0482010c04240ab82a604940508cd3199e01dc0c0922902c2055491f92110142332c65f92cb197632f413a805702f601040dd80850d9e1fc436d839f0156335422c918d19b106ee0508239047a4b5c66441538376017c092921100f618dc31586870302054c01892e506120e5463f435980f60634191432186ea0d6a0ddc12500f61a1c0c08153006206ec111c687264106ee09292110c6e18ac18780a1199e060491f81350b7248440dd821d814233320ddc39506b202843498cc719a632fc66482e3082a17445aa8cdd25fe112a0d9c1db22e1049609293390366087414a86050b2a35320d9c221083e0c9420b81252672028434a86930d0e332c0d9822306422e041508a7d199a09940df81ba864302849c9918e8447049434a8691073a06ec00f8320836702846658cdd044606ca190d3390642036403c80a11996017c34a86930d0e0a540dd81bf198a099411d809514fa06548d1918e837702840dd8cd1052a017c343820105f24afc65f918f097e3362190c0a11996334c34a86930d0e09a465d83e1047a463453f8a7d08960c8220fc1252672059a20bc12501be0a1c20b82ba883b060c064441781420e546664401837e07a21b9c0b1016a149a16ec0a119b507b63538228837711cc2d341ad80fa45da092c2a3044206ec0d68125231a0b740f683ce844746340f6c0a124d104960508cd3024a06b40dd80a105ba0f3c0d98cd908b632d40bb86370c5613d41ac830f030601cc05081ed01b2068c0d5815502d614a465e851701d21e7409f874d0e0907b64978223259602cc05581ab0dbe14a43e487990a2d06ce0508cc9231e4e42092c0a119a606ec0d680a10366331c16e83cf06ea016409293452591049622d83cf196a05dc0398223017e030c96580ab0dbe1f243a4835b05b604941b941b383da060c0d941ed835a07b40b343e38142334a111c07d0d2a1a4c3439237046506b60dd81ad079e1a1c148807d046e070405092c9198d06ce0d98166835b0284669822302ce463405081ad19b10f860508687231e100465d43cf8142332a1dec6df0155088e0dd8222873f113c95a4321882a29e2111ccb502ee01cc0508cc719aa3324665805901ae113c19281b501561b6c3f886fd0e42088c11c823d047632ec66280790092496406c8cbd012a03a40aa813c8377028466781bb030e18dc3158321061e0dce0508cc7197e463c1718b688643060c0dd42dd814233720ddc1bb0547028466041bb837608860508cce837701cc1108687037601f41428237004e08cc11c857f266e05dc16e832105450c9e2fd8b7a854702841518cd28643038c23280c88547028466e845b198e016415142dd82ee01cc110928524fa1a1c0dd807d050a08dc0138233047215fc99b832105ba0c8e071846701910c86110862b0c6616d40508cc719ba33448c78d628443028466081bb268611cc0508ccf00e6088497f81bb00fa0a143438233047215fc99b821b24fa32e416e42ff802e4c1436842dd8142334c151c0a1198e33546628cbb04fe010c21780d104b34d240444221844235049cb832684434e5c45a41bb814206ec110821d04b20a8c66786370c560c3c343832505ba35cc69682e3167d0b7619283cf0c6e18ac187868705ba0c8417f8ba50b9e) (ReplayFast.packedGroup 6 0xb41008fa50e160cac866881a86571c2c015801b021e02e401682011f4a0cac46781151e7e381410783951e850cae385802b0036043c195470b9166223416182d50e6e1c2c3ee850711791f760ad813911790bb632981151e760bb2195cfa5017200b410090cd058a01f403d87dd05aa1cbc1958f3b022a0b8c48881391ea53cee7a083251e751f7603d88a1113a04e408a8f3a86570b1439d92b1065604e448886530fb94336162807b102620ac16a81390e5e3cec7a992b105c60caa7fec5030d1d3fee20a85d89deb01e403e807b1dea3fec11e8ffca03301e403e8ff7872a098a7f5c01b005a078a7d2c0b70056049a2c5c58b0c7d3e8e35e86129f331dbc3d885669f1b09a405c80ad05753d4600d802d03d13d2e69f85d49d5b1a143d34de38e72378a6ffc2c3235937ae01d806d265e1f526f4c0b9015a0ada6f2c6bd0edd378e3f6865e9bc30a340e382029bb70a1c6e74dd9809602626ebc1cd039e18fa6eac63f039e46fa6e9c78f0f4214ca6e8c07504e24bba6e7c1bf0405373629280b1092d372e06f8dc9872a0aca6e3c0df030a03226e2c43f0d39370e1ca82b49b83037c6dfc187019136f623983e89b770a1415b4db988ca12526dbc1c1045d36a61ca83872199369e075817500ae4d0494092bb0d52496c1eb81f89b4b17946b54da38ada36868b7865e9b3f15442b44d9d854e461a697cd2f0ba9366635e87e89b2f0ecc6cb8129025e3fdc2e88fca9b2f365c0968f410ba23d426cbcf6f0ba23e626cacee7025a3b426c9c69f1b230c4c33c4d8f81c203647724d8d807610bc04346d5847a021436a8d029b1705d4075813c9b131e943ec4d8780fa0a3c0644d85852608026c1c0e701d63b4a6c0c057250d35fe02892e29afb014401b4d7b8abe35e632c863e9aef062407a81269aeb062c19a828f06d135ce1b7833319990af612e80db01310ad615e80b3056935c68ea875084430994134816304be0a8c0b38325044135be1af82c7067135ae2a785689ad31edc3d54d678d421a726b1c28f06e1358623a860a9abf177c2a88d2b0ace1ebc3e14d5d8c8a1dba6adc76f0d7a185a6aac5030a651efe2ef8d2a8baf178c3f987bf0bad354e351854c8e4b1efc3924d518f4214c26a6c4810bce10da2adc55d0ab600da6a5c65d26220de26a4c19d032e03226a3c2a7048935061a2869c9a7f1f143b74d3d8d1e186432e4d3786861a7269ac7730f250cb6161832c9a6307041184d2b80ee01d46954d2f8fca1f0a696c9510cb934ae2a885d89a530a3c19a92d89a4f01e49ba4d25803a078a691c3a707fa46da690c04b012d347e02681e89a3b347c0ba8d1c9a3f347c7d1817d2031347e0bd817702fe3e9268ec17902ee3f9268ccd191d0a0a0c7494d1b80ae12f43f791b50239346613b82751d59345e1458d1188d2181a687c18901ea052a686c0b501661822684c2b7018e1252683c183071206aa680c5490d3933fe0c781208b47168c229845d223d168e89c8451224516762ce85a30c7d33f692c825d19dd0ece1d98129025e3faa1d9cf4b025a3e321d8c3b3076218fa67dc07504f648ba0f6c07504f60c940f64cf98a8e12421cfc39f21d933ce8c881a699d733ac677c39b07261a72675c16f23220aec15e80c70126125a48cc25d123133a614480df07120aca673c0e30575334606f8cd099cb00c40874cdd871e1a7266dc2db258533669978086999b0dbc1b883471999107602e841c99af030c0d14cd585124c7a669c0df092933461c482ba999f0c940bb813c999b0b1c8df4ccb870a0a2415d436386c60322664c28903260c8a663c121006646da662c47107d5330623883e8997f0e9c65ec471236d221e01d80cd110d32ee16d836899730f3401a81e8996f11948db4cb585a61cc43a7837699670ffc8db46b18232165c3584cb181b2068a657c4650925321633985c698ff02cc058836e84bf098412f869c974b0e9c8db4b9b806a0f325c3c4bd02392e0e29d8498967f0e9c1f54b3b804e078a55bc31f06d129f618f813c949b46ac0f54a0382aa04224a3c6290e5d24be8c881aa9233111c04c48e18eae1a3a133c1850345098e133869b04c523762f287a691b3012406c825f11a305bc04a48b5a35e15a2443c0850daa0892400c6d10dd204221d6c68f0eae0de21d5c3ad075618fa3ffc04904c2112404c47fd82f21da23fdc29706e11fe63ba87d8861b03b40904305860a18c4186400980ee002212cc07104b10b9622b82e48fef01d499647f580ee32c216fc27f05bd1fc602d92d08fdf116493d47e7809a47023efc68723911f560388a4c8d571a1435547d38142463a3e6c04d03c51f2e1fa91b880db015403645d78d02175a2ecc6810bb1175634085d48ba71a042e945018d06140227ec68309f913e634184f88ad7190c2b5413d80e604f2044c0710111089603a8224827f01cc09f414380e6050a1edc05b07b502160388084883701dc20d43d980b60f621efc05b07bd0f7602d83dc828301cc0a041f980b207e208ec0570239046602b81188237015c08d411780ae045a20cc0770831021e0388086811701c404547c98902455a16bc64505ad0b5632282d485b3191416c42d38c8a0b4a114c0750451197e320865e89ff1a0c27f44fb8d0613ea196c68506590cae342832a8cc71904331456d8c8615b22b3c6430acd))) (q (ReplayFast.packedGroup 6 0x483e2db85bd22b54836105820d1d19482e6d2920990260b4a903ce070256388a902c20f025e3d5a901ce29025638328dcc81100be006401381e9105e076c816506780be01748338e25025e3cfa833c05f025a04ac7044fdf80be01747ef493780c2017c02e8019004e23d42de81e920ce24dc408882f03b63ea425a9026926f006401381e900be017426688bf114624dc08a81db1f51419e00c802703d2017c02e8823113224540ed8fdf9c9604b47d44ea98b76480c8dc48f59d5223d448984d711dd23d626684d111e93aa6416881f0992208a418d1a920ce017c00c80271d52470441890a1041a452483481e90b7a3fba7e2cce721bd20c68e8805f00ba20c47e290671d5247047ef86a10622480c32a86750b763fba901d187099a24e645f81f71271461e8c388149063419c75491c11fbe018402f84b5025a425490186a1062220b440a84c903ee207c3958830a407018475484b52256419c8e0805f00c2425405f820f23db339c86951c180c201747628e359c6a12d47594ea9a0ce3f7c8e091ed23a222e618888b9070e3aa28f6d0671fbe470403080c1017e017c8e88311104622e403581f711de245c32a85bb2329474605e91c9815e06aa8e0c05d00be42847398fc5025a208a8dec2ab11d13f7e83391a91fbd3fbe02e8061018202bc24c91411fde44ac1f990c7896a23ba7efc05d00c2017c885910521f23f7c84484b5218e195432b91b9922e07dc45c50c7a216018487c805d1fbe12d405f86790d4223a467382ab218d46a606080bd0a49469e06080bd00ba469c8d4812d0a4a3f7a8d4c0c1017a149488551a7818202f42928e9ea0cf030405e852520cd468e0fc9221023942b60948fdaa0cf139c41d80bd015e42b4339866b03560c4481b9066a15b139c856519d817a02bc8cdc1ab06960692754c05d1c6a0b8c7544f819d3e3f7c0948f80a14f429c8998583229d465630485b2a31f018487c4d418d0e35028c5c5f503d51e7e3cf84c4a13f045447750678032009c83381e922ae3b0c02f806b116e23e40fb909ea30f07dc4185177817e02bc15d488183ae076c440506780be3b0c84f820d20cd45d602f8e6720e208448115165841e083481e515b916e07dc47c515780c2017c88fc5590b6143b610790bea19b006401381e88f3f1dfc3cf50ada20a40de06080af0931409631c863d03a140861639019868a0cea804c1890241401e23983e49ffb031405a81aa8e07093c15b44f3816a13ca002d1ef0401000e192823d000a04f400180110da9001638187010e461b4c3fb800501093e9e1a3869c828713d40a146d584e21b527d2c17501d604727d0c05702fa4bba7cfc38707220ce27a9c0f11e83007c0874f3b84f207e2786c04f079a12ac2074ef58f8a1e4a6c3c121061d35be1a18d6e9a6f3d747b084b51e79053e02e814e9a67017c101802d01911c1e3f187ad0acd0576383815c92771a1c69b49298bde10ca492c6a32379244632b85c10ce9235e2a8856691ab23543d885690c36189432f91e105ad235639a87e905ae187432f48cf830a361a460c7cf0c2d22f62f7808311671dbc3b984388ff314243fc87c8915717ec2ab85d291530d342fa809304d1229e025809c8e17191438548a1a0de420c2e8908c913b1ebc3e848978caa22563508676911f1ae48ea82d2911b3f3483882e3217921ee272867890e30904786486d83b215b2430c47f0c25217e13c876890b70e843594859805a0802299cd890a65215616a884f8e721fb432e48498bb61a72421c50d0a0e2412419c5f30d3920ae2ee82c4903701e403e826904c617cc7a848178ad2204e3d8873490170b0408282d48fbb0b0416a473380f201ec0b8470b8e661d22355c7e30e621d22278c07900f608fc11d8efa8443088418c42ed8c9a0b163208d3284433e9405c807f003600b43508201058a0d2c1ca8387033e02ac17684f1111e08840f1886d0d56076445388ab043e1a7445280bb015a01f42f88897092e120415290ac8d5701f43854221870e0e541a5807d0d560882278c07f06960e1c055819f072a1a8403c807b0c8a1a740b885db020213c4355887110f621fc34292e70a061cca355c01b005a40642f981e889e3176c1608645003600b411c81e305aa1cd439c91d50f621aac34184f10d1d1cde20a85d28e173bd43858325204a394c107903e8e1740d47d582e3204113c603f807d0a06235c0eb8ef5127613c410f90368d57176c32288d512421a140eb86b90a1224142f889251b3e24a2195c41509f10bb6459888d1182191416182ed05aa1ce4342807f01561a7445e85db1ff90bb603c807b020205c2162c0b9005a08043508fa5058a0bb41958817020a2232195c0ad0d4202dc1958813103620ac09c88270e161aac27281a48e17006c016807b1f4238840fb820d10663e7c7d385b703d11aae05d80b700f61c2c35590070966149c80446ab85c60834355470b80f638ec17183871c810cae082888f114204e4195811511390cae03d8fa11c4207dc03588a90e562252176c01b017200b410088491016210c3858855022a477442783c30e56217c0f4886103b607dc7d442c58056006c0878fa500fa01ec1958849109a202c42182c505aa1cbc39d8855058a0bb2385c859017602dc27384e5109e215428f885b00d604542888e34865700ac00d810f0172) (q (ReplayFast.packedGroup 6 0x46f2934c581246d491e1c781b907da018402e86bb1c1a384c7078e05097a42448de80c1015e126490bc6a31f370e4434e4f878932249415b453f80c214fc7cd8f8707ea3e127cdc3f307e23e3a29fc06124d2384a1c7c53f1f363e5c1c791769f371a6c7cd80bf19de339a29fcf9b07da0304057853f1f2e12648f6d09123213e5e030926b1f2e0fcc7f3c3f122053e5e87b893d87ea43d245cc54b1d8e0fbc761453f837214fc1cb91768a7f143c1f6853e8a970fcc1f891428a7f3e6c34e80c1017e02f405783950356153466985f5057106e605f81b9127a3e5c45c854b07e20fcc7f3853f232e440a29fc3ed0a7e028405f80af004a0064848869d23da491c15c4fe7837224f47cb88b90a9649dc7f351ed804a00641a6810ea25317b40ee82d92243204c2b64fe78a7e371405083ed21221a726e2c3f307e2017c84d820f21b1152e0dc893d1f2e22e429f8061004e152c1d28f5d1b8a0fd4929820d20b937167ae8061074a02841f680bf00ba014c0148019004e43dc7f3912901aa494c82f9277007e1a742b99197079a43442158dc50bea112413991211e56113c93c454b927a06e47cb88b90a82152a848c0c1015e424284ac299041e48a22a5c53f01420fb406080af00c244bc1fa912b24ee485a29fc0bf00c21a8c2a5909524fa14fc8f6527d80c245dc86783f521a1425635180bf07e20fcc7e2853f22ee43627e2cfc52281152e84a83f107e6150c2a59140a12b018402f820f212a14fc7ae527b84163a1a93cc241101b0964406811310ed3a2e1058e8aa4ef009400c927582da043a935c0611d2e3a741f78e9a917306e449e8f97074622e2731c05f04e609c47315251817e009c11c822f246e37cc11d8df6a46f08f41208e4ca38323a4153887691730fb406080bf015e01840138ec51d3e3acc8e083ef1d823b2c92988b90d2e1a643518ce711d212547478445054e09b443b48b980c23acc76283ef1d82470402f8e730dce0fb406080bd015e208c26d891b1172068c0b692178d3a424622184949fdf4ebc0b34f9b818200a46d581ba9f2f12ac0dc493da4a224f27afc20d20a124f67af83ed018202f449e83f10a4a3fba49ec0c1017a24f42928ec49f130fb42e34f5f837201840138f5f08f212ac7ae893d1f113d7e0dc80c1015e0fb424c8f5e9f2b187416a493da46e20c47ca893c9ebf018402f802721223abc2558f5e9f2b133c4894f899d623d7e1d29253041a386a7aec06100be424c90b90909c37417c1fa905c874b44b41fa913083730e940dc80611c2648dc70d43a58372018470983a51f0a0fd47c3853d1f112e0e2bb820d1eb90e9603081b91f121504174c3ed206d06e61f680c1015e06e41f883f305d23e5c7c98b831f350ba60dc83ed05d240dc1f883a49c3701ac41643a5874a49047af43a580be08347b542e983720fcc1f882e90747030405e852685d33e542a38f908373386c1f6926b106223d42758e18836f06e40db862885c3160c140928124fe0f7c00983a507464aec17482e124e71974938c6290fc149be25a8822a4d714f42a092699c320fbc70b52658932385a931c76124fe165c940800b023148de2949236a48f0d2c0875237906248dc92352618e6a1b0410a52479062120c92383ed018202bc24c84eb1d7d497e2a885df0ad149763318838a4ab02fc05785c70be60ada923d24724a30fb441884eaa49b153c2b35247a4a20fcc926924709060fb406080af00be009c24c909b24a6083483152538aee347a928c831246e120c1f680c1015e0184929524da49a4942929c499225149461f68831246e018441884eb226149361f9924709060fb406080af095612648a1524789060fb406080af248e492e24c8f928b671cc416c45af8b6618b42d7524789060fb481b92471062171a923c05f1ed615dc1068f5ea48744341f990faa2eb45948ba52418aee433291fc5730d3948de26a84c9123548d63f1920f8e620b4a8e4c1db0e9146a60ee85ed0ad9463e4008086900f01c403b88071bf6110474c48bf890622fa418c0bd106247228abc05d1c6d427e030893787aa3ad2418c8f9126e20c4273909e90db17b4436509f9d52207a47cc93711f219cc41880c1017a139c29288ff231e0fc474f49398bca14ca47cc937112a139c47c48958cae0c4444a48f9926e20c447c909f234e0fc402f8e750cd60064013893922ae07a472f820b072a3a4249cd1a700be0fc449c8e74a34f01840358eb4a13f20c48d4918f1fe70fc476548f9916e017484f805f11f23f1a7dcc83303d123e6448805d0032009c0fb88f90caa455c47b81e903b63ee249bc83108f2018402e8937246a47443aa91a7081e207c45b91a911de04547f951a7a3a21d5491a89371062017c02e9237103e22dc8d3920f213e3f0a91bd1d10eaa24dc2de85bb234e461c8dc51a7a3a248dc49b805f0032009c8d381e9247e40b41ca821120f148fe106820f072a411a91bc93723523b1291ac937106246a4918523385563a32918c0611d8a0fc48974ea9890620b249bd1d10eaa20c423c80611d52195447a840f0cd224dc8d391869d531d54350867511ea3aa449b4cb5858232d2917c2ab06fd483e2db920f1273120c49c522d896a3ea2914c06100be39ac839d027042241ca90bc06100be0fbc1fa8e6aa427017c737902b042241da908c1db2415) (ReplayFast.packedGroup 6 0x19c17482ff06fa04a40958e9c86fb0bfc16f805d1c560fcc7ee42ff80ce0ba416f83ed00ba0bfc71583f11b8a42b217fc06705d20b7c1f680bd015e04a417f84bd1d3e14f40d588f909d50bfe75782e900ce04a410e82df07da02f40578dc51d361144750837d1ca20bfc8e881a30a9214f474f817d087e10ac40385cb0d3a15cc27285c68b97055402f8e67017e014c013816f069a0d1c6fd822f01a2021c42f8e78887f152410e80c1017e00a400c8027079a15cc480869d02de0d341a38dfb10ee08bc2178423047e39f217fc05f05d2019c0948e6707da371474d837d1ca206c47508eaf0052006421f82ff079a15cc754443f85d2019c0cf8851020a226217fc2e900ce04a4215880701ce0b7c05e80af00a606940aa8ea9089210fc6fd8e9901a2021c1d082fe86fb0ba403381290b9637ec0388eaf00be399c26382df07da02f40578053005200642288ea101a215dc1e6842b1eba47440d1853d09ca055474f88e91236021c0be86630d9a1fb43b4875704e609fc1be4f5d80320fb401482e900ce04a47508577079a009c8c5821d1d520064013892503d53aa602f82e900ce04a4733821d00ba4674754869c8b97017c17480670252399c10e83ed017a02bc02e85ca9d5f017c17480670252399c10e83ed017a02bc02e8041008a37ec72885cb91b2172c3ff869d1d3615240d58ea9871a0c1474a82e3117d0ba6174805d1c560b7c0dc82e91d523a6c7cb8e9f0a7a120c49f4ea987da0304057849905d20b7c2a385411d3a3a7c25888228b97030405785ca85d30b7c1f8805f05d24214883820d24824142174c21d07da0ba4752924122e93a9684880c1017e02bc7c38ce69cf710ec24a42e980c20ba492148f582fa12f408c42df80c223d487d806111ea0b7c02f90810032009c10692e3209934561e385c0940702bc00c8a03012d23d616f8b831a2a490447a4dfd817a02bc00c81a3034a02546e4c097089224926d4c17d022d34565c1806100be425c10790d497070e548bb4b3b817a02bc8e881a30a92244e0b7869c91eb425403092291013083482043a380322cea16fc06100ce3a5c1d182de88f701d40da86a885bf018447a8eb100ba38bc07383ed12260b7c81b8eae85bf4744030805d1c5e0e1c752817b00be39ac1ca8e8704e60b8c40480d708f64aec16f80711c86058c6fe491380c223d4758805d1c5e13940738809033e0c72404c05f00c239ac02e8e2f017a02bc25f81a3034a3acc1ca83870a8e05f47438ea51d5e09cc06b82e308a6202495d48f580c20174717812b10450e8e030805d1c5e23d475884b307463aca47ac06117063abc47a805d1c5e3a5c36e83ed0052006441d81150226152429e8eb309ca345434e89130bea17cc1e6491388a6017c0308e6b017e02bc6e4891304e609fc7438da90571244e754805f00c239ac05f8053004e4a0492d8e7b12253aa605f8061004e01d44894dc9817e02bc03080d71b923a1a73dc1b504f20fb40fc857d0b8a427a42fc85f0d99381634e8d1587220c72689c62f09592e0e47a806100ba38bc2a085471d6612cc75848f580c23a5c03083ed11ea3ac42758673206e3abc8d38ea8922708c473d490d84e6244a3e9c50f018202f402e8029004a1b3c6d591f7097a1f4c486491384f239da1c7c24101110b863f48662837312f44114067871e0fb406080af17063d74255806703720fc47c98547092506e62558e1c80cf0e3c489867307da3d7425581b91706117426380c1015e017c02e80531c0a0fc424a8f4d1ed63454689817d097a2404404891b1046198c03385e70fd20b847d14e05871e3d742558b830372017470284bd12020fb406080af092a11fc70b4f5d871e12ac1c78f5d1ece3dd42a38f929eeb06e45c1838f12263d747b38f89097a131c3398f7507f21d9c3f4866312353dd61c789131eba3d9c1f686731f7e151c7c58f749f7f1aec66e4f8980ba151c7a64f679eba244c1f6838f1ece3efc7c45093841e3dd27dfc6bb07da40dc3398f8b1eea337692a9177072f0e5c66e4f8b80be083c7b54f89818202bc9254f67818202bc9324f5d878e2e0c1f889131c3a0e3c3398f889707244c1c78f5d00c2384c7c5867300be3d9c1f68b830b8d3d76255838e85d3151c1744f498e720b6270dc4f51219244e48983ed071e371606080af05cd244e1c7806109561e767078f7b07e23df228cc6f50f3a146229fc64b0cb90e3e0dc805f004e0e3c7a48f970a7e371448988b91c363a3473892530416396a70dc9131172143c1f684b11c3623d2489c0610a1e01747578eb11c5e3ad429684b31226386e2a6866f1236136c4114dc580c237147ae8e1b07ea083c8674e1b80c20e947ae802721a2494c1058e1a9e930fb402e91bd01420ba47a483f31f7e47b47a74fbf837249e47a4c1b900c2017c02e8f49212649dc7df4f49a37a0ba405083ed00c2017493a91ed1e9149d60dc838f00c249d48689277896624728f6d27723d949d610791bca48f197c8f082d4a37b0fb492391bd043a42441748025003249d48c851bd85d206e4030805d237a3ac47199279897a24728dec1b9248e0e3c8de526b818202fc0148dab24d3489405551bda4ee0fb406080bf015e018402e8019004e125493586dd1d0e38bc25991bd0d3a17d42238877238208c49348dfca4d712c448e51bd8d46)))) (q (q (ReplayFast.packedGroup 6 0x38c6dc4d458512371a3fbc27b0fed1fd622b87f48fe309f43f847ef80b61fba45fc1c9117d201602888048a4706342914d43831a053269dc28b232d34e607a900891571774455491981ba24623eac0cd0fa92e0e03980771a8a471c6a180751a764ce469c92df1a9e18cc3158b829b131a1c0a88033244e03146d5818b01551f4e05e80610dba03043e985270dcd198632086609a7f063437e4711851a1c42695c5030a12240a66ec07300ea0cb265dc47505220322642cc851cae083c8214c85841608347444b838b0616d44a44245915e09144a9472d83ba091a2ebc10105b110de271854c848b176c3968245086e34ac2eb4b3b837e08022ebc8890be6251221bc5db0d02191469f42458d02191403b80750bae01dc038807522d60914308876f0ee610da396c72d0be2242a396c9450bb61cb45c185f516762422396c5db00ea01c40ee82470e524754396864505a618843474b838bb6221459dcd2b0aa21f0c3d7891a94070b1c183491b83b615a2486c287040d23e60ec85ed042a35ac3d6871891d300c400e81e891a3036446848bf85e608120d4c395035122e60df820490ef17942b3485f8c7616c2428c6171b32198a416c63d061520360da8f3a901317742f385e5188d201e60e85fb18411f2e32c85590b55152e8df824b0fbd0e961d28ec30f963b1a1d2c54b074920161258577100707040f347fb81a2115412c47218a0e47a2383c63f07561bae2b080368c0b164c8034603838e1c822c0d073041e2022291c46d0a45150e30180c70c0910d6143820285d3069449281a285bf19242a787070cbd06e62848434822f0b048bc4001822e000416f83ed03720fcc02e83f11fda1b3c02f8fc31d4a083c7e941b980ba1b3c1f6805f1c6638941f78e311c6e3a942a1411780ba000417482df00be045c0dc8e2523a20e548ab85439c52490424dc20b1c4506e61f680c1015e12641f683f100ba1b3c02f8fc11fe249043398cdd1f66082c7e841178a8e000408b805d22ae06e49208e2283730174000811707da0ba436791570ce63374714805f0416389208bc2df000201741f88ff100ba017c7e09241041a3eca033c163012d000617480010a8619cc0dc83ed098e0b7c0338dc52482160401e81290dd6045c24d925c8dd704a402f853d104612f484e820d20c916061f682e924d6150c00081b91b8a490472c805f1cde19cc66e8e8a822f131c07381171059150e0dc83ed0002019c41d81291b8a3b0a23dc5e50ad906e616f83f107da0ba40dc847b015e00a400c926b23a246742a18581079a1a742b985f30132380a2c0c39524d6017c00c80270d3a11242fa8df51bf216041058df288f706e416f83f107da0004174806724d6152423d86eb1c0637f4224819f16751bae33992410dd615cc2e346eb8ce649ac22880bd015e017c34e853b0722068c59d834d068e05946fa8df31bf20c5c9288df1008a06c406b827305b620146d3447b8002152417483ed05be0fc40148019079a1394375847b1c051bae93580af003237f404c819f0be62cea23dc00107da00a400c83cd05d249ac16f83f100be49042b9869d0a760e4459d8df51be6082c6fc41b985be000403380e705d2010429b86eb09ca0fb4014801924d6152429e81b9079a11ec2b98e0488f70fc475d8ff3085e12f448041b98a7a0344040807108a20fc423c80bf00be014c013842b089617d411881b91cea3aec7408ff3074209e423d817d268106e603880bf00be014c92091970ff639947478e891cee24340be83a103711fee0298e63246e2032375c3ed00520064013926b23a246742a183950d3a1bac1e685f50b0232141f8805f0b951bae1f8805f0ae615e42e5ce751d22082c72f45438732474229dc397063914de01480c11b550df66c4853885ff14ec28f41b988f64d02000c2df00020fc41f981b905d20bfc5c190d885ff017c107909a837306e41f682df0002019c09480a105d215048489217104612f416f83f107e602fc02f90a1041e3f120dcc3ed018202bc24c82df00020fc41f980c1017a06e425e851f228106e603380010252208a08bc5370a7223d428586ea8003019c00082df025649ba000c2ff05d20b7c03381b91d7e11442e5837d0a861fec0738053022e499c376807100ee000490f8e011d7211045014543817e035c2a147fb83723afc06080bd02fa149c918437d85be06e475f82e900ce039c17f845106fa017c73880bd05b60b8c75387fb100e200c746480797060ba2401c6111d91172e02f8e71017e09cc2a1d1971d190df602f8e7100a60e541c38e8d1d4e09cc06b82e302f6200c93341b985fe0b7c1f680c1015e12642a081b91d890bfe033805f1ce20ba416f810107da02f405782ff1d7e0df40d583871d4e0b8c02f805d095a22fc21fc62f0c7a0c3a1bec2df07da0ba417f80c1017a0df41cc85270a990df61f682df00ce040417482ff1d7e114445c805f1ce202fc05e80af00a600a400c81a302aa0df421f8697232e15cc74684ad079a09cc06b9185085611248e08e01022601c4020928a887f0b7c370869d0a8649e4762437d82aa114402f8e7101ce02fc05e8053004e05bc0b2834d068e3804723822f00e2010406881751cfe09e40da8cfb1b4e32ec75342ff8dc202f4057842121223ae481b854123223b1490b84bd0346059470d8e4685d3) (q (ReplayFast.packedGroup 6 0x18841694d2f9a5e197a9bdc2c10c9a0baa9bcc2a106ed4c3605b930ca4f3155c2fd9278903f000440f402380f6008c9a65375a6760ce29b4d36926854dbe8db85ae925301ec05b80b906e24d32452c07b005a0a3a3fcc12106091e8e1e383c3068e1e8c24883cb077e1fe428e8b2726da4ddc418936f228212942558733268624a433591049147229445193428f471fe41e183c716662c9c9a9936d26ea4ddc29887a30fca3d9a9bbc48109062bda9bad37509aa132458b537595fe4dce2658af8961f2c742658b0ea6e3155c2fd85d4a6df4dbc4bf84cd15f14dbe26b84c913054db658f851116314da605f8230a6c34d7c4c384d316214d7e26c84cb13054d761a39339030a0cea9adcdc526af19046e64b0b8bde2c2a9a9c5090a062c129a6c33b067a01f499d534980f601f419e5345815a02dc0d55343868e4cec01b933d82920a3a5fcd33d09a6136c5fc533d936a133c4e55153854e454a99dc2cd059e00da695cd2b048946b632291aca67305c406c81aaa66f14448be4d3d8fda34f299ac5090a062d3a999c0dd09314cb61428230a657192c3268b58a5db1fcc8ed9166a5d70f1c21249298d0e0b342ae863e8ff31fe42ee92ec8ff324a432283c707864b043fc8c8b1876302c340847d18ba13241be47f98c8a4bac995868307860f1c3fc8511093e13248be8bf4a6570f0c61084c918e94bae32286830fb21e94975932b0ff31fe41e38c2ea5d70f1c975532b8d06144429952eb98a2120497547f9882a1fe2994c4cb09aa30026a8c5111aa24562992c48106f94bae975853099e3015c67852d18bba4b42990c5b70cf52a8e2ee8aa29253191464d8ac518fa1a042f183c707864b046218c150ede10543b9847f12514c6631784a50ce9361e1af82c71b0d4c5e0eb82d28fa31f443f2865ea62716c42d6931188e646da986c0c303264762984c64d0cbd2d965b2850516a14c1e32b82c705ab0d1c16a51538ea20dfa1bdc2a7068e1ca43a8915304360ce41a8837aa60b1a0c6455303a4a22d9a97fc1d724a14bf632691eca5f71e9c97cc74f06fd4b462f48ad085ab0cec19c814702924b420afc2d502bd4bd6350893aa4bb35bc1af925ca5db17a456952eb8a2231d2974c3a9084d2a8e2f385e915451e0e3c18790a5cb19345bd52e1899631d296fc64b23d93a9675286190c42215296ed1710fc618949074c919586324496dc1dd0bd2368c8d492d98c3a4822969c04701293ece7d986628e132b4c2f68ca485ab1914384870d23aa1a3c31082d482b7142c0ad4c7b899613545fe4c4183ba22d261ccc390a0a140c6204c3998f6142461c52d18c06361a967c6590ac218fa58dcb070a0a2c6a966c06b02654b2e3018338a56b18e431792b4a58b2c7c2818b26851f46fc19d828f04613a963208ea4a5834afc281850918754afe621850518f94af6842820f1d354ae63258c5ca56f19243258c70a56b07f42da52b38c8234b2958c7af0ad14ab68b7865ca5570ea4953c04f07993a968f686b90c3a3a92951d27524bd4a6e94d8c43253f1434524529b8a12142c51b529999264a562848c4a94174a54583850d14154a56284850b14094a4e34382c70cae18fa948d1d524a14a2e16383409b43177c6d088d6a5130a641bf4cb583b632d28d7d1af11ad4a1639c9284a50f1ebc3a85273858249ca942c61d05a54a0e06c8094911f1914447527d858e35bc1af86570622180c183527987aa133c32e87e90f76161293bc54f0c9245c2314c2c10ca218a293ac81305b149be1638659061549ae3ab9330a4cb07748e8d1d122c13e9e3438fa6a4bb180c501525583ba494616082d29e933d2434752418bbe4902925c5e30bc22962921c343058e0d7c19d4c47988e17b42f58aa2988f2b242f78c46a483178c2f08aa0a46f012404b523590260b5a918c29904c928fe3258a3ea453074c13552278bd60b7a8f6c6451a5947a634382c71af5477e34085510bbe22d28e8c2c12469470626789b6a37b19542da51a78c9619345b14661931a1984571519d80fe0ea401b4c0da33a303426d89dea33b135426c89b6a31703141b851858692359a8bcc7c30f5e235a8bac0ef021d23fe00088fe91fb000447e48fb800223ea6dcc64b1b71455e0188033046e031c6d550738186031483950d5851e062c1b74d518f1e3542867c35105d542b616082d6a13f1a7c34e509d8c9631b26ffc6850c8a37fa84acef509fd42460e781c10af541ce11b80351b55410e0c480f5029940de0708498a01348d43314f958f4e1ae43f191d51f2a197a7f9c5b70ab23f127e8c55112353f1632a85aa9f831cbc1694fbf822a47727d9c5b30fc53e8e6b8837e9f2f00840f44f8b804e02fc11b4f89856209b27c3c0c303550cb619691df0e913dd61ea85849ecf19747aec64b16313cee2da85ad0b7646da757c0bf006d3aa624684e90a993a968ea82d49d1306040644e7d83a60b62448c0011121398e1558d5a9c370a1415d4e05838e0a3411b4e01816602c411b8031029537f60e081e89be317946514dcd92a2198a6e3c64d15c537163408b309b73132c696400384ea000a45ec50d117933ee0bb8cfa83db05dc0f646d5819e1b5246ac5e511a9369e2338dcc9a3705f468d4d0784f64d4a172c0d505c9246e2f2891a8353037c0d4438f81be341a021c043071d050e0bc81429a9f) (ReplayFast.packedGroup 6 0x499455c47db836613143308781058e0afc3d187090c8634f439c82d303ba4f1453947818cc213143ec93b515a24e1c644850327a919862628b308ba7077491a925e898b13140d982c70cc2174c55e93b10aa21a04559849f2795174e2a885df0d02174c28193cd22f645bc2658b568cc306cc26285510d020b1c15f86431b8e198452e8a5b14a64d7c24f91608cc306cc9b682c7098a1f643c0866115c51e066e38b0f24e5174e3218c4089fb174c77a84fc898b154434081b3058e0afc32187d9125629d45588abb0ca6144424f87db0f0213144bc492b8fb2190c0d982bf058e1a042a889470bbe0b3c16681dd25621ae42818c39125a24ac1e4898b877600da4a3cae1162e194c58e8511093e1f6c3c0898a83672c944a381b30fb232643d18c90a5bf1a0428292eca5b34b642b441b3a5be2c944a385df0aa24cf40d98aa8a67b4b7c2a885df164a251c0ee933d18cd1bae2af86eaa5bf251c3ec8c9c964b4b7c9b08b24a5bf251c5918b25128e4b2e52f8b110c9649ca592c9470fb22c924a3d2df128e4b8496553b189b2132c4b952df928e4b2c26c84cb27b64f64281868312e6177c32181dd0d721ebc92f52cba5964f6c9ec89470f464b7a539d2fd14e54b7e281868327622abc38492dea763190c2f693b0a5974f6c9ec89470bbe140c34193dd0bbe4b2a9eed2df15654b2e32193b09bab12b40b08dd48cc32c644c68661093e4b2a9edc94726be2cc49ec936d0bbe140c34186430a650b861708568a7b3251c3d18709163e4f5e6458c5d0aa206ce32581b2a413482492f53d58c8607749e9c6b90f5e47549e7c2d30c4a15a24a3d3cf0fb24ed49e98947248604d4281868327a9251e9e787d90d06190c63b8b33195a2b545be849f0aa207741608946a7a71f649e785030d064ed49e981350fb2140c34193b527ab190c3f991db0e8e31da9e9c643068e0cec5f293d186a20eb24c5c4c513154f3e3ec8c8ca79b192c3268b56a7971904532927114ed4eee1528218a76b17b42ef8ad0a763077469647c9882a1f22170c7b105c145e68bc93cea4e7177c9d852718c9a49ca8b7c1dd22dd45869389160a76307648b7533d8c9645c297dc5a70436090a8b7c65d22de367a965c4c50efe1f825f1d3b524bd066e0cd80c88fb32f8c3ec87a3192549f6035821897c71f645f18c9aa4830b1c9658a0297c7490493e85510d021f643218c7d17c62b12948d28706ed49063ec9241260e0d445ed8ac5164e0a9c94852c5868e00c499e52918aa24f341bb5241958a31f42a886810c862f8e5b88c67164e0774160849f128f194c4a39250954f077454847d98fb249f43d18aa7260a31b46418ca5159a2cb45ba849f0a22140c2f186450f4e1e0426289ec954f2a9c3ec927d0d4224ec2ed8be30a06322c55e8b6922fb15448bdc1dd058245ea5f1d3050c861e9c5f18781191631d45bd939113e945ee16987350f62246a5f1c5510c861a843d3876f0d721e043d087b122fa45ec24f851124822f8c4cc5241899a13142988a77090607745a58da50e562de28bdcab322f62d8a8becabd16d245ee0ee929097c70b04329878c954f190c3ec927d1b8a2c6459885df163e4b1424f87a70f024ec2147cd77024600c4167828e9523076c53247d98f461f645488c83189632946368b2d093e1444322917c95231e8c3ec8c47260a2f8c548864322f62a9c5699241156545ee15385030c864bea548c7a30fb2311c321930525822a425f1c64317922f3c5eb924117c52a4662e89dd1876133499247d98f461c243ec493982523f4a3ecc9390f464c14548813518da320c3a385030f2a1f643228b2c92732a443218135260a4eec49c917b2796140c6458551054e0dfc9e6c74f0f5a246a9e5d30527494eee5598abd12f6374e26685030e8e14446e951d98e9e4cc28bdcbd7179e140c8bd4a918f461c243d18a91165a191498293ba95231e8c9e593cd268a476408082c7057e4c1449c83c1152124e64c68b19099a24e28ecc34723b24ce2548d305235a140c5eb8a91157924e6321936d258a24e28ecc0c3030a47629e6c34706760a3c8df81cf279a4a4c0c28d62a79f15442ea53cd89524d729ddcbdf159a4eec64153c783b64f1a6eac6871baa0a3a384c5dd0e114f2e2ef8708a35f1a048d753c987920eec99d53c7a4a24c0e4098d9e952307741538a91090645743e787ad0e62367c9814a919f462a429e2c6830d022ae29e1c2c103ba4f069048d9e837b06f430b53bf8d061a0464053bb8a064e9247cc1f711f14ee639886f6a76f1ebc1bd517ba2f61d1a99bc5570ca217ec92ac1f70b0d2d1e77a85d295232d1c92a8a90886710542195241893e4cda623d241188d4ed68ed87aaa7670ec41f551df8c86477a9d8cb19131a2b8c9b684c4a75f0a5400252798c9649e29d6c2ab10a14ea607c81228f3f1e7c29853a781c206ac06284968f071e0c8ac53a5a4d61a3a9d1c46d08494e7e1528614a73b118c212539b854a21429ccd1db09f54e5e3418681186d4e569c09393809605c29c8c49f0a2213129c7c603271b0bd419c4d63a37e358c19d538b854e18529c3c68119594e162368422a7070a54100524b858246b2585d24b161629829c0c17101b202626bcc5591af14c1634093049a5b34f439c82d30c421874696537fa6fe17842f18a9ea6ff30fc2f78ac2a6fb))) (q (ReplayFast.packedGroup 6 0x2cc7c34c81830247d2587c51d08ed1a9e5878be4848700dc0a4934c843f087c12140a7879e029c3534c7b87aa31da639c5031aa131063418685174d2ff60c28c7f03552fe603d807d237d21c6855887120652f8e5f190af1e3208fc8234be397c608ec1208f1097c73c1411e903896cf0f3c0558b670db12f561a98ae282cf0a1411940a7a43a029c11e8166978f00c46924b6d81ce04625b3d2191fdd08962e88224965336ac05543b5876a108a592c30b19fe0c1a591ce9d218a083c8434b1d81d2333c9a58d06828b05140c180fe961f2ed41a98b7c92df25bc7c14af38cb229cc31f4ae1807a01b2196c1d7065924b64968e5122ca408a568d32917f12b0e0eb82129577075c3a44ab986162a9607c863e94e70b2455247a380be02fc3d1492d94e624b2552c2cb006d2a3e284847d0a7129d68439053041a3a72539c2110416399a530c93f1262144448e49f39d4243244dcc20f2115261e8af8037021612b24bcc093089525d631e830692df25bc7f143f788fe0fda4b7c1291d4d25364ee89478a222752496d07122ca3a0a495c2d1075524a632b88a481e703c4079863e91c716dc32a85b0914b0b2c183487d830a0dba439c47f06c51f7e0fb8c948f47017405e836f06090dee00082ab11c50d8e2f38d5a86c30d841b1428f86620a3c1e087a30fbe0a3c263837b0f460f044398c73183e13444f947a3851e0f04384887d0f461e0243ec28f098e0dec43e8ad510e70b1c49547a38f461544439487d90fa0a3c1e0837b054e22946118c7709a227da452c709058e0a3c2638947260e07741a88377250e367a43ec28f07822f0c5e784d1135d21ce0ee91710c3a4f023b7c471081d0dee147837b07821e04147837b0e121dba3efcc21099e31d23b7c3c10edd1e8e58084cf16311e063c08a8f09b625ca3c0c4cf09a625ba3b7c76f0f022ff426d89d08f031e0426d8983278626423c0c551168a45ec57c476f899e134c4dc898f278625fa1bdc7090ede32b41bd8b328edf0a3c26381b30ede18bc318878109591dbe0d984c71b251b5689082d2851f06cc0cf828e86f72b549e18b7c8663067c0d942d58c9a3682147c709051e0cc41bd82d510f90dee2a88aa705c10cc6384828f1ece1f941bd83311ecd0dee579915314c10cc63f187ad11ad0b560ee8ad285730004439428f8f4632b414782c705721e8c9c387090c862ccc0ed925f0f621ebc3b7892d0a0a2a941bd8bc685731e8c1478b3306620c7416381b3033a0d1c4528155063e1f7c0b08163095a3dfc791862f09420f2402082d512ae0d9419a9343057242dc0d786d521891f7e16383470fbe076c8294781868e065c0b08d62851f0cc438487a3051e32b49c387810c7a0afc2568b330202323495191ad0a0a25323c0c1b306621c243d1828f195a190c1a381971ac604d40b084ad093a1e0247ed0c522061844887428f91fa0c5c14748fd868e0f041e483bb11fa24a499d428f868e06cc1478fdd032e358c0b08f7f1d3a04a44fb47a3866206cc34f87a30c620b1c6c847a386621e8c495c1b3068e1a1c84f85f7260e0d9c34f86570cf20bd4495852708ea375434f8639078224448f991bc925724ac0d94947a60e06cc1a38687213e17dc1b283670d3e195c33c82f5114a375434f863907822444448848f1a92153423a847123791e8e0d9869f068e1a1c84f83310bee25d449581470a4e031c23a847106e20ce40b08603046212b40e783c1263246f42e04781991a4b7c62944ef97c6459a198c1b3068e1a1c3d1897903661394271833111fa251a198c34703660cc427292c506760ce40a38603024213bc1e481b309ca0d1c1988b33062e138c19c89790e660eec9b481c10b8e076c82b44ef863a0c12198c1b309ca138c1a38781058e0ccc47e84ef0662251c6ec81708f4717dc68044ef816602c41b843318f020b3408681eb020206cc27282c7062e0ccc15f9387276a0cc45998c8d235a2b540ee8fff09de4152198c3310f46149c0638d728f0306cc27293b50f0125e60d984e5020232b40d984e5276a2ccc0ed930305b125d60d98347032e358a3c0ccad15aa2ccc0ee8780929b0764552494ba06641642e8904e928f0d1c39993c8925b2f541bd8aba8f032b543c08be49257110c2a648a3822a3f7243fc28906e121f6804862505c120de32c85ac8fb701ac72d47d98bf63dd23d1c347028e4c323c0d3b71b3d131632a869f09d247aa247c48f091203220d9c1b30f46324c0d987d90f46131465187db0f02140c64047db899631aa3c0c7a30366131463587a30fb206cc2628ca30c962ca49df870923d913160d987a3098a140c64144c583661e8c26285e315991316262868103661e8c330cc6d0c8236e2262c7a303661f6465341b38fb206cc15f82c7098a19845918c9915862db40ee82d30e721fb49844661898a06cc16782cd057e18f43308781098e12b4080810d0fb6174c43e887f12ea00dc26d83b915251f6e0d9863d0f02131c256810d0cc2131416689871146136c1dc8afa8f031e0433085510d0213140d982c70c861f6c5368ab524e2127c55447db83ba47445b847818cc2131496546618fb23274262c1b3059e0b3431e87d9098a198426384ad021a1e0463d84d9077220d441b933a8f0325344a589f3006e135c1dc8c1e8cc313140d982c70cc21e043ed850316ce) (q (ReplayFast.packedGroup 6 0x3bb42cd8ee108be37bc9bc8069282f061c77453799bde02c40618201037e3b541088edb0576046e6f78edd04220e5476d40699dc212f4776857d02e60b6c08d86f5269e504c1ef8069001e004c7b3828304fa4de476f5409a812080a685cd0b1dd55046a08941583063652a08ceeb28223b72a09c4bd07b9504606280b10186465c76d86111dca0b9e20682e68497092c15b53f985b608029bcd3791db1468e1438ddb040e500c76a4dd181be1072008c57d00223b941468ed9050e3b6c14a8eed00ae09bc06380b31ba250143cd927f0c0217447758ee30b363b841ee83ed1cf500461438edb052a4fe2006c17b00ae0b8c00592812576496c00881f88017002c00691a2a81f09bc14382891dae3b7c0da82e31f4b07e49108fa4954b03dc552540d889e1144a05cee323da3b82a04c5951dd5501e77284031dd5501603a827b2501500e1068edd05f23b5a6bec3ab1af9500669c8ed2a7ff184476d53fd870a3b72093c1271da14fee1ca8edca7f3184477653f787e237ba9fac2f91db94de60e3936785ea3b7281ac20f1bdd3c2e3788ee28b2305cc961458b8b22162a302c3ff0c0935c69bc8d71262d2ec65f08bb106a62de2779c99926ce26ba713c3451e15382e705812b1c4d3bbe777823f04763bca777ceef047a3eb2818c01f012e098a138c271206209d481a427184e209ec81f4deb819a37aa9f9c2db0fe14fc66f08ddb04d54fbe6c08f2327db004c1ec53eba0ae422c1068ea09e170cfc0c583389c073c6c7858e02a7d303ec0a553e7973e2d8c1a98bcea5bf178496f53258a124c92752c6850d02236a490c4810a71241e0828ea4920b2484483850312092486282850912412d1e27184ac89f310542f08b4709f14f9603c807d0d2e1a6413553e3847e08f47ab53e18bea460a809c13920254f7e318863b0b5536762f48d9ca7bb02ec05b84e50a3d216e22b885aa7b717cc49253d9858e2fe29eac07d00f60b1c19f4df980f201f46fbcdf727aa37cc11d8df8a7ab08f411f8e4ea79b142c1be53cb817602e43048ff2a79318242d7485f8c62217a73bc0bb016e14923f7c07d00f60d0c19e411f8fde047c0a14df79bee39341208e76a78f0aec13153c5817602e430442d7a4c20b5a9e1c6810bc214343d353c18bbe4f1a956d2ad11ad4ede34693b0a6fb291c2858c7ca4ab09ac06d8096a4631a042ee92b2a41f483c312856a9bc719346f1925096432c840ec8a5e957f076c0eb8abe9b4717946d151af8bca15b43da873926fa46c2357c6af170d45ce2228d20a12b177c8d7494d929a279a311c659061d13f627e841522e6188c84a44fd8bc2105428284fc9a5f194492a4ab98aae17ec69743778e3a2b0a194c7b70e5d0c2e1a9832906ee086c91841178d02154408b418f860e0c2c0c78ab902410bf68f782fca76708b419f505d9cb20fcc82e4b9b803e2e6a17ec29305fa080204ec04701394ec60ed9160a6d317cc2bd4ea788ea3a9a83dc913089217cc6ec45cb8b9640be817820f041a4122817d02f042241ea9b0c05526c141f613e827904e241f29b0c05700b638ba9afc035005a009c00f834726e94d4e59483a901550cae24f832a92eb18bc4ba534b852208da595c46507d12b7e070854c94df075c0ec8b2a8fa31f4430b4a5394a62b7c0eb8a6e94a7076c0ec8a5290b321640644f0b841e3c2a9a1c03f00d94cf61078fc285f7081c10182fb23dd4ca689082d6a61b00bc1e6530781d60462981c0f3021d4bce8d58d1ea5db03ac09f52e786e6032296ecdd7045d4b66027810e83d715dc0f552cb85e60bec962c58f0c7d4ac61e68033021d0a8e6c482a2a54712d426f528787f64c6a939c3a108ae0f6a938c03b00d9499e05880c5092948ae00e922aa4cb0644961526380a200dc1df81eaa46b15c40f5522b80660f32495c035006624aa913d235235148762ac92f2838f071c1468200a4331954902c20701864b0a8f9c183267147b623583af07d510c62188248a3af0a2c9de9192a2f71184300516f852a081a8b2c2990c2d45868b0861b25b1458696e865e83d701440f54dcd8c8214346e651538d3e13a433a50b78b0643ea857c1630302052c0128d26a12317d415a504f830a48aa819d1ef0409349609f8d2500d9355645f83eb276600d417d8204970f115c1d083d894c303d46a14383871a0e0c34e493f82fa2e1a498c4810a6920c684382e321e114fe48e90330a7e255c53088308a7f247449f853f0fd61e945308d55126140ce49f84cd1075405e1a3833a922b489c48a4fff85b60c627f7c05f00ba18ec316830a9f47399c2c18e969f1319646808f838c760c3a471c55900c2017c4714f758cb216d2683c1771a0d235e2ef88d68087033c0214d4f8806353a64ac5f31929045e32281169ecf015c9334ceb81ba33aa791c05724c53c6610692049e233e8c9734ef58a0a1ae2757c1d30436098a390c72123ae4b9a42ac10510a93a9e1458dc0989f17742f38c4e9bab3dfc74e81291fb936e6136826b055e08da6cfc08d1f11364e03f807b21fe405c88584f5126935ce317863101fd008e1a3807b00fa02dc05c8ccd00452c6e9a98b1a8007033c0014d5181723aba69ec63b0c5a0c22478c4d309b623c2692d23b0d8916962d2863e9a0319642d84cff894647d264cc427015532562ae81df0af5324684882369913) (ReplayFast.packedGroup 6 0x50c14682931db23b7c0518374828702a42a5413d8a2e3b84012802b00d2113422f845d1dda3ba414a92e6815300c4054829326ce0802054c059026a35cc01880a9281a50647728edb0e960a1c67382cb264d02a676f8eeb0b2a3bb405485171dc2117c1ba8ed9027a0c7c702413d8a2e3b8402c8ed100e605d4072803f257612d477384bd1dd2015c97783e1268248ec1ab814302790dd628b8ee100b23b44039817501ca00fc95d84b51dce12f4774805725de0f849a0923b199e1dac0a1c15506ea12ea054c5171dc23bb422f80591da205d40398057007e0394019803100d20b6c1148edb283208040e39341018e3b6491d83251b563b8c0a180a88b3b03ec07e85a08a2f0164768859d0a2e3b5c76e82e31dbe37bc16d80690eda40d476d8799870a0dc23b6c289041e3b6a28bc5170b363baa2d2c0591da2009401580690b49145e019851707d5169666480e31dbe4e841718ed68a2f0164768803f01ca00cc226847108d611947748ee31dca05f403b940d0b4a360428b83e68b4b016476884711dd200cc25983e707fa3b9a2cec0591da200fc07280330b3a1134238846b08ca3ba47718ee502fa01dca0692bb09663b9c2d2937907cd16962ce84711dd20164768844d02fa1194772940d007e11ac771807700ae4bbc35b857d1bde3bac2cd8ed7101a083476c820f1daa201476d459d80664fcc8db45179bde4de46ca4281a4422032114c28700624fe2051c2db0409016605180591dda0a5476b828b1b85016614080a301ea3b4c03980f901ee00fc67185171db60a1c114859d1dd601642c68ee080b33b5c02c845f268250344978ee48b3b08a405185171db60a1c76b805901ea3b4c1448edf050a3b6419280f706820a04039803f175a4d042ce8ee10b0637bc032899e8b3b028c063803307d508a607a8ed30146145c76d82891dbe0a1476c8325050e3b5c0da80c7007e00cc94682290ba2167228bd0351dae3b7417c85a4877b166496242818146031c07a8ed3004a00ac0bb8edf1a8a0a4c6f78edb041e3b5a051c02b004a01a405180c91b1e0a047768dd127fd0c8e18f81428503028c77580f901ee338c2c5860a814702d40518edf05023b5c81a8edb27fa0aea051c0f51da603dc072803106a2028c1918701077a11d42378ee91dc6050c1928516877b028c07c80f719c60ef42c58eea8b3b36ac77143bd8c16028a191c0a30d5a03d4769817705023b5c02c807301f203dc01f8ce3077a0c8c228844f1dc23b8c2ce91ec864700cc07b80f9014603d4769817700e600fc1408ed700b21ab41de802b004a01a43b68ee91dca0c8c6e1476d99c6114c22e8ee10b3a501c80346ad804a00ac03480cb281a03242348ee4814703d4769817706a203dc0728025005600c40348eed0d5a032ca0680c91dca119423384631dc23ba477184f501461db43fa85178b523b62051d40d1dca119c77484631dc613d405187010f3204fc28b81550a5246ea356ceed0d5a03d47698073007e05dc1408ed700b22eb497786b70066336c2c194011dc1336e1a882811dae03dc07a803100d216a476c8cdb10192eb622f845b28151ab603486ad0cb24b0a356ceed01ea3b4c0bb835105023b5c02c80f901ee00740188ce30c7e15642d48ed9068206d419286ad0fee08e40f38ed503b22eb2356c073007e4a349a0845f08b63b848e38ee28b5308dc80c823085034fd414045a18b4216a431f45a580d24b0a2a5c03104050a060188200807f00fc1378031040200fc1408eed0506342a197c11d236a2e1a140c03f04de00c4a0442738b3e1692054c5271dd1029680c8603068100fe1378ed705023bb43048ed704f23b641378031046e0a04776846f1dc611cc77083a108ea3ba401282791db209cc76d827f1dbe02a405280e500660074015831f26760cd41978ed302861bfc2a58ed503621ab401f8dee85ef05fc2c882f71dbd500e01a940187ce4fce1ff8eea996f100c65b53f18b7e3baa95ac2c9256a4b3a7d2c281097a160c7d251a388aa0a0c94051939dbe05ec76881772801370e81a8eda925f37bc071806919c63b5c1068edd1daa370c1ca825b04ae24ba66ad19302fe3b7c9fe8cd4a3270fc4a06845f00b609f403a83bd0dc6165c9a7919327e2160c76b890d05b6468c76884bd27da24fa9f8c07504fa117c8c9805b281a4bbc35b86e3269e0fc403494131da2468c76b93f32585464e02d940d0dc64d3c1f8806919c615f4a098ed102424b0c16580f9280635e44748ed48c031744300422584fa0892791c57d1e463b5c143890d05760adc1a493f10be616fc1888edc9e4715f42c18eed08ea464a6c1cf2307b10c8635b880c80d30c84772806908a6505a659c3a7196501a61908ee5281a01a476b8173030606040c28def1da23b4c6c18edf00e609fc1718f67041e3b74a088edb1a763bb2a06c0d51bdd4de62028eea864337bc19081851dbd0c869bc8eeb018a02c419082e728290c860348ed705c650340348ed705c609fc0b980c30de60f841078edb0642339aa0dcdd7046d50660698deea81b060c0c08ed10ebe3b4a685d3671dbd046e2cd820280d301a46f794111a163bb2034c173018637bc0348dcf1bc2081c76a8d0b1db20b6c10894031dda01d413e8edb1da2046c6738ee5281a03540c08d831ecd01a6034937983063b42034ceeb0b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4775803f08ca046c76b80fd00c21b5c76c81b5080612640068eed1a9e02a415a909104720474387928d044a3c2a08ec2b51bde338c106880d1daa0b6c12b8edd213e0c5208dc2870b3634ca07eceeb007e353c221811a807f4fec0f98eeb007e047407e8ee3023f102473d40fd9dc200fc0068eed08be047405483a101fa0f6c3ae928d05760ad414282391db206d411240fd9bde0fb41f984990a8e3b9a01fc11d1dc202a40348ee5036e3b8c01f8ed900fa1b5c9d08ed7028601747688def023e0b9413f80fc823f05ec07e403f9dc202a46f78ee5036e3b8c9d587630d6e07c401f8ed704f2203408f82e505b61644768403f83e2086c77080a91bde3b940db8ee327561d743b2811d1dd601a402f828710b200fc9d08d6f1dda01ec13e85d10fea3b4c172813b11b507c60db8ee31dc23b940f881f3a62a3b5a0f8c0a91bde4eac3ae928d036a09e417281111dda464c112828915c906de7708ee508a237bca06811d00aa002c034807f27423b5c9fd81431db20aec08882891dda3b7c8c9940524b61fc416d812785c6049a0a1c06922ee1b5a08fc4511bde503402a8edd070a3b7c8c982e3280a496c406411d818e465c76e411b99c60e5c76e40fd87123b7a054d3fb02223bb40548ed70b063b842be93f323f902a62be8eeb050e376c6f0890d01523b9467382b7069209ac2f985c127e210343aa40a98afa3bac6f08ed90a863bb40548ee11bde33547918ee881530a1c02b40a3a3de080a031cedb1daa0a141254059856e08e411240579dd6500c08d400d801a3b6c775846900d203846f7820f1dae00fe14a85951a650056070846905cd00461d38604801b34ec76e400b8a2e3b84005845d08a23ba48c68ee48017003477680a91dae002c774802500563a9c6e1400d801a002c77482811db6005402c8ed101523b5c008803f0a2e3b842c181b6801b00540548ed70a2e3b8402c8ed1007e028c0318eed0b06003402b8ede8147031c00a80a91dae002c77485171dc2016476880e5013e5034a0c8ee51db616941458285023a3bb476c86f30b060c82031c01501523b5c02c8ed1007e039414b82911dbe3b640bd82e3166900560058ee90a2e3b8402c8ed100d212d47738015281a004477280c705fd005628b8ee100b23b4425a8ee701523b5c0058ee9004a00ac00a817b1dbe14f46f78063041e3b6c6e083891ff9018e0638428802b02a476b80631dbe005402bc2891b85005614680591da202a476b80151dba0b6c0318edf01463b4c02b803f00d24d0494681f1206a3b6c1c28d7506d23b6418f8d0304720ad200ac00b1dd203f400a8eed023e11d49b2814280c7145c77080591da202a476b8057007e039417180151dda047c9a08f6702860f5c0548ed700b23b4402b80e503e61aa40318dee82870164768803f01ca3d9c02b928124b649fc0548ed70a2e050c770401581fa02a476b800b1dd2028c76985171dc201647688057007e00942c1828d250249fc92d903503f23b6c00a835907b64fdc772428d80163ba4012802b00d201dc771846d25cd03f607e8edb050302a4114d0351dad03f60548ed70a2e3b8402c8ed100ae00fc14582851dda3b642c1807524362032054c00b1dd202a406380690a4d02a60518ed301fa00cc00e8025005600c4671820104062bcc2c78eea8023009401580690196503406484671dc9002e018800b1dae004414993f900163b5c008829300b23b440be85171dc212f40518ed3007e039405492bb00ea3b6419a8e04815300c4054401180163b5c0188edf002208a4a0c8edb050e02a6054857d040508a676f85171dc2039402c8ed1002205f425e803f027b247c95d401180163b5c1148edb28320b6c02c8ed102fa145c77084bd00620814008820080170164768800b05c60a3476f400ba06a3b6c28b8ee1027a3bb42c1828100b23b440be84bd007e0394054800b25750a3681a8edb0a2e3b8409e8eed0b060a0403482db0f323b72140c5171dc2016476880e5050a0a2476c8edf05c60a0449f41b7801a3b7c76e8385263d04f681a8edb00b23b440be85171dc212f40518ed3007e0394034828b0d5a047c95d82db05c63b7c1c480df06d205240d1411f806601dc771846f1b55028e0518ed71b86047c7768025005601a414586ad1ab2047c77680591da205d403985171dc2015c01f844d08de11d423486e31dc63ba4772934f074212f49fb83d8823f028c76b80591da2047c09e8edb283206dc6f782e30eda3b7a09ec11f018e145c77080a31dae160c02c8ed100d20a141448ed91dbe06d4a0782e31f4a12d40db8ee91dce503417f8ee4823f145c77080a31dae160c02c8ed101ca00940158069027a0a34065940d283202a40648ee51db60b8c23384631dbe3b747748ee3070a2adc08f428d81463b5c6e180591da2028c76b81b71dba0b8c76f813d00d21e620dbc5171dc2117c02c8ed102ea00fc03980570dc64d3c97786b701463b5c2c180e51ece050e0fc801507b601ac6f7413d8a2e3b8422f80a31dae160c02c81351da205d40398057007e039466f8ce105b60b2c07f849d01524bbc3718f6725761adc9a784c1206a07e400a81b1036e0f6c38b927c8153145c77080591da20394012802b00d2032ca0680c91dca119c2318ee91a363b8a051c0310152028ca0c84351db5028e054813d0062) (ReplayFast.packedGroup 6 0x2236269891c8f47230c02e88ff00be0c143d18351078249bc1e192b7111a134c48b8915120122366a588ea8feb017c02e888d0fea3fbc94987a29dcf195433c488d817e02bc15d88eb017a017c02e837111860aac4464ee583d224b2771c05f1259049e2ee81269aef08447384d0f82ee3f8a0c4c04f272503d668780f51aee06246c343378c7e0cdc96e46378c7618c431b863d0b624ebc9ef4d9b9b36356a770d03d0ce6411a430c5e710c1215607984a910a93b7e2ae81bf0af52c8621787d4957f2afc5904e898ba243026c1c07b1d11035e9b68b26819f033c79080d71e29033e06780d12185003e9f7800f1b053b7603880771dfd33c60398cf0876b11b41da4edb868a0ce276cc44f085e121c98e80889a0f01d403880771e1d1d1625a84b321a505de0bb84bd096644520bbd117096a446a0a0c1771a0e0c943a2923b0281338e31c8ce29daf42fc25a8fcc9dab114422a844f224d36e667380c71b713b4e0c3854c89f314142ab85fb09f12ae63d688d68c93192455c4ed1809207a2756c6851769149605a85249d233a443088ec2997701f465d47fd80e61ff2754c4b3100939ee5a48b6b07aa2d62708c0b1018a1262707c54f123538062888c008d571aac32e4def86860ce2548c1d91521375688990b72115370e9f1800a9b7f0dac8774dbb856a430a200c051080136e6071849893772b4460984cd13751c7638e821897ff2b444e98bff09ae31926cfc4b109663f826cac6310c7616b2651d3b51596178c6514d8f83a61d226bec3b10b6935d61a68a509ae7190c2f28eac9ad7190c84a42818d360a026acc4d7259932d61558cb49a9f120430b4d4d8c823e52699c01b261934be708812d1e8d0db634c846506d934b62ef93b09a3717942604d0b83062f52681c1db08312f5656f81a295db2f545764ce381fe1baa670c2ab17c9337e16181db2411336e1318de10b95335e1a4831c99ab19345aa427b84fe09ec8374ccf9c02098a329c65316f9332e2f4938a85cf0b2c1734cc98cae486210fc5e3043d0cae282832a995f0d2c6cf428f8aca0a3a001c17700052eb612891e496cf060c95740a7a472029a59ac1c524690a260669270805f0a248274023805e008a58ec69f1d510c560b5831481bb03748b94243868e090a572c3491b712ade3228d2c933f195479d497982ee2c72396c5ed0e5924fe3438b668047006c011493b8a123532497c5df22f1248616492ce91471bc498d844a90b70d0c9a6485981b234821fdc3fb195d019e06c806690ab01348f3482d850e3702402c175260d0e2e02583a908820f321c0c38107161a72148c2911a611fd6317882c8fe3139434f854c8fdf043408586ea8f330a4c103476d8a1224823b5c1b30bea3e9a3b1cb3f081d14960588524883f061c20f42ff8bce0bfa3aec1fd03a11c8e2f383088e2f139425640f989ca048407680f909591c3e2fa8d408e0b153c697470189a6228a379c5b711291b8e56f84950a991b5e85c8f27047a432a369ccab0bf632b2356c0830a1a45ac12446a982da0e440d343db87b63bbc778461381be06aa098c115026118160e3820705260ce2300d2751ad5169693a8da4826f0aac09b45918ae617022a5c4e52385148e284848106c5145e38c82148983076c32293d2897717b40ee87ad0e624f3a239d02320960b8c7d7445f881a124221ac2790ac6474c7a0441985861b521f0c59522dd0f6e0408eef1f5609047e443b1876246da1ebc0b319ad0e16351893a86eb0134024817086b701dc42d43598d72187c2b343578bd61784652432181de053218ac0d9008f011c04b4131820a04c49dc87dc861311fc0de428d83b60a3416c42ff8902184a17bd0a920da083476742e7a48635bc1af80f51bc20c3a172c1051e210a36409856a851701ac7504281a542112a13cc0330042043a12bc07f08da36fa054c0a91e363c1c11d8f1284971a5c34d839c847f3f6c7be81291d3508a68a2861121c908966ea82251e8a04bc7154225825a04ac70741f98c5e18f418441f39ff23b340948f9c83e3195c0dbcd39061106d62fa849482ff17942a78613113a159a031c05f00c5050e1608854827717749b841278bf6184a08fc21107f104763d685e503b615b208dc5f512f10446229817f0ed103f622980d1085e13d409f87050e020d6c3698419000e021a054c0a9216208fc82440a9848208f481d405981b609346dd400b80b23b6c0058d8f001618446868eec80d314f42914063837e35f202cc0df0015015e2be83dc807f0fb4378400d88c6047a005c00b04523bac0058def04223b540df8d7e80173b6c775803f00163b5c143859b00ad002e0068ee51db600fc030806900b2002c22a844f1dda3b8c145807f0191002e07e805900c63b6413c80751bde3b740068ee5281a3b6c01f806101520154034928124b6203416d800b1dda0a2c08880c904420e143f7400b9db602a40318ed904f20034772940d1bde015407e80752502496c40682db00b200fc030800b00d2046c771807f01920a240938ede82373b6c05480631db209e40068ee5281a37bc02a80fd00ea1b8c3a6860081fb3b7476d8ccb232501660318ed9036a09e46f78edd001a3b94a068edb007e0154063844d08e211ac2398ee91dc63bb402c82f702fa3b4202cc07525de1c8c02c40639bde0834031400d9db6)) (q (ReplayFast.packedGroup 6 0x442a4845800232ea420c0011b0520fe0008ce2905b0004416483b8002216a3f7c0010fdd095e00082568dd7000437548398002262a0cdc001033520de0008af28ab700042ad48358002498a417c00126e9208e0008ea684870004121436180020d8240fc001130d123e000848e902b0004539481180024cea3ecc00123391c1e00087068fa7000446747a38002370235fc0011a8918a60008d268a7f00046a440c98002032201bc001006d0e8e000915e86f71f043dc429d826a4e643d5428f8e1e0a3a0f3c5f5230905fe0ed854f058218a47e040c18bea024c13540bf8d02308205ec5c50af502be240817e80c326ec5ff405f8d7e14e202ec18102c2068a014c0df1c35009e0fe8836804b19746cc886080332a9409040018a7e009c057802900be017414e831100022044411881f098a461c00c8025096a3ea40ed882f0b7a3f1a012c029015e0a7418880010a7e207c26291870f46017c8dc85bd2145006601380af00c2017c81381db105e16f484b4001805214fc012801903ce0004057853f017e02f447740bf8fb21e8c14e8001005202bc188837b074603042dd80bf116d03063e980af00521a8414e83910d3a1f642c8853f015e02f605e87d9018220d21bdc53f015e0a743ec80c1017a419c1bd8815106b102429387f0902b000401480af0622456a1bdd067000200a40578311004e017447185bb112222dc47b837b022a076c71147d9815e1e8c01486a10cea18bc29f80250032079c256429d8f4620ec14e853e8f4714fc27280ae804f00a405786a1004d1cde2ab87d8874700a402e839504490cbe87b90870b06443a057c0af11fd0ade2ee93568553178439b4231a0d23b1410690a0815f02bc29f41259cde3a2c72c40bf822a08c2013c019004e0adc0f140af824a02bc05f832f10c502fe197883f10824b6c1e1885c815f00a43e98925005202fc1ca80290d460aa415b819f0be6017c2e585bf0cb217d401480bd015e009400c809704c6361c7c542b780520d243e98019004e3ee205fc2a900521a8c3e9805f0032009c05f83490d3a17cc1d18ee4817f02fc057805f0032009c15b81e312590e8e7f780c1017e018402f825b0c124fac7ba85be85530aa40928845065f067c0144125865e0c64092832f07460f0c00c802902aa1f4c0578dc9005200940aa80bd00be01743d18815029635bc163835f049e188c4ab4815805202fc0139243046e3fda3d1c0290fa624921d1c019004e0f0c0f4432f865e0494013801900521f4c9ed81e8865f0aa4197881502aa01740128019021e138c112432f9dc6017c014805d07120c12092c0bf015e017c15b83a3125a049401486a30fa63e6a092c5db017e02bc15b8155004a0064013812503c6043c3d1832f020a20e41e193b1105d1e8e09283c311010cbe02f8f551c0e083c7ab4125817e02bc15b87a302022044456832f09c6049426988988f47055405f80af056e017c0128019004e078c197810f0a6f3d8c706820d1ead126e32687d0865f0a9443442b3990a40a483a82111cd90aa67ff82a8846301741188e328553138c154829d078620bc3268da110690aa641c829d8052006402e8225004a079e0cf810e80531e8c776932303ce00a2092c05d1d1a03ae49c8f76805300a40758e5b1a9645dc74640eb81d6083c8bb88d081d700a405f805f205a4c7c6a59078805320ec05f81e7263e00a4468820f04223f7a014c0bf03ce4c7c02f805d005238a4029c49b1c4900a605f80bd03ce0acc98f80af034605ac0b081550a7e20ec475806100be014c0148e651cd638ec6fa8fdf05520a740398175024a1b343b484511ce615049094029817e02f40f382b3263e02bc0d1816100523bb43d1806111f6082c7438e3d096a03ac16d81f7063616ec48b40eb81d605d40308e8700020cbc29b8c8491f702fc0f3931f11d60aac72742b3907602fc02e906706f64c7c159820b240d0dee097812d041a3cf215cc12f025a3d0a159c05d2405079e0138029003207a477687a30b7a0c72014c53f22ee0004475806100ba00a40f382ab1c52431c74341e7805248cc4754029805220ec3d187d3004a009c0f3823102520dec4688f7726d6347c446831c8463017c02e933d1fa5079e01488eb055620ec096812f0f46017401388d11e863bbc68f402983ce23ac15c82a1015e02fc15980bd004e068c01487cd02d623441188df691a320ec02f88d1025a411c106907891a3017c02e8fad0c0f08347dd41e791d60ae415080af017e0acc41d800100ba006401381e711ee07647278fad025a411a014c0bd015e068c15c80bf056620ec02e8019004e0e8c014834711a208bc211cdf717c604b41ed402987461e8c15c80af017e0acc41d87d3018201740148019004e0c74471909f0be2026421182310c0e23ec6cb8df69ddb009c00c8eed00be02bc05f82b303c6172a778d1cf09ca344a776c7a31dda3bbe18e87d3017a02bc0d5888d03453bb602f80bf015e0aec86685ca999717ec6654e7380c2017c739845d1cd53bae2f991829dd317cc8c84d4b80be08441058e7092af16fc2e5491d8f5a483a48ac6831de905de0bb8fe49203153c14648c3869a024c2fa826c911b0d342f9909e8feb12f47e9409f813e01b23d1c83b0fea255c47f80bf017a02bc02f805d0356138c3d182db06e22234418c8311fb9) (q (ReplayFast.packedGroup 6 0x1eb41ac496180fa01e47c6495d8a120b12440ce991d46174473c482b8bc237322f1ca050a0a282218dc5dd0f4d0c2e340882a85ab0c6c16a830b132e134c5af430b85aa27d418d82d50c9a131c32d8c330cbe1f8c39884c7062e2cc43ee810104490b562f182d506160c6c4c884cf0786263a380c64b1b41178e18582d51322192c6d0899486170c6c16a84d309b60c2c1e18b4486170c6c16a84d309b61a045cc8b450bbe0f045a68e590a0a2d5a16ac2d512c20c2c326831b0cbe1f941e191f90bc60f1c3208701099e26fc48a89c88e0326c448a89b285ab2584185831b0e020f0416a91c113991c06326865f0fca190462382d5138624544ec430b86160c6c380864d0c82197c3f1888112ba4f0c4c083c112fe133c4c148818c9a197c3f187ad11ae22041e183c7119e3b44468c9bf099e26c2467c965099e258a440c7310cb63b944b384cf1da2233c1e089c28e030c6c26d84d30616193432d865f0fc61cc438083c311a2202c51147018c9a197c3f187311b423b92185c31b0e022584326865f0fda1d5c3f0873b0fc61cfc39887ad0fca131c320898d069a0b0492887dd1102074c0808733095a235c4bd85f307960c2c4be899b133a178448a497d874618f4771822d03de433c76d497b93862fac4ec49618636193432f87e512c20f1c1e184db09a619045fb8beb17cd258618d84db09a6196c57983c10c9a197c3f286411b4230a45f58c568e0326bc18d84db09a61c041e18bb88e0319346d08bcc86370c6c5bd831b13ea193432e8ab90636193432e87e90ece25841e383c3178a1c045e049618c9a19743f1873117ba2cc43bfc1db24a10c6e2ee877f063625841e38b5492c31dfc4b0831b275a11fc1e18b4a8eff0c6c571877f16e9258618d8b408eff15442ef81db05c10c6e3bf897b0636193432e87e317a219044b093c31dba25f24bdc31b0c9a19743f187310efe3c1c785897b25fe2632785c5dd0c9a19743f687570fc61cc49d683c3137a11fc4e3888113193c1e3bf89ae95070a945414bd9918600a40604aa5961a11fc580477f8c9a19743f68757245e0c6c326865d0fd21d9c1e383c317862f24380c06b08fe0fe218dcbd10efe2f644d4865b06362f343808aa497b31934956477f8efe2f463268aef8cba2ae609b87ec8eff193432e87e30f5a1dfc55c4aa5954a171c1454ab993523f444be477f8c9a19743f187ad15de1f843bf8ab9179a4e445e84aef97b23f445774eff8fb2046a77ac50b26ad3bbe0ed81d914a922ae2418a9e885b22ac21681269ddb0f5c3144ee5962628ec40589cc9dc70e8c1169024828b048c96180f702893b760a183c713493b4632293c28ca7192c32946498bba1922013c561004d3a9e0398edc84471a54349826d044609aa745c6811e9507c618881f086b3190c1ac41178bbe045a1adc05b06b5050e326814281fb05e407e4e8781b241ea27ec50509f91c2e342870a905f4d2441747378c9e1cda55cc66315721f8a582c507160930de317885a946b30dc51a45afa69616ba739c4a90c7d39be48293569cdb292c2838c8294934df42818507149130de283850d186d3996325864d265613644c84e598c821ae416287af0c36192c326856716b51c062718c330e0138f63428681167938ee2868a4a9c371a5c34c82649867048c98084a3095928c6518850d18652e665ad84d313291f4e5d4850917310e361c6850b0a1a2d421c6ca0f0a1228520a4c68116f502361a68149048605c419f808d0a920e347fe87d297df303c2848bee98f314142848c7884d309a41324d7d863208725a7d1ef262529062868507169d28c65208505146130ce2838c328ae315c46be4a7f8d0a1a0453f42879bc20a1a707c559223e0e9c9894d99877e3662706c6a322fd37de3408ca89beb031c1f54dc981663482143c203050e09926e0c0b3018e125a6ccc559079632020ffc1ff0c11361e283850d186926ee07680ef137532ee65d80aa9b0702cc04b4d7d894a18fa134d23704d1352e2888c969a930a1c17d4d45a3a603ca622cc45193d349e1dc881e920f143448341f983f2028a671c435260532ee0dd80a6990b14245934c81874620da60bc357189506de31c87ef095902961638a03036e0292602c2651da209a25ffc04f09592fee26d8c00832711941d840c983260322356c3c5102917be2f786ac97d7179c48a4be99a720c3a5f1c1fd1a01261e2f3932492af261c4ab8a24977b0a643e84b89811e0f325c2c48117dd2be618c910c95e7308c552cc1914e72c04513c5e5276128865c4850917092246448809311f528665c68353169508d66eb82349377029418749b7a0860c3a27fd22b029905760ae84fe82631334098498b874612b24c3c5070a1a2fa24abc505144124e650c850b1711245e48b850d0a162faa495cbb709022ef248bca270a12288247fc0b5018a068a47dc4ad0946238a47bc1d703b22bf2477c6111d4523ae7e68faf042238aa471cc8102e1224625684a30942320444845358a2214d2468caff12fe134c57c48cf982e26dc2698bfa916f140c5f44881a4a2074c44048ad89a62f9a44cc92b079922460c483cc90c307f44304881a512230a434cafb0a122bda431cc0f0a063012430c5c7262503061a680c090bb34e48f9485b8c7218f46be48558c960b1204dc0db0135204e4098e0e8003) (ReplayFast.packedGroup 6 0x10e633187e30e6249443f487670be6124424183f9014208441069085072e41da1b1c64d023e050c61f929b2461047e33187e30ee2026c2f982d50692050c08f838d0872179c78586630fd21af43f1877108fa45941b14439969211fc21c411f8bce126c0a1811f0a7302fc48b92fc823f126c33187e30bce1fa43b387310c9a494423f811f0fa1126e16a809b0692050c505849b15b22b7456b916309aa11f43f187710be610e62f384388937050c58881430936193432f87eb0f4a282c9bb85388d172ef41b1449b8c9a197c0a18a0b01360b541a48b070fc61dc42f986fb148a10e6428829906c709b4040843885db1fac3d2876c8137050c3458a130532190404d84d5017e245c1768b4317ce0d8a176c4d5122e02fc5f982ec8137050c248868b1426026c14c849b13f629b45a88a151692075c23f80831e0527ee326865f0fc61cc497f937f1401126e51286fb15ba291424d468b82862a8c52189fb09221a2c5344a4393f6050c2f48a42909f193442792fe93f7050c4fd4a438cc647845214a138286284c5518a5f14d22a34500ca0109aa02fc48b82ed14cd28065008a6d153e1434176868315692a3632d82a503ae0c6481e4a698922198c3f18731148629a478584831bbe2a349ab4a69940229b45498a9f0a1a4bf423f8dde94bf12443208a0b13f628945228d9b054a295c26a8a5e948b11fc9bb8afa9427050c24884c70cc61f8c3988a131546290c345ca45098e198c3f1873114863c2c2418a690d162a361c6864d1dcd29a6263865b26ae0c646d74a4582862b12521c1d725fe0e3455b4a13898e27ee5858a0b26b5266e23f939a8df7179c58345f9a0a63a7410890c482870f0c32d831905aa1a8c0a18349043a20ca0a1c14315464c144fd8a1282870f0c16a8143069217cc49292e90156480469083e30df609b20a1c65b0632266c113809b01c6050c14c88510cc61fa435e8615148a17e452186c105aa29a48868f25077e4bac691936f220229040f7842f15862a32534c65b063208742b98cee948b171448693ea9337196c18c8a6905aa29140a186630fc6290c3988c4126ae266c55d899694d3415c86482111d41290e0a18dc5148529162b983849487178c9ab4a358bba179c5f884d5187d284e50982ed146a133c5a14a3585da2d324fdd30513f60bb45a584cf146927ee286850513f528d61768b62944b2c1c26a8af6942728b4267895693f728942678a3892e34e5c61887a6804b19743f292b312ae009451a8a1324f228b2012c6410a1a2fac0128a430bf629120a1c5e70bd229644fd8971028629a2788cc1508fe310a5f9c5e70bd22fcc5464b11962213549b94f0fa1d643bc1f88e9496232c442678afa9e1702fc48b9356936f26dc80c4dc995ca372411b4a799bc24e321bac5e90bce29e204cc37511c6012404c4ef59dea18fa783c07d00f202b405c93c69deb07441d14eaf9b82339a61acc351d5539ae2c0927b1cd52a261558a889c4f389c0a6437586ea4e023c9c5510f221e4c3d787c524be3abc2ec4a89854a2a2241fc63b107d3b9e77a92b30a1227ea772cb7b040d37c663184d313c5307e4718c1f2729112e247844a98f717746f84bf798f6308a3b7c76f0ec50dce1b9854c93632fdc4d84ee393364d5a5e5cbcb06750dce1b98ed09dbb12049e64c1f809602625f9c4d5153d16be60f8bf3082a30221b8ce050b5d062e19c83710672062c8df4209818e0822768ced303450db61b683e893df235c92689ee9d770f5426890f68133238c04c80b123e93a46063918a9d13153c2c28d690ad138067008c969cf349541324c13a2a2304a624c5e70bca312272cc69f0cf130c6283850b186122d632188b4932713244c94e57a61e320a726c5fb19413806643851118e1373626984d9184d361e2888c2e9af7506c1314d778b8e0b72440c88111412f9e5f38b429a13201c8894cb188ce125263cc4f51d753196703820b1c11304e5f98481182530f60e888450b6926c64d88481136930d671b82e31ce92f2e69c8304927b24f45e54bf7890611fc4e04be789022d225e0cbc11ccd274e0948fd680c3274c0304bdd83ce171a5e8c6a11dcd274e56889d2979b421c0968fbc979743dc7f38e9c978342041f8908497732ee49068e5b041e411a5dcd0791aee40b25ccce5b20c60fc482f4b8fa0d2437c1088ec481d72e3c10780ea971f3db40948fc291032e3c1078880971f42ac74490ca96f702cc06181a48ba3395c73085d11c990a5e14b929c96cb302c7008c1496af00f401d800a96ab39fc76485d11d71029e053839c81c7038c6844b459d223b3a4f2d14f2176174489e49d393ca135c26489d293cb27942688c64960b442487e85d1216924f649e8e9b07de3a5a49ec3f312792906750910707e243ea51bc0c7255123c60fe818e904f46ec81b482191e2209c26788209437286c61d8507146d28b661285071459287663c8c350a0630f250dc5050a1a291a509cd871465283e284929e94133b4c6584a0598da134c4f649ff89b6133c4e6499d934e134c5e545e38bc61434582499b9336143428289fe933727ec2838a9c932f265c28685051439265e5c785071435263e5068507163d260e6bd86eb106d25fe2f38b528b3332540ef822d0b3207424bdca41141e141450942b78d020ada4b1d33516c90d6632f87e30fca)))) (q (q (ReplayFast.packedGroup 6 0x5d4678414f8bca340a083c8d7249a32a2081c2a50bdd005e0d6802504d60abc00b8d2d18a1005e1ab81db002e154492f91710f66192c3ba92b90f92319a00bc1db24ee4edc64d894f12a6120446a814f13ea198c17088510206041c3f4861b0aa6155414f86bd239a005c17f874d22f50abe62593bf19264a641ab866084d709ac51381ac84d7067c0128c4b06ae4efc518909d058906b658681ad164e263426c82ed0cc506b60cf8b0d141a14340128b2d0bd637147ae82c4829f4b846f840cf854a092204dc01f0409009632d809b004a03d40678f0707960efc40a86590ab20c7410e88f11b31033e1e180e301ea026c32d8025063a09ac15a82db077e06b4974807b00fa01e405680b7017202ec24a814f06de46dc3048527019e364c68e84ab12aa2c144a58ed5111637e443886d707b609f46e184f1025233c2135c09b01ea196432d8025063a156434382c7031e07f46cc930500460e5a07ac3c30c824adc32f87e30fd21f943e087670f761af407182af246209ac07a42af98ea308465483f718a109ae2168beb190d092e1638be9067506ee9338ed282cf034476c40f5985e313439b8bf481c7038c26984cf1379038e5fd89d481b7031c8f840bd8b0239ac72a40a783fa0c3a012c3c3004a036c0128ad1014e038c158865b0be634841a4809b124a1a1c05e40e3804a2b4405386a3004a131c04d8de901c6089c2a6882d07120e541828975095a2ffc8e240a7814e009406dc19f15a1029e04d865b014e17cc1a4826504da092c03e85590c45029e0128ad1004a026c26380a7104206b4012809b098e029c3c0858b023e020c62088a70cb619042a185c51e363ce430888bc814f490c0cc86fd095a2ffc8ba4025804a0d2c053809b0cb603d406d83cf07960efc05e8079049a059c01881ba82cf14e401b9369046a171205ec5f3055e09ac05e85c51921036e32d802501ea029c04d8491044e10940b380db1bb1059e9c48de90366059c8fa8031003a00cc0ddc4eb103d059e6f481b302ce0d2c0b881bb021a042c2ad8381046a366207ac19f004902a61fc8b30804b029c04d802501520ac469080bd8be60d24135807d0ab219641e583bf074a205470292e903760c1a054c09b004a156405380f502ce08d41ca8de9043a3662012c0a70136196c01285f306920ac415785c51a420f2c9b48c9504d618b411b807d05ce156a012c09b015202f462092b71546009205ec2c706860d7c6b78603179502a61ca80a7813602f42ac8659014e0d2c05485f304ca09b440d808f079e0efc702881525d20e6410e818e87330e641c380ab1dd502a6053809b017a067c0d981ad154602a20d6c55925d224fc6cc81ad0469029e04d80bd0ab2029c2f9834904ca09b440d86239a42012c1df83a51c0a196405a8d0d236e16d21d2c687045a3202054cea51cdd029e04d80bd01ea31040538aa30d15029e04d80bd01521a8c07a88a7074a1a5405343a5813631042ac81ad046a36641cbcaa326ae210c43340a9817a2a8c04d80f518820e5c34981ad114e15cc0548ee2872f0e44351869d25d224fa11ac2c90eb906b632c8603046606b411a80c710b503d632c82c706be35bc921860301ea188a05ec0bd0cb6067c24883818b8a150c1df84eb07ce45341d28806817b026c32d80bd049717cc1a4826504960e0205ecaa301364adc1cb865b017a3104012468ba5364d5a32ed1fd07490e5e1c88aa3072e026c32d85c5058e29e42e54397a56e310450d82c4850f4ba4055424b850e18b42e29368817b0d0c1af9241049618b405e43818b8a32546e442879ade08b42f9834306be0b1c14389b6860f0e041cb83068b17233c26d84d31445047e46884db1159026e16a809b0cb6047c21c814906c6162a1e7c5f306961a1c1e744398be635f4492409b823e026c1b18439036638f42c5c96326ae0f0c8aa455d89b6266224dc5091ab50f3e8c193e5077e0f2c046822d04ca0e04417408d9022207c046803686c3177424d430b8812102c2a6411f8872047c1e18a350c9a4c141b0411f8872026c16a834b0616193432e87e30ee215742f99305023e1a2c3b68361a5820b1208fc09b06160b5421c855d25d2193432e87e10e760f3c32d82c106c20f0c37d85f305aa0d2c32d82651c0a047a1b0ceeb27ca17cc65783c3077e0f2c248881112fa1f442b785c50c7e16342c58599161e0d8412147d1a7ca20449b48c950ab6207c046c10b01191576326865d0fca213c3208aa3036629fc2ae895d153a140c162476d8bba3142345c5e70902142434546fb8532310c2f38f1110a1157655a8915153d0f3e055835126f6087496492f7079d14e62f9855d0ab6023c572449b8bce2e52185c64d08722c34642830a8873026c0cf82d487f317745868a6513362c02185c30b16610d8e2ee897e81370f0c04d42b78bce353a0a1c2b71661047e18c892c8137050c08f9155023e050c320864d0cbe1f8c04d8a3506c6135405f89170f4d0d8e326865f0fc619044b88a2e8137026c0a185e7141e193432f87e30ee217cc16a83490d1611fc05f82c4823f026c2f982d506920f2c73c81c70286124433187e90ece047c1b18b5116860fe42ee8b5286c7047c33187e90ece026c2f982d506920f2c73c81c70286124424d8363087214e41fcc48307f22144108820f205510e621c85dd17e1) (q (ReplayFast.packedGroup 6 0x156e320855a8acf1954990455b8d1e4a1416244ef8ab216dc32a93131676031c14a91b71fe50d6e1a1835a891f04143904377854a07dc1bb92fe843f0a8410f435b858e29e41254309854a087a165c0c71a45087e0eb821f0b922aea0fdc4b1097a3fd20eac3f1125104de1558750814f190c3228afc80fb2e6482e83f507de3952014c07d0c5e222c2dd8029034e0f5c47f869f09ca19e409b8417231a123c1e48d0b030a0e8c189863d0c5e029a09bc4e50d3e0dca089c3ef1c2604ac7174029911616ec41e807d0c7a129408987d1056a00a435f8edb05c1044e252888b0b7604dc41e807d094218f408983a3079a0c240ea876d032e123c24481fb0fc10756445883d094607547fe82ca8613070445481e485972f640d9828111c507562dd81370c7a18e431a862f0d3e065c0ce87f10cf24f8418981e503fa30f209bc4a10c7a18d43178193236e11c43f88ffc822720f444585bb094a01441e480390c5e127416582e1069a098c13692e9101205c419a8697026a34e433c8313087e1654277811316622cb458f85671619044e4048645026e312c0ea8c1900d6346408941d598d64b7c62b411380d613448ee8e8d1cb6386475c8eb101ce044c15681d506b504de1848137178a2fc42ad8c2c826f235c3da813717910c26982871b0612235c3da8757245e2f5a184cc0717a60aac184471b8a0a13022b3c4150f26459a277c71b13da159c0ed89ad134e13bc4d2456783b626f415585668e3726044c4898510ee2cc2165c5bb11c20b2c38d88d10acd1c6e623871b0ea30a94543471b8c863bbc2b687af054a1c6a391c4d10fb51c6e54089151509159e727904107e6411a2adc2ab00d6134474642cba45e311c3a787510f5a1c6c39186430ace15b430f82cb0f4e1414436855a8e470aac3918aa113862c240eb927c91c3311c05f895d152a2efc5f68c0315fa4cc4282864511c12576321858b0ada1ed43d78757245e2edc5f58bba911701f425084a30c7a18e431a862f239e3ff40d3888b0cea1a5c34c88fb02e2051c0d58613016618240d9899f00c609b2445c62f239e3ff4250863d0c7218d4273931307624d8c2d5483d80fa129405cc4a10c5e18e41e185b72626128c31e86350cea1a5c031921c80fb18f431a862f017601f41e183b1279501f605d80b9016e02b400d807d005a18d425b9345098a1a7c07c84e50a9a105c98f84430d3a068c0f4834d107a108c445431785e20c5a4aad3a3084215324a7cb010e922e320f0c1e103be00da4a5c0e71b5124fe1898657063924a65ab806c91e3181c86848d580b601dc22b928091a33bbc57881d7150d082e1058e84919f16dc9b448c3895a128c60f43cf8d0e4f641e74233836608ca45ece991d3e13d471f48ad9cae31b2455c05103d121de2a891670f221ebc43b48a78c8a075c7a44813902647223eec6451e910ca699b83290fb922462a7858890f7164c6de487183a6219e1e3802490b7495c3ad84bd08ba4fb447a48518c0e437a3a2c2a5055625b2303c7451faa12c47e745818c0e1604428820b1cd612d471248519caa12d471145818b020844107922c89e73ff42798f870c15213e0978f190ecf04b479f46078ece12d47d686071c5105de6cf817690874ea4256482d9ede39fc0948fca8ff30aac54147e1806a15840e889a1133d1f4606393bc8f9325bc697812f025638b22eac5d502e11ece91186128eeb071c48682628edb3ff481b47679cd641023aec6571cb11d3671f901507e2404239bcf1f1bf60fc479046fb974a43da36bc47f115503d61e380f487f318bc1fc4235845a08d2345c4e70ea91986314826c8c470f2c1d145d58302184a29ac6830a6916e632b85b886f70dec2ea46038bd237949cf45ef8a16140c09f45df99ea0e722dcc69f10f5162e0ed81d914ad0c160ed91de8597076c0ec8a5c859318f416482cb17fe12b4693810e83f3195c0fc83048ab7076c52c455583b2076c4b541f1858e0d7c0f892428aa713ac03091488a7303848cd44f180c213ac8a0442d92521fe21fcc6390c7a063a1fbc3bb0792207a1edcbf719550f3e1638982874b08b49af439983fa2c921cbc0bb236d0e061af8a0286b31a6499c42ff85aa005e17f865b0aca005c1c085f506b20f041cb435986b21f8c3d688d705fe005c1c085f501260d2c972839902e204d42dc8cef1186074c6d1439982022cc40ed85b287030bfc0cf83590fc61eb446b8380872f35dc7064381872e2cc21acc6631cca197a1abc62b0d39005e00b81d306ae0d641c085e519aa45c21c0c5eb234e45c21acc61b0c4a4a921abc01703a617946e38358866f00d47cb4307a232160c84742ff85aa0bfc2ef83371b42193495c8507142d0bfe1ab83810bea293c18383851936179428582fe860f4b945d983991936197c2858306873324942dc813919150e061c08b30872f4b6c569438187022a9c6f14381a5b629da1abca270bca0d5c56c864d05da074c1acd1710aa22cc2176c2ed004a0d6462542ed86b2009471d802506b2179c5258b2d05da0dbe08289ec86b30d5c2f293b116190d5e1ab850d149e28fc6d043578bd60cde32083590c3618647cc43079ae61f8a17fd1a706b10bb66a686190c42491a173c4ad17fe4ac211ac56104690b861a6889082bb141c0ae42afa5ae0cda135c2cf137505fe322817e835b) (ReplayFast.packedGroup 6 0xfd473340fd8956421c015908507de03b407e8c0081db422c1f684ab210e00ac84283c107720ffc733908101da00be07e800905121b243c5802f09be420c2969385211103f625884b521124d1c7de401d8012147400e402b8056022407e8463092d03f6733802b01120fec84084ab210e420c07e908908ce125a07ec009096200bc076c3151e1100ae0159081077632dc845402f87e600ba015c4ab078200aa02bc3f3096a00be35782888057421c0048e6707e626f200ec94d2111002673381cd003a421402b8089003a42142a380091c220692004c01d210a151c0048f091cce00ec06680891ada055407e876d09321244063844d08ca118c234842b2102420c04383a10d9a1d6420d908b114208cc1e38bdc8013399c00e908501da10f48418447085600bc0158163200a05ac7b280e902aa35b4094812f1f7a421c5b3822f0a3a0e0c677908920fe41c422c84f504ea034c00440ed805e00748428491005605ac7b280ed1ccd03f600e908500af1034845402f81fa00ae00e80dd21090076044811100ae00ac00e81a2805700bc84081831f7a061c84484bd08f2399c5e08bcd09c6300200ec057022200ac0cc8e67035649649418f65003a04a40908fbc835735b4044802b0222015c0cc86a304be0ba412e892c80af00bc8408089022206940c18fbd030e422425e8181200a01cc0c2907f02e646ec0d38b7b08a2016c01584791ada399c5e080d502523d9467e90710c2209d484692810c1649fc02b4111805e4204228805b005602240aa816b02c63d9480280e91cce04a47de8183022203dc0d5422f82f2147484440f79cce03546b680f7070633bc83f8cfb20de27cc4968577175903de025808901ed044601580fd82d63d94733812f210e05bc0448d6d0a921a7402580f78ffe112415e892c805f399c01580891ada00bc7b28129025e3ef48438183061a0ff496183f923fa03962c6908a805f0c540b5925908920ba40c184ab179900ae0158fbd04b2399a015c02b1e12034423c808903064d5496181211a723d9416d803101ee40140ab80e52102016c7338bc1025e03f46009087045e13ac29e908902f200bc181907f02220a142d4402f914a0e2401781a3068e05c2117c183258610b407c838e81fb4d547b280ed825e421c205908a81cb4d547b28f091a7240140ab81830242039407e83fd01da421a07eccbf0de2422407e908281db04bc733402b9cce0734496802b1cce41c40769083075226e4028840b0aee07941e68dfd115103b601581551e12399c83880d11b1a1b4430889f324fe4234205857700221704840857d275500ae733908b01da00ac14d8fbc8057102c0448d6d0306069407c92c326a2171c2e2803100563662076ce67210e2f340978f6501da4b620e6d087179a04bc9aa8f6482831154229908d10464222088d06f04f60c94039835d028102261209089022202d405880b30c52037c7849071080a3d9428986ff011208e411e82af20de40140bc81cd045e055c0748a7c8113144c36880b1016602d43148f091cce00ec070908501962c84044897d2105144e2028f65016202cc05a86291e12399c088896b0d8e0a24094830d1f79101606f8111009e0f740e192e313e50f7606f892c861b03dc9a84241822218ec31880b11ada399c12080191f7a096614d8bcc848302b405a80b30f4641c405886291e12399c0709085048210ac12c424192d60902157c1110c7618c431e80b3047208f4157906e853704a44454291a36e059e1ff908a82231ddc7338167210e02c414d8291015a02d408880b30f4641c4733896b12de37aa120cdeb0472090411e902320de0144401857721150a7e227908285372f34097830c852310ac08880e1210a096621793a32105059e08880b5085104460709085016a35b484481110a5a421c0b390812116101443d83e9186e16320b3c0e1210a422424080b1016602d407090850c523c2406f907102ce08e4120823d204641bc148897082cf02c405980b501c242143148f091cce00ec02a80df20e214b4843845312d6032c3ea86d124fe26e4496829f04b2144c1ee857d0aee102c2e0411181c24214844896b01b23c2406f8e6720e200ec3fe908302220a6c0b347fd9cce037c83887fd01c24214229896b019625fc2438779125a4a5c3ea8239047a25724bfc0b512fb10ac2124975a6aa3ef23fed08d0ffa0384308908492e3184484647fd81be41c23bbc0d91e110446733803b00aa41c403880e1210a114c4b580cb016610bc0b38487047208f43bb892d20de1ff40888db7200a0cd483f496f8472090411e90231a6241ba4b5c0e1210a02d41f6896b210e0fbc5d2908092d725ac05a8d2292db1844838496b81c22f02021cdeb008608e411e902312bb0a4483748e1a00a34e47de430d861a3d92445c4ab1ec921de76f93828faf49ac3eb483d8caa19d2140c8ff05011f862ee8e8a8fb7120c63947d98d0e41cc8fb46858bce3b721d6c6450d0a179c1d640cf8bd24bfc0eb87350b4e033a1adc35f1bc20d6a3c9c5dd0bce2fc23a8d09b21b2083c75f45818b022ee20bbc1771a1d1c6e4e3848113cd032623380c881ff18e431d80fe8b9313a458e848d0edd0e0600f8ce486b70d6c1c0410d821a0e8a2cac59514de076c531459594de2b2a010c21d0d0e16540108033006a1f622cad2150155))) (q (ReplayFast.packedGroup 6 0xfe2aa803e80cf0c04051405b87fe11da02cd3012752051202bc1f7000d01561938b78808f3a8c10790ca80873e8c751402f8f764cda00ec5e503b61304310920a802b0ffc8fe400d856a07940178015054a003200ac015003a179401781e5056a0c7481e82ab22c22952017c8d1055600bc00e81db008100be00e8015056a010c01782b5063a102c864402f856a171c0174043863a155426990c48083076452d401d856a04dc00e81e5063a40f401f8e83025a04bc7e693551ee100fe4bb81d7131100be18e90c8803b04dc15a831d2192431420585c6802b0ad40f28a890b2a003618e903c801343a4767821120d9001e00381670029001e00a83a7236e4c448fe8d6d008e001c186857f07f20392003c01508e242249439085211a11342be8fbd0012001c4b640099cce0354846800d210601dc83788a104fa3e843cd917a800f005423890891f7a05f473380d5211a03140638055001a420c03b80071eca002400e86c30d8e495c0a991a3129641fc16d83891a520da41919004803b005423890891f7a05f473380d5000e3d9401e805500122b8400e907f050611fc113805904721fec784401d818e334200ac02f003a00540c1800d210600240448d39097e069480290890a8e13d45e084e31365007600a800d2106001c7b2800902aa399c01e802f008e34e4802801d0a7a151c8449085178205e427a80d51a4900be00a8183000e35b496183f9095900567de9081001a420c0038f650012399c01e8041002a00fc5c340158082001c7b28e67007a00bc7de80e7001a420c84083a108ae016c03b800907da2f041f99087211600548468713211205f447a86b10dda1bd40d78765269e106c1ef88a10bfe360406980cd20e23c24126932c8083399c0178fbd210212f425a9089210e01041f687131781010629e8187000e3d9401e800d210642041d084570012463484280d500da1b0c3ad875924e6106c2fd924f211900fe3b0934f0b2e1b2c04f8b6c805f3ef401790850856420401f8f091cce003484180090082015c843403f9f7a00bc842842b001a420c8408457000e3d940048d6d01ba058c8028175007e41c4733803d01a6004c8438041880e33e2009c3f3096a01b400986c2807f0374025891919d500be215800d210602242178f09009621646ec806702aa401401780d51ccd00be0ba80071eca039c840800d210600bc376926d2476235409f826f09ea42240c3862908ea423413b827d20e20934837402f88f2001c7b280e7001a420c840845700b601dc00488f52112061c7338bc1007a01b407b81110d8500463b58490801b00440038f6500120104784802f21020034842803f01a2055c8028e67178224a43618d391f7a216c0349088808300440038f6500120224220804b012e0554733803d00860fb420380412109010e02580890882025c6ec80111ada0e2c7758043210a118c2a2849280870224220804b012e001c7b28e67007a0554008802f210200241f8804181aa01b4362921f023100460089089082201042109084802300447848441076a001c25640419cce03540204011800e3d94008900502ae108401f40118822010c844918d0822010c84491c7210211b4842803f02aa29848d08fbd000e3d940048529002242246a180330e290046228817d0021010e73380cd0083421c84180071eca399c01e8009001a42141fa806d0d921e2c020852d2106002423590810962137a020d087001a42142968e6707ea114c00480071eca00f403686cb0efa25f4243400d81120034845403f800e3d940219085000e3d9402080090282421c0d5803f1cce183c144403f87de00fc84041aba10a03440038f6500820024841842f231d03b61fa80ec8283421406880071eca01040048e670282420c4008d8c8283399c84280d1000e3d940208081001200bc840860f03a904660848047800e3d94021c0e701d22382017c3fd0de1004607384bd0a3223d2003c007210212ac8438e6707e600448428e670232037478480072102002414486c90f1612ac843802b0a52002495189748023001c08c8089005e0ea41dd90831a423c2421780111ccd00be84084ab210e0fbc08c802b0a5200240448e6701aa00bc3bd86c70f12422c144934309c23c24811865b008e15dc1e085c6805f0354255908707de114401585290356121c784842b005d001e7338007250e4212003c0071e120e9c008842f210611ac1484011801212ac84383f505121b2c3be86c5252e03340158529090e1154227908d210601fc021814120e1001e25590870232002404492d3008e0374220842b210a420c2278e6701aa0fd40d5877b0ef21b1c3b2934300da408c003928f04a2106c4f98011110106ae08c80dd210a022402384ab210e00ac29480d507ea06aa08cc11902d63c220d5c42b08820a7c243411982aa00ac0b08197033e40144ba800902ea04642a085472112421c75486ed24764bb427a84212105046673380cd00aa01c4842908b02320444228844f2102420c1ff86f08233421473380cd00121b343618d8d0512420c1f686f1178104460ba800924ae054c3b4875f1b1609bc1aa82db063e0da483f40fd88ca1cf2076c289019a3362009c75b24ae0f6400981188057002401590850956421c0768111136a03f484083a700564214255908701da14b465e90888223) (q (ReplayFast.packedGroup 6 0xb040ee922680571a841a486790c5620cc350867d17a217041e2854300b619e4315834922d210946fb8755018a03bc31784ad230a14747008a1d0056074c0f481c104b622048d88c9e805700ac82a820d1d3d016e35086790c560d248b4867d17a203bc02d41eb82c245d202dc51d25d217042a1840900b503be11286a10cfa19e4315862f17a21d540cf87170502013c087827903d600c4077834922d24f6c173830b096e4e8c3f3820505be20ec1c4892c85bf28dc16f82ed16ee25ec18242ed83b611ca16fcb73188a0e7a0f5c2250d4219e4317867d0e2e067c027810f006207ac14080910c562f443aa8205125a33a4677857316f20b04239824103ae2b1a140c755186508965e88b2e82cf127c1fe40c58f3224341ce40918d4219e40808d1280f30d2434c869b0d2a460c0d3809109ca01e4271854711b223fc1a28c41050208948db8cd702ce15dc520895718021e4c42a80c51ae9059e1a481a711fe151c46c828119ae46dc2e38a411012255c60081671845089603c83bf066d024603c86990d361a548c18349034e0244256862f0c7a128c1b98349034e1a6434a854117aa02dc0c1818500c60c3c16a83130cf208944fb409180f21a6434d869523060d240d382df0a822f5404887e7078e499a048c6990d361a548c1809085bf1a6434a869b23060d2447f81a70a9a0ace769852681230f0c3f3407980f21a6434d869523060d241eb81a70122151c2a08bd5030606141a286990d361a548c183490566381491182628567339c1318237003e00c408784ad056618bc21f8d90845f24fc8e7409180f20d1434c869b0d2a460c1a488ff07ae069c29482812542024427184371da2037c1318e05046e00c499f822f05670c74496422f87da0bb43958b3f056503561d985cd1c8902461a486990d361a548c18079068a23fc1eb822f034e4a8414082ed174a024406a8cd6818b26f457f8b8b091e3022048c69b0d321a548c1834905020d1406a8d75018a024206ac4e506e5031649e84e5095603146ba40918b5e2e2c8098c0880f31a6434d869523060d241eb88ff034e0d1403c80d90c5210740c2818705be335c42c83c1077602448db83c701ba153425282ff1a7a20dc04480d51482342217fc2d515e61a9c78742df86921a6434d86952306069c06e87f0845f210485780df199d07860108b2882cf02fc42a411f83ae2aaa071c0e3140a059c08f8d6a82cf27d42698c7481c70f0c071411f83c2047c0b38505045e134c617422f938a1c044df41e1898e10cc08f83c103c2136c26782ff10420fdc1dd85650d1a196c16f89cf036e08ba0f0c9bd09a6300208fc11f07820f1c216411f82ce141408f83c302ce1414625416782ce4ae46d08c5b09a6276a0b3c167086610f40f08c5709a627620f0d2b90cbe1fa435e87e30e4e0f0c43381e1086315dc16e41e19042047c263886703a607845ff83bf0af215dc40f8e0d192a10c43c041e19042047c43381d30942128c0f08781033e10c6346899d054a10c48ae443d87820f1c60c84cf18ad10ce219843d09a6192c2238da112d1111e28384d313b910f621e850718b910f621993b7140d10ce219843d147228ec28283c7145910f62868507184a0f1c62b4433899e10cc4ab83c3146110ce1e38e6c885b27fc60c416795a2059c21684d318aa14141e08dcc885b275c28283c11381059e26c850909aa132c0b38c0088570aac4d4440d85721034215820f025e1d9a215ce0b064a390c25a8e20881b20b407583251c8d0ae615c92031d190ae615c80ea85672ee405e858109ba1e1c3ad8b870565014e208884f081a04ac029441b9fa604a474644118a6e3194108820f1ea910364279202880f084482644059ebe3a6a1fec4cd0f3d06ae0d5816311fd0fee32a91ea87f3190c46e42b785560ada1f0c54f0efe076c40b42978bea461431982dd0db2170419b83df052e02ac59491c7018e11bc59d91bc852f0a5c51b91ff133d0f7e188821c87b3272428389648743076c4c64291852248721c7c5090981082e5dc80bd07e639a41058e5287073afc7f6812904650dee2da85f71c0a0da61008b3b20610d760278279021e4a9c2b780f286ab139434f86350e2e255418a8cba864716f419143318b6e473a0d5c18103550c8e26285c8863f0f8443b430d91721dd2157c505055d0a7e166829e8607135c547430181c232c2174c56117c50af62ac88ce855f178421942a98bd2351a14fc5610b31056e082815a8537008464c4291877e13ba144c481093509f63ef8b6e84f7155c154427782523fc213ac10d02e109262f08ffa82b309bc2f681dd054e0924322827505b205649d242758e624762137c5a70ea64cc212cd38f049509463e88cd2849b0a940eb871d262d09062f281db265108f6146861f1a3508ce7be86731f1d08be32c8860844f076c1558219123a1c620ecc5eb03b644843bf41d58e621dfa0e6c7350f6227bc4f641ab82c63bb20bcc7832721059e1e089be828b0d2c19888c2828316dc41e413f8bca190c35c41378e0a35a4926401b805a006c40d81e28233046422c8461224d0466891845b2269044631f8815206503de6378c59082a30aa072c5570bc20dec2c240d591fe1832062c7370e9a055c3ce40a3a19641641088ea2813f081c6f0928a81130f1c1e085c280d32a4456681d71659) (ReplayFast.packedGroup 6 0xac3aa80c5001e0e0410281f70db60c9466d8669086a03cc96c400f8eaa00ac062805b05d60bfc19283290afe0e541c8800f16062c4c08982df00820c1408f835582523ed216fc02b0eaa0c340294113940e002c041811314b5003e3aa802b018a0bac17f83250afe016c194838706aa0e440078a3b16b630a408281f71016002c39a80830f762aac1868d0505bd003e1f68373001e28421b9c54f020a0a321aaca3d162a2d746158c69020a076c0058f3d1eb6020c1718aad061a3d52194c3ed05ad0c961e1805a860b2b6c58a8a5b11f22c4a17fc3c100b50bae02d83c105d5014e1ca805285d7031442c42d7931a26444e7800f139906d64c681db1385044e20886ef040a081c186851b003e360a07bc6ef117e1e646f740eb825e03aa04ec5750b81016e4ea8c01013a03143aa806b01ee085c0fb8101180200ac3aa838705061bbc45f82051172081c486805b1bde00c401a81af0166030c063814b02462ca43e493610722359c0898eb11c66106c4168e5b1c8e0f4c07380750476011435a87f682270404600812b1c16480c0898e211c4608ec7188325036a29ea141ce71025615fc712421795b6041450840f7980201ac04e80c500561d5407b82170702081414181f715b62d6426b8d590dee0e543988e7d17710a0e1c08c011cea39c436d866924a6135c1ae8e4b164e0f1c924421780d6386426b8b5903ee3b9470440f796323004035809d018a1d5407b8a1103ee0b0416b81db03ae28ec10b89fc81ef3004035875501ee0bac1418a6a85d71d545af82ff05b21cd43d8925f05d50bfe3aa81db05d72d6c10bc3c706aa4f6a07bc75500563004035809d03ee0b04405838705ae1cd40e981db0d821eec10b8299072203dc16f8693053602ac13683c707150b7e3508833266e31aa07bc2c1180201ac0fb82d703ae0ca4557409d980200ac58a80c5147a1d545ae82df1856076463486a1139e01ac08291fd013a12b470c86bb27524c6426b81130ae6318470b83912321027658a80c50eaa2d7461581d918d2273c03586a104f2013c087809d069220cc07b842707c502766158b15147a02745568bc703ae020c6f942df818a1d545ae89cf162a28f440587350f62041416f8b15147a273c08283c718d21f9c0ed91290db2079c55642df962a1aec1e381e718d246a455642ad8af2079208fc12d025e3cf2029c053177103be2418b84818b03bc062811f0b7631c208fc0c50d4219d432a8c7081df03143508755180203bc33a8655162a273c5ae82df058201ac1268aac81df30043aa80ef033e0ab42fa85f103ca082403582eb09ae396c08f80411625047e0ed811e85d72c9c5ac8c632782317a156c6a10ed60d2c6b386e10a3a1b9c1e380d7129a22b426b85e503b610645d44209931a26444b989cd22fa2742077c19f018a1d5407785b7041226344c889bf03b22732104c49118021d5402c806b04122c9c62f8c2708fe3afc718812b05da2d62104c4d709063afa077c4911802273c6158c6100d611fc15640c58afa03bc600820905be03142e042df8d4219d431593e10cba067c24840c584121a841e385f3018a45fa104c19f05be18d41a586a101de15f431786750b82173c600875516320824035849105d62aa436b82ac85d7075c17581f724c24bfa175c645169a2d64152824d0a12188443942df895a03bc6008755163208240358101050629ac16081f705ae076c55583c7033e300454d847f15521244156c4d71d7d0a0e0eb82d90e6a1b049dd428185060a02077c0ef16321d54559828386ee2d8a140ca6b001e2aaa104c99106ee25ca077c0ef0b7a0fb458c875516c631b4007c1f7058219442a781db12361eac3da873b0f6e1c7c39c82eb05de161c4488213042a42b40bd82830bfa0ab4094800e81df2c643aa80ef0be62d8c6368c750a9e246c6b4933681df1a8433a862b22fd03160158755070e0a6a048d0a521c6083c764402b81221d545718091131a024458c802b0d4219e45e88755022a015c45c890d199223aa048c02b0d4219f410485bd0eaa2f4404880c501dd0826077802b01222f443aa91fd04120a0416f8c671d76279a16fc7550d422f4404880ef23fa0824140802b0cf218ac24182df13aa135c8818e11044a14e46b342df87aa132487b4281980226f460a8115099a3f749808f7e844b110c24842098d4219e431686310c5e19f410485772331082635086790c5a18c4317867d2332067c35086790c5618bc5e8867d0eaa15cc1e587171ace043c0188205072624b2077c6a10cfa1d545b182090b7a2d2c07784d1133103be01586a10eaa2d8c33e85bd16960f545e880ee84131d545ba802b01222402077d0f71b7a015488740c5858207dc1bb8007018a0d2419492111591016e1f383e9006a0822015c02b01de089404886a10cfa2f443aa82810b7a10240f2805b05be2b1c53882ed8582090216fc5e903ae0b7c8948b7285bf0b046ab91ad20a614bc8284281805603bc11286a10cfa2f443aa91fd0b8215dc1408b6b181e0b7c56042818d4219f45e885c10b221a845e891fd0056089432280910cf218ac3aa82ed017e2a5c5a585e905820a948d6828905010bb6350867d0aee00ac1128bd10eaa0bb42648acf03ae414a176cb5d155a0b7e16081d7049a41341f990528503142c8bf83c71465016e5b58c8f1582))))) (q (q (q (ReplayFast.packedGroup 6 0x31c25b409b8eaa000c010802b070e0a6c1c88d67012e067c35082e70c5e18e42508675197a17dc0d083950b82104c29385b5018e071c1b440978042000c35081ba812b0bdc486800880b726340ed89ec80430f0c0d0819f00560e443aa800f0afe131400180950272008484f8205003e025c18685f680431d54015800f098a15fc1ca80950136016c010898d07220e1c09c8581213e074c0f282530bb60f1441789a30e92106439a899513d600bc4f4409b806a0cdc1028580812b0e9c26286a10129016e0cf802b072a1d54350800f0afe131413c83810fce08142c085cb01d632dc6a9402180560e1c3aa86a10afe131401091ed0156010402d809581d60fac2458d5280b700ac19b80528083081c0638d54804306840cf802b072a1d54007857f098a000c0109237012e026c2c040218d4201043aa802b07220e1c0cc819f072a003c2bf84c500060c342568ef10042127431a863d0dfa25541858d7f10920cec3e4850f0382103402d809517262ebc50f8ba3082a035204acc41014217ec04a8b91026e2cda050cb3d02fe2eaa04ac4f916724f045d0405b96622b9c57584f915d101060cc81e500431d54350802b0afe1314778830b0a4e014c063820680071d54350802b001e01042bf83910006050419185cf23fa04e2001c02b000626343aa800f008215fc1ca8021021e0f0404a805b0e462b5a02dc1151f7e016c7d6409594a63efc47b8a568083003c015875500824994001898d164e133401086e1012a0e541c88d67166217c40f280c500a6106c0e3882d2342299423a846d0476365c2e84095878e000c593875500824994010800314ca00840f2800f0006263426680210056000c4c68755072a49645dc81c708450106010800f0006263459384cd008202840f2807d801e00ac4c68b27099a0e5406b8b8e8083003c0158003131a2c9c26680210eaa01041dd83c1072a46ec8db83c701ae21440f28ec5042241a2020c123258600c45e380c301ae08041184021801e000c4c68021164e13340f380d70a3a379a010c5f50692003c3aa909f0afe0082001c00f0eaa000c2bf804103ce008603e848d027203c40108cbc80fb00ac3508d531da6149c1c3846d015501061e081d9078e000c08787550056003c2bf82090416031c05a8489072a16040e38201003e0e0404a8217008234dc03e89bd020a27e210bc1d7084601f44de420b8412000c3aa802b001e15fc10581390886485a105c003096e354a104c003041232fc6a94209800612245d241d9833e000a087c00f0d421d540f28bc702820c8c09191fd021e04e637086cf096a1b72087c02b0be2485a079c1c7121a0992078c6e70dc212cc36740eb88e233142dd91a4808303c401f4003878e000c02083810eaa4c041e083bb0fce03aa078c1d714a63efc54c40eb801e00ac3aa839516f646ec10091b70b01010600183c107761d5425686350c7a4ea41e381e703ca03ac02092f5137a00fc112807d237646da075c02b0722000c25684a302a20f1c31a81e703ca003c3aa93a90782359c384844901d603c45298f611f6a396c8018f050252055c4af40eb83ca03cc0758fbf134600fc20c8f6120063c140ab896681e707944de8c1916ca162c08a841f1f6d000e350834b0ed6000c25688fb08924602001c755001e01641e383c1020203cc160800301d626f460c8115099a1b3c60881e70ba62a62075c4d10992277c9e089e2800703cc08087550d421dac007834b00b20f1c1e080eb03ca000c0878fbf007d043e3848fb5215a045439a89a30f6215b44bb830913d5000e0f28c190b16000a079c6a106960f1c1e0800f0eaa03c407581e514a6000a078c0f109a2264a078c9bd099a2d22001c02b0eaa05541c3839502d6058482d8bb9208e3c1480181c7000640e2075c6e122d103160f28f4f1ec2045452940a186961a8437085ce80b70a9452b404180561d5402981c71f3d003e00786a10caa19d42dd875518022c6402d81db008201ac4c882c10bca1b52020cb1900b6010400786a10caa19d42db80c50eaa02840f281db1986396c70388431c4604ac1ec91b081432c6402d81db001e1a8432a86750b6e16ec0508755018a2c6402d80eb0aa24f041468217132103ae5af81d918590286350870f052d016e0208b19001e1a8432a86750b7630042db80c50eaa273451d8b5b00d6041440582c10e6a09343b98aab0d42195433a85b70b76300435d8c6b03ce30a423f82af18ad010658c800f0d42195433a85bb180216dc062875504f24a9c020805b14762d6c160824d1556079c3878c57054604e45ce405b8eaa00ac00786a10caa19d42db8b19020216ec60080c504f24a9c027810f008203c425487e72602076c2d991290db2388c38c81e701e616341c38395042a29ac2c782e304150106050806b03ce0822007c0410eaa00ac06282ff064a003c0e9828103ee23a409188b90fce0b7c02d8283072a03aa02dc32500b60fb43aa82d685bf01043aa80c505fe0c9400781d3050207dc02d83ed11d2048c45c87e71c123db479f812d05ad0a0656d8991042e2d345ad85eb0c01010619280c50eaa28f458a89cf16ba31a408282ec801f1d540078b5d162a0c9463493c118dd003e0078101064a0bfc3aa8b1900822d345ad85eb0227076c3004041963200ac3aa805b064a0fb41ca828105d6) (q (ReplayFast.packedGroup 6 0x1c44a2807d0d46250449d83c7121501f603e8832813b016c00b87e3014225142ee805b10e21cc439380c5013a21ba062c07100ea091a050c05b002e1f8c393807100ea250c44285e910e2091a04ed25110d501be47687e300de17943e087bf00b64ec4598406f8fc625144a987c10e7e1cc402d806f00ee01d42ee86490bb2252431288af19ba4c5c46f88890d0e0b1c6b7822d012f188c6bc407381c6198a02dc05b10ca24cc039807700e2247c24f815c812b138c693405b92b2016c04a83c712a6357c4a240959282242c039807700e224cc48f893b1a6a1d1a02dc07300ee01d402d834d00fa427c04a8255012e058c80540958d3e01f49f0809d012a341a04ec4e5012e01dc038807d0d3e4f84797809d1e62153456f80a11e5212c448f40a180ee01c407e8f32813b01c403b80971d4e0d3403e909f049e3c5c0c6819d0a82211479686111e69025e03e869f27c202569d1939d0fe101f603b807100ea1a1c5c1809519da01f467b4095a5aa2e0a02dc07100ea016c5c192d725aa33b202dc05b012a025c04e83c30bed027604a84c509d20274245806f213e1a7c039807100ea244c0b2853f1df20a1477d8889054e23b204ed09f068e252434f807300e201d42a68ed3033a244c0b28ef91d4e21143888f011dee160c8f68efc812f0f0404ac8af09ca025484f8245012e1a7c0388075013a02842e7814112920314473890905521c9409d40c580ea1414479890f124e0f5432785fb01c902864a2807100ea1cb439487af10d902760508883051e0272050c5cf013b21d42828878812f222404b88c504de01c403a82a8812b0d1c04a8889012e027446684d1118d02761a3869f012e231404e8655028219d415582b503ca075c770409d868e231c466807300e225241b683d51e5605a480d409780e601d4196409580e201d440e880f103233743a085a70551016e02d895901231394000407da2ae1f6202dc94112b201cc02d8503048a01f404888250e8e1e5c3a18cdd25ea2062048c07d0a06091403b809122b2247a048c0730f2e1c343a1815b19ba1a8404888cd1f4e214a048c6a100ee05e404888b11f4e211a048c6a103e2212c1ef917e80fb0004263807709ce226c3ed889280b7243c44f800109ce23cc02d88d319ba1d043b987c500fa0f1c49387bf124501f603b8071120611f40dc405b913e20a4350868703e222ec098885722fe1dac69540538fc61eb446b8b3080830e9c9534037a6b209b2015c03710224eca010c3a50365003e63d83c7189d000e3298c76800302443aa800f00b21a840208001028215cc00a813922fd00063aa80410056014c3508003014207bc33480010122003c02c802100b60fec1e283ff077203dc1028207027208840e580c722fe04448d085db0952310403e8645012a076c4568c9310a24a541088e350a65025669b80eb012a047420c8719175208542668354812b22b464984cd20d1016e3aa80530d42000c05081c7000202446998b9b1b0a0a6c8bf85f704c6023c0b5898a80a700ac020800101221d5400780590042000c350809502820fec24883950b020e9c04d92a700a6025c4d8805b20c902560158041000202443aa800f00b200541ca8580808302743aa802b001e000c010809100021a8433a8655012a4c64256810b02020d2c1ab85db17fe191c1dc80410a4203142e581ef038e03dc0ca831504c64624620807d0c8a01a406a89631e91035616090ad0e5e1cec1778115129a41a425a9060818b0e54015404181221a841a5867506ae195431686310c56000401587550ec6103c06380b5236601040e887030b9502763aa802b0006008400086a10cea195404a8b9b040a0e542e54095878612442a1865d100e0252000c09106961a8400085790aee0d5c33a40978006008424880910eaa003c02c8b65129a13447df875109062dc2000c02b1ea20cdc0f288e901221d54007834b00b2000c350805103d20f340e081c3038a025c33483ff0272000412f8f9f11c5025e3508337000601441e683fb03d206fc0e081af0122079411c81d30eaa003c1a5805902aa008433a93190c56191c1ab84ad04be212412d8e03012e369c3b740978a860404213809713ca42ec765907d110d025e70081fb01ae22b41208e8905820c9a048c09d03a600ac04b80210006003c350875500a203142bb87e711d2079419b81e9079a048c1a481c1037e0fec1ff840901e2359c2ed825b01aa054408782b9070e1f242a1840d175213341c186110121043e4c680eb934607343a440d58386070471391ca818b02743508675263218ac25683810fce1f342bc9184813b00ac1ca809c814324343a5814107f62e6a04ec02100061a843aa809d014205041fd8b9b16f60802050c75500423b92020c0410caa166c33a409d8042003c3aa85cb0afe46ec659858081370ffc65e40978a3a00860cf809b0042025c69f8321095900860cf802b013636240108003001e1a843aa8d5315be485c1ca83910332027427f409b833e00ac010800f0eaa30cc00186a10136354c0788adf242e0e1c1ca8391013a0b9c31786390c7a19d40c9833b0b821254063846906f5027661981411dd22cac24a80c7040e027204dc19f0056008400787551866000c3508387072a0e4414d8d67013605044198cc1014202762c08bc726d6027477840a1840e) (ReplayFast.packedGroup 6 0x40c155813925f200bc32280bf0f4e0f1c5f74139805e177460d4103982a191405f8103078e0aac0e2837f0e9e1e9c28488b68207040c60c891d01a9040e041802503a6487409c40b98ae202e2038cb0116960b0460a80bf020601c44478503013901c6580810300e204e60ed8c1880e32d2c1608c1500e2020c01280bf243a074c4478509078e2fd2081c5dd184103563a7922e80e33074017cb01184217740388b4b01aa02fc0178d5c80e330842ab810301aa15f40418025017e2c0432288070bba01c43f0868f0f9e086c39c861505320aac5e1834903e209940e9894e82072c0406a857d1532191405f88070c05035606a8025000202740128503038503562be8083004a035404e85050a0e140c5fa8a2b182a1394049834d078e1a7c451909f180224442bf813881ab2f0c54c8c210fae332a067c68701a9020e580808317861a6c34980cf18321a5c4198a9903ae040c0678c190be22fd4322925123aa2fac04e41038d361a4c0678c190d2e20cc54c82a70be22fd461086450bb602fc5a581d70396040c16381cd0c4e0274282916d25be1f744bc8d9c819f033c54c808302862f0a0e6c2a10d36176c6b882d306a21cd497d8338819f17d405f8bf51a36029e282809c810730840e685f10d361a5c3498833014e176c05f8b0116962a645fa8645019e0a941448083182a067c51541cd814e306458093c11695029e0e685f3014e306401285f50002131c05f81d103aa2fc44c38c1083ab00940f88b8d19be2c020e8c0910049073601281f1039730845808b8d06122a620e1c4e51829063e9bb8b26804b308c32080bf004a063c61180250386071460c41c3817e01cc1fc87e2804b2c046118025276e3062012c1c3184600940cf8bc3157201ca0e1c3c712ad00960e18c19039607340e18c1903a217cc0e58c2303aa0f1c1e58025120a300407181d303be192c3558a21022b04546a041d5838630640ec81ca83a3070c60c81cb184601cc3f1873103a207540ecc3c7122d07560d983c7004a363c51041d18396070c60c81cd878e21a20e5c1c31832308c32080bf00e61f8c3d381c5878e1e4a0e1ca73184506ee15a903c82ff05fc34483e083733e4c13b8ec2834344ec8a484f5203d06662f191d112f5063e4a88072831b11a420b41798cb62be20bbc17718e20c1c88e4169830a21fa0aec22f0a9505466f0930a828712ec8ec4115877e0232031c8711bc5006e00d86870ab21964163863f00c64f5404c862280c7006c32c80d70ab2219c7f586870cb20b1c31f84a30cb60c74031811481af050c92e409983be08d200dc0d710ce006c04c83c700e61f8c39881d30e920dd40a8409981ae01cc3f1873110ce074c3a4801b01320f1c75288db11962134071882a8133219c0ef801b03a6035c6cc867f078e01cc3f187310e92265c1b0855a80370f0c04c834d078e219c0ef80d700e61f8c39881d30e921fa435e8361003610c46cc401b9192232c00d847f22c902661e380e301ae219c0e9809920121874577409980e61f8c39880d710ce074c3a483750fca05742eb8bc701310576320834b16fe24545c04151932e05420a1c2c706be0d0c12c40d787860f1c06b8b1916022c3457a8aa5099e179c9d640d781ae038c0a140d781ae067c4c740d7964e0f1c9bb8b1100e61fac3d280d7163614c203ec0730fc619043d3868300f9056e63f935282a3156c30c86212549016e02d86b28283016c6c0413780b64bba08ac6590ab20452091c2a505562a2a08ac2c70d0e063a088c6591a0207fc2d5410f87920e8a079cd51040503c606d80aa81d722e407940e5878e0a1a062ceb10ce63ad2010c0210485027604e8c0b0786320c58f807d16d20b040ed9209191501f603e8c8d013a302c062868b17ad031604e8c0b018a0f0c64140c5963e0286917811d0e9d01f658f807d190602741e18c0a813b02740508c8d0cc61f8c3d680c519062c7c0ed925f191503160508c8d013a198c3f1873101ca03140e99251163d03960508c8d01ea2da458f89dd00d619640508c8d013a198c3f486c10fc61cc406281d304321d2410a8ba703de0aac5eb835f0686092a062c0a110ce3232050c0c513ba01ac05080eb01ca1bcc58f8b69058203c42f9824d157903c61f680eb01ca031405086f3052103ae05080c50b6e0a2c4ee40e597ae028406285b713ba195449a83c7239e30ec63e83030f421ea4398875726622af415e8c95163e0c4c0e98d990e9212e2062c9dd00d6320c0728c8313ba01ac1f68001163e076c06284e518fa120c0758a471492041411e40eb800213941a5821d1d3639446b384910bea0792062c9dd163e000403580a10caa19cc1888b69239e317463e8131022a291c02c8e368143028403589dc814302846418c8707da17040628c83112a03965eb8227163d03165b48b1f03ee07540ed85168143031405080010ce627740358c870a86322c2fd8ea2818b031423f83c7187503561a3909e818b2f5c15581bd0bba322a050c9dd00d6321c1f68c5d23fa24da04ec9dd09a2317203ec5e527ad01de1d783b70b6901d673a8eb50b063b3a02bc05716c101be1c381a680b7254c02d806f0f861f94039406f80b601bc03b80750bba176430d8ab90cbd01c6340831a80df016c037865f00b6192c48f406f91da01bc04e87e30692016c00b877100ee))) (q (ReplayFast.packedGroup 6 0x17d404988a908960a6494881cc80af027402b8037033e01dc04e81350046003c00b8347012a0ce49af82bf058e000c04680e30d06190c2a8878d0f22042a04ac037033e01dc04e81350046003c00b821b01c6154404a81270f8e1e54085d16703bd0256116808d811a1c3a03bc0370d0e003c00b8643068e027403b833d20420cec10d822d057e0b3c0718551012a049c3e186830006015c3c640958bea46441e48efe80ef038c01b8077033e008c1a38189001e042c04a825b022a02740bc81d1058e0c5c74881df084a1054255829a83a3005c19f8d6304360f3c117892e82f31a1c01b8077033e0d1c08a8171095a15246a0825f04aa09748df8ccd062e0a4c496409580620254915410b868e1a1c2fa809303a246440b891cb02163bfa093c24903bd04560cb803680ef18f401b819f00460d1c19f822d04ea023c1d14037813a00dc122815b01c6077c20a800f002e01c434181df0bd605e48ed915903b100de101876b0d4a024c3b585f5068e0e6c01b808c80af127c0ec400f801e02741e380e300ae077c282868100e219143478757245e078a02bc09d033e14740cf80e3078e0454093805707861244121829703be105489c8425084e09640638035040201da12cc46f0849015e08a8127033e17cc1a38253045e150c0758319000e444402b851104b1049e6b7808306b504560cf80e3078e0454129822f03be09ec3e087cf058a049a08ac3470c622fe41e5829f02290b16240815a85530aa487e411382260f0c04b41138b8a025c2f9822f0a8637b44924097822616fc04b8515045e150c6f64113802e090412982bd022601c204bc253002e0af4038809700e50b0e145904c855f0abc12d42c19d9631e472442bd8122096c0cf82af80e2041409942a9a20a13d480a42a78caa447c7f985590c6e0c7c3498697263218fa151c01703b601c20aec09102b90a861459106853743fc74c812d26aa3f6214bc15b0a220762148c3ed090d01b61f6806c804b0f44012428f890a0092146c3ef00490a2e1f8802485130fcc012406b80d60092143c48300490a161fa802485071344012428187aa009213ec4c90049019e033879882d30e240b4409b874e026a076c5030a6900ee01d80ec80cf0a4c033427784ee09f41e3801684fb01c4099825b020a038c13cc551051909de099850d03bd09be66f80e283f707ec7f484b3226109a632e802484cb46ac4554017802e329a0a1c0170285015e00b805684b7005c4fb4003802e000a12cc01704f9094e00b8caa849b005c2ca4247802e0f6a122c0171871090e00b8c128483005c624423d802e328a11dc0171d5908d600b8a888463005c670422f802e1b4a10bc017270d082e00b92d08413005c63d4203802e256a0ffc017162d078e00b8be483bf005c62941dd802e2ed20ecc01718ed056e00b8c9c82b3005c5cb4133802e294207ac0171561038e00b8cac801f005c007407d802e2df2039c01715a901c600b8b3280c70cd486a402f80e200ba00dc2ab1681005e00b8063003603d400b4063802e0f0c0314053816a1a1c0ad401780a6005c5968a4b13da01cc1e080e31896305c483407380a6292c082802500d6136c03987eb0df204ca00bc1d900a632940cf807d002e2dd498487e30f1e0f040298159189501f6029819f192602742818ca50bba01f20acc15918d9076603987ed0eae014c9178bde83ab04045a3405380e61f8c08e805283a317d46a080c1045a02361dd808c839b17d422092290ad5072e7a88f0680a7014c03941c7830a1afc33040d581aa15c20e2c051197104662d184570231070e00081998ce608720bcc6450fe5056604e88ad065502361e4808c822b17cc08a4083a7aa0b1c343808282930eac953414396660b0c5da40a985e6217a031c2d502f2018c0ac80170cb60c640a480a9033215e41e58143043a33bc4f9419995460b540e98575070a310407191a703324aca054c15902f2196c18c80630152005a0a4c65b06320b540bc806302b2005c21c80a98aee12440128ea1220e0fd40544145914611949994143a47a3b7c0e3820103c602cc1a48268815305640e9818f0cc61f8c39891d1028605241c683630589018e0ac80170cb60b54031843901c60c6427585772219018e0bc802500c6263426d80a880c7005c0318179004a056416a81d30cb6070c0808145033e13aa0e1c55d1f6505e61e3801682b3219c00b41438c3a19341698ae282730144526401785aa04e400b865b181a171c27581788273067c09c801716ea292c160864d06de491a09cc65b0b8e009432d831905162632081c6570ced03561df83cb1029033e274875c817f047415588c08173135c0124095878a025204cc47f0049025e0ee85a480bf0d4c02f40838132025a038c5fb194900be7268c9e804b00bc60e80b9010600941488025160202e4038869f010602fc60c8b4b09ca00045e18cb51432033c6a08a2b02b22a6205cc0b900e216e401240b9805e30740128311160202e460c80a1178502e601280710cae0cc2038cb01005e3074038802501720f7c06a40b98172035606a8bc28173305401280d5017230640388083017e1a840f8917f1a36142c49c8cdf145102e601280710cae020c379921d0ab2239402883c7077e2054248892b0dbe02e441b40d5827230640178103017e035443183f88273) (q (ReplayFast.packedGroup 6 0x1a7c00685f3078e20cc1df8357084e473c055857707ae23fc0e3400d80061394048869f001a18d438b82e7070204ec68f8222801b000c34f809109ca45a447f841705661b8a001c25b002e01c402b800303ba003409981e304620b92006c073002e003402b800f078e077c0f181dd02b6029c0068017078602642f380710c8a003c11d834d075a37fc1a8810101ca3bac45980810a9223ea039c017001a01cc00783c703be0764038823b0bce0274288808c80e700341e1800d024e015c00b800303b204cc11d827d00e219143424017801a0f0c02b8235056a015c12d831d00d63a0a006c057001a01c400b814f03b9018e03c916880c302ac2368b2880af02740308057033e01c415e81330e420772030c05700c2038c03882bd0d0e4f6c13c801680c301cc0308071041609dc3418057057a229a030c19f00af076402b809d052e01840ad807d0a060a1c0b3825a80af01c41e083c30482005c02b80e300ee337c03140778aa201c402b823b03b622d2031cba90a12056202bc05700c201c404b825a80c301dc32c806100c6035a030c10f0546043c00b8061164e09bc5d4406180e2043c0308241022609143854113821e0184120801704760e3c0ac410f80c20f0c2488243013a0a5c28e84f081eb14748824061878e0f042e3825b09d601840358ec6812f07640ad8133026201f203bc07701ea044c1e185c523fa0f1c04b40f581ea0f0c03b40f58b8a043c2a1822f20da47f412985c5226e0a040ff81d701e9043e12985c523f60f9c08d8281021e07fa08dc11b1d69043e8fd83e700ee0f1c08782bd03a601cc15282d90e6a1b0410c811b80d6096a087c5c5012f12441218247225901de2df809704a6005c2a7810f00e2246c15185e50f6a1ce43a481dd00c601da087c0170a9e09340f2823d00e235942b488b50f6a09dc39c805702860b4a082c4271975026e06191e2801b000c0064033812216ec01980f100021a8422f8827088645fa01fd1bb174900ce01985bb0b6e03c4000867301221a84255809b034a46ec25f818103062e9404e810f055200fc27b84248137000425284ab0b7616dc078867301221a841a5917f032a04140b88d390236026c2cd858d013a001c07d91f5059a1dac45584051362063c7c081410272144478841419ca23ebc0948f58823700041a584ab0b7616dc048867301e21a848bf810502e234e408d81e703ca00fc0a082c31ca105061438abe807f079411f803f20a1046e000834b095616ec2db80910ce603c4350917f020a05c469c8b9b1156046c74d8daf1b5a08fc828898d0422076c0da852313bd046e69c85b70b7626c40c7811b1c563a5c7288139097a147474f4139850e492208dc28b13a63dea082c4490716012c0b1809d079a14741d381168067000425580010caa16ec07886a1012219cc2db811b094a05041a1834902720d2c34d8cef0066041474d814720a1041607880010d42024433981410d3633bc25283430caa0d242db8139069602d42dd8ba5016224b41de93e908520412019c0b5174a000405880330752052c21481170139050605a80b1016602b401b85de82370514000867303e215fc04886550a4a032c05a85bb0b6e03c426384a5174a0534003814102360ccc31f856111560f720a0d0f5046644147ed823f08ba05f425e80e7028207d44c841458b6e03c400086730caa12940a28e9b029a001c95e820d2186414415881e4829b0bf41de41478422430a0a2c5bb01e2024400086730b6e1294058814511d2051c08d80fb19ea0ef44964105813a36ac0824147816a02cc0568036828b02d405880b3015a046c01b814a8237027405a8ba50162147c087d2a1020903c60e1821d0d0e16ec08786f101e22e92087c6730dc218cc2dd86550dba0a3436f84210156491496385b481830eec1e481e70bea195434e909f12c219b408784ad0182207c0d340c18062375c8d5870701823d4a087c5f50d3a19b433781e7213e043c5ec81a6821f17d44b083bb021e16ec25481450166031c24c8dab0236069a0a2c1c10b6e16ec251863d0caa0e640c582e1034d04fe60281bf1c3504ee2228a08822f0aa4082c8bd051643e480884f521e502960a284908113352c638408385423a82031c1f10472018c044865906be490c041826b022d020e1af80890cb202941a2824b248607c411c806302760274041820900e235bc09a82c70d0e060437e814d23d20ef409f81050a2a2d1c915410581c6147414b810504da17d40ef8427082a44f2082c25b04ee0204099810502bd04fe127853a827702240418d6f045a22aa044c1f11ade08bc071821b248604d404e81130a3a0a5c27e81df078202242a94127878e077a001c1270006085c00b813f0f5e038c2a8891b00e1049e03880e30bba085c00181e304ee19146ae81270f8a0b1c04182530276086c9e88eda824f000c0388277042e0abc093413f84ee04fa093d24b00f9045e0c0814c822b3c8480a81571ef9042e0968e9a812b41141428e4e81270a1474b408d8c8a1424498407787c201f2031c00300e5015e00181b2806f06540cd400381c601dc01b819f00ae018c04e8147001e005c046887f1152000c0ef850503b201f424f811700e1023601b819f03c601dc04e81d9093e015c1b2800f002e154401b819f00c60d440a381350046190c1a392df03be) (ReplayFast.packedGroup 6 0xa087d19f0005042e000834e821319f400141038cea000a080c66f000503ee34f800281ef19a400140f58cca000a079c657000503be32a800281d3139c00140e780022f22072c00106d5038e00082ba81af00040d140cf800226ba066c5b70005032e2dd8002818b000415a40b98b7a000a055c6730005029e33d8002812f19e4001409580022f82048c00117b5021e3388002810b0cdc1f54083a3de03ca038c001034d01b6000831280bf3e4c02f83ff1f0a385c03689d50006017c27384ad09463e3c09693511e9901b6001805f09ce12b42518f8f096a12c47a6933f1f21017e0018f930466017c7c282891c2d017e8fe80011f26385c2cd8f6b174a1f44849404d80022f3a01cc00100e100660018095003200e482891070b7a26340ed80868073000c00c80390b76139c8cf4039807234e40018019220e16f419b80951fb6013402f91030966275202fc00309ce0062026c003003202548828cc521ea275425a8096809300040a840398006006404a898d0106017c11c8345220e16f404381db20a2472c0f480390092013474d8f21022a0334042932f00d9021e04a89ec81070064041808701560272043c0cf0005020e00080951de636fa00cc0192206020c8fe80030032440c6d880950caa467c2b3867901221a6474d828921ea0e9c2cd8007080a014406083cc810743d41448e9a80bf025404840198006000405c80a721ea13942558f7d098e0254041866d0cce3a6c01e8ffd034e32240aa80c5050227844d58087202a03a408486e524ae054c00c8fdb02ea1d7c6c585ef00bd006600081a7268a32247fe8db10031031600081a7268a05546448ffd1efa00f404a8db11396021c80a80e902121b9492b88051fb600660c18dd110ba0064861834d166a0844828408782aa36b46d78db1012a34e40b1884102ca3f6c79080cb0d3a039c2ed810906fa1ba428486d1010d020e05c80a7010643d205cd10700060004252865509ca36c42db82651d36414410887b3218502ae04a807901e9029e00184e5012a33044a69104812b3a6c03580030002029c0c18e9b1a724d547be812f220613a40d3800300023a6c7be812f220613a404a840b06b2040a053c0031d363f6c096809789ce440a04ac001012a32243d990c3257a084459d9050812b000c272800322061d7404a8f7d2602042c7ed4095825e3a6a048c0010e8a36ea02cc0450066124428e8001050e377c6ee9141013a14442818bcf00b230ba046c001000619541308265094e00a2040c1cf04c501fe0008123037501f600081e500d2048c15a809500e501ee001800109ca069a03ac2f3075501ce00081e500d2048c15a904680df1394001403380022f6c59380331926279c0358226806700cc1e392be806700040378bdb164e19141e38033188501be3408c9a80b3179c7314045808a275413e89e6808b0a0c022405793e20a0c63840458172319a01fc00115e900de00088ff096d00ce2f38056804b0a3405e4001800600dc00084e7006619cc3358311094a0094048806f23762dec01f81e1000a465201bc003006e0d2400084e7006619cc3358311094a1a8416e9169206620cc0e285cb072a00ca01bc0372712000c00084a5006619ac01b80b70ce60c44061820705ba011201bc037000600cc01280910352000c01992f5055a0c4407b80030066000433985ca806f000c0198311000219cc33584a504420b748198037008b172c5e391ab106900de0018033004a02440d44033800600040198025006d00ce0018001094a139c10e80450cce00cc00a85c10ade0efc1e5863f00b2205403d807f013a4f7408b4059800600042738045006617042bb8667043a1294819892d00060004273821d008a00cc2c88cee808b000c00084e7112e47f4039403789ce0244413402580060d2c00080251ace0664001834b004a0b746b340258006000425584a50696139c04886a10d2601f444a80810cd6009401b85f30ab2173c70782a7272a06cc31f91ef0b3a0b4201bc003004a016400084e706960204335807d0d2612ac39984a501220994112803708920f240b88045013a03ec2e582730013002428e8b450452016e0358078808b0eec41c86eb169d00de001800109ce48ac2528693010219ac132802500b201f444a85f7008a00dc06380050b9500de001800109ce129434980810cd60994012805900fa22541a584ab0e662e9431b8707011e098c1158036808b2e6c44c808f04c635ec1658370804b000c00084e7012208940018001010219ac252869300fa22548198059008a009402d8579205d016e0018045004a0004040866b094a1a4c03e889520660164132902e80b30e540404045870e0202012c0030002020433584a50d2601f444a903309ce47f41a580590956024426386a100ea4d84819808d012e375c73a8e1d1c6e30d47618eab1156039c73d845102f609fc72f828f027a01140d8802500b501d68fe80590d26173c2a18075186a3b0c0778b6a812f4d840468e751c3a38dc61a8ec31d563a040738e7b08a205ec13f828f026e04f435b82811019023606280028103000c00084e700fa225c8fe8091044a01ca03ec00300660004273859080f3251c4f340779d2a412c10890bc80e7020c87d407182c2069a02bc0991cc5005e1e18490801f44ac8a082891d81003603c80030122)))) (q (q (ReplayFast.packedGroup 6 0x3ec34c8691026201c40db8031005a0f041648e73008d00b601880f3020603ec0388131026e012c1fb83bb0059012e079810301f604dc0388131036e1a643488047009300040798e73174a02a2023c4ad272a058c0144043809600a201fc0290285000e1a680cb019a050c25080f100062e240144035869a049a018c06d0001006662685fb18a10056160828b000f449489984f52039000600080e9000e00cc00080e9000e0a1c0cc8018800f01bc000c031002a0004028813d031e001c053811301e6243401a8b3f1ba900d664b8c71099a27c2003c01500a202e40038b2f007e0252003c015000e000414c8043006a2c9c1e0807309022c32021c007002a02e464983c100e61204625403583b617946d287b50f5a1d5c3e78617245e024a003c0150172000402880fb02f2025c486862f000e00d40fb8ae316ea076c0ea85a48063005488680b900a201240bc8031006b32845bc8ca927822cba018c001002a01440248179121a04f40c78157065d005600080350062044c00a80191a2a068a00ac031022600d400a4031806600c40004035800203bc04b80fb006600c60bd82870031000600080ef021e032c04b80fb006100060008095006a0aac862804300b242fa021c2891d0500d601a8001165e025405c803f8142328201ac001012a2cbc089803101420f0c6504001808e031c0008109014e1a5c31680f3006a15ec59f88b90a86375201ac001014e03cc08486990d2e019c07589f2800300d40008543008500d601a80b90002011c0638085125900d603f8001808e0a4c14a80c700aa081401a8001219600fc2e083e501b242fa01fd0bd218a08140e480351bc202e40338edb07d6481476b81588003011c14980c700aa081401a8b29039222e46f0812300023b6c70d830d00d202e490288b9008e0a4c14a85f9014601dc475802f02b200fc257817e80d3031c2e08eeb0bf202c406e801880ab37840798179012e00c434c8697017204fc0334047808e01541038dcf01e605e40538123207a01a405c80308127024424083c101cd01fe00381f7006205e45b18001050247f485f40478a862c8c4f98007008e010c03f83ff00b10076593801d19250166595805880ff184429080188087001c021804680e700640af84911b820144688807300ce0154003807f0806011c04980438086160c8764093989a2cbc65080950bce02fa03fc15f092201446e0807300ce01544f9407380a202e405380f3040e27ca033c1e500d201fa02acde1040e373c0798e1b012d0146065810e806300c40288019002a09a2028c049165612441e385c121f60a24750403181de025c34b810f009200c42c980a50032016414288ee806303bc04b86990d2e043c0be821d0092014401880191c224624248844504da015474b8407217d01561448e9f1d0612c40dd4051866e01441e6800303c90126024817d00aa2c8c20085f880ab012408780cb031e05ec00c80e50df501266da80492216149404d809301c6443c47e8525013639dc8c480c9032205d4103883100a901260338049031e01cc05980190782057a059c479016602e43b140b39b66325c2958b2f1a363282039c18f02f602d400c404980922c8c2fc910d1b9e005405980c709320062024c543164617e488688b9017203cc04b86970091019e2a1814121ee0cbc887910d1b6a036402485db0d2e1a6c04b802f0c5e18c407980670c0a015487883e1007d01260398de1221e36d402480970c5e18c40798067117243c476d802f20a6076c01f40d981720a0406c40498d32378403980491bb604fa0a0d10d028203cc04b86970d3205dc1f483eb02ae02e419b804900e50506886814102ae05de0c7846511f9055e1f483eb01720cdc53a4141840a081c01a8df48127026c6b0401581ca005404990f681cb0a341458e9c81b317ec63a40b581623a7414583e921ed02c6142828d07d23a5a029c0e500a501862f88ed30a9a055c03082571d0e112a02cc019050a3a0a01fcaed007d014e0bb814102b207ec8534031850a0a3474b402da36e0ba2002c035016a46dc002401f850e00ca002c0e1000a09a4002810f05d201b2002c0e1016a02c400283c700b2149c0a2400f801e007c759828d1d89007e142828b225d00162e080d900a602d40598031005a007c07786eb017a24840028609023502f62548028804b02f40128bb8824b12d402640bd8ea202f4144812481830bcc2d0401b8c12009a000c0010035000e060800281e303c400140538002014a0e1c001039505760ae800281b7000406d41c18002099a0ddc0010ff106c60008cf28357000464441a9800217520d3c0010855048e0008122834b00040d541a380020942014c003000200a20cfc00117f9066e00093a6833300043b6419580021eca0c7c0010fa1062e00084f283130004911417d8ace000a0bdc0011b7105e63ae800282eb07e400141718002184a0b3c00112c1057e0008eae82b7000442e415980024f9a0abc0011da1054e00088fe80bb000402e4151800221f20a6cef10005052e4468002828f00045ea41458fe2000a07cc0f90005050e38b8002828300045d8413d8002475a09dd1cf000504e68a9800280470004011413780023ff2099c00126b904c60009344825b4c64001412780024ce208dd1bd0005045e7e28002822b24440014113a386) (q (ReplayFast.packedGroup 6 0x2c6424080be8027004c00c8c6c80271a4401f80fb00360f0c1df801700264c4413482e9278a366200cc0fb1896324c596880909021914076809c80271a4401f80fb00360f0c1df801704d2009c3e583971b31002e14082831d61002600483c1078a0ee41e180030086002c09b84250316027409b91a100e204c440f83c1095a18bc0cd863d093a000c08c802b02e606140c18021032a00c418781bf0032004c00e80888027004c404802f006a014c834811f1cb900d61d08048803304dc8d080370336046400181950032004e766913503e63e748a58ff921ce034c01e8012805712b404e813703560f042518003024218a4015803b003205c425684a30242027409b91a100e2066c00180351d1e3de47ea90db02521c6a01ac505093a048c01780350bd60a74083403b811200dc00ec505003a319c636804d056e179c44e924c803b144400e402b813a04dc8d0807102aa066c001802b03e6013c04483b309da13d401b803b1ba6007201dcc67015e31b201bcd87188500ae03c8ecd228e3cdc8a5803b227d002e0048043095a18bc251849d013a0f041e283b90786000c07d81390616143c0c3933f006e0ed49b08527089a11d48d9818f006206bc00581ef037e01046f0935f19fe00ac025805300a2011c4c64053805e076c5988b0d09f22cba028c04f042201946cb900f03da42ca027ce1f1c7204ac764404b90124d8404e8049009615b43da871f04260854069811f1b2e20b40f69002809731b40178d3720d604bc7304049931a268c20c870b0a0a270a015c03105b61f244c6802b008e09c4729903f1f62034c0d6404783b606d44f584f913d100ae720900d04224002005c009095a18bc09c83c10006027407d830b006e00c40c38527031e11d422680c7017605541da84a3267e143c2048529008618f431c8635093a0f141dc83c3061e0d440a88fa7005604d419a81631dea074c15682390016011c025847b005e01248718e931e3a437415c803b885e00ea024c02f00920aac75b8e39024a3b22025c7ab0f6a476c3ab84fb0a0a0de40734049841e00bc0d3812f2149011e28087910f5e11ec01790d72132083c75e400b8016017c023842f1c2a3da41078f72808f0344045931d052100ae1a3802b2701010e1dc800307d60ffc0a6813680130ee4001800907d614846628145026d000617d800080830bd4000403f8202000201cc0f7000100b607a8000805302ac000401b810e0002004c001000e0f041dc8315020a0f0c25480030012352400d8101081206240ca818f0a4e10da00dc0df00ba4d540018f0d231a006c68b863101e6014c0b490190682405c1c0932c8013001c1e083b90786002478683c1003603cc018401b8272066a004c00107820ee418a8105078612a40279355000603dc0808d4501060024671806d02da0c3c34e86ad038617da004c00125e60c540018ce300da05b4178869d0c7e17dc0408562800f00241e383bf062a041402781eb00120f1c00d816d0006027401482690602108400340298002040491f401b82a6105c01240098006006c004402580e200dc0a2401b8036000c070843b231a0174012809c803712a400192ab05ce058404e801b060200962e0800783420b0414480068037000c004c5c104d1000e00080ef001202ac06680cb0006006c0788d33038a00a41ae814900821fbc03682f3023634ec01240298002002406580cd00362e6c69980ab095a010c4c5401b80020024055801b0196000c066807c8037000400480f10202018a001c00100da000400480cb0332000c07880e1020203bc2228443079200fc05e869d26aa4b2c0b681c11f064c0a001c0010012032c07880ab01c21c4c08080fd0922105c0c69267017601b40a392b5036e046c965810d0052000c6ec401591e2214430387f48013006c004854701d20662004c001003605740d5813700e200c400486a902ca04c401693c905f200e408b855f01fe1bac07483c9084e027428e801500b60b0201cc00102ba06ac09b8031001200b49e480a900e205bc3548695005209ca016c03102ba006c0388009068e067c0d5813701de00b401c830f0c12365201cc137030603a4663402d8002057403880090d5205bc34a803100520302004c0010062006c0ae81ab026e021c004869d0c6648949348b29075e0442004c001006203bc349800900ea157c00d815d026e03bc69185b08013006c0ae8071026203bc004802d01d21fbc989402d801200b400d803102ba01c409b819f01d2056c8db8f88805b00b40ae81b300e10026000803103fa006c0ae8131007200b4349804703ca06ac6e580e91902167c004809c807300b402383c90bed00b6000815d00e200b409b81ab01de01b409880490072408430482f50fde16b2024c0010036021c0ae8071005a04dc03682c7013a06ac343860900920d340d4869d008e03a40468008809305ac0d28132805b000400d815d00e20d3409b81ab008e021c098806d05ba1a740ca8609011a009c11b826302d60694047815b107e00b200ac0152289011e000801b00da057409b8559005b348c088401b800201b4077810301f604dc038802d003603bc08186990d2e059c0db8691008e0124256404781de18f41d88110803700b407781030d321a5c0b380fb00e206dc09b81ab0d220b2431f83c500360e8a016c0ef0206) (ReplayFast.packedGroup 4 0x18d400180e1003a005406b80b7001a042c2c881b0802b18d4018801d000600a400980150296045200ac635006203cc005863d032600740cb80f9231a00a4062801f0246005200fc0290006004c0188115001611e402681bb078e2a8c0de401d8332002a007c13b0065002e04e800f003a00c401280030002004c019806f0a9a3b4c0ce801923fa03e429384ad0176031c06d847508da128421f81ef1bc2007c65489f500d6002a00fc06f0026007c02b89f100d62d5200fc49f0c9e0a042ab85890f721ef43d6878f0f0a235c19584c30506271c03089ec801f00940018013009a31c4007806f003212b431a8b9f163231d4409821f18da3bac559401d8002143c0a2803280374514765828b2265003e01980018a52000c09b91a107d2000404e801b001e01e4022806b003e3afa00dc5290331000629480310052000c0d580f305ba12940988001032a172c06a82648033000c00bd1fd000d004e018803f01f6006c00983c10006066413440138032005c009803f01f6006c00e809101ce133424091431b4e02742889148803b00fc07d801b055600745868b27099a12048a1815f21c10076155869901f600b40ed811d0e321d3c10992f103de0d440a791af04961f4a00cc0130bca03ec4c6871b017e033a00bc013009a179407d8c67185e))) (q (ReplayFast.packedGroup 2 0x1e00280130259001600280290011001601480130062001c0058005000600644c583cb0229002e000801300163e9c00185908017035c0c080010062035c1b380c3058e00e40018183013e0c3a003c001015a02dc01180d68003000407480088003000401880f3001e002c014800d095a4a1c003400d8016) (q (ReplayFast.packedGroup 1 0x4009800701d201bc0088003026e0fa400291a100360d1c255815b0ed600dc03c80990371001e00180070011002e001800700f600262568009002d) (ReplayFast.packedGroup 0 0x9d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39057 : (runProg 6 (evenMask 217) (s39057,get4 s39057 0) p39057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7311,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z4930,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1849,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1849,Z1849⟩,⟨(R Z2851 u63 63),(R Z6727 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z247,Z4230,(R Z7590 u28 28),Z247⟩,⟨(R u7 Z1148 7),Z5236,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),(R (R Z5824 u109 109) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6827 u52 52) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,(R Z4518 u107 107),(R (R Z7757 u28 28) u52 52),Z440⟩,⟨Z1385,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1385,Z1385⟩,⟨Z2321,Z6108,Z2321,Z2321⟩,⟨Z3446,Z6931,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4788 u76 76) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1634,(R Z5513 u109 109),Z1634,Z1634⟩,⟨Z2630,(R Z6456 u28 28),Z2630,Z2630⟩,⟨Z3718,(R Z7134 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4004 u76 76),Z7489,(R u65 Z23 65)⟩,⟨Z1038,Z4991,Z1038,Z1038⟩,⟨(R Z1919 u109 109),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2944 57),(R Z6748 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4284 u90 90) u109 109),Z7627,(R u7 Z305 7)⟩,⟨(R u20 Z1193 20),Z5262,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5856 u63 63) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3303 126),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4624 u109 109),Z7819,(R (R Z541 u76 76) u107 107)⟩,⟨Z1458,(R Z5397 u90 90),Z1458,Z1458⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6184,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3519,(R Z6996 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4822 u76 76) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1672 1),(R Z5560 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6524,Z2655,Z2655⟩,⟨Z3759,Z7175,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4058 u90 90),Z7515,(R u1 Z40 1)⟩,⟨Z1088,(R Z5030 u109 109),Z1088,Z1088⟩,⟨(R u98 Z1957 98),Z5736,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6770 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4344,(R Z7691 u28 28),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z5293,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,(R Z5968 u68 68),Z2209,Z2209⟩,⟨Z3341,(R Z6875 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z623,(R (R Z4671 u63 63) u127 127),Z7843,Z623⟩,⟨Z1499,(R (R Z5442 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u80 Z2489 80),Z6260,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3594,Z7041,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z4852 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5594 u117 117),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6584,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3803,Z7222,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,Z7549,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5204 u90 90) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5797 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6805 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4420 u63 63) u127 127),(R Z7728 u52 52),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1355,(R Z5325 u90 90),Z1355,Z1355⟩,⟨(R Z2268 u42 42),Z6031,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3388,Z6894,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z679 80),(R Z4738 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1581,(R Z5479 u107 107),Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z6384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7091,Z3647,Z3647⟩⟩,⟨⟨Z909,(R Z4884 u76 76),Z909,Z909⟩,⟨Z1797,(R (R Z5646 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u62 Z2780 62),Z6680,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,Z7258,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u107 107),Z7329,(R u1 Z11 1)⟩,⟨Z969,(R (R Z4944 u90 90) u109 109),Z969,Z969⟩,⟨(R u98 Z1856 98),(R Z5685 u109 109),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6735 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4251 u63 63) u127 127),(R Z7594 u28 28),Z270⟩,⟨(R u71 Z1163 71),Z5245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R (R Z5833 u109 109) u117 117),Z2058,Z2058⟩,⟨(R u62 Z3181 62),(R Z6833 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4539 u117 117),(R Z7762 u28 28),(R Z462 u42 42)⟩,⟨Z1390,(R Z5367 u90 90),Z1390,Z1390⟩,⟨(R u62 Z2362 62),Z6128,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,(R Z6961 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4793 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1640 80),Z5525,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2637 u52 52),Z6476,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3727,Z7155,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4019 u76 76) u109 109),Z7495,(R u65 Z27 65)⟩,⟨Z1049,(R Z4998 u117 117),Z1049,Z1049⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5719 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2948 57),(R Z6753 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4296 u90 90),(R Z7632 u52 52),(R u7 Z312 7)⟩,⟨(R u20 Z1199 20),(R Z5278 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3319,(R Z6853 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z548,(R (R Z4636 u109 109) u117 117),Z7823,Z548⟩,⟨(R Z1469 u30 30),(R (R Z5404 u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨Z3530,Z7016,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z808 80),(R Z4832 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5571 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2659,(R Z6544 u28 28),Z2659,Z2659⟩,⟨Z3764,Z7202,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R Z7520 u52 52),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R Z5041 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u98 Z1969 98),Z5741,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z3020 57),(R (R Z6777 u52 52) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4376,(R (R Z7695 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5299 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z5984 u68 68),Z2247,Z2247⟩,⟨Z3355,(R Z6880 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z4707 u63 63) u127 127),(R Z7849 u52 52),Z631⟩,⟨(R u126 Z1541 126),Z5447,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2499 80),Z6280,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3610,Z7046,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z5607 u63 63) u127 127),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2722,Z6600,Z2722,Z2722⟩,⟨Z3823,Z7227,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4190 u90 90),Z7561,(R u20 Z160 20)⟩,⟨Z1126,Z5211,Z1126,Z1126⟩,⟨(R u71 Z2013 71),(R Z5802 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3106,(R Z6809 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R Z4434 u107 107),(R Z7732 u52 52),(R u1 Z392 1)⟩,⟨Z1361,(R (R Z5332 u90 90) u109 109),Z1361,Z1361⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨Z3415,Z6898,Z3415,Z3415⟩⟩,⟨⟨Z686,(R (R Z4747 u76 76) u117 117),Z686,Z686⟩,⟨Z1600,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1600,Z1600⟩,⟨(R Z2582 u52 52),Z6404,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3661,Z7101,Z3661,Z3661⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4889 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R Z5655 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6700,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3862,(R Z7276 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u76 76) u90 90),(R Z7355 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z982 20),(R Z4957 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,(R Z5689 u117 117),Z1871,Z1871⟩,⟨(R u56 Z2888 56),(R Z6739 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z292,(R Z4266 u90 90),Z7613,Z292⟩,⟨(R u71 Z1171 71),(R Z5250 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R Z5839 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),(R (R Z6837 u52 52) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z493,(R (R Z4592 u107 107) u109 109),(R Z7767 u28 28),Z493⟩,⟨Z1427,(R (R Z5383 u90 90) u107 107),Z1427,Z1427⟩,⟨Z2402,Z6148,Z2402,Z2402⟩,⟨Z3501,Z6978,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4804 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1644 80),Z5536,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2644,Z6492,Z2644,Z2644⟩,⟨Z3737,Z7164,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u76 76),Z7501,(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z5006,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1939,(R Z5725 u109 109),Z1939,Z1939⟩,⟨(R u121 Z2957 121),(R Z6759 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4315,(R Z7641 u52 52),(R u71 Z320 71)⟩,⟨Z1222,(R Z5283 u107 107),Z1222,Z1222⟩,⟨Z2194,Z5902,Z2194,Z2194⟩,⟨Z3323,(R Z6865 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7828 u52 52),(R (R Z569 u16 16) u28 28)⟩,⟨Z1484,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1484,Z1484⟩,⟨(R Z2475 u64 64),Z6224,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3564,Z7024,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R Z4838 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5580 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z6552 u28 28),Z2663,Z2663⟩,⟨Z3780,Z7206,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4086 u107 107),(R Z7526 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,(R (R Z5056 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R (R Z6796 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4390 u109 109),Z7714,(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),(R Z5308 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2251,(R Z6004 u68 68),Z2251,Z2251⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7052,Z3616,Z3616⟩⟩,⟨⟨Z859,(R (R (R Z4872 u76 76) u107 107) u117 117),Z859,Z859⟩,⟨Z1767,(R Z5626 u109 109),Z1767,Z1767⟩,⟨Z2735,Z6652,Z2735,Z2735⟩,⟨Z3828,Z7243,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3116,(R Z6814 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z421 65),(R Z4480 u107 107),(R Z7737 u28 28),(R u65 Z421 65)⟩,⟨Z1368,(R Z5346 u90 90),Z1368,Z1368⟩,⟨Z2304,(R Z6064 u28 28),Z2304,Z2304⟩,⟨Z3427,Z6905,Z3427,Z3427⟩⟩,⟨⟨(R Z703 u110 110),(R Z4773 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1604 u127 127),(R (R Z5493 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u98 Z2596 98),Z6424,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3672,(R Z7118 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1825,(R Z5659 u117 117),Z1825,Z1825⟩,⟨(R u126 Z2815 126),(R Z6715 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,(R Z7285 u52 52),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3995 u76 76),Z7367,(R u65 Z19 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4967,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1893,(R (R Z5697 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6744 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z296,(R (R Z4278 u90 90) u107 107),Z7622,Z296⟩,⟨Z1182,(R (R Z5257 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R Z5848 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),(R (R Z6842 u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z515,(R Z4603 u107 107),(R Z7780 u52 52),Z515⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2426 u63 63),Z6160,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3509,Z6988,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1651 80),(R (R Z5541 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2648,Z6512,Z2648,Z2648⟩,⟨Z3754,Z7169,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z7508,Z35⟩,⟨Z1076,(R (R Z5021 u107 107) u109 109),Z1076,Z1076⟩,⟨(R Z1950 u34 34),(R Z5730 u109 109),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u121 Z2961 121),(R Z6763 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4334 u107 107),(R Z7651 u28 28),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R (R Z5288 u109 109) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2202,Z5930,Z2202,Z2202⟩,⟨Z3327,(R Z6870 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z609,Z4654,Z7834,Z609⟩,⟨Z1495,(R Z5423 u109 109),Z1495,Z1495⟩,⟨(R (R Z2480 u16 16) u64 64),Z6244,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3570,(R Z7036 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4845 u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5589 u107 107),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2695,(R (R Z6564 u28 28) u52 52),Z2695,Z2695⟩,⟨Z3786,(R Z7213 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4092 u109 109),(R Z7530 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5197 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R Z5791 u107 107) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z6801 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4402,Z7723,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5316 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2261,(R Z6020 u68 68),Z2261,Z2261⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩,⟨⟨Z670,(R (R Z4731 u63 63) u127 127),Z670,Z670⟩,⟨(R Z1577 u63 63),(R Z5474 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2535 121),(R Z6364 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7085 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4877 u76 76) u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨Z2744,(R Z6668 u52 52),Z2744,Z2744⟩,⟨Z3833,(R Z7251 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4223 u109 109),Z7584,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5224,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5818 u109 109),Z2030,Z2030⟩,⟨(R Z3120 u122 122),(R (R Z6819 u28 28) u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R Z7751 u28 28),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5354 u90 90) u107 107),Z1375,Z1375⟩,⟨Z2316,Z6084,Z2316,Z2316⟩,⟨Z3437,Z6920,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R Z4782 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5502 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),Z6440,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3690,Z7125,Z3690,Z3690⟩⟩,⟨⟨Z943,Z4925,Z943,Z943⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5673 u107 107),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2825,(R Z6720 u68 68),Z2825,Z2825⟩,⟨Z3876,Z7291,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),Z7316,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z4940 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1850,(R Z5681 u109 109),Z1850,Z1850⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6729 u52 52) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4231,(R Z7591 u28 28),Z267⟩,⟨(R u7 Z1149 7),(R Z5238 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6829 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z443,(R Z4523 u109 109),(R Z7759 u28 28),Z443⟩,⟨Z1386,(R (R Z5364 u90 90) u107 107),Z1386,Z1386⟩,⟨(R u62 Z2351 62),Z6116,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,Z6954,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1635 80),(R Z5517 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2632,Z6460,Z2632,Z2632⟩,⟨Z3719,Z7141,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u76 76) u107 107),(R Z7491 u28 28),(R u65 Z24 65)⟩,⟨Z1044,(R Z4993 u107 107),Z1044,Z1044⟩,⟨(R Z1920 u117 117),(R (R Z5707 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6750 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4286 u90 90),(R Z7628 u52 52),(R u7 Z306 7)⟩,⟨(R u20 Z1194 20),(R Z5264 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5858 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3306 126),(R (R Z6847 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4627 u109 109),Z7820,(R (R Z543 u76 76) u107 107)⟩,⟨Z1459,(R (R Z5399 u90 90) u117 117),Z1459,Z1459⟩,⟨(R (R Z2451 u109 109) u127 127),Z6188,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3524,(R Z6997 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u1 Z1674 1),(R Z5561 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,(R Z6528 u52 52),Z2656,Z2656⟩,⟨Z3760,Z7179,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4060 u90 90),Z7516,(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R Z5031 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z1962 98),(R (R Z5737 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6772 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4366 u63 63) u127 127),(R Z7692 u28 28),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5294 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z5975 u68 68),Z2210,Z2210⟩,⟨Z3351,(R (R Z6876 u52 52) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z4679 u117 117),(R Z7844 u52 52),Z625⟩,⟨(R u126 Z1530 126),Z5443,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u80 Z2490 80),Z6268,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3596,Z7042,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z5597 u63 63) u127 127),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R Z2716 u84 84),Z6588,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3805,Z7223,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4114,Z7557,(R u20 Z155 20)⟩,⟨Z1123,(R Z5206 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2007 71),(R (R Z5798 u107 107) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6806 u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4422,Z7729,(R u71 Z370 71)⟩,⟨Z1358,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨(R u106 Z2279 106),Z6032,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z680 80),(R Z4739 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1582,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1582,Z1582⟩,⟨(R Z2556 u117 117),Z6392,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,Z7096,Z3649,Z3649⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4885 u76 76) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2781 62),(R Z6684 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7261,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),Z7337,(R u1 Z12 1)⟩,⟨(R u20 Z971 20),(R Z4945 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u98 Z1858 98),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6736 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z271,(R (R Z4252 u63 63) u127 127),(R (R Z7595 u28 28) u52 52),Z271⟩,⟨(R u71 Z1165 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2061,Z2061⟩,⟨(R u62 Z3182 62),(R Z6834 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4551 u63 63) u127 127),(R Z7763 u28 28),(R u106 Z473 106)⟩,⟨Z1391,(R (R Z5369 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u62 Z2364 62),(R Z6132 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,(R Z6969 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4797 u76 76) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,Z5530,Z1641,Z1641⟩,⟨Z2640,Z6480,Z2640,Z2640⟩,⟨Z3729,(R Z7156 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4020 u76 76) u109 109),Z7496,(R u65 Z28 65)⟩,⟨Z1051,(R (R Z5001 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1924,(R Z5720 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4300 u90 90) u117 117),(R Z7633 u28 28),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5279 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R Z5868 u63 63) u127 127),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3320,(R (R Z6854 u52 52) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z550,(R Z4642 u109 109),Z7824,Z550⟩,⟨(R Z1470 u30 30),(R Z5406 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2456,Z6208,Z2456,Z2456⟩,⟨Z3531,Z7018,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4833 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5573 u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2660,(R Z6548 u28 28),Z2660,Z2660⟩,⟨Z3775,Z7203,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4067,(R Z7522 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,(R (R Z5046 u63 63) u127 127),Z1103,Z1103⟩,⟨(R Z1974 u110 110),(R (R Z5742 u63 63) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3021 57),(R Z6793 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4380,(R Z7696 u28 28),Z334⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z5988 u68 68),Z2248,Z2248⟩,⟨Z3359,(R (R Z6881 u52 52) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z646,(R Z4714 u117 117),Z7850,Z646⟩,⟨(R u126 Z1542 126),(R (R Z5453 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2500 80),Z6284,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3611,Z7047,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4869 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5617 u107 107) u109 109),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2723,Z6632,Z2723,Z2723⟩,⟨Z3824,Z7234,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4191 u90 90),Z7563,(R u20 Z161 20)⟩,⟨Z1127,(R Z5213 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R Z6811 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4466 u63 63) u127 127),(R Z7734 u28 28),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5335 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6052,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,(R Z6899 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4768 u76 76) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1601 u127 127),Z5489,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2584 u34 34) u52 52),Z6408,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3663,Z7102,Z3663,Z3663⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4890 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),Z5656,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2789 62),Z6708,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,Z7279,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u76 76) u90 90),(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4958 u109 109),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1876,Z5691,Z1876,Z1876⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6741 u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4267 u90 90),Z7614,Z293⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,(R (R Z5842 u63 63) u127 127),Z2078,Z2078⟩,⟨(R u126 Z3197 126),(R Z6838 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z500,(R Z4594 u107 107),(R (R Z7768 u28 28) u52 52),Z500⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5384 u90 90) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z6149,Z2408,Z2408⟩,⟨Z3503,(R Z6980 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z4806 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1646 80),Z5537,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2645,(R Z6496 u28 28),Z2645,Z2645⟩,⟨Z3738,(R Z7165 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u76 76),(R Z7502 u28 28),(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),Z5007,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1945 u34 34),(R Z5726 u109 109),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u121 Z2958 121),(R Z6760 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4316,Z7642,(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,Z5906,Z2196,Z2196⟩,⟨Z3324,(R Z6866 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7830 u52 52),(R (R Z572 u16 16) u28 28)⟩,⟨Z1485,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1485,Z1485⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6228 u52 52),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3566,(R Z7025 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4841 u76 76) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2664,(R Z6555 u28 28),Z2664,Z2664⟩,⟨Z3782,Z7210,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R Z4087 u107 107),(R Z7527 u28 28),Z88⟩,⟨Z1109,(R Z5193 u90 90),Z1109,Z1109⟩,⟨(R u7 Z1986 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z6797 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4391 u109 109),Z7715,(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2252,(R Z6008 u68 68),Z2252,Z2252⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1554,(R Z5460 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z6356,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3617,Z7055,Z3617,Z3617⟩⟩,⟨⟨Z864,(R (R Z4874 u76 76) u107 107),Z864,Z864⟩,⟨Z1768,(R (R Z5628 u109 109) u117 117),Z1768,Z1768⟩,⟨Z2740,Z6656,Z2740,Z2740⟩,⟨Z3829,Z7244,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4206,Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5218 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,(R Z6815 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z422 65),(R Z4483 u109 109),(R Z7748 u28 28),(R u65 Z422 65)⟩,⟨Z1369,(R (R Z5348 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2308,Z6068,Z2308,Z2308⟩,⟨Z3428,Z6906,Z3428,Z3428⟩⟩,⟨⟨Z705,(R (R Z4775 u76 76) u107 107),Z705,Z705⟩,⟨(R Z1605 u127 127),Z5494,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u98 Z2598 98),Z6428,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3675,Z7122,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z4899 u76 76) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6717 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3873,Z7287,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3996 u76 76),Z7379,(R u65 Z20 65)⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨Z1894,(R Z5698 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6745 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,(R (R Z4279 u90 90) u107 107),Z7623,Z297⟩,⟨(R u20 Z1183 20),(R Z5259 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2082 u120 120),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3208 126),(R (R Z6843 u28 28) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z518,(R Z4614 u107 107),Z7791,Z518⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5390 u90 90) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2427 u63 63),Z6168,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3510,(R Z6990 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u80 Z798 80),(R Z4815 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1652 80),(R (R Z5551 u107 107) u109 109),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2649,Z6515,Z2649,Z2649⟩,⟨Z3756,(R Z7170 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7510 u52 52),(R u1 Z36 1)⟩,⟨Z1077,(R Z5023 u107 107),Z1077,Z1077⟩,⟨(R u98 Z1951 98),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2962 121),(R Z6766 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4339 u109 109),(R Z7685 u52 52),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5290 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2206,(R Z5956 u68 68),Z2206,Z2206⟩,⟨Z3328,(R (R Z6872 u52 52) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z4660 u117 117),(R Z7838 u52 52),Z615⟩,⟨Z1496,Z5426,Z1496,Z1496⟩,⟨Z2485,Z6248,Z2485,Z2485⟩,⟨Z3572,Z7037,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z828 1),(R Z4847 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z5590 u109 109),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z2700,(R Z6568 u28 28),Z2700,Z2700⟩,⟨Z3789,Z7216,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,Z7535,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R (R Z5199 u90 90) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6802 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u117 117),Z7724,(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5318 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2262,(R (R Z6024 u52 52) u68 68),Z2262,Z2262⟩,⟨Z3384,Z6890,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4732 u63 63) u127 127),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1578 u63 63),(R Z5475 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),Z6368,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7086,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1788,(R (R Z5637 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2772,Z6672,Z2772,Z2772⟩,⟨Z3835,(R Z7252 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4224 u109 109),(R Z7586 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5226 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),(R Z5821 u109 109),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3121 u122 122),(R Z6822 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4498 u117 117),(R (R Z7752 u28 28) u52 52),(R u65 Z430 65)⟩,⟨Z1376,(R Z5356 u90 90),Z1376,Z1376⟩,⟨Z2318,Z6092,Z2318,Z2318⟩,⟨Z3441,Z6921,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),(R Z6444 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3691,(R Z7130 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z956,Z4926,Z956,Z956⟩,⟨(R u98 Z1845 98),(R Z5674 u107 107),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 Z2826 56),(R (R Z6721 u28 28) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3877,Z7308,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z4941 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1852,(R Z5682 u109 109),Z1852,Z1852⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6731 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4239 u117 117),(R Z7592 u28 28),Z268⟩,⟨(R u71 Z1158 71),(R Z5239 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R (R Z5828 u109 109) u117 117),Z2048,Z2048⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6830 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z452,(R Z4524 u109 109),(R Z7760 u28 28),Z452⟩,⟨Z1388,(R (R Z5365 u90 90) u109 109),Z1388,Z1388⟩,⟨(R u62 Z2356 62),Z6120,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3449,Z6955,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1637,Z5521,Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6468,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,Z7153,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4015 u76 76) u107 107),Z7492,(R u65 Z25 65)⟩,⟨Z1046,(R Z4994 u109 109),Z1046,Z1046⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5717 u107 107) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6751 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4288 u90 90),Z7629,(R u7 Z309 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5266,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6849 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4628 u109 109),(R Z7821 u52 52),(R (R Z544 u76 76) u107 107)⟩,⟨Z1461,(R Z5401 u90 90),Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u127 127),Z6192,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3527,(R (R Z6999 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4827 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u1 Z1675 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,Z6532,Z2657,Z2657⟩,⟨Z3762,Z7185,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,Z7517,(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R (R Z5032 u109 109) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u98 Z1963 98),Z5738,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6773 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4371,(R Z7693 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5297 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5976 u68 68),Z2212,Z2212⟩,⟨Z3352,(R Z6878 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z626,(R (R Z4691 u63 63) u127 127),(R Z7846 u52 52),Z626⟩,⟨(R u126 Z1535 126),(R Z5445 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,Z6272,Z2497,Z2497⟩,⟨Z3608,(R Z7043 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4855 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5604 u117 117),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6592,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3806,Z7224,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4119 u63 63) u127 127),Z7558,(R u20 Z158 20)⟩,⟨Z1124,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2010 71),(R Z5800 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3104,(R Z6807 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z387,Z4424,(R Z7730 u52 52),Z387⟩,⟨Z1359,(R Z5328 u90 90),Z1359,Z1359⟩,⟨(R u106 Z2280 106),Z6036,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3412,Z6896,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4742 u76 76) u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1590,(R Z5481 u109 109),Z1590,Z1590⟩,⟨Z2560,(R Z6395 u52 52),Z2560,Z2560⟩,⟨Z3651,(R Z7097 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4887 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,(R (R Z5652 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6688,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3860,Z7262,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3982 u76 76),Z7344,(R u1 Z13 1)⟩,⟨(R u20 Z973 20),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1861,Z5687,Z1861,Z1861⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6737 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z287,(R Z4256 u90 90),(R Z7596 u28 28),Z287⟩,⟨(R u71 Z1167 71),Z5247,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2067,Z2067⟩,⟨(R u62 Z3191 62),(R Z6835 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4590 u107 107) u109 109),(R (R Z7764 u28 28) u52 52),(R u106 Z484 106)⟩,⟨Z1392,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1392,Z1392⟩,⟨(R u62 Z2368 62),Z6136,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1642 80),(R (R Z5531 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2642,Z6484,Z2642,Z2642⟩,⟨Z3733,Z7159,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u76 76),Z7497,(R u65 Z29 65)⟩,⟨Z1054,(R Z5003 u107 107),Z1054,Z1054⟩,⟨Z1926,(R (R Z5721 u107 107) u117 117),Z1926,Z1926⟩,⟨(R u121 Z2955 121),(R Z6755 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4306 u90 90),Z7638,(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5280 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3321,(R Z6855 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z555,(R Z4644 u109 109),(R Z7825 u52 52),Z555⟩,⟨(R Z1472 u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2459,Z6212,Z2459,Z2459⟩,⟨Z3534,Z7022,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4834 u76 76) u117 117),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5576 u63 63) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2661,(R Z6549 u28 28),Z2661,Z2661⟩,⟨Z3776,Z7204,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R Z7524 u28 28),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z5050 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1977,(R (R Z5746 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z6794 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u107 107),Z7698,(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5302 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,(R (R Z5992 u28 28) u68 68),Z2249,Z2249⟩,⟨Z3372,(R Z6882 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z647 u109 109),(R Z4716 u117 117),(R Z7851 u52 52),(R Z647 u109 109)⟩,⟨(R u126 Z1546 126),(R Z5455 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u110 110),(R Z6288 u52 52),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3613,Z7048,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4870 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1761 98),(R Z5619 u107 107),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2731,Z6636,Z2731,Z2731⟩,⟨Z3825,(R Z7238 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z163,(R Z4192 u90 90),(R Z7566 u52 52),Z163⟩,⟨Z1128,Z5215,Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3114,(R Z6812 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4467 u63 63) u127 127),(R Z7735 u28 28),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2297,Z6056,Z2297,Z2297⟩,⟨Z3424,Z6900,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z690 80),(R Z4771 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1602 u127 127),(R Z5490 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z6412 u28 28),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3666,Z7103,Z3666,Z3666⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4893 u63 63) u76 76) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R u62 Z2790 62),(R Z6712 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,Z7283,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u76 76),(R Z7357 u28 28),(R u1 Z17 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z4959,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1879,(R (R Z5692 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6742 u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4268 u90 90),Z7615,Z294⟩,⟨(R u71 Z1174 71),Z5252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),Z5845,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z6839 u28 28) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z503,(R Z4598 u107 107),Z7778,Z503⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5385 u90 90) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2412,Z6151,Z2412,Z2412⟩,⟨Z3505,(R Z6982 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z787 80),(R Z4807 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1649 80),(R Z5538 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2646,Z6500,Z2646,Z2646⟩,⟨Z3739,Z7167,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4034 u76 76) u117 117),Z7503,(R u65 Z33 65)⟩,⟨(R Z1074 u117 117),(R Z5008 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1946 u34 34),(R Z5727 u109 109),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u121 Z2959 121),(R Z6761 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R Z7647 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5285 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2198,Z5910,Z2198,Z2198⟩,⟨Z3325,(R (R Z6867 u52 52) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R (R Z4648 u63 63) u109 109) u127 127),Z7831,Z599⟩,⟨Z1487,Z5419,Z1487,Z1487⟩,⟨(R (R Z2478 u16 16) u64 64),Z6232,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3568,Z7026,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z4842 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z6556 u28 28),Z2665,Z2665⟩,⟨Z3783,Z7211,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4088 u107 107),(R Z7528 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5195 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R (R Z5789 u107 107) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z6799 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4392 u109 109),(R Z7716 u52 52),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5312 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R Z6012 u68 68),Z2259,Z2259⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R (R Z4720 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨Z1564,(R (R Z5463 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u57 Z2516 57),Z6360,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,Z7082,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1773,(R Z5630 u109 109),Z1773,Z1773⟩,⟨Z2741,Z6660,Z2741,Z2741⟩,⟨Z3830,Z7245,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3118 u122 122),(R (R Z6816 u52 52) u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R Z7749 u28 28),(R u65 Z424 65)⟩,⟨Z1372,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨Z2310,Z6076,Z2310,Z2310⟩,⟨Z3430,Z6918,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R Z4777 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R Z5498 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2599,Z6432,Z2599,Z2599⟩,⟨Z3677,Z7123,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1836,(R (R Z5662 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R Z6718 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3874,(R Z7288 u52 52),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3999 u76 76),(R Z7381 u52 52),(R u65 Z21 65)⟩,⟨Z1027,(R Z4971 u109 109),Z1027,Z1027⟩,⟨Z1895,(R (R Z5701 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u57 Z2941 57),(R (R Z6746 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R (R Z4280 u90 90) u107 107),Z7624,Z298⟩,⟨(R u20 Z1187 20),(R Z5260 u109 109),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,(R (R Z5852 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z519,(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7796 u52 52),Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5395 u90 90) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6172,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3512,Z6991,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4818 u76 76) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1654,(R Z5553 u107 107),Z1654,Z1654⟩,⟨Z2651,Z6516,Z2651,Z2651⟩,⟨Z3757,Z7171,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨Z1079,(R Z5024 u107 107),Z1079,Z1079⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z6768 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4340 u109 109),(R Z7688 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2207,(R Z5960 u68 68),Z2207,Z2207⟩,⟨Z3335,(R Z6873 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z620,Z4666,(R Z7840 u52 52),Z620⟩,⟨Z1497,(R Z5427 u117 117),Z1497,Z1497⟩,⟨(R u80 Z2487 80),Z6252,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3589,Z7039,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1744 98),Z5591,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2706,Z6576,Z2706,Z2706⟩,⟨Z3791,(R Z7217 u28 28),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4098,Z7547,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R (R Z5200 u90 90) u109 109),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6803 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4418 u63 63) u127 127),Z7726,(R u71 Z364 71)⟩,⟨Z1352,(R Z5320 u90 90),Z1352,Z1352⟩,⟨(R Z2263 u42 42),(R Z6028 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3385,(R Z6891 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4735 u76 76) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1579 u63 63),(R Z5476 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),Z6376,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7088,Z3644,Z3644⟩⟩,⟨⟨Z882,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z882,Z882⟩,⟨Z1790,(R Z5639 u117 117),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6673,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3837,(R Z7253 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4226,Z7587,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5227 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2041,Z2041⟩,⟨(R Z3123 u122 122),(R Z6823 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R Z7754 u28 28),(R u65 Z431 65)⟩,⟨Z1378,(R Z5357 u90 90),Z1378,Z1378⟩,⟨Z2319,Z6100,Z2319,Z2319⟩,⟨Z3443,Z6925,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4786 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5508 u63 63) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,⟨Z3696,(R Z7132 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z958,(R Z4928 u107 107),Z958,Z958⟩,⟨(R u98 Z1846 98),(R (R Z5676 u107 107) u117 117),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u56 Z2831 56),(R Z6724 u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3878,Z7309,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,Z7328,(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R Z4943 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1855 98),(R (R Z5683 u109 109) u117 117),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6734 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z269,(R Z4240 u117 117),(R Z7593 u28 28),Z269⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6832 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z454,Z4528,(R (R Z7761 u28 28) u52 52),Z454⟩,⟨Z1389,(R Z5366 u90 90),Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z6124,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,(R Z6957 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4792 u76 76) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1638 80),(R Z5524 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2635 u52 52),Z6472,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,Z7154,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4016 u76 76) u107 107),Z7494,(R u65 Z26 65)⟩,⟨Z1047,Z4995,Z1047,Z1047⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5718 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6752 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4292 u90 90),(R Z7630 u52 52),(R u7 Z310 7)⟩,⟨(R u56 Z1197 56),(R (R Z5267 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2166 106),(R (R Z5862 u63 63) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3318,(R Z6852 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4635 u109 109) u117 117),Z7822,(R Z545 u107 107)⟩,⟨Z1464,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1464,Z1464⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6196 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3528,(R Z7000 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4830 u76 76) u109 109),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2658,(R Z6536 u28 28),Z2658,Z2658⟩,⟨Z3763,(R Z7186 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,Z7518,(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1966,(R Z5739 u117 117),Z1966,Z1966⟩,⟨Z3018,(R Z6775 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4375,(R Z7694 u28 28),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5298,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,(R Z5980 u68 68),Z2242,Z2242⟩,⟨Z3353,(R (R Z6879 u52 52) u68 68),Z3353,Z3353⟩⟩,⟨⟨Z628,(R (R Z4706 u63 63) u127 127),Z7847,Z628⟩,⟨(R u126 Z1536 126),(R Z5446 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u80 Z2498 80),Z6276,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3609,Z7044,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5606,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6596 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3808,(R Z7225 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4120 u63 63) u127 127),(R Z7559 u52 52),Z159⟩,⟨Z1125,Z5210,Z1125,Z1125⟩,⟨(R u71 Z2012 71),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3105,(R (R Z6808 u28 28) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),Z4427,Z7731,(R u1 Z389 1)⟩,⟨Z1360,(R Z5329 u90 90),Z1360,Z1360⟩,⟨(R u106 Z2282 106),Z6040,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨Z683,(R Z4745 u76 76),Z683,Z683⟩,⟨Z1591,(R (R Z5484 u109 109) u117 117),Z1591,Z1591⟩,⟨(R (R Z2581 u34 34) u52 52),Z6400,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3656,Z7100,Z3656,Z3656⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),(R Z5654 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6692,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3861,Z7274,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u76 76),Z7352,(R u1 Z14 1)⟩,⟨(R u20 Z976 20),Z4955,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1869 u68 68),Z5688,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2881 56),(R (R Z6738 u28 28) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z290,(R Z4260 u90 90),(R Z7603 u52 52),Z290⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z5838,Z2071,Z2071⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6836 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4591 u107 107) u109 109),(R Z7765 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1393,Z1393⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3500,Z6976,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),(R Z4801 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R Z5534 u109 109),Z1643,Z1643⟩,⟨Z2643,(R Z6488 u52 52),Z2643,Z2643⟩,⟨Z3735,Z7163,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4026 u76 76),(R Z7499 u52 52),(R u65 Z30 65)⟩,⟨Z1070,Z5005,Z1070,Z1070⟩,⟨Z1928,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6757 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7639,(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5281 u107 107) u117 117),Z1210,Z1210⟩,⟨Z2193,Z5890,Z2193,Z2193⟩,⟨Z3322,(R Z6864 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z561,(R (R (R Z4645 u63 63) u109 109) u127 127),Z7827,Z561⟩,⟨Z1475,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1475,Z1475⟩,⟨Z2465,Z6216,Z2465,Z2465⟩,⟨Z3563,Z7023,Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R (R Z4837 u63 63) u76 76) u127 127),Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5577 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z6551 u28 28),Z2662,Z2662⟩,⟨Z3778,(R Z7205 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4076,(R Z7525 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R Z5748 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6795 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4388 u107 107),Z7713,(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R Z5996 u68 68),Z2250,Z2250⟩,⟨Z3373,(R (R Z6883 u52 52) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7852 u52 52),(R Z649 u109 109)⟩,⟨(R Z1547 u90 90),(R Z5456 u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7049,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4871 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1765,Z1765⟩,⟨Z2732,Z6644,Z2732,Z2732⟩,⟨Z3827,Z7241,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,Z4195,(R Z7568 u28 28),Z194⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,(R Z6813 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z418 65),(R Z4478 u107 107),(R Z7736 u28 28),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5345 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2299,Z6060,Z2299,Z2299⟩,⟨Z3425,Z6903,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z692 80),(R Z4772 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1603 u127 127),Z5492,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u98 Z2589 98),Z6416,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3670,Z7114,Z3670,Z3670⟩⟩,⟨⟨Z917,(R (R Z4894 u76 76) u117 117),Z917,Z917⟩,⟨Z1823,Z5658,Z1823,Z1823⟩,⟨(R u62 Z2792 62),(R Z6713 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3866,Z7284,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3992 u76 76),(R Z7358 u28 28),(R u1 Z18 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z4965 u63 63) u127 127),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1888,Z5696,Z1888,Z1888⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6743 u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4272 u90 90),(R Z7616 u52 52),Z295⟩,⟨(R u71 Z1175 71),Z5253,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R (R Z5846 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z6841 u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z514,(R Z4602 u107 107),Z7779,Z514⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5388 u90 90) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2425 u63 63),Z6152,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3508,Z6986,Z3508,Z3508⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4809 u76 76) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1650,Z5540,Z1650,Z1650⟩,⟨Z2647,Z6508,Z2647,Z2647⟩,⟨Z3741,(R Z7168 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4036 u76 76) u117 117),Z7506,(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),(R (R Z5011 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1948,(R (R Z5728 u109 109) u117 117),Z1948,Z1948⟩,⟨(R u121 Z2960 121),(R (R Z6762 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R Z7648 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5287 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2200,Z5918,Z2200,Z2200⟩,⟨Z3326,(R Z6868 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z606,Z4650,(R Z7832 u52 52),Z606⟩,⟨Z1490,Z5420,Z1490,Z1490⟩,⟨(R (R Z2479 u16 16) u64 64),Z6240,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3569,Z7035,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z825 1),(R Z4843 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z5587,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,(R Z6560 u28 28),Z2694,Z2694⟩,⟨Z3784,Z7212,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4091 u109 109),(R (R Z7529 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R Z5196 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R (R Z5790 u107 107) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z6800 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4396,Z7722,(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R Z5315 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2260,(R Z6016 u68 68),Z2260,Z2260⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4730 u63 63) u127 127),Z657,Z657⟩,⟨Z1574,(R (R Z5473 u107 107) u109 109),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6363 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7084,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4876 u76 76) u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1779,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1779,Z1779⟩,⟨Z2743,Z6664,Z2743,Z2743⟩,⟨Z3832,(R Z7250 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4218 u107 107),Z7583,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2024,Z2024⟩,⟨(R Z3119 u122 122),(R Z6818 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R Z7750 u28 28),(R u65 Z427 65)⟩,⟨Z1373,(R Z5352 u90 90),Z1373,Z1373⟩,⟨Z2313,Z6080,Z2313,Z2313⟩,⟨Z3433,Z6919,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R Z4778 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5499 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),Z6436,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3689,Z7124,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z5672 u107 107) u109 109),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6719 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3875,Z7289,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),(R Z7393 u52 52),(R u65 Z22 65)⟩,⟨Z1032,Z4974,Z1032,Z1032⟩,⟨Z1897,(R Z5703 u117 117),Z1897,Z1897⟩,⟨(R u57 Z2942 57),(R Z6747 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4283 u90 90) u109 109),(R Z7625 u52 52),(R u7 Z304 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5261,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2095 57),(R Z5853 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R (R Z6845 u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4619 u63 63) u107 107) u127 127),Z7818,(R Z540 u76 76)⟩,⟨Z1447,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1447,Z1447⟩,⟨(R (R Z2449 u107 107) u109 109),Z6180,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3515,(R Z6994 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z800 80),(R Z4821 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨Z2652,Z6520,Z2652,Z2652⟩,⟨Z3758,Z7174,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,Z7513,(R u1 Z38 1)⟩,⟨Z1082,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1082,Z1082⟩,⟨(R u98 Z1956 98),(R Z5734 u117 117),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6769 u28 28) u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R Z7690 u28 28),(R u71 Z328 71)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2208,(R Z5964 u68 68),Z2208,Z2208⟩,⟨Z3337,(R Z6874 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4670 u63 63) u127 127),Z7841,Z621⟩,⟨Z1498,(R (R Z5430 u63 63) u127 127),Z1498,Z1498⟩,⟨Z2488,(R Z6256 u28 28),Z2488,Z2488⟩,⟨Z3591,Z7040,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4850 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5592,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6580,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3801,Z7220,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,Z7548,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5201 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z5796 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6804 u52 52) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4419 u63 63) u127 127),Z7727,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1353,(R Z5321 u90 90),Z1353,Z1353⟩,⟨(R Z2264 u42 42),Z6029,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3386,Z6892,Z3386,Z3386⟩⟩,⟨⟨(R Z677 u30 30),(R Z4736 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1580,(R (R Z5477 u107 107) u117 117),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7090,Z3645,Z3645⟩⟩,⟨⟨Z897,(R Z4883 u76 76),Z897,Z897⟩,⟨Z1791,(R (R Z5642 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u62 Z2777 62),Z6675,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,(R Z7254 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R Z7588 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5231 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),(R Z5823 u109 109),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3124,(R Z6825 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z436,(R (R Z4510 u63 63) u127 127),(R Z7755 u28 28),Z436⟩,⟨Z1384,(R Z5361 u90 90),Z1384,Z1384⟩,⟨Z2320,Z6104,Z2320,Z2320⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4787 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5510,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6452,Z2625,Z2625⟩,⟨Z3716,(R Z7133 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z961,(R Z4929 u109 109),Z961,Z961⟩,⟨(R u98 Z1847 98),(R Z5678 u107 107),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2838,(R Z6725 u68 68),Z2838,Z2838⟩,⟨Z3879,(R Z7310 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39057 ok39057)
