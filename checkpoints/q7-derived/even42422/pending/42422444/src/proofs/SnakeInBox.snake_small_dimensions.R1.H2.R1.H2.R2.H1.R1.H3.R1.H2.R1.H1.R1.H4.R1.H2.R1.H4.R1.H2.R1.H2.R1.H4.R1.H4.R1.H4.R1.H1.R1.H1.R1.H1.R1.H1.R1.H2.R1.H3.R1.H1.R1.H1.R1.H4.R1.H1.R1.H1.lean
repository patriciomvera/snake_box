import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 6125012668180596998164) (lf 57349)) (node (lf 87046201075363972919820312) (lf 1035930175722176536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1613957) (lf 123151745499188) (lf 1613957) (lf 1613957)) (node (lf 974965) (lf 1130512368859136032) (lf 974965) (lf 974965))) (node (node (lf 9740061028098951421958) (lf 94560953106443) (lf 1071953478404145174) (lf 9740061028098951421958)) (node (lf 26940786647049) (lf 8486340029205837201436) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 8486367067296275890234) (lf 114912724082885) (lf 114912724082885)) (node (lf 25636552766) (lf 1130522267282505802) (lf 25636552766) (lf 25636552766))) (node (node (lf 5436219409) (lf 9060401206) (lf 130856783183904) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 918839882200645672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 8486529206778466173004) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326241) (lf 6125057697579801018376) (lf 3326241) (lf 3326241))) (node (node (lf 50031738707987) (lf 1117015861950873696) (lf 122058140106794) (lf 50031738707987)) (node (lf 4362592287) (lf 864785693569187884) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076771388835266596) (lf 1130491476795719692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 1044916486805815308) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335429) (lf 85771235328024) (lf 7969741118750436147220) (lf 1335429)) (node (lf 1335331) (lf 136347495612440) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 918836583665713206) (lf 14564335815) (lf 14564335815)) (node (lf 2056403) (lf 101166210785318) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 125353386082344) (lf 7674755344256643710998) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 1026906483659063324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 1116994970223067194) (lf 5436465223) (lf 5436465223)) (node (lf 3482023) (lf 6493884492663606050824) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 102260621656075) (lf 999895885305741348) (lf 10403094675)) (node (lf 105564995960976) (lf 125351037157416) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321755) (lf 125351439925334) (lf 6510321755) (lf 6510321755)) (node (lf 3391789) (lf 999890385868472328) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 1026906483658555416) (lf 999913478297354288) (lf 15944730714125)) (node (lf 35738356162593) (lf 1035922479141044268) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612353544697462822) (lf 1130494775867523092) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3359067) (lf 7453178237092054122508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 9060433944) (lf 6125012669280108625942) (lf 2483101701)) (node (lf 29139809902627) (lf 774704900767809564) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044953874766020804) (lf 112155958018102) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974903) (lf 138003608846378) (lf 974903) (lf 974903))) (node (node (lf 253963) (lf 1008900883859898412) (lf 7969732114849716273178) (lf 253963)) (node (lf 130304007577771) (lf 94563771711528) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 105559156768832) (lf 6510223437) (lf 6510223437)) (node (lf 3162383) (lf 7305577260705321746440) (lf 3162383) (lf 3162383))) (node (node (lf 10537312389) (lf 1116998270033264704) (lf 130857454305316) (lf 10537312389)) (node (lf 65425170161687) (lf 1117019159478976552) (lf 65425170161687) (lf 65425170161687)) (node (lf 1585320401323098192) (lf 1026943867457142880) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 130854232850440) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638221) (lf 94561490010136) (lf 122059079745606) (lf 103914654638221)) (node (lf 141300197695665) (lf 123151745204276) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093924) (lf 1130500273559961622) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506533) (lf 999892585160196108) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 85770967105564) (lf 6272631657866327261206) (lf 13221798021)) (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389532298) (lf 7114276918) (lf 113263389532298) (lf 113263389532298)) (node (lf 1153058410315186360) (lf 1130514569895690302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433735) (lf 6040223755) (lf 828753601639006240) (lf 1433735)) (node (lf 3288719403) (lf 136347495333928) (lf 3288719403) (lf 3288719403)) (node (lf 14564352197) (lf 1116998268758081600) (lf 14564352197) (lf 14564352197)) (node (lf 3408153) (lf 5903651732698609958920) (lf 3408153) (lf 3408153))) (node (node (lf 13745439023113) (lf 136348770959446) (lf 130854233096230) (lf 13745439023113)) (node (lf 105015911211163) (lf 1026915279751790636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564843680) (lf 1130493675550572552) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506497) (lf 1071975467697504264) (lf 3506497) (lf 3506497))) (node (node (lf 12819112095) (lf 136347495333912) (lf 999907982081310788) (lf 12819112095)) (node (lf 14161600707) (lf 1008911876090232884) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 1130507970409906202) (lf 7315693613) (lf 7315693613)) (node (lf 3457393) (lf 1044946173620207628) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548869) (lf 3416479) (lf 7969714097152671875092) (lf 548869)) (node (lf 106113677910173) (lf 1008911876090232856) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 136347495645236) (lf 15369543813) (lf 15369543813)) (node (lf 974947) (lf 138003608764448) (lf 974947) (lf 974947))) (node (node (lf 221195) (lf 9060139048) (lf 972878684648833046) (lf 221195)) (node (lf 1333091880732491784) (lf 864776896402423836) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886871693) (lf 8412634134196832010298) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248821441) (lf 138004280246352) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940557) (lf 123151745204235) (lf 7305658340891777351716) (lf 14026940557)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843417) (lf 9150621000632472748108) (lf 1843417) (lf 1843417)) (node (lf 3227943) (lf 7010501413119470108680) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 855785096081817648) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 8265060173910305767468) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 1130500272888872972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211601) (lf 6493929530858903093260) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 94560952975371) (lf 7969759133148945661972) (lf 1335431)) (node (lf 6644097059) (lf 7114276888) (lf 6644097059) (lf 6644097059)) (node (lf 14564253833) (lf 1026922976333217846) (lf 14564253833) (lf 14564253833)) (node (lf 1728691) (lf 1130512369261789222) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 136347495235595) (lf 999913476552523798) (lf 112711552868493)) (node (lf 26941055131661) (lf 8486511165991677591580) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8486529196882861523002) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 7969624018563054534664) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 102263641948218) (lf 972878685588357156) (lf 12013723795)) (node (lf 3959857203) (lf 123151745499176) (lf 3959857203) (lf 3959857203)) (node (lf 6510321693) (lf 136347495776342) (lf 6510321693) (lf 6510321693)) (node (lf 3178801) (lf 7969759126551875895304) (lf 3178801) (lf 3178801))) (node (node (lf 51129505521677) (lf 3489988632) (lf 130857454403632) (lf 51129505521677)) (node (lf 175926222913568) (lf 8486511174787770613804) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 1130507970007253012) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 6125039685380314759180) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 125353386082328) (lf 7969687076654419230742) (lf 4630618117)) (node (lf 55528357437477) (lf 918820090991149084) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044953874766004360) (lf 1035940071326974006) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712130791) (lf 1130512369932877872) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 9060139060) (lf 7453250302382673575962) (lf 647199)) (node (lf 97318390243469) (lf 1035922479140667432) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 105560230510656) (lf 15101206735) (lf 15101206735)) (node (lf 3293455) (lf 5682272789415183171592) (lf 3293455) (lf 3293455))) (node (node (lf 47830836387863) (lf 1026932874287022156) (lf 7674638259462424887334) (lf 47830836387863)) (node (lf 1573049) (lf 864785690750517292) (lf 1573049) (lf 1573049)) (node (lf 12986944727638820388896) (lf 1117015860944126048) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391803) (lf 7453367386077380771848) (lf 3391803) (lf 3391803))) (node (node (lf 846764701413228684) (lf 94564040146968) (lf 972891881070067792) (lf 846764701413228684)) (node (lf 9445602264933595545760) (lf 136347495350324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1630362445917470762) (lf 1130514567211335702) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3424615) (lf 999895883695128588) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 85771235803164) (lf 999889287296352278) (lf 319495)) (node (lf 88858040197222780681601030) (lf 85769020932124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 123152416636982) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056379) (lf 138004280098878) (lf 2056379) (lf 2056379))) (node (node (lf 1695919) (lf 123154631229492) (lf 999892586502373408) (lf 1695919)) (node (lf 4228243499) (lf 5771804712) (lf 4228243499) (lf 4228243499)) (node (lf 14497235140) (lf 1035940071327055948) (lf 14497235140) (lf 14497235140)) (node (lf 3244315) (lf 7010456377123196321800) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346057) (lf 125351037190155) (lf 1044943976341749798) (lf 48929945346057)) (node (lf 9224218816401005428890) (lf 7084387488397454164012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181475939) (lf 138001058430984) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 5903624713299868942348) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 5771804696) (lf 999917877820325958) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 112155958018100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 1130517866014703642) (lf 15906480301) (lf 15906480301)) (node (lf 3391859) (lf 5682272796012252938260) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3539325) (lf 7305649324896429572116) (lf 548875)) (node (lf 123705863938193) (lf 112156226453528) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504384708614) (lf 1117015860944044084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 811059) (lf 1130500274499485732) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 105562176487464) (lf 7305766419586253045782) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 102260621885498) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 16846274782) (lf 3195139) (lf 3195139))) (node (node (lf 11879587985) (lf 7113981963) (lf 7010528450110397169700) (lf 11879587985)) (node (lf 4362477609) (lf 112156226453544) (lf 4362477609) (lf 4362477609)) (node (lf 51133398278219) (lf 126450683035734) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457321) (lf 999889286356828168) (lf 3457321) (lf 3457321))) (node (node (lf 6862900449933387776138) (lf 136347495776267) (lf 972878686393663536) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 94564040491052) (lf 106115691405471) (lf 106115691405471)) (node (lf 1044961022799544484) (lf 1130514566540247052) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408215) (lf 7674521151578461880332) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 9060139032) (lf 972878684514615316) (lf 1597579)) (node (lf 15235063971) (lf 123152416636952) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 918839882200645686) (lf 14027366537) (lf 14027366537)) (node (lf 958517) (lf 138004279902246) (lf 958517) (lf 958517))) (node (node (lf 112711552966797) (lf 837764092583575559) (lf 127558248218646) (lf 112711552966797)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150620990736868098106) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 5682263782215928414216) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 1116994971498381370) (lf 999903581887250468) (lf 1220629)) (node (lf 102266595197074) (lf 136347495645224) (lf 102266595197074) (lf 102266595197074)) (node (lf 15034212510) (lf 1117015860944044122) (lf 15034212510) (lf 15034212510)) (node (lf 3309873) (lf 7453277314084833198088) (lf 3309873) (lf 3309873))) (node (node (lf 10478164982626875817996) (lf 112155286634520) (lf 936853188446388286) (lf 10478164982626875817996)) (node (lf 106115691389089) (lf 1026915280154820652) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394278) (lf 1130517865612050452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 1044925282898968588) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 9329000472) (lf 6125039690877872898070) (lf 10000343173)) (node (lf 55528894275589) (lf 1026906483658653724) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 123151745466422) (lf 50032947060803) (lf 50032947060803)) (node (lf 206716307161204) (lf 138004279984176) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187975) (lf 105562176487476) (lf 999917874867535898) (lf 1187975)) (node (lf 130303739076749) (lf 105557411659816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1035933474257322048) (lf 15101206673) (lf 15101206673)) (node (lf 3227925) (lf 6272568599774962565128) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546408279848181766) (lf 9328869462) (lf 855785095410728998) (lf 84023517546408279848181766)) (node (lf 16644571321) (lf 1008900880973856812) (lf 16644571321) (lf 16644571321)) (node (lf 123710025113761) (lf 1117019159479009382) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 999907978054778888) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 1116987273641295896) (lf 122060287705176) (lf 2214846491)) (node (lf 1597507) (lf 102260621656116) (lf 1597507) (lf 1597507)) (node (lf 893035) (lf 138004682424342) (lf 893035) (lf 893035)) (node (lf 3441003) (lf 909828289194442764) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 999890386807996438) (lf 1368199)) (node (lf 95668720124038) (lf 85767947206684) (lf 95668720124038) (lf 95668720124038)) (node (lf 42336231399437) (lf 1117018059967332406) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 138003609059396) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 7113965579) (lf 972878685319921696) (lf 2214731789)) (node (lf 12819243183) (lf 126450682740776) (lf 12819243183) (lf 12819243183)) (node (lf 14497120404) (lf 1026932871938129996) (lf 14497120404) (lf 14497120404)) (node (lf 3440925) (lf 6051252706886319079432) (lf 3440925) (lf 3440925))) (node (node (lf 48930482233353) (lf 9329000538) (lf 1044953871946547238) (lf 48930482233353)) (node (lf 12953559213) (lf 8412553061706957799468) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130517864806744072) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 6493920523659648335884) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627843104918) (lf 126450682740760) (lf 999917878491414608) (lf 8191210140627843104918)) (node (lf 1459221259480481796) (lf 112157300195380) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407076245678) (lf 138004279803930) (lf 131407076245678) (lf 131407076245678)) (node (lf 3252619) (lf 6272568606372032331796) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 828753600833699860) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 123151745466392) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027382981) (lf 126450951569460) (lf 14027382981) (lf 14027382981)) (node (lf 2023651) (lf 138003608797220) (lf 2023651) (lf 2023651))) (node (node (lf 24740957921293) (lf 9328869416) (lf 7674728322658879438870) (lf 24740957921293)) (node (lf 102816082665643) (lf 1035913683047989276) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062962225558880396) (lf 1116994970223034426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293443) (lf 5903588682303826657288) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 864793387331960843) (lf 7010555471708161441828) (lf 1543675923)) (node (lf 864788446912544912) (lf 112157300195368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558296054712647706) (lf 1035951066443415638) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3244331) (lf 828753600028393480) (lf 3244331) (lf 3244331))) (node (node (lf 837756402512576650) (lf 85765531074584) (lf 999906881227489328) (lf 837756402512576650)) (node (lf 864796144299262110) (lf 94565114232876) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 56631493189671) (lf 1130485979774369812) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178841) (lf 6051225687487578062860) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487448) (lf 7969903248337021779988) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1117018059967332376) (lf 12013887651) (lf 12013887651)) (node (lf 15638143185) (lf 1026926274868150326) (lf 15638143185) (lf 15638143185)) (node (lf 8121147479) (lf 1130511270018580522) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 94567328825388) (lf 6125039693076896153626) (lf 7527046286980976582794)) (node (lf 11068532857727317475340) (lf 94561624227880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125297862) (lf 8265060184905422045248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244301) (lf 6272559592575707807752) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 1026926277217255488) (lf 999913477492047908) (lf 83417800140907063963435012)) (node (lf 11363716796102272647188) (lf 1035953265466703912) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 126450951569498) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 936849886690279432) (lf 3473717) (lf 3473717))) (node (node (lf 103914654638235) (lf 125351036780568) (lf 909834889216999492) (lf 103914654638235)) (node (lf 106115557171377) (lf 102258474139700) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835916005) (lf 1130491477466808342) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 1044926382410612748) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 85771235426332) (lf 7969714098252183502870) (lf 11074117765)) (node (lf 94569074278532) (lf 774704901304713244) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 136347495612470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303956185305) (lf 16846143672) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302667) (lf 9060401204) (lf 7969732118148251156512) (lf 1302667)) (node (lf 8707709976289488486540) (lf 123151745187880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1008911876761583680) (lf 6107586627) (lf 6107586627)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 10134634630) (lf 7114244107) (lf 936849888703545382) (lf 10134634630)) (node (lf 1414164371814629418) (lf 1116987273641361452) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345441441) (lf 1130484879457419272) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375425) (lf 7969930263337716285448) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 123151745187864) (lf 15973810360) (lf 4228112411)) (node (lf 6644392003) (lf 102261695397940) (lf 6644392003) (lf 6644392003)) (node (lf 893029) (lf 765696606900404250) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 7453376395475658784780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 1116978477548142603) (lf 7969759134248457289750) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1116978477548355612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 864793388808405050) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941693) (lf 138003609075782) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 136348770959412) (lf 999910178688679968) (lf 3288473609)) (node (lf 16040452267) (lf 102260621656104) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 8412724216084984234060) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211553) (lf 7010483398720960593928) (lf 3211553) (lf 3211553))) (node (node (lf 32437539397651) (lf 1026943869403299936) (lf 7674638261661448142890) (lf 32437539397651)) (node (lf 35738356244535) (lf 864785692495446060) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 138004682309640) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 7305577262904345001996) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 102260353220632) (lf 130856783642712) (lf 53330676293661)) (node (lf 1679557) (lf 125351037157428) (lf 1679557) (lf 1679557)) (node (lf 24696946768) (lf 1130496975696117792) (lf 24696946768) (lf 24696946768)) (node (lf 3449251) (lf 7453160227091591118868) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 7969687075554907602964) (lf 90117)) (node (lf 87046201075363972919820304) (lf 102261695397912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369609413) (lf 125351037190196) (lf 15369609413) (lf 15369609413)) (node (lf 958563) (lf 1130514567882424352) (lf 958563) (lf 958563))) (node (node (lf 79174032212100) (lf 94567328481320) (lf 855785094336987158) (lf 79174032212100)) (node (lf 1333091880732508196) (lf 837755299711893532) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082829) (lf 864793390150582330) (lf 114912724082829) (lf 114912724082829)) (node (lf 3129406) (lf 138003609108554) (lf 3129406) (lf 3129406))) (node (node (lf 9731940489) (lf 9328836662) (lf 6272640672762163413028) (lf 9731940489)) (node (lf 1450033) (lf 105558888153128) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1026932872340865100) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195173) (lf 6272631650169745866760) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 7453367404769078444074) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 9150449846254446313516) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418382180388) (lf 1130493675819008012) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457357) (lf 1071938084570038284) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597573) (lf 9060024344) (lf 999890386673778708) (lf 1597573)) (node (lf 2617548835) (lf 123151745499160) (lf 2617548835) (lf 2617548835)) (node (lf 15638077639) (lf 102260353220662) (lf 15638077639) (lf 15638077639)) (node (lf 2056371) (lf 138001058676774) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 126452897726504) (lf 7969903249436533407766) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 1035913683048022044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 8412724206189379584058) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 7231754255613330292744) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 102263910252602) (lf 1044931881579446308) (lf 12013707411)) (node (lf 105564995944592) (lf 126450683002920) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 1117018059967332438) (lf 6241869901) (lf 6241869901)) (node (lf 3440941) (lf 1044926382142177288) (lf 3440941) (lf 3440941))) (node (node (lf 51129237069837) (lf 1035913683047514136) (lf 999917876343930928) (lf 51129237069837)) (node (lf 175926223028272) (lf 94565114265644) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 1130496974890811412) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 999883789067042828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 9328869400) (lf 828747003898052630) (lf 4630585349)) (node (lf 55528088969251) (lf 85765396955164) (lf 55528088969251) (lf 55528088969251)) (node (lf 972891882010476680) (lf 112156226453558) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7986798679) (lf 138004279935018) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 94567328989228) (lf 828753601236353050) (lf 385035)) (node (lf 95119232770189) (lf 94564040146984) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 1008911876090413120) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211535) (lf 7453151213295266594824) (lf 3211535) (lf 3211535))) (node (node (lf 85771907383428) (lf 112156226453515) (lf 828755801064947750) (lf 85771907383428)) (node (lf 11437512784544503578662) (lf 136347495776296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401323098144) (lf 9150612004428334268512) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3424567) (lf 7969849198544423469064) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 837764092583575576) (lf 127556637884486) (lf 103914386137229)) (node (lf 141300197630113) (lf 125351036895284) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930564976683) (lf 138001058545686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 828759097855049740) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 85771235541020) (lf 6493992586751244533782) (lf 1105927)) (node (lf 125355869642884) (lf 85765531271196) (lf 125355869642884) (lf 125355869642884)) (node (lf 112163810721930) (lf 136347495645238) (lf 112163810721930) (lf 112163810721930)) (node (lf 1153058410315055288) (lf 1130517868430622782) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695879) (lf 9328869428) (lf 7969741125347505913888) (lf 1695879)) (node (lf 3288719399) (lf 102258474139688) (lf 3288719399) (lf 3288719399)) (node (lf 14564352149) (lf 112156226535500) (lf 14564352149) (lf 14564352149)) (node (lf 3490073) (lf 6125012661583527231496) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346069) (lf 123151745499147) (lf 999903582021468198) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 1035922479140749356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214162190496) (lf 1130494775062216712) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522881) (lf 130857454075912) (lf 3522881) (lf 3522881))) (node (node (lf 14966595743) (lf 102258474139672) (lf 999917877686108228) (lf 14966595743)) (node (lf 15235342531) (lf 1026926274868150324) (lf 15235342531) (lf 15235342531)) (node (lf 7315497005) (lf 1130511268944838682) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 1071967771384430604) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3441021) (lf 6125057704176870785044) (lf 155655)) (node (lf 123705863954589) (lf 1026926274868150296) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1026943867054456884) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 138004682506272) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 3624206347) (lf 122058139942934) (lf 352267)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 8486421110491804434490) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303889002688) (lf 138004682899536) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805715081) (lf 123154631229494) (lf 7674593222366639472676) (lf 10805715081)) (node (lf 3288703017) (lf 1035933474257109032) (lf 3288703017) (lf 3288703017)) (node (lf 16711950553) (lf 1117004865827848268) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 7305649318299359805448) (lf 3260711) (lf 3260711))) (node (node (lf 87421711769747) (lf 1117019160754192486) (lf 882806693846089776) (lf 87421711769747)) (node (lf 4228309023) (lf 8412634126500250615852) (lf 4228309023) (lf 4228309023)) (node (lf 130307497435301) (lf 1130507969470382092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 828744804203675660) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 94567328481304) (lf 828759098391920660) (lf 1597575)) (node (lf 11208532131) (lf 136347495645208) (lf 11208532131) (lf 11208532131)) (node (lf 15637995657) (lf 1035930175722176566) (lf 15637995657) (lf 15637995657)) (node (lf 1126035161941164210) (lf 1130514568285077542) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 95118293049477) (lf 94561490010123) (lf 999917874599100438) (lf 95118293049477)) (node (lf 24741897609229) (lf 1008892085552283676) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1026922976736215098) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 999876092217098248) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 102261695397899) (lf 122058140057636) (lf 14161207443)) (node (lf 3959873587) (lf 125351037190184) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 1026943867054456922) (lf 6241755165) (lf 6241755165)) (node (lf 3211569) (lf 999892584891760648) (lf 3211569) (lf 3211569))) (node (node (lf 51129237020685) (lf 3624206360) (lf 882809992917844030) (lf 51129237020685)) (node (lf 106115691421881) (lf 1008900881645305900) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726941383) (lf 1130511268542185492) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 7453205258689818394636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 126452897726488) (lf 999883789738131478) (lf 4630683653)) (node (lf 29139809902597) (lf 85767678656540) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663051) (lf 112157300195382) (lf 1663051) (lf 1663051)) (node (lf 16645021926) (lf 1130514568956166192) (lf 16645021926) (lf 16645021926))) (node (node (lf 647215) (lf 9328574516) (lf 936849887898239002) (lf 647215)) (node (lf 130304007577765) (lf 94565113888808) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206733) (lf 1116998268757917760) (lf 15101206733) (lf 15101206733)) (node (lf 3326223) (lf 5903633718300100444168) (lf 3326223) (lf 3326223))) (node (node (lf 47832447000599) (lf 112157300195339) (lf 7969786164642314584102) (lf 47832447000599)) (node (lf 16644571321) (lf 918828887084269612) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179345) (lf 1035953265735155812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 7674728314962298044424) (lf 3440955) (lf 3440955))) (node (node (lf 846763051944411276) (lf 1008900880973791256) (lf 122059750834256) (lf 846763051944411276)) (node (lf 9445602264933595480224) (lf 864793387331960884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630362445917274154) (lf 1130517865746268182) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3457383) (lf 1071953477733056524) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 85767946993675) (lf 6494001593950499291158) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1116978477548339228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 1117015860944044086) (lf 51132727140427) (lf 51132727140427)) (node (lf 893021) (lf 138004682752062) (lf 893021) (lf 893021))) (node (node (lf 7600842271574581133446) (lf 125351036878859) (lf 828759099197227040) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 6040240168) (lf 4228243495) (lf 4228243495)) (node (lf 14497235092) (lf 112157300277324) (lf 14497235092) (lf 14497235092)) (node (lf 3277083) (lf 7305604282303086018568) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 125353654517850) (lf 999910179091333158) (lf 18143619751945)) (node (lf 12953559227) (lf 7527109346167288709164) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 1130507969201946632) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 6051198665889813790732) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 6040240152) (lf 130857454583878) (lf 12819095703)) (node (lf 1613893) (lf 112156226453556) (lf 1613893) (lf 1613893)) (node (lf 130307430383788) (lf 1130522264061280282) (lf 130307430383788) (lf 130307430383788)) (node (lf 3424627) (lf 5903633724897170210836) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 7969732111551181389844) (lf 286739)) (node (lf 123708011454621) (lf 1026932871938015256) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503777987) (lf 1035953265466703924) (lf 15503777987) (lf 15503777987)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 105557411561483) (lf 7969849206241004863510) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697860) (lf 1026922976333447226) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227907) (lf 16846274792) (lf 3227907) (lf 3227907))) (node (node (lf 14027071633) (lf 9329000502) (lf 7453250307880231714852) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 1008918473160097832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 7114276950) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522857) (lf 1044925282630533128) (lf 3522857) (lf 3522857))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 122058140155952) (lf 711654513434574986)) (node (lf 864796144299262110) (lf 1008900880974135340) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1062975421309026468) (lf 1130517865075179532) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424599) (lf 7969669056758351577100) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 9328574488) (lf 122058139926548) (lf 1335443)) (node (lf 11476983971) (lf 1117015860944044056) (lf 11476983971) (lf 11476983971)) (node (lf 15638143173) (lf 105558888153142) (lf 15638143173) (lf 15638143173)) (node (lf 2023543) (lf 138004682555430) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 837764092583575563) (lf 130856783101974) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 9150620974244193681436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 1116994970223198266) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 5903624711100845686792) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029715) (lf 105562176667712) (lf 7969876235535350530084) (lf 29138736029715)) (node (lf 29140480991253) (lf 1026943867054456872) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269275294) (lf 1035953265466703962) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 7969786148149640167432) (lf 3375413) (lf 3375413))) (node (node (lf 10478164980977407000588) (lf 5771690008) (lf 972881985465417790) (lf 10478164980977407000588)) (node (lf 141300197744825) (lf 9150611975841031946284) (lf 141300197744825) (lf 141300197744825)) (node (lf 8781695141208057757862) (lf 138003608666132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440993) (lf 828753600296828940) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 136348502523928) (lf 828750302432985110) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 1035913683047612444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 125351037157430) (lf 58829979623499) (lf 58829979623499)) (node (lf 1693419988264583256) (lf 138004682637360) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 105557411659787) (lf 130856783134746) (lf 1302673)) (node (lf 6936768500368374268044) (lf 112155286732840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 105560230543424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277077) (lf 6493929528659879837704) (lf 3277077) (lf 3277077))) (node (node (lf 84023517546408279781031942) (lf 123151745466379) (lf 882806693175001126) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 1026915279751774252) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490593) (lf 138001460928574) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277119) (lf 1044943974328483848) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 112155286732824) (lf 130856380727384) (lf 2214846487)) (node (lf 4765294659) (lf 1008908577555300404) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 1130491477735243802) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 936849886958714892) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 1035913685531148316) (lf 1044926383081701398) (lf 1630343)) (node (lf 1035923583015338118) (lf 1008892084880850972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 126450951569462) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056381) (lf 138004682801220) (lf 2056381) (lf 2056381))) (node (node (lf 3288473613) (lf 9329000500) (lf 122058140024864) (lf 3288473613)) (node (lf 16040468655) (lf 7113981992) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 1035940071327088716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490077) (lf 6125039683181291503624) (lf 3490077) (lf 3490077))) (node (node (lf 10330320810210796666888) (lf 136348502523994) (lf 1071975469710770214) (lf 10330320810210796666888)) (node (lf 12953559197) (lf 837764095804915756) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1130522262853320712) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 828743704692031500) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 7113981976) (lf 127558248693840) (lf 1318945)) (node (lf 1614019) (lf 1117004865827602484) (lf 1614019) (lf 1614019)) (node (lf 16040706222) (lf 138004682457114) (lf 16040706222) (lf 16040706222)) (node (lf 3375481) (lf 6493929535256949604372) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 7231871355800711905300) (lf 1106053)) (node (lf 1008911880453079196) (lf 125351037157400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564253893) (lf 1117019159478976564) (lf 14564253893) (lf 14564253893)) (node (lf 2023635) (lf 138004682539044) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 123154362794024) (lf 7969876227838769135638) (lf 42334217707533)) (node (lf 102815948431523) (lf 85769021210652) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027648652) (lf 1026922976333479994) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 918836587893719098) (lf 7305703376888051138596) (lf 1812111379)) (node (lf 105564995961004) (lf 1117004865827602472) (lf 105564995961004) (lf 105564995961004)) (node (lf 1558296054712582170) (lf 123152416637014) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3260715) (lf 7305658325498614562824) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 837755296490422296) (lf 999907980739133488) (lf 1286173)) (node (lf 105565935485086) (lf 1116987273641639980) (lf 105565935485086) (lf 105565935485086)) (node (lf 65427854647335) (lf 1130488178797658132) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227993) (lf 6125012663782550487052) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1089541) (lf 105557411430411) (lf 999917874464882708) (lf 1089541)) (node (lf 15235113123) (lf 126450951569432) (lf 15235113123) (lf 15235113123)) (node (lf 14564335753) (lf 1035933474257109046) (lf 14564335753) (lf 14564335753)) (node (lf 8121147447) (lf 1130512369530224682) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 94567328858156) (lf 6272631660065350516762) (lf 7527046286980775231620)) (node (lf 11068532859376786243596) (lf 837764092583575592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 8412634137495366893632) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 6493920521460625080328) (lf 3260685) (lf 3260685))) (node (node (lf 10182728842672787832836) (lf 1035933476472012864) (lf 999917875538624548) (lf 10182728842672787832836)) (node (lf 1387172460461588500) (lf 125351439925288) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332555800657) (lf 1117019159478976602) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506485) (lf 972878683709308936) (lf 3506485) (lf 3506485))) (node (node (lf 86322065875085) (lf 126450682626072) (lf 936856486981271620) (lf 86322065875085)) (node (lf 106115557171361) (lf 105557411676212) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257893) (lf 1130493676490096662) (lf 15638257893) (lf 15638257893)) (node (lf 3391845) (lf 828755799320117260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 774704906874748956) (lf 999887088273063958) (lf 13221601413)) (node (lf 125355869642914) (lf 774704903854850076) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 123151745499190) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956185273) (lf 16846274744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433739) (lf 5771788299) (lf 999889287967440928) (lf 1433739)) (node (lf 8707709974640019669132) (lf 125351036878888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 9150593972437638709312) (lf 6107586579) (lf 6107586579)) (node (lf 3277079) (lf 7969669054559328321544) (lf 3277079) (lf 3277079))) (node (node (lf 10604437638) (lf 9329000534) (lf 972878685722574886) (lf 10604437638)) (node (lf 1414164371814629402) (lf 94563771793452) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564909264) (lf 1130485978969063432) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408193) (lf 999913475612999688) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 125351036878872) (lf 999907981678657598) (lf 4228112407)) (node (lf 13356277955) (lf 1116994970222805044) (lf 13356277955) (lf 13356277955)) (node (lf 893005) (lf 1130496975293464602) (lf 893005) (lf 893005)) (node (lf 3375473) (lf 999907978323214348) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79790579942186610048679940) (lf 1116978478823964700) (lf 828759098526138390) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 7527109337371195686940) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 864793389076840506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140754267504828) (lf 138004280164422) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5435957257) (lf 102263641554998) (lf 999917875270189088) (lf 5435957257)) (node (lf 12819226791) (lf 1008908577555300392) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7305631303900850290696) (lf 3244321) (lf 3244321))) (node (node (lf 50029725442067) (lf 1035951068658057312) (lf 7969786166841337839658) (lf 50029725442067)) (node (lf 35738356244527) (lf 8265006130714777223212) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134604257418382426180) (lf 1130484879725854732) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 7674512144379207122956) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293657) (lf 102260621656088) (lf 130857454731352) (lf 53330676293657)) (node (lf 15369609413) (lf 126450683002932) (lf 15369609413) (lf 15369609413)) (node (lf 24696946736) (lf 1130500274231050272) (lf 24696946736) (lf 24696946736)) (node (lf 3473785) (lf 7969669061156398088212) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 6051252713483388846100) (lf 155653)) (node (lf 87046201075363972919787536) (lf 1116994970222805016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 126450683035700) (lf 13758931077) (lf 13758931077)) (node (lf 958547) (lf 1130517866417356832) (lf 958547) (lf 958547))) (node (node (lf 1138699) (lf 9328558120) (lf 909828289865531414) (lf 1138699)) (node (lf 1333088032240467976) (lf 9150422815860589019164) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886871749) (lf 9150449853951027707962) (lf 130305886871749) (lf 130305886871749)) (node (lf 17249018081) (lf 138004682850378) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715085) (lf 9328869430) (lf 828753601907441700) (lf 10805715085)) (node (lf 35737416622121) (lf 105559156588584) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054346977304) (lf 9150611993433217990732) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3162407) (lf 6493992579054663139336) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 125351439925259) (lf 7969903260431649685546) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 918828887755554860) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132933) (lf 1130494775330652172) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490125) (lf 6051207673089068548108) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 2684551179) (lf 1044926382947483668) (lf 1138823)) (node (lf 2885984291) (lf 125351037190168) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 102260621656118) (lf 14027382921) (lf 14027382921)) (node (lf 1859795) (lf 1130507971215212582) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 9060565032) (lf 1044946174291296278) (lf 95118293082253)) (node (lf 1417261) (lf 85769021243420) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8486511182484352008250) (lf 14027448523) (lf 14027448523)) (node (lf 3547567) (lf 7453115184498247565320) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1008908580441292858) (lf 855785095276511268) (lf 14161191059)) (node (lf 1466419) (lf 7114244136) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 126450951569494) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 6494019600652427411464) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 1116978477548142616) (lf 1071975470381858864) (lf 18143888187405)) (node (lf 175926223028256) (lf 1116987273641672748) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777063) (lf 1130500273425743892) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 1071941383104970764) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 7010456384819777716246) (lf 1409392645)) (node (lf 55528894275619) (lf 85765531172892) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874094915720) (lf 1008918473160097846) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7986798647) (lf 138004682588202) (lf 7986798647) (lf 7986798647))) (node (node (lf 647179) (lf 1116987273641295883) (lf 999890387076431898) (lf 647179)) (node (lf 130303739125925) (lf 1008900880973791272) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 1026926274868330560) (lf 14027448525) (lf 14027448525)) (node (lf 3244303) (lf 7969660047360073564168) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 112159514902604) (lf 828759099599880230) (lf 1237015)) (node (lf 11437512784544503578646) (lf 94561624293420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401323032608) (lf 1035951066711900256) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522871) (lf 999903580008202248) (lf 3522871) (lf 3522871))) (node (node (lf 720662262378037388) (lf 864785690750451736) (lf 130855172767814) (lf 720662262378037388)) (node (lf 7121298999747529801888) (lf 126450682740788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 58830516477995) (lf 1130507970141470742) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 7453277316283856453644) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 837755301926486044) (lf 828752501456273430) (lf 73735)) (node (lf 1368103) (lf 85767678754844) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1026943867054456886) (lf 113263322349706) (lf 113263322349706)) (node (lf 1121531562716496056) (lf 1130522266477199422) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1433759) (lf 123154362794036) (lf 1044926383752790048) (lf 1433759)) (node (lf 4228259887) (lf 105557411676200) (lf 4228259887) (lf 4228259887)) (node (lf 14161584277) (lf 1008918473160179788) (lf 14161584277) (lf 14161584277)) (node (lf 3162395) (lf 6493947543058389352456) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 123154631229530) (lf 999906880556400678) (lf 18143619768329)) (node (lf 9224227824150620029082) (lf 94565113970732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 1130496974085505032) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 105557411676184) (lf 1071967775276744774) (lf 10671579287)) (node (lf 14161633475) (lf 105560230330420) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 1130512368456482842) (lf 15906676941) (lf 15906676941)) (node (lf 3539313) (lf 999917873928011788) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548871) (lf 3473789) (lf 6493992585651732906004) (lf 548871)) (node (lf 123708011454623) (lf 105560230330392) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027664488512300269574) (lf 1035951066443415604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974899) (lf 1130494776941264932) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 102258474024971) (lf 127555698081814) (lf 614411)) (node (lf 58827831877675) (lf 918820091930968092) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 918836585679126586) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162371) (lf 138003609223256) (lf 3162371) (lf 3162371))) (node (node (lf 11879456905) (lf 7113981959) (lf 7969741127546529169444) (lf 11879456905)) (node (lf 4362477613) (lf 1116998268757737512) (lf 4362477613) (lf 4362477613)) (node (lf 2040025) (lf 123151745499222) (lf 2040025) (lf 2040025)) (node (lf 3309863) (lf 7453223270889304653832) (lf 3309863) (lf 3309863))) (node (node (lf 102815008792731) (lf 136347495776263) (lf 891813893100847152) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 918828889097732140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062977070778040516) (lf 1130511268005314572) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342673) (lf 7231799293808627335180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 9060122648) (lf 7969786154746709934100) (lf 1204363)) (node (lf 11476967587) (lf 1026943867054456856) (lf 11476967587) (lf 11476967587)) (node (lf 14564335813) (lf 102261695397942) (lf 14564335813) (lf 14564335813)) (node (lf 991349) (lf 1130517866820010022) (lf 991349) (lf 991349))) (node (node (lf 112710479093893) (lf 94567328546860) (lf 1044953870872805398) (lf 112710479093893)) (node (lf 59926403964965) (lf 9150593952646429409308) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 9150611983537613340730) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 1044912088490803208) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 102263910383674) (lf 130854233079844) (lf 14161240211)) (node (lf 12550824099) (lf 126450683035688) (lf 12550824099) (lf 12550824099)) (node (lf 15034212558) (lf 1035951066443415642) (lf 15034212558) (lf 15034212558)) (node (lf 3244337) (lf 828759097586614280) (lf 3244337) (lf 3244337))) (node (node (lf 10477894764999764770828) (lf 102258474024984) (lf 891817192172601406) (lf 10477894764999764770828)) (node (lf 106115691421857) (lf 9150593961442522431532) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 1130512368053829652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 126453166161944) (lf 1044919786011836438) (lf 4630814725)) (node (lf 55528894308389) (lf 85767947091996) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 1117004865827602486) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 1130517867491098672) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 102258474123275) (lf 972878684917268506) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 1116987273641295912) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 1008911876090445888) (lf 14027432081) (lf 14027432081)) (node (lf 3178773) (lf 6051207670890045292552) (lf 3178773) (lf 3178773))) (node (node (lf 84022336846697872777953286) (lf 112159515033676) (lf 1044931881713664038) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 94563771777068) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179297) (lf 9150621013826612281444) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 999906878543134728) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413179532) (lf 1026915279751708696) (lf 127557308973136) (lf 846764701413179532)) (node (lf 9445602264933327044768) (lf 918836583665713204) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13355929156955920744490) (lf 1130522263792844822) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359083) (lf 855785093665898508) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 85771235835932) (lf 828753600967917590) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 918820090991263772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1035953265466703926) (lf 44535388921869) (lf 44535388921869)) (node (lf 208914994790492) (lf 1130512371275055172) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1187857) (lf 125353654517812) (lf 1044931881311010848) (lf 1187857)) (node (lf 11879702699) (lf 123151745204264) (lf 11879702699) (lf 11879702699)) (node (lf 118761350267028) (lf 1117004865827684428) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293467) (lf 7453178234893030866952) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233365) (lf 9060565082) (lf 999913477626265638) (lf 48930482233365)) (node (lf 12685107373) (lf 837764094731173932) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 1130512367248523272) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 6124985642184786214924) (lf 3260741) (lf 3260741))) (node (node (lf 14966579351) (lf 123151745204248) (lf 999917878088761418) (lf 14966579351)) (node (lf 1459208065340948484) (lf 1008918473160097844) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040902862) (lf 122056126406682) (lf 16040902862) (lf 16040902862)) (node (lf 3506547) (lf 6051207677487115059220) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 999889287162134548) (lf 548883)) (node (lf 123708011454609) (lf 1117004865827602456) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007486173379) (lf 125351439925300) (lf 127007486173379) (lf 127007486173379)) (node (lf 13651122103079349665842) (lf 1130514568150859812) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1663115) (lf 112159246352424) (lf 999903580947726358) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 9150503880653881835548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 1035930175722405946) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3252619) (lf 5460866824533992112136) (lf 3252619) (lf 3252619))) (node (node (lf 14027202705) (lf 136348502523958) (lf 7969759141945038684196) (lf 14027202705)) (node (lf 106114751783085) (lf 1026932871938015272) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 136347495645270) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 6272640657369000624136) (lf 3162411) (lf 3162411))) (node (node (lf 837756402579759242) (lf 85764591550488) (lf 127555698294832) (lf 837756402579759242)) (node (lf 105565935583406) (lf 1026915279752052780) (lf 105565935583406) (lf 105565935583406)) (node (lf 1062977070777794724) (lf 138003608600588) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490135) (lf 999881590043754508) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 102258473893899) (lf 7969849205141493235732) (lf 1597587)) (node (lf 12013854883) (lf 1035953265466703896) (lf 12013854883) (lf 12013854883)) (node (lf 14564237449) (lf 105559156588598) (lf 14564237449) (lf 14564237449)) (node (lf 991351) (lf 1130500274902138922) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 837764098019508268) (lf 130857454190614) (lf 7526974222789667537028)) (node (lf 11068532859376786292772) (lf 1116978477548781596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 918839882871832640) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 6051198663690790535176) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 105559156588555) (lf 999906880422182948) (lf 29139004497941)) (node (lf 1387172460461703204) (lf 1035951066443415592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160269275294) (lf 125351439925338) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 1044931879700398088) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397525) (lf 6040125464) (lf 122058542874686) (lf 88521223397525)) (node (lf 106115691323553) (lf 9150620983040286703660) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 138004682407956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 7453232280287582666764) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 85764591550471) (lf 7010483406417541988374) (lf 13221568645)) (node (lf 125905692565667) (lf 85769020833820) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 126450683002934) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307144792) (lf 138001461477438) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433745) (lf 112155286732811) (lf 6125057710773940551712) (lf 1433745)) (node (lf 8707709976289488486564) (lf 5771788328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1116998268757950528) (lf 1728595) (lf 1728595)) (node (lf 3326229) (lf 828744803935240200) (lf 3326229) (lf 3326229))) (node (node (lf 86871553228934) (lf 125353386082390) (lf 891813892429758502) (lf 86871553228934)) (node (lf 1531963) (lf 1035922479140732972) (lf 1531963) (lf 1531963)) (node (lf 141302345441489) (lf 16846274677) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309887) (lf 7674755336560062316552) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 5771788312) (lf 15571075256) (lf 4228128799)) (node (lf 5033730115) (lf 1026922976333217844) (lf 5033730115) (lf 5033730115)) (node (lf 7315742797) (lf 1130493676758532122) (lf 7315742797) (lf 7315742797)) (node (lf 3506539) (lf 122058139861004) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 85769020735499) (lf 6494019608349008805910) (lf 1122313)) (node (lf 126455045701766) (lf 1035913683047727132) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1117019159478976566) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 1130514570432561222) (lf 2105581) (lf 2105581))) (node (node (lf 5435957261) (lf 136348502523956) (lf 7969849211738563002400) (lf 5435957261)) (node (lf 11745452199) (lf 136347495350312) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 112157300310092) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522845) (lf 6493974564656153624584) (lf 3522845) (lf 3522845))) (node (node (lf 10330573015638421454868) (lf 136347495645195) (lf 127558248349734) (lf 10330573015638421454868)) (node (lf 12684992669) (lf 9150422824656682041388) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 138003608567816) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 7010429357724455305228) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 136347495350296) (lf 130856783577168) (lf 35736342732825)) (node (lf 13758931139) (lf 6040502324) (lf 13758931139) (lf 13758931139)) (node (lf 131407076245678) (lf 1130493677161185312) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408249) (lf 828744804740546580) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 7305658332095684329492) (lf 1138821)) (node (lf 1008911880453079184) (lf 126450683002904) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15637995717) (lf 136347495776308) (lf 15637995717) (lf 15637995717)) (node (lf 2023603) (lf 1130496976098770982) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 123151745089547) (lf 999906879482658838) (lf 42334217805837)) (node (lf 783720904639398026) (lf 1116978477548617756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1035930175722438714) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 6124949611188743929864) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 102263910219834) (lf 7453277329477995986980) (lf 1812127763)) (node (lf 97318457409680) (lf 6040502312) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765561280206010400794) (lf 1117015860944044118) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3309867) (lf 7674593206973476683784) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 85767678558232) (lf 1071965574777061424) (lf 18143888236565)) (node (lf 105015844126878) (lf 1008900880974168108) (lf 105015844126878) (lf 105015844126878)) (node (lf 1612353544697692230) (lf 1130491477332590612) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3277145) (lf 6272586616372495335436) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 112159246352408) (lf 1044953870738587668) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1117019159478976536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077577) (lf 105560230330422) (lf 15638077577) (lf 15638077577)) (node (lf 974951) (lf 1130514568553513002) (lf 974951) (lf 974951))) (node (node (lf 139275) (lf 1008900883591462956) (lf 6493992588950267789338) (lf 139275)) (node (lf 97318390292645) (lf 864785690750451752) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 918839884214009920) (lf 5436465229) (lf 5436465229)) (node (lf 3293453) (lf 828743704423596040) (lf 3293453) (lf 3293453))) (node (node (lf 10182836929063844724740) (lf 105560230330379) (lf 1071975469576552484) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 1117018059967332392) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332555735073) (lf 136347495776346) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 122058139828232) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 7113867288) (lf 122058945527876) (lf 88521223348365)) (node (lf 106115557105825) (lf 5771804724) (lf 106115557105825) (lf 106115557105825)) (node (lf 16712016103) (lf 1130494776001740822) (lf 16712016103) (lf 16712016103)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 1044923084546768918) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8412490002516081475612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 125351037190198) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835801273) (lf 1130511271360757822) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695883) (lf 9328836660) (lf 1044925284241145888) (lf 1695883)) (node (lf 8707709976289488437388) (lf 126450682724392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1026926275271098432) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 999881589775319048) (lf 3293463) (lf 3293463))) (node (node (lf 86871553228934) (lf 136348502523990) (lf 122058140074022) (lf 86871553228934)) (node (lf 1414164371814563866) (lf 94564040228908) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1013431976446263456) (lf 1130488177992351752) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440961) (lf 999917873659576328) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 126450682724376) (lf 999917877283455038) (lf 10805829787)) (node (lf 13624713411) (lf 105558888153140) (lf 13624713411) (lf 13624713411)) (node (lf 892973) (lf 1130500273828397082) (lf 892973) (lf 892973)) (node (lf 3408241) (lf 7969903243938975268876) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9739988966106397196292) (lf 94560953106439) (lf 7969786155846221561878) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 837755298369716252) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 8265006138411358617658) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3129462) (lf 138004682817606) (lf 3129462) (lf 3129462))) (node (node (lf 3288604689) (lf 102263909990454) (lf 1044953871543894048) (lf 3288604689)) (node (lf 16040452263) (lf 102261695397928) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1008918473831350348) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 7969714090555602108424) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 123152416636939) (lf 909828291207708714) (lf 50031738724379)) (node (lf 4362592315) (lf 8412580083304722071596) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 1130485979237498892) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195211) (lf 7969660049559096819724) (lf 3195211) (lf 3195211))) (node (node (lf 87045020344130017658339344) (lf 1008908577555300376) (lf 15973810398) (lf 87045020344130017658339344)) (node (lf 13758931077) (lf 7114244148) (lf 13758931077) (lf 13758931077)) (node (lf 202317387923504) (lf 138001058627616) (lf 202317387923504) (lf 202317387923504)) (node (lf 3506553) (lf 999881590580625428) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 6125039689778361270292) (lf 286725)) (node (lf 87046201075363972785569808) (lf 105559156588568) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840311429) (lf 7114276916) (lf 125907840311429) (lf 125907840311429)) (node (lf 958515) (lf 1130522264463933472) (lf 958515) (lf 958515))) (node (node (lf 106507) (lf 3624206343) (lf 936849887629803542) (lf 106507)) (node (lf 1333091880732508168) (lf 7527136358968959959068) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 112713566560397) (lf 918836584605384762) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018049) (lf 138003609157712) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456909) (lf 123154362794038) (lf 7010510435711887654948) (lf 11879456909)) (node (lf 3288719401) (lf 1008911876090232872) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248956297240) (lf 1035940071595622476) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3211559) (lf 828752500516749320) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 1117018059967332363) (lf 999913477894701098) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 918828888023990316) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132901) (lf 1130496974353940492) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178833) (lf 6272568601973985820684) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 9328459800) (lf 7453250299084138692628) (lf 1204359)) (node (lf 2886000675) (lf 126450683035672) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 1008908577555300406) (lf 15638143175) (lf 15638143175)) (node (lf 1859763) (lf 1130511269750145062) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 136348502523944) (lf 7969930271034297679894) (lf 112710479126669)) (node (lf 26941055131685) (lf 1116978477548650524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 9150593969139103825978) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 7674476113383164837896) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 1035930178205564986) (lf 936849888569327652) (lf 10403111059)) (node (lf 3691421747) (lf 136347495612456) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 1117019159478976598) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 7453250292487068925960) (lf 3522861) (lf 3522861))) (node (node (lf 51129505521685) (lf 94560953106456) (lf 130856783314992) (lf 51129505521685)) (node (lf 1441187619047604256) (lf 8412724198492798189612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608413863) (lf 138001058529300) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 6051252709085342334988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 123151744958475) (lf 7453178242589612261398) (lf 2483134469)) (node (lf 29140078370853) (lf 864776894657396764) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766020744) (lf 1026932871938015286) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7986667575) (lf 1130507971886301232) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 1116987274916986924) (lf 828755800259641370) (lf 385055)) (node (lf 130303739125901) (lf 1026915279751708712) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 1035933474257289280) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260687) (lf 999880490263674888) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 1008918473160097803) (lf 7305703377987562766374) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 837764092583641132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401054597152) (lf 9150621011627589025888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 1044939576281907208) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228692) (lf 94563771711512) (lf 936859785516154954) (lf 846764701413228692)) (node (lf 9445602264933595545776) (lf 7113982004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1630362445917470794) (lf 1130512368188047382) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3408231) (lf 7969786150348663422988) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 85767678558219) (lf 7969732112650693017622) (lf 188423)) (node (lf 56628540153895) (lf 1026906483658752028) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1035951066443415606) (lf 1679437) (lf 1679437)) (node (lf 1153058409375531192) (lf 138003609010238) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1695903) (lf 123151745187851) (lf 7453250305681208459296) (lf 1695903)) (node (lf 3154468903) (lf 112155286749224) (lf 3154468903) (lf 3154468903)) (node (lf 14564237461) (lf 1026932871938097228) (lf 14564237461) (lf 14564237461)) (node (lf 3195163) (lf 828747002958528520) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 125353386082394) (lf 999907980068044838) (lf 48930482233367)) (node (lf 9224227824150619963546) (lf 1116987273641377836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 5682263784414951669772) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 112155286749208) (lf 999913479773749318) (lf 12819095707)) (node (lf 15235375299) (lf 1116998268757737524) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 1130514567479771162) (lf 15906676909) (lf 15906676909)) (node (lf 3359091) (lf 130856783020044) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 7010501419716539875348) (lf 155659)) (node (lf 106113677893777) (lf 1116998268757737496) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 123152416636980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 1130496975964553252) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 102263909990440) (lf 130854232965142) (lf 1155211)) (node (lf 58827831894059) (lf 8265060165114212745244) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 9150503897146556252218) (lf 130306155323533) (lf 130306155323533)) (node (lf 3187075) (lf 15973728373) (lf 3187075) (lf 3187075))) (node (node (lf 14026940553) (lf 9060565046) (lf 1044926384021225508) (lf 14026940553)) (node (lf 35737416572945) (lf 112155958018088) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711950553) (lf 125351037190230) (lf 16711950553) (lf 16711950553)) (node (lf 3408169) (lf 7969732104954111623176) (lf 3408169) (lf 3408169))) (node (node (lf 102814874558611) (lf 136348502524010) (lf 936849889374634032) (lf 102814874558611)) (node (lf 106115691405487) (lf 9150503889449974857772) (lf 106115691405487) (lf 106115691405487)) (node (lf 1062977070778040484) (lf 1130512367516958732) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359063) (lf 7453160222693544607756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 9328558104) (lf 936849887495585812) (lf 1335435)) (node (lf 12013838499) (lf 1035951066443415576) (lf 12013838499) (lf 12013838499)) (node (lf 15638077637) (lf 1116994970222805046) (lf 15638077637) (lf 15638077637)) (node (lf 958565) (lf 138003608813606) (lf 958565) (lf 958565))) (node (node (lf 112711552835717) (lf 94567328563244) (lf 1071975468637028374) (lf 112711552835717)) (node (lf 59926403964941) (lf 1026906484061798428) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 1035930175990972474) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 5534689829625983565832) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 1116994970222805003) (lf 7969849213937586257956) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 7114276904) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 123152416637018) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260721) (lf 7305703361494888349704) (lf 3260721) (lf 3260721))) (node (node (lf 10478164982626875818004) (lf 105557411561496) (lf 909831590682116158) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 8486529189186280128556) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394310) (lf 1130514567077117972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375457) (lf 7969732107153134878732) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 9060565016) (lf 6051252714582900473878) (lf 9463472261)) (node (lf 55528894341157) (lf 1008892084880736284) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 6040502326) (lf 58829174317131) (lf 58829174317131)) (node (lf 1693419988264583256) (lf 138003608895536) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 102263909990452) (lf 999903581216161818) (lf 1187979)) (node (lf 103915460010125) (lf 3624304680) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1026926274868363328) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195157) (lf 6124994647185017716744) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 1117004867103031372) (lf 1071953479477887014) (lf 84023517438318590189256710)) (node (lf 2031801) (lf 94564040212524) (lf 2031801) (lf 2031801)) (node (lf 141302345490641) (lf 1117018059967381604) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 7969885227341442498568) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 94565113888792) (lf 130855843856464) (lf 1302559)) (node (lf 9445602263833815416992) (lf 102260353220660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 138003608682518) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 882806691430170636) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 7969741119849947774998) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 85767678771228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 125351439925302) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105595) (lf 1130517868833275972) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 126453166161972) (lf 936849888300892192) (lf 1140957193)) (node (lf 11879702695) (lf 125351036895272) (lf 11879702695) (lf 11879702695)) (node (lf 14094467220) (lf 1008918473160212556) (lf 14094467220) (lf 14094467220)) (node (lf 3375389) (lf 7969687068957837836296) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 7114276875) (lf 999917875672842278) (lf 48929945329673)) (node (lf 12685107357) (lf 8264979109117012951084) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 1130514566271811592) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 6272559594774731063308) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 125351036895256) (lf 130856783528010) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 1026932871938015284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040902830) (lf 138003608715290) (lf 16040902830) (lf 16040902830)) (node (lf 3539315) (lf 6124994653782087483412) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 6494001592850987663380) (lf 548899)) (node (lf 864779649745649808) (lf 6040502296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 1117018059967332404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 1130517866685792292) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 9060401192) (lf 7453367393773962166294) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1026906483659030556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697804) (lf 102261695627322) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3285391) (lf 5682227753418909384712) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 136347495350283) (lf 828759099465662500) (lf 1204243)) (node (lf 106114751766673) (lf 1035940071326973992) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558296054712647754) (lf 1026943867054456918) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3195179) (lf 6494001586253917896712) (lf 3195179) (lf 3195179))) (node (node (lf 837755303000948874) (lf 774704900767711256) (lf 130854233178160) (lf 837755303000948874)) (node (lf 105565935583390) (lf 1035922479141011500) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892455) (lf 138004682342412) (lf 1892455) (lf 1892455)) (node (lf 3539287) (lf 1044917586317459468) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597603) (lf 102263909990424) (lf 999907978860085268) (lf 1597603)) (node (lf 15235080355) (lf 125351439925272) (lf 15235080355) (lf 15235080355)) (node (lf 15637979273) (lf 1008911876090232886) (lf 15637979273) (lf 15637979273)) (node (lf 8121147495) (lf 1130507971483648042) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 864785690750451723) (lf 6051252716781923729434) (lf 7527046280383705464964)) (node (lf 11068532859376786292748) (lf 94561490010152) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 918839883140268096) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 6124985639985762959368) (lf 3195149) (lf 3195149))) (node (node (lf 29138736029701) (lf 1008911876090232843) (lf 999907979933827108) (lf 29138736029701)) (node (lf 1387172460461703188) (lf 1117015860944044072) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966964382) (lf 1117018059967332442) (lf 14966964382) (lf 14966964382)) (node (lf 3424565) (lf 855785093397463048) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397517) (lf 123151745089560) (lf 130854635896894) (lf 88521223397517)) (node (lf 141300197744801) (lf 1116987273641803820) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 1130488178931875862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 999890386136907788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 85764591550475) (lf 7674566193072293806102) (lf 10000375941)) (node (lf 125905692565637) (lf 1116978477548240924) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 7114244150) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905775456441) (lf 138002266783818) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695889) (lf 112159514787892) (lf 6493992592248802672672) (lf 1695889)) (node (lf 8707655931444491223180) (lf 6040223784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 8486511185782886891584) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 7010438362724686807048) (lf 3162391) (lf 3162391))) (node (node (lf 86871553228934) (lf 126452897726550) (lf 909828290939273254) (lf 86871553228934)) (node (lf 34638576050203) (lf 94565113954348) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622460577) (lf 1130480481410842632) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 7969903241739952013320) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 6040223768) (lf 15973728440) (lf 2080595991)) (node (lf 5033746499) (lf 1035930175722176564) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 1130494776270176282) (lf 7315742765) (lf 7315742765)) (node (lf 3539307) (lf 7453340366678639755276) (lf 3539307) (lf 3539307)))) (node (node (node (lf 22541666164741) (lf 85771235967004) (lf 828755799991205910) (lf 22541666164741)) (node (lf 126455515504774) (lf 85769020948508) (lf 126455515504774) (lf 126455515504774)) (node (lf 51132727140365) (lf 136347495776310) (lf 51132727140365) (lf 51132727140365)) (node (lf 2105533) (lf 1130517868967493702) (lf 2105533) (lf 2105533))) (node (node (lf 2214731785) (lf 136347495333899) (lf 1044939577892519968) (lf 2214731785)) (node (lf 12819226795) (lf 864793387331960872) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 1117004865827717196) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178785) (lf 828750301493461000) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 136348770959450) (lf 130857454321702) (lf 1269787)) (node (lf 1564735) (lf 864785692227010604) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 138004279656456) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7231790286609372577804) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 864793387331960856) (lf 127558248759384) (lf 53328528777241)) (node (lf 15369543875) (lf 123151745466420) (lf 15369543875) (lf 15369543875)) (node (lf 131407076245678) (lf 1130494776672829472) (lf 131407076245678) (lf 131407076245678)) (node (lf 3424633) (lf 7010438369321756573716) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 7674593213570546450452) (lf 1204357)) (node (lf 1008911880453062800) (lf 7114244120) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277897) (lf 864793387331960886) (lf 13356277897) (lf 13356277897)) (node (lf 2056419) (lf 1130500274633703462) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 123154631229480) (lf 1044943975268007958) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 1008892084881145884) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 102261695660090) (lf 5436465227) (lf 5436465227)) (node (lf 3449251) (lf 6272523563778688778248) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 102263641817146) (lf 7969786163542802956324) (lf 10134659219)) (node (lf 864788446912544912) (lf 123151745466408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558295504352788506) (lf 1035953265466703958) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 7969741112153366380552) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 85767946993688) (lf 999910179762421808) (lf 18143888236557)) (node (lf 1581121) (lf 1026915279752085548) (lf 1581121) (lf 1581121)) (node (lf 1612353544697692198) (lf 1130493676355878932) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3342681) (lf 828747003226963980) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409359877) (lf 9060401176) (lf 6051225692985136201750) (lf 1409359877)) (node (lf 1351717) (lf 136347495776280) (lf 1351717) (lf 1351717)) (node (lf 15638143113) (lf 1116998268757737526) (lf 15638143113) (lf 15638143113)) (node (lf 974935) (lf 1130517867088445482) (lf 974935) (lf 974935))) (node (node (lf 253969) (lf 1008900880973791243) (lf 828752501724708890) (lf 253969)) (node (lf 97318390292621) (lf 918828887084204072) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 9150503900445091135552) (lf 6510223439) (lf 6510223439)) (node (lf 3326221) (lf 7010429355525432049672) (lf 3326221) (lf 3326221))) (node (node (lf 10537312403) (lf 1116998269764829248) (lf 130856783216676) (lf 10537312403)) (node (lf 34638307581975) (lf 126450951569448) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 8486529217773582450784) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 127555697967112) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638229) (lf 136347495235608) (lf 936857586492899398) (lf 103914654638229)) (node (lf 106115288670369) (lf 6040240180) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712016101) (lf 1130496975025029142) (lf 16712016101) (lf 16712016101)) (node (lf 3457381) (lf 7969759128750899150860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 6125057705276382412822) (lf 13221666949)) (node (lf 125355399856260) (lf 774704904928591900) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 126450683035702) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058410315186392) (lf 1130512370872401982) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1302663) (lf 9060433972) (lf 6494001599448057430048) (lf 1302663)) (node (lf 1433647) (lf 7113965608) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 9150620994035402981440) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 1044917586049024008) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 136347495612427) (lf 127555698212902) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 1008900880973873196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564909216) (lf 1130491476527284232) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473729) (lf 1044953869933281288) (lf 3473729) (lf 3473729))) (node (node (lf 10805829783) (lf 7113965592) (lf 130857454518334) (lf 10805829783)) (node (lf 13624729795) (lf 105559156588596) (lf 13624729795) (lf 13624729795)) (node (lf 7315693645) (lf 138001058578458) (lf 7315693645) (lf 7315693645)) (node (lf 3441009) (lf 999910177346502668) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740061023700435124228) (lf 94567060045864) (lf 999895884366217238) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 837755298638151708) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 8412580091001303466042) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 25636552766) (lf 1130517869235929162) (lf 25636552766) (lf 25636552766))) (node (node (lf 5436088337) (lf 105562176487478) (lf 127558248300576) (lf 5436088337)) (node (lf 16040583343) (lf 1116994970222805032) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 9150593979034708475980) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293473) (lf 1044923083607244808) (lf 3293473) (lf 3293473))) (node (node (lf 50031738740763) (lf 123154631311456) (lf 972878685991010346) (lf 50031738740763)) (node (lf 4362592311) (lf 8486367059599694495788) (lf 4362592311) (lf 4362592311)) (node (lf 13134604253569890156580) (lf 1130488178260787212) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244363) (lf 999880490532110348) (lf 3244363) (lf 3244363))) (node (node (lf 87046200935750735069642768) (lf 1026922976333217816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1876165) (lf 136347495612468) (lf 1876165) (lf 1876165)) (node (lf 202317387923504) (lf 1130507970812559392) (lf 202317387923504) (lf 202317387923504)) (node (lf 3539321) (lf 6051225691885624573972) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p34897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1341ea80188d1f19a41d7839484c705e470d86211c66098c13e8d791d2616c621b843f09d1098e0bc828f0ce619c43348263039e4b7c705930505aa0bdc1ce42638cd2098c72982f10e89098e0bc8e332626023c14782a50ce619c4334830305aa0bdc151803325d237cc04485b104c603f470592fb1cb516c633482f72626023c1518029258e12742d880ea84c70b8c034866925aa0e7c1ca41798b6219a40bc82fb073905e6131819b258e396c0bc8e0b0762085a0bcd313051e0b2472993171af203e41618e451c66089c034931504c6066c9808df300b24b1c04780b505c2022c152866925be0e541cf831325a21ca4745868f091a120c34687151ce63a14148804307aa05e400c5317a62601649639242a62b4c4c14782c91ca6016496392c31c6609fc98a52f583ae0532965c1b72601098e13192cb01c24bd498b8d78a5eb4c4c14792cb05f638cc07082c91ca619a41ca839f25e94c5e9898059258e020a98ad2431af14bae17886690b624bac1cc5313851e4c4c1788669262a16c41cc5315851e4bac989c6730ce219a416c82dd01260bdc987531185ba4c3e11682a2a61b12bc29b530b90021dc2984c6e7260f200c361530583c219a417883b507310a3e1478e5aa6071bdc0ff53018cd24bfe0488194a59f4b3c0cf808f1b2d4bf61ce82f1079d0a3e14780e125954bee33481e107620e62147c28f25954be6334839ca5e7040c04152e983ce4aba147c28f25d2391433480d501b6039417d82f11c66394c15382a91c36365c02c80b303360e541cf83b11c164bcc97ad2f502d605946da8dd125ef047c0aa52f584fe03f496f806903fa1bec34ac6950d5a0202979c0831af14bc60a6807b0dae200435452ef8df2484e40186ce851f16c4334839d051e484c17d82f11c66394c13d825b1c354bb640a87e6a5d70ebc72d52e98cd24b8e04992e2a5cb120c230524b812a492a970c69b0e190a3e2d88669051e0e52441c04f010521f640b869790121f3a147ce5b073e2b2c3348abb11064b94722828f10fa220456192e107620ebc7058e5325a203f474592d5093a115434b8e911d0a14cc2678460a5cf1c34066869b0d914b5e33492d6a5cb19a4971c2f7053d4b8696f82639c164b8472d425b84b6008413152e18cd20ec41ca52df839e19a40e881d31be6374496ec09125ad4b6e1138268a5b314dc7485213a576484a96bc12703314b5618980cd0e524b4e40086c0a5a3040418987290d1e1b04066849f09424afa34bc66901fa0c4c39786970dfa3a4429985390406066c96781951be54b3e0cd819d033e36d46cb92cd80ae02ca95fce7d24d23a1295dc66901be03841ce5213a57e4b1c6aa837725960bec1788e331ca64aec9098acca57709fc95d8d78a59719a43a252c9a582386a95dd2bb01054b1e33492c581a603541ce52c380e20bec960c22b04e14afe2df8e928fc317ec350c6a10fc14af627d837725714aee338861f00a601542c952b98c6a19fc908d2110c9d4ade33f86a790261a9c402c8050cd94ad60858082a5670ffc27452b18976124a957c669255b02440cc52ab896614da909c63524251d161ce85b183de3a421cbc5bd0b610e561cb80e507291a963528744a5274a4c3a34237846a08dc31552a98a1a4a9e2de865ea54b14a40fb8542a547029c24d52a182fa06ba94fc6350d014a763fa873590121cd294dc3f909d11cde33685450e6e201a926d24d00714a663208680a52f07ec1d2473f902a1cfa39bc8090f611a7e39b83a50d3e1d7294ac813252720543995291866e493e336924f0e6d1fae0a583448dc71fac30a46a38d461b8a12ec05d04b91e8640a87a0a51f084c2b1528d8d3e1d0c1a2478f902a1e3a945c66906ca0d9c196829c8de31bc4944c7f90e6d4a1e01980350ae94a1632384ff2507052c27b52818c3e48c293fc2f5053949f62f28403092549ee28586850cbd49e633e85f924ef204c40a87daa4eb193c2a092738fee1fe43d95271845e08b4930526f86ca4984049822d05ee0a72936c06d24d70434041445d87be1172934c095095a0f7c2325267823e050a932c6850ccd498e0a1803304bd0da6334836d06d149863348368a4bf034c06b852ea4bb0dc433d525b81ae039c10c52598eee495e3ec86daa4ab03740718038a4a71764317858324a319b43de924f8ff2202a926c22f046218aa925c4af08c940ee039865f0c92105a81bc4b701d53ff681d8ffd09e640da924c1e30a5d491e3248664a48b042c921c06d0105087e91e8d748437087c069821aa483143c333523f82220efc190523985e617d222ec095095a11722a7c54f0cf514c604a83dd247114b629880e70a5948f60f18551247712a429952398902129422e52378cda0e8c40388090eb5194e31d85030ca548d62f4862124670dd433d523186e619ea917c52308a61754916c5170cda1e84915c815100948a617c829ea44f175422985caa44b18b4328857d24471fd43ddc8090f75488629185e3056a487e33687250fc6203290ec621243717a433d52198a46114c28e52178a42146290ac4c909a203aa909c6510cfe48463f9920f902a204a906c62d0c721404329520b825a064a904c62d0c76194a903c4dd09be00e2902c5dd061a17fa13cc23305ea09e2901c5212403135c28b44798bb6149c23c51ff84ce0a0a327c62d0c9d) (ReplayFast.packedGroup 6 0x7a49578117012219a40ca819b15fa1d1c4948ddf121e09041c3890d276e07540af814d0dae200437b8201052714e4296424b95fa1d1c4948ddf121e09041c38db302be27ca120c38707124b5c0f98241265219bc33993b719060ddc0f993cf079509066308911121a4b5c048866f0ce64edc6418377079619a46dd8bc70482092c1238b6527a6065495781cd016200d408b82bf1896118c6df8dc90526114438e80190f5a1a629e9d2d726514f46164831ca7970bbc13853c18ca24e2e33687f51012201a963c4030b2536f639c87118fc61c42487c74712520e1c487938a9b6f03346d3d2c700f9243e9e589131bbe1d1c494890f276e320c57e86691b6e366c0ee92af032a00cc1098da7077e36946d9827f0a66368407482709b6f1d1c49493872796243c9db8c8315fa05849e083bf1b7a36dc0ef815a9b7b244c33492d703ba4abc6e08195006609fc1098dbd04e203a42998dcea7974f2c3a38913276e320c3348d5d03ba0654109852d1ae94f2e6ef89290e8e042c9c1c90f0c424e0c041538b9226377c3a38929121e4edc64183770ce619bc33483cb1ba6367496b8db92716357c0868083278f007c02781cd032d4e2e0b089f29bbf1d1c49486691bbe024496b8121032e4abc0da81e9270e39946e78d7502ca3822703ce071b7205c46ad4e0782d2059c6af4deb9b9a381c0b28d72921f0e1c4874ddf92521d1c9db8c8306ee19cc3378a031b6e4e1c6ef8d5d00da0144041810d02160f2a6efc1691bbe37ac6f8865d069d4e1e1c389f29ccb034c06f931a940701bc08f81589253280c7328db71bde07b4334892902b54d76179939a9ccb4b5c5018e6502424abc994c1e91b9d49ce2f98dd09ccb280c96b862109d639941a793c09ccb142c2968dce9aa70bbc9604c97a4e6150a501c669185a280c0a58c968e8f2bf4334874727164e7c6f08e551cca36a4501834902be354c1df8dfe9ccb04849e992ae9aa719a45ec86730cde19c472383cb27a207749658e1305ba091c5b94747a7961d1c11f937b178d1d1e3a38669278e4f2c6a98e6503ce0e7417b8c3d075e2bf4339867105aa2f1c5b286310652091c9ae4e65a79219a49ea839c9aa71d1c9e393cb187a19a44f993c11bbe4e1c0f38dfd073a03a499447479caa4f2c5e38d53273e4f2c57e861f0ce20ca41ad8747102a1ccc3f98335066e08fc1268c6f0b1e4f5c63b865d13e6058c73253d78c6a19429eac1ef1bdd4f3e048866903324f3c0ca53d383d2399a9e7c6730066007c09093cf04b14f4604886730cde19c43348303079607740cc8195259600cc013801f041e096404182d91ad60a8c13f82f51c494f3e16481cca79b205c3d1c8090f454f2e94c881710121d249d153c985fe05e29e3cafd27920cac9e353c995fa2f1c19493c786b61d1c40a8759278b0c441d147f78ff21fda9e1c6c901994e7e6f092d71b892bf63348afd273e0e1c57953c19b864b5c6ef53bf89ee1a049dec7950f6e20729cfc66915fa2c9431f8681102e20243a4939ea70f057c6ef93871b4d4eee3188329066d4ee61518e36a76f0e7c33493b9276d320e3348c8327730e1c1be8c3ca76f0dfc61653b5852e1c643f8870927674cc49d8c5970bd94ebe31f8680a75b0ca419a53a9812219a49d453ab83ce0e729d4c2a1053e00cc07292aea74f077496552d783ca4b5a9d2c0910cd200f401f8d8b1b5204840dd8196a7470cac1c3835aa5f7041497d53a182ca05846ce92cb1af54e7e1ad832915bd4e7617f939b895617ca9ccce59272f12dc2f95395895603aa9c9c2e105c638729c8c4b70a654e3e1eb8018a71b040c99e538b82f24e2c17f866926b14e2e0bc938985fe17ca9c3c12125d14e161158258a59b034c06c92cc9aff4e149c38d7b033a35fa9c3c1a5033e366a9c2cd9d1ba606846c0537b8c624dea9c1c05509dd4e0603781eb02a94dfe07385f2a6fb12742f9537b86524d7238ac8010e294de60f78536a6ef1fc438453759b7e368c6b2937382c205329b8c0f901e6355a9b7c27b04fe35829b6c1eb26cd4dae37d93698fe21ab29b3c06f02b54d966b792691ad94d56034827f26a94d8e03380cd262e054a9b0c5371c5d4d7e08080cca6bb0cd4949835aa6b720543a3535981ce0e729abc0fd01f2357a994cddf265239629aac03f00f54ca69949300a6a719a40f0839ca6a3200c35b522b8c2a19b491587e6a69f18b4353929ea69b483c3dc534b9cee4aac74352ed8c2a4bb43dc534982124d1e02c80b2a68b200c38b534384260f3a9a0c1d1033e0334050933f8d82200435a533d811e013c05952e58ce6013c02881ca8d971294972469d8ef6033434e86caa6771b1406653398fe21dd299bc2c3053d4cd6034806b1c514cce11082a2a663089c13552e5811e4b92997c1bd042d4cb601982a2a6574b2c6fd5329842614ca96bc09125ad4c9e9348e78a64b48f47205323823a1cc2990c07b000a053298fc09f06261adc98ec8030e554c6e02880828e631cc406653198fe21b6298bc6d90fe21b12398c6c724ae053234dc69b0e614c56044808b1bb54c4e08080f91ae14bee04781bd25994bae40086d6a5bf01c404152d3819a4b1e96986a88e8b0bec375c07104e10a3e3ec86ea82f319cc3388669051e4c4c047817904c60bec97582d504660a8a394c225011612342418e731d0a)) (q (ReplayFast.packedGroup 6 0x9b60e7816501ee0bac978827d03e6039c07280650ce619bc9ee86d90fe209b43a883cb071a17cc1ab838880f7092c0f98145281607c41bd816501ee073c07280651bae389408e93dd2632366c36c8d85033606743f88da10ea24b3403d8e1d05d239761ab838c84970dec1258e5ca7d7039c9e8c0e50be501ee152806527da0b0c70f8e0d05ca0a04020831300f64ee69b4872ca633502c6eb808906f6059407b81cf01ca0364334819f03fa384437e83570fb2387435d829f054a00f404f4e5d81ce03942f98e329c230474044930f0305092e0f9940b02ca03dc0e780650ce619bc19f8e110336072412581fd07961bec3f886ad00fa034c072804127a2384a708d40b067e378404493b901ee05140e780d301b201949f58e63282600ec01e80410086362c7098e5d016602d412082a5090e4c64730827f05c6127c96a437b82ca03dc0a2940b039e034c06c80650cd20e7c1bd83951c220cfc6f0808904964ee49f58e63282600ec01e80410086362c7098e5d016a090424393191cc209fc171849f25a60202a09d40b1bc2047404481f3028a07c40b280f701ce0364032866f00fa1aa4400868d00320f44232852d1cc2158c1ea83d71cba106c72f53eba816378408e808903e605140f8816501ee039c06c8065282601f435488010d1a00641e884650a5a398429c93eaa827034c06c803b007a010c6c593931cb94faea058de1011203dc0e7806500fa1aa435688010fe21a3437d801903fe0f549f58e5ca773039406c86690442089c9dc53ef8a9614b29f5c0d301b206740cf8da91b16015c9c9c48d0169092e0b280f7039e066c9c981ff0df61fc4356824aa72707cca058669072a051414981f0849719cc0f9940b0392066c3348395067e37840a2816501ee019403e8081008209fc1259318a61f1b9c40186f9052607fa708c39f0cd20dec1ca837f1c490dee1cf816501ee502c0e780d301ca01941bd826d1bae02249ee86d70db620043ec86b50d521b1c70880cd27263834020807b0502387c711831927de0a949878d84a72703dc06980d900ca4fac03d803b007a361412080b31c3e0b0c9c953eba816375c044839f01ee034c07283051c3e090418c8d85054a00f49874e119c5e07bc71283a127d6387a136d40b039e034c072941104da0c846ee426d839e5044136816501ee01949ee86d70db620043ec86a90e1629dc6c48e11007a09f403d541182ca03dc13f82e325e1503e2cb85f6a61f067c04f43899c8a381c70d426d82ca073c06980e500ca0e249ee86d70db620043ec86a90e1609b413f827d0642384607380e51c22089c173826f0b2e17dc729437b873e07cca05867303920dec1c480890ce607cca0581c900ca05940e7838927ba1b5c40086a90db61f64385826d04fa09fc36c87f10dd204740cd80e50306092c7088e4f051607bc9f2424b81ca4fb41258e191c1e07bc9878e1284db059407b81cf01ce039403292f100f60b8c17380070082384413693ed0b2e17dc722438982ca03dca0581cf01ca0e2497882e305ce37749f68dda8713502c072827f04fa0e246ee4e2780ca01f21bdc67303e6502c0e4819b02ca03dc0e780e701b201946eb8089023a4f7436b86db0db220043ec87f10d521b1c3748183030a0dec7158461090e389c021807c86f702240e78e2f03de38949db837b08aa0332a06c2e905c2391aa05c1e92813039c07285f31d21501e07380e5094639e474885ad8b5a17da964c0e501be4b22a02c5ad280239eaa01c59704e5500607380e50b4a17da999c27f1c9d4c8607280d90cd24b6c13493331bf14bc603286b10f5a1c341348013000e4bc2358c0650d621b7499053ff8cd20df461253fd9bf2381c6fa53199c8e0cfc6e0530f823a075c0458357067e060c9ee93190dd14c1e00c80cd260e1a42364c6c905221c763d6871c9c2319a47088e3501264c3a9fdc11f27ed4fd69fa8df29c0f08b470353f985da17ca0acc06f02b14fde03781ed02ad4fd61ab8e44a7e301bc08f93f08ed71fc43b55381823e4e029f9c06f27e3077c0ab477b8eae1dea9f7c2df020e4fb470e82e91c4a0ebc19053ed811e19a415f829ea7d7127471993e985e617ca99fd33f01994f9e36180cca6130d5c066930903054f9671a83571c8d4f8e04982009c0f19a404982bd054137ae7038deaa7c30d5c0c14d9f80ca03bc9f04d7b807a00fc6cf8d7b048236929f0c09f00fa4f7e9b486b8a7bb04740a653db86ae0a429ecc52127af135c28c4d3380e2354a680cd3308a634029eac5f31ca529de0728a76a7a7022c14853cf8c5a4f5a9d0d2af024207329c3c30907514e0e1be83a2a68f18b49eb88138fe6205440993298c6a19f2935c6730ce219a416e82db05da0a8a100c6690401377e2f98e0a9bab205c3a4c8090e91366e03280f703a607f40a68afda6321bea53bc0d3064124a6036805125692446036805124d5243e32e8352921b044419047478f1a1d5c35f46bd8e3a11463d686bc87133754125c10705920c62120c08f020e0b249a3420184660bd415141958e8e24a41c3866f0ce61d1c9db8c8306ee243c0f983cb032a377c0e38a771afe041c6cd8929270e4e0c0b58d5c832b19bc3398747276e320c1bb890f03e60f2c6ef892915fa19a40488241049607a40ca81cd012e041c100938727064e846ac42018496) (q (ReplayFast.packedGroup 6 0x4fac9a980cd0d8a1fc43ba80e501be09dc2cb83408daf4fac9fe407da81601ec9f193152642073c03293eb26a6033436287f10db21b0440086f700fa1b5c7088df88daf01f4a05807b27c64c5499081cf00ca4fac9a980cd0d86200c38b86e708ae034c07283570306004c14882a5063901f6a05807b27c64c5499081cf00ca4fac9a980cd0d86200c38b86e701a6039406f80d903361b5c03e8d7f1af60d5ca0a81890026046c1488dab054a016c0594d7b9bf206746d1407d8dae502c03d93e3262a4c840e7806527d64d4c06686c310061b9c03e835703120054a09407d8336090ca05807b27c64c5499081cf00ca4fac9a980cd0d8220043c386a908ae034c06c8e3f1bf2067c6c3824100ae02d470784670082130c0fb807c8daf066ca05807b27c64c5499081cf00ca4fac9a980cd0d86200c38b8457060605f471c8df51b02001c0208d7b1c1e360c36b82909b03090ca05807b27c64c5499081cf00ca4fac9a980cd0d822004354866f27aa15840f68d81283636e46ce941d82c201f2a0dc19d283636626c0c2430cde4f542b081ed0a7201ec9f1940b262a4fac9a99321039e019406686c310061c5c0be8e391bea066c36088010f0e034c06c93272666506c7028d81016a119c261541ba81601ec9f193152642073c03293eb26a6033436088010d52059403e53d58a5a4f52999cdbf1afa36ec9668225266550660328165029d37d60cf8df91bea08941558290a7ab502c0cd837703e238240ce819f1b66047c9938142a727034c06c80b51b294c9e03d93e327d64d4c990940b262a073c07280df00be015ca0a8d8ca5830f742324e3980f6039406f92c08487502c03d93e3262a4c840e7806527d64d4c06686c50fe21b6436088010dee4c9c9fe94191c7a4c646fc93d5048638467088e4084870f5c36188030efa1a4436088010ece1aa49908457281601ec9f1931501a60364032819b033a09046d18e0f00ae01049c980b51c72119c22c83ef00fe05ec1218018a8334fac9fe940b00f64f8c98a9321039e01949a980cd0d86200c38b835728360a441529418a83701ec07280df044209c2a0cc457282f034c072831ca827502c03d93e3262a4c840e7806527d64d4c06686c50fe21dd407280df2825505603280cd0d8a1fc43ba83d32827103ca08c59704ed500e0108272a7ff373c6d98d95023a06840c153fda81637ca9c9c0d301b24e4a708d40b00f64f8c6ed81cf00ca38429eac07b27c637e4a058ddb039e01946c3819f1c8238460f68dbf02ca4f74708837903f94d4e1748e44a64f4fac03d93e301ce03642328e452642502c03d93e3262a073c07280df00ca0ba406686c50fe21dd41e8803700ca500c2075321a7d6102c03d93e32816073c2508e511be639140bc8e911d161b2c73581e303da365c1ab8e0b1ba2067c939c1651c210d06032840f07ae14b41a04457a4e6039c07293d4802f0ba41ab8015002e062422b8296a4e7039c07285f324e6382c0f18e908683039c06c80651d0649a42328e7907a2103a19ec341067a48aa98cc1e31c814b9e9348e82a4e701ec07380e50be605e4337867303e60f2c93993e3281619c43348e6b1be639145b482d5045601ec07280df04e149ce07380e50be639ac185830d0cd22bdc07380e50be6502c03d93e327e9366e0b28d9a9ca339f42518e849bbf1b040664b6987420d5c5b44dd3a81a0b9471b407b81ce03942f9807a987b39442d18e48983f38cc1758e6a80f701ec7484771a64e3a0a385c0cd0db71b0440086a900fd1146973826a84db1dc4400876707d901ee0f6807b01ce0394939407b80f609b498c93210db60cfc3858dd3028a114407380e503c6377a228c377281619a40f88e591c9e0efc1bd8451183d1b6e03d826d26324c8418193eb1d220cfc6e983770ce619bc0f183cb06f61b6c61e4dd3a816374a385d40b1ba609f413f833f05d6073c07380e500ca1c2c6fd93fd044e0d5c1c687510fe21c24137940f1c151c2e13f81e30e1639641df8e4ea643039403d93ff26414c6603d931926a64ffe0f181ef1bfd4d4e072807b26324c823f4c8090fd21852990ce6726a6382298cc39f04da01eca05833f27fe4edc6e986db0e164c62228c08905d6039406c80650cd20d5c0be8e4105460a7c9f68221054a365413480ef007a027c228870ca63319a438dc37d15c51c2e06980e504fe0c8472746db81120cfc1758145039e034c072806500ea078c98c8deb27ba1b6c3ec870b0e364c8413f827d1bf64ff418c93ef844e0d5c999c2a505214c660f180892632380499993ef1c094cce0f181cf01a6039403280fb0942033436287f10e124c8413f83211bf54c660f18089039e01949348e030a5a115422985390a96381407d80cd0d8220043c384c29ba737bc0f18dd28d5b0dfc611469586fe4ffa1bdc669186a0e1c63d426d80f637dc0f18e2e80f70dec03d826d03de38ba136c1ef04da1a5437d87f10d5a4ccc0b2872d81ee0194040469584da07bc99981cf01ee05940fe826d03de502c0328def26321a543965319833607bc0ce819f1c9e36546d982e306261b5e15292cc84db07bc125c68f1cb101ee1bd816501ee502c0e78065049601eca08826d1bc2391c08e93dd1b361b5c0cd819f1002362c354807d04820104709426d80f6092c1bd940b01ce039413685f31be5) (ReplayFast.packedGroup 6 0x1fc43ba86c310061c5c36088010f0e0d5c0bf807b0cd24b0464682930b2e119c229846d280624b414a8537054a035c25b80b71b2d4b9e0bf92c91d0a4b3625b93e8a593383c174808903b2019406686c310061c5c36088010f0e0d5c0bf92c100f60a4c22982970a6e089c25b8e32a58301ec29b9273895212dc74542938526130a707c17f1c1e01ec9864e7180f614da71cc0e90a6d384625485369c1f05fc6c4807b1c1e4aac7284e0f9c8a024c1008e3306ee307c0ec808900ca033436088010d5237d47298df984fe024c03d80650cd201fc01e80410a6e365c70d80e9266d37d636287f10e12391404982011c660ddc60f807b00ca19a41c482ed04fa088c1518269005200cc19f8dbb82aa37426dcc33f25e136ae6d58e751c76127c1218e769b57128c2508e3d048639fa6cec2e505d6387a6c6c0650cd238a471d8e4901260be4151827f044209aa6c4c07b1b05032e71e82430195360e25b85369b03047419f936282ff05fc7484d7d85da4fb26a9c0951aa53556083849a9aa7129408a86d78dae119264fc1791cd51ca60328e331ca639cc13f804300fd1c6601e80a288af035c190417f811201940bf8729012a49a4258844d08ca39e472083dd1ce2010c64f8e870d963654077845705be0bcc17e8e4f1c5e0aa4113827f052201fc9b48718993f022403280fb094217cc16f82f305fa0bfc7278e2f1cce09fc0ec870a8e5305fc04480651d061ca42558c9f05be0bcc17e82ff05f2393c7178e671c8203e4113827f03b2354c22a93b49aa712ac0328692993f4e6c394ce830112019474380fb093e1ca407482df05e60bf417f82f91c9e38bc7338e4104fe089c0ec86928e531ca42f94c8d893e01941eb840e96d3019420747299d063a1c3948e6700f64be2394c4b51cf20f5c06e849f01f6022403281d900fa390417480cd0d8a1fc43ba840f0dd3165c2f7407d80ca19a410082a31c5e08b4175807d1c311b6e07c80ef1b111a4e9d88450830319a404982a300520602227c2a916d1060633986710cd2024c14f82a301d608b4227417f82fe060436d82ff0d26399a36dc07b0cd21a4c1ce8e668daf00ac0754693811219a41ab8e410126080417c844d054638bc7418221045a0bac70c827d00821a4c9cd8e868d27019407d849f08a203342cb86c30bee200c25a8691271e39e222bc4b10be5113e08482dc889b19a404982f9054600dc2588464819701943348e3d1cfe024c10082f901f6032a125c2df0be5090e255817b85f217ca065c2a31c5608b41758e1500fb033413e80410db501ee0bd807b01ee4fac705407b80f6502c07380e500fa032c6f285ad27f9032e03e940b00f64f8c98a81cf01ce039403280cb089a077c0f081e30496090c06686c310061b9c22b85ad1c8237442278e6a88af371c71d8e5f089f04741ab8188889b073c22b81ef03da4fac227844d0dad113e9f5845703da07bc065807d281601ec9f19315039e01943348c8d1aa63744735811d06ae327c0c486e91c164afc3f8819f093e113c3498d971d16321c39492c89aa732349f580e501ce01ec03e845703de092c065940b27c64c540e780d300ca033436188030dce1c5c19e4c8da7d61b5e03d93e31c89115e03d845727d60394073807d02f2092a22bd3eb00f601f412180cb28164f8c98a81cf00ca03340bc86c310061c5c3739315039e115c0c38e4106ae39aa22bc1cf01a6390419ece0b1cd64b3c1ab82a50312004c14840cb819605ee0f19408819701f403d81cf01ce0394a0481ef03da032c19e817b0b5a113673583571ba249cc705417b83da07bc03e940b00f64f8c98a81cf1c02371c0bd8165261d0cf69f18e3b0b5a3912125c24b05d2397c2d68e6a84974f8c71b8e3b0b5a4d4a0bdcdc71c76397c08e93e08197092c9f58e0b00f64f8c03e8e4508ae502c98a80d300ca067c065817b02fa19a495f92cf1b2e127c22a844d054a0b247458c8d052a386c39487190fe21a4a125d40903de01ec9f1824b067a170e9a98e6a867b5024125940b00f64f8c98a81cf00ca033436086c30d8a200440187f10dee1c5c36c86d71c1605ec292817d033607b40f7807d08ae502c03d93e3262a073c032819d033e354c0b2941927ba135c2968539040a355473592bf276e17142e1833c9aa736646be824126651b5e03d93e300fa039406f8e3b04ee169c721424b80fa01ec07380e5280a17da121ce79280e4b9a03ec07d03de01f4125845680fb01f49f58e6a80fb4c849f58457281601ec9f19315039e037c0329353019a1b0c40186e70e2e1b5c03e81df03c60d041218d8103063904009811b023a0a446cc82a51aa64bec6dd82ab1af9360603d93e306ae4c621a0d315068206246bdc11d1b9d0d061ab8e408487066ca05807b27c64c5499081cf00ca4fac9a980cd0dae01f40f181df04861b0c40187170dce115c0be8e41068236049ff8d83054a35ea6c1c0e701a6036433880b30172008c02d84650925360612093fe8683037c07281cf00f6502c9f1931508ae4c849f5935300ca033436b807d03c63904a0a82430d86200c38b80e701b219c46a98341264e4e4c6bd82a5259a363496084969af7502c03d93e3262a0a441128e188683037c072807b08ae4f8c36b807d1aa6034c3398671012e0b6c1a0820d06310d06a05807b27c64c5499081cf00ca)))) (q (q (ReplayFast.packedGroup 6 0x56c17280cd0d86200c38b86e70d822004354826306ae3552131c08102b605742f685970be60be40448065019a1b143f8870900fa36342d18e4282bb01f4044806501d212dc25a93631c52397c175827f019a1b143f887090dd238a403293311b19056e03e80891c8e39240ec84b502f616b471a8e1f1b3a032e1138c3d0bd90206040815d1be902060ae938902ba166c03d8b6902ba01f4044807b00ca032ca0680cd0d821b0c362880110061fc435486e70e2e1dd438482631aaa0d5c712827f08a24b6c03f80810b2e00242fb840d01c2052c0ad8dc484c70224032807d281a033436188030dce0a2c0bf807b0cd24f9448f8189022e04746e040cb80fa098c0658d9d05c63892065c26302ba022403280cd1bf2113417c940f019537e60448e1d04fe4ec4228426380fa391c71a844d05f239b20aec263097201f40ae93e304c605e472985c30112019406686c10d86200440186a90dce1c5c7228d5506ae327a6aac17f011201940c48005002601fc185829084c703a403d8669096e384c074807b0cd20e7425880e900fa02240328dfd096205749f180e900fa02240328e371c6a0b946aa415d82ba098c25cc1d9193d098e03e815d04c612e41458e531c66022403280cd0d86200c37386c110021aa40bf817704fe01fc0028c9f27ea0622131c263183d12e6338867300fa03a406e866909760574722829f054608b416e80370816022403280cd0d8220043548e5325f212e46fc8e32a5f3118c243872882bb03a403d8669096e0574709c39d26c50576074807b0cd20e740ae4dc182ae3702700c35715f1057625880e901ba01f404480650cd238040ae82a3045a39b47128e471c260b8c13f80410e1539b603e808900ca36746aa4e01896203a403e808900ca37f6a068d559bfa03320aec0e900fa022471a8e371c3a0b9413f86e908a101f603d807d05de057424e8e6d1aaa17cc03d8e91255638026aace6d093a0bbc20584a31aaa354c9f48e509aab355473f4e6d893a128424f92bf0b5a355473a415d80fa0bbc0ae85f31be905760ae8d8f24e63a426c7c4b71b1d2da629b936282bb05745b48df580f64b625b4d30f00f92bf657e820482bb05740bc815d0d1e12dc72c415d82ba2da40ec93630966397a5b4c15d16d2397c2598e6696d301f49f192f90b86022403280cd1cda057603e807b16d207640eb815d1b892da697c8c9f00fa4f8c97c85c30112019406686c50fe21dd436188030dce0bbc038817f1bea0d5c0c4801528222da20aec071279600cc0ae52f9896e12d49b192f91cf14d8e0ec8e66a5f312c425b807d27c6022403292f9019a399c982c2e91c814be603e82ef1bfb1ba4065c6c50fe21dd436188030dce32345b480cb1cc10e6603d82f10cd20e641d793051bf94b0617392da80fb01f403d82f125f1380624e807b0a66394473b8461812a132c230407d9c0201f49604e0186823a4403e8d8f89563a1a03ecd8f00fa01ec70085369b1f363c24e84a1093e4fa495f4d8f80fa01ec6c785369ce7024c17680ea9b7702542304d8f80fa12dc60f84b701c602240ec8065019a1b0c40186e702fe01ec6c783570312045c08e8dba9b1f02240ec80651bea03323b8c49f0ee101f603e834088a3019406686c110021aa403f800708a101f6733807d00ca05fc6c7849d0112076460f80cd1cdb39b436188030efa1b9c0ec849d01ae03740bf8089257e37d422c835708ce11a423681871ce6365c0cd805b016939b636188030dce07640bf8089002a06241ab8df49b1f076424e80e901ba022433484b1096a39d471482eb019a1b04361880110061ad437387170efa39b422c8009002e38ec6be829f1b1e0a940514e6d85d6035c06e808908ce11a42368e6d1b1e35f402d8e3b27de02da03ec07d06834fa4748407d9cce128403d9363183e4e3c04481d900ca033436188030dce03a406e817f02ee01f41a0536383b21284044806526c603341758e2ea71f038c0ad5363896203a425086c30d8a200c3f886e70eea032c3748b68819707640bf8089002a0f5c0c4835701950a4e0669317029d05fe0bf807b052614da99bce63247a37fa999c10726654c9e04a8464a5774aec0754293852605fc700c4b7193d1a369558e00852705fc14980f701f603e4990868d264d4cce03882ef01d54c9e9f48e8b247a382a990cdfb247a393298ccd931afa38fa737ce451afa365a346c29301f649cc0bf43d1812a12bc23283dd07a200d4015807b0a6611849f484cb011201ec0328e2d1c9a39bc113827f008601fc35488010d1a006408e81551b950a4e0bf807b261a0a4a6aac09508ca0f7401584610ce20bbc6a98d5501d50a4e0bf807b0526127429b45ad85fa16b2740c07b093a14cc29c81d900ca102c25184a11ca239fc91e854b2736380c74082f305fa05c47258e2b04fe0e8404092e7a6d60812149c29302fe01ec9738536a61f0bbc2f94c3d80ca165c228827f187936060ec80891b014b9e25984b71cf90a5606b80e906390a4e0bf829505264b267428e0f896e166e17e85f2852705fc03d8e3905250a5614a8e0f05d202240ec8065019a1b143f887090d86200c38b8357259238ac725822704fe0a5c14893310bae15ac2e3859b0f9f1f3c40488170cf90a560bf92e705de0a4c9cb8e84852701c470782e90112076403280cd0d8a) (ReplayFast.packedGroup 6 0xf4496b819900660484151877100f2392473a8dc71b5a02340b080cd0d822004354935504e238a203cc15d0cd203a406e807b07a2066401982a30ee2048496b8009096e03b425580e300fa09cc2cb85a500f11dc6a068dd31c6901e603c8e8882ff00fca0e407d8cd203a406e807b02ba0f440cc80330546048408b92d7001212dc07684ab073212740328d9d02fe022c06686c110021aa43b8807d1c9638ac6e4869d1b5d1dc61cc8e2d1b9636c4726869d82c24d5203ec49d02ba367400484b701da12ac1cc80e900f90f4600484b701da12ac1cc84b5093a03a46ee8de71bd23794172807c82bb05741e88c9e8d2b398423284af1ccd0f461e8807b0a6e057474843d187a2038c0ae869506f50f4634e92730d3a03a403d83d11aa63a1a1e8c00901da057460f80e901ba01ec334837b25ae0664019811702420a8c22880f701de0f42228c49d00ca11440bfc49d01d20374032807502fe38746df808d067e033498b937480f303ec24e80e901ba019403c817f1b9236bc394c08b007e05846db469d82ba0dec2e180e30d2b19a406e807b04c5170e33480e901ba01ec0cc80330546048408b92d70b861a360ed8dd08b874d4c07d849d00ca3914228c08b019a1b143f886d91c6601946e88db5067e4dca1e8ce0b2596365a1bdc0091be5090e0048dee82bb002403d86730cd20bcc12182f30be605741e88d8e82bb002425b80ed096a127407180dd26ba0e64179807b00ca19a40ae8de501160ba496b8199019a371c08b81210d8a36b43f881610db205341bd833f1c510f4625b84b11d060f449f18009096e03b424e80e301ba4d741cc82f300f619a42288199006609cc2cb930500f111461e893e3001212dc076849d26ba0e641798ddb05d201f21e8c4b709623a0c00484b701da127406e82f300f619a41e8819900660a8c22882e908c30bac70e4451a6ba0e64179807c87a3002425b80ed093a4d741cc82f31bae0bac03e42439bc202449808199004e048412184b71ccd090e12180ea8733002403d80f701de03ec7028d93259637a21bdc00900f619a46f28263833200cc9e54243820e04440e64201896e39020c4d30b0d510576004807b0cd237940ae8e3a82ff002403d86691bce38f40aed32d033103b60ed8dcf25ae37ba03ec6e900f30194046869d1919002603d800901da03e407d807900fa1b6c726808f1ca60bfc25592ba80fb01e400480f7073101e603e8079193d056e3f280cb8eca1d8c1d440798cd205fc03c800901f203ec07b80cb2642393a065c00901de39bc03ec07d09564fa400480f900f619a40bf80fb02ba01e4723407d801203ec07780f902fe19a47268e63263201e61ab8af9001205fc334807913f50026004817902b6002603e817f0ce619bc33481890012394c12180cb06ae3a4491e83cb1c160e8463d40cb9cd60026065800905fa4df2004c0cb093a01ec00480818a6e399a004c009040202040c4807d02fe01ec339866f0cd20d5c131923d079631ec1d0868c84c719a40bf818906ae0204717827f15f1002610080810312032c24e807b094600247338e6108c214ca004c0cb0946002403e817f06ae098c1e88e8084c70a2c33986710cd23a0c36582d91b2a0aa45b642018312002403d934b019612742cd8009094639fc1e88e868103032c24e859b00fa062403d820101023922125c69506f50806065800900fa128c72583d11c9d062603e817f0312394c12186730cde327c7228e910126080491e8e330796382c13f83a11609090e0048e8a8313032c0c08d891c81060624e817a82bb393471a82f90301032e06581790196056e17f80091b1e17ca065c0cb001201ec74592d909523a42065c00902ba0224032815b00fa032c9f18dd3019a1b0c40187170dce0bf412181891cc612ac2fb85a51cd1062617e800902fe02243348357124606240c380130236066c14882a505520a9c9cd8db11b26385c2cd805d01ae02ca121c2fd27c638fc25585f70b4a390a065c0090196057460f807d00123a2c0448065019a1b0440086a90e5210bc74940cb8012032c0aec1d903a24cdc9b140cb82ba032c03e940d02b605fc04480650cd2033436188030dce1c5c1218e2506ae248c0c481870026066c14882a505520a9c6c293491c19090e36287f10e1212ac032827f2765032e0ad800902fe19a471680cb1cc505760ad815d0956090c1258e3703b237e20aec15b001219a47168e3f1cc60bac04982f9053e0764152845082b701f40048e4d1c9e12a473840098012128424f87711b124afa065c27f1c0100260658179001102069558e4e8013032c00493e30b860224032815b193e076406686c310061c5c37386c110021aa40ae4009923e01ec5b480cb193e098c04980cb183e022403280cd0d822004354808102b64afc719827f00fe022403280cd0d86200c3be86e702fe00ec0048005007a11640c284511b2e119c0cd82a50175098e0658c1f04c6056a48fc0cb010239f42598e9088a30224032817f04fe1a5496a42638112019406686c310061c5c37386c110021aa4065815d82ee39149fa8d5482b701f40408e4902b639c4727415b80fa12cc72740cb8102032c0ad938881970204065859b02b712dc25a8e78819702040ad807b02ba2da4040815b02ba01f404482631c4a05ec17180cb1c6d098e04480650102)) (q (ReplayFast.packedGroup 6 0x33411386c88d2748f4727446581da12ac29b83418cde19cc03e83cb030e12e433986710cd20b647208e4f1c12113c6ca40ed81da360c71740ed80fa03b41a08d8308c91a3624f935e88cb11942e1c04f2489168e08d81828973013c03692f288cb19cc33882d9092e39041ab8d951d0e19a42368b6b0552393a1c4c05324890d0603e80ed1b3a0d046c1810300d207640448e4106ae089c23086c310061b9c38b8291054a4cf41c4819b1af6060a230ce870733127c066810101fe37ea1c4c10300da19cc99e92f7038d0d063398671092e07246c18e4106ae0d02076cd83030d01f603e80ed27d637ca076c38901da0f442158e9287134fac03e43418cd236547048e87033e11b453d415d8cd230b46128453184103b603e80e727d2327c076807d01ce4fa40048d79087a3a4a076c07d01ce4fa4742807d01ce4fa460f815d0682078c0768d7d001219c43348d791c6637449fa833f185a0e6461240ed9ca24cd433884970cd238cc6e88e8b1b2e03b419f846d06ae30821a0c07d01ce0d020aec07d01ce4fa40f68e9081db02247458e6f0712382c23680f5008e4d0203ec0ed07a201f4049866905da0574151445189ae48ba0bfc115095203aa0aec10d02fd03b6334807d01260bb4151800927f2035c076817f1ab903b603e93f9096a035c334809305da0a8c00480ed02fe35aa076c08901da4d7403e809305da19a414f82a51afa381c14593351b5605749f480d70cd2024c176817f05450576004815d1add05fe0148021010505760048d631ae235846ab82eb008e11b407a933f014501f603e80ed097237ca076c15d1bc24b34076415da59a4d8a03ec15d193e0574742817f02ba37cc03e8e910a6e12a41ab866908a21184612445186ae0f4422884619c660cfc6e844518ce219a4616839988a6308414bc493086e3a4a0bfce4502bb05749668dee82bb01f40bf815d00e612d4955935d05e619c40c3810d01d6023c24b8e670cd20d5c47e8923125a246c6e78453067e38aa0aec15d262a4b340c38e67259a4fa49ae8357052e11441cc8e8288a319a41258c2519220efc4fd814b1b850e6633886691b9e38bc73c833f185a308c22984f318423a3421a8492852f4cd43378561052d0cf6717833f1b9d0a5e24e86691b9e38bc7048d8f023a0cfc07f8c27019a1b0c36288030fe21b9c36c818303ee05320c3c0091ae905fe9668e4080fb01f46f992d900fa0f441cc807d1d0a01f498a817f07a23a4495584a902ba327c99a849d01ae0d5c74582971c1603fc06686c310061b9c38b833d030d0a5e1ab9335093a035c0378e331c16089c07f80cd0d86200c373871705220a5c1528453259e060c002811b268236d46cb805725e50f460048d78873301bc1bdc157003e4ad203ec07d27d108060048d5f01fe35c20bfce4500123594086806f05e60804075802d02ad05760ae82e905ce38920aec4611c6d01f625b80d700de00240aa801f010635d203dc7d90da5002600493c90cd201ec1ce800880f30bc41ce4009801201ec33480791bc202440cc80350d2a01e403e8e250103327c7078e6680fb02340048079273e3784334809100f606640908da902c24c040cd815d07a24e9472393550d56200c35b807d03a6399c6ff93372596362c23680a080fb057403c8e4700124e7c6f08669012201ec0cc81211b5205841e893550d52200436082e3011a0194066849d010101e60ae800900f601e403e93e30ee2090c0bf809500f619a41cc837b03320f4401a812108ca12740328e451ba21ca46da4399a5ae0dea121c4b10b3505fe98680ec80fb057403c8d9d00fa025403d866902fe066401a84650b8612942578e8682ff36741bd807d801201ec03284b1089a4c9c01a83dd255e378c6ee8dd71bb6010c07c827f00fe1aa44008705276501e603c837b25ae1a3403c807d27c60dec334809100f60664090815d07a24b5c9a9806502fe37246d78e3d007e05840458243019a127429b8e82848701946d3417f80f201f49f1837b0cd2024403d8199024205741e892d726a60194046817f019a127496c417f9ba21b0440086a900ca05fc6da4117874207f203ec07900120dec03e80ed0d26170c939407d82ba01e460f837b0cd2024403d81990242045c01992d707a201f429b80791d2101f633480e90546114203cc0790b3601e4349807900f614dc03c807d0486024403d86690332009c01a83991c52105c2d18e308733057403c807d0486024496b807b07a219a40cc8027024217cc17c80351b3a1b6c13f83990d3a1ac420b469d9b8e1a746d646b180ca165c998870d1b9e36cc3d6833f02c21ac236dc15d1c9d0e666d1869d1b7d090e03d8537048501f603c859b00f201f496b869302ba0f44334809100f606640908d9d0be60be41cc8e4b1c5637246d7827f0d3b0cfc0b092f08d27002403d853701d90f4603d80f701f24cac36d439987ae128c0468d9d00f6019406686c10d861b1440088030fe21aa4348870907324d84334809100f60664090811725ae01941138019007e36946cc827f067e4b6a1ccc669012201ec0cc812125ae38d46d18dbf0d3a387203ec0790012379c2cd815d0012377403d85370012375c13f85f305f2376c11384a3011a0b9407c806501da1a4a03cc15d001201ec032866901ba038c074849d095612dc25a839901da) (q (ReplayFast.packedGroup 6 0xa7214fc093053d0a8604982a086cb19a41b240b5811e02d2059c08f016502e604780b882af01bc0ab43678cd20d9a1b1c66906c51b6e048920a832702440c94191812206420cbc091032d0026004936484f301c413c46d9801235ca369c0091ae11b3e0048d6c8d9300246b346c780123592362c0091ac51b0e0048d5e8d8300246ad46b780123572358c0091ad51a5635588030d9e04ea349c5e50cf51a3e0b881fe8d1b3b0c0d08ea48b871ce42d6c7e30e49168e2f4837105a9166e10c8417042d12ae0ef936688cb17a416a446185ca03f41d0831286f701bc0ef837a889f4c7438b44178d120f361b8921a878b03542fa43418bd2124a180c1d900d20cfc9ee427180ae050a131c1e30a9a0862125c073082d06660f1853683031eb43aa415d879a19dc1e24083a2ae0cfc842408188aa1a3c00b407d90021b9200bc0831cae005c0418e54802f005c041808103ba01f433480910332009c019827105fa396a03ec01702ee4b5c04181950cde01f433983c7010205740ee92cb0ce20604125849708621262040c0170106020422a421f810e03cc1588047013d020e03e801701220024334808303ba0664013801f256a35bc6b5815d811a077498081b503364b2c96b80091ace356c9b88d571ab20b9403381db008a057404f86b710061b0c346821f1ae1057600482a505524ea46b240838cde19cc03e83cb06910206040844f00da19cc04192f301a60d02040c1211cca4aba03ec07d00e2005c048866901020774131408180fa01c400b8081021a113c041408180fa00246bc8081073101f63348017012201f40ee8199003e009c088800902ba020c6b5415d8cd202440ee8199003e009c08892cb02ee065496b815d01061152125c301049506060c08dc288ab00246b4415d82220efc041824b001219c46b18d6f1ab60cfc229815d1af24d7424b407d802e01f400484551ad501f600b807d08ab49b4227c051012219cc33493c686830734980430188a605720c0c33f1c4505760ae8c30819b0934912407da5ae02440048d631ade357c6ad82eb03aa0cfc6bc808d00d2002433482f326ba35c4100849f019a1b143f8870900fa09bc11082270546359203ec2f30dd1005e03e80171be60bf42f785a51be1005e00b807d00e20c040c083411cb60bf49cc43418216185c337808325ca086c10b83530a1e078c32f843d0ab5060600b8301021601f40c080710ce619bc1e3808300420d04038861f0c2e19bc1a782750b7a197c21485ae86830c0403e8071002e042c041802105fa09c2180c34100f9020617785a50bdd005e00b808100f9005e03e801725923a0a00bc07d06824f8c00b8e4506ae0c0474892df067b034c06b8536802f01f417e939b002d0c06338866900a2013c97280551afe126453f8a8308a629ea00bc07d06020bf40c081d927c61dc498a859b096e390419e84610d861b1440187f10dce1c5c3ba80170bde0c0419e85970b4a113c2078e7a8683061c70783d083030d0403e818107a10d061a0807d05de4e5a227c4a3093e39da1ccc0091aed0d0603e8181030d0cf60358e78860312d42d641818ce603b408682ef27c601c4338831d11060b6a076c05324d901f603e818101da37ca148c093245106066f7807d80fa327c0768e6682ab0be42fb40ed896e4f4429b407d81da3a1403e80ed02aa0c0491e818082bb0df40ae41819b3a07640448e531c663a2c034849f0202033436188030dce1c5c1488009030235e2148c0091af2042c0ec80891c8a4fd41138291054a0aa46cb933d25f6066c2d18db4852f1454289922a8303042c03680930cd20e240418021009e49ac150415581da3a140aa80e501b219bc339807d079603b4334830103da0a5c14f81810586382c152824b1b3a07640448e53074203f464184551c66386c034827b25a90a5e3378673079636747298e0b0496076404483a101fa320c22a8dd100ce033436387d90ea607647198e45067e39720aac0ed1d0a01f407681551ca60c0414b8e0b1b3a38cc1d081d9011214dc03480930cd203a4939829f054a0b0c968827b1c350c060768e90852f38e40c0c0930ce619c43349311053d055603e80ed1b3a076404483011ca60d041e8806d02aa023c08180eb095212cc99a8e4506ae3a2c34686c310061c5c0c082271c650606081804f011e19c414882a5052e02da0aac07d01da19bc33983cb1ca619c433482d91c8a113c1a08e1100fa03b47298e45044e01a46ce81d90112055440186c307323a2a0aac35701121c5c14882a91b2d03b60aa80ed05f24dfa0aac6710ce601f4076809305f219a414f82a3045a0b740aa81050052008407584b725e6061a0aac0ed0cd20be404982a3045a0a7c152807d1b3a076404481551c56392c70a8e0300d209ec1d080fd03024b520aac07d01da0be49bf86710ce6024c17c8669053e0a8c11682dd044200cc01482a51b3a076404480090302055425b80eb020611946b341559b3a07640448e4f08ca040c07584ab096a4cd4717808903b2367423086c50fe21c240aa833d1c3209ec13444658012358c6af935726de01a41d092d481db4fac076444f9bee113c6c240ed81da360c74140ed80fa03b4232923d264a1a4c34a85c30d3b48f40c3469586ae01f46ce81d9011219cc338866905b2365415480f316da22c45b984551c5e) (ReplayFast.packedGroup 6 0x1ca28d7c7290f3a15ea8bfc01d005e097a461c5d10bba230a87cd28d10313b0e39e8ec2a19f175c48950cd86524a42825c03d1c4e4f7c38c503981260244866917f06ae46ca81bc6e310313fe635087289d871ffc3284e9380b602da748c5d7051a20149ad8358847308e411d862a9d1719dc337832d0c5608ec9304e89a40613f4743c7a30f62150a742c08b05c24f0a741cdfd06ea02d2740c53501a6134a73fc11509a539f608e82929cf3015c73c4e7ba3da14fc87c4e79820e0afc05b419183ce0d840c84e778c7a19fa73ac1e101d51216242867a9ce30444737c1e301d539b6176831c9cd7176470c4e698ad24892733c5831cc7488c3284e618ad2160272fc30d246d39762fd8e5b8d421fea72bc5670ad631ba72acf7d02d23d92729d3cd0a3139463428e4f8692198a726c03d08da028235ec2a9013e1af49e94e4b83ae04740c14e498f6a1d52723c04b0275391604982f701d5390e08c811d1ecd0a4e03382929c7f01842c4825e9c77089415593d2889f0b84189844f27a538e62c985e50bce02ea71bc1e5024e055a71ac1e706c20bdc1c94e338b9238c61bb828b06c538be3d4881d0f4e1eb42e38e2d8c1219f2715c2cd0647041c05b431b8646035418d475da5121d72714c2d505b20e240db82cf0d6e1b1c1ab86b09c3f02c40e64e1b9c360f3a70ed20f0cf9386e0bf85629c33159c2be4e178b3e38563be87b89c271ed440e4e0f8d0e19ea706c1210321382e1fc84f09c1317644024e078c4a1632702c2f70735380e2bd87b70fa1380631887289bff1ca435085fe9bfb042405b4dfb83e6157a6fcc5210a8537de3fa93ce8b9717442e5435d86fa0d726fac3ff09e137c6344855a9bdf0c9c1bf83449bd31ca43d685cc9bcb1d2c94493ba9bc7084c1e44de186ee0d926efc78d0f0137763d885409baf0fac27447898ed21e226e9c4c10bb611ea6e8c14109dd372e2b8856f007136b62948dac9b930c3415b4dc786da19ea6e2c5092565370e3d687289b834d6c1af4dbf86d619ea6dbc32906bd36d6116829c9b5f02340438dae9b5302340458da89b671fdc3e84db1a716193a6d7c4c108f536b6044808703f206c26d5d3d90f4a1fdc3274da98ad217326d3c2f706c24eaa6d2c05b0169368e6dd932707ba126a6cfc05d04bd36766cf81d71b39367e86781db03b2412a6cec1d9212936669a887729b2f069404f4d95809e02d26c9c5e90931356e04f8d5b03fd363e07a804908ea028a6c6c0d3063916ae08a831c8b5300d40918125049616a42d5862a9b17362c0b0816f2145362e7fc816920710f8e1f183e10c55362604582e92611361602d84f08107020c8d743bd87860ef433d42d7859a0b5a6c0c6e30f4a145a6bfc2f102220ed418c4d7b822a0c826bcc7c51aef00cc0a14d75877219ea6b9c03d08ea389c6b8d3df014135be00f92429adb14843924d6b85e60c626b4c2f30639359e2b385809acb0ed4178890c9ac70bc41904d61872203aa0bfc2f103de05fa6abc1ef1aad357e29f84c29abb0f4c2064d5ba6a21be26acc4b30495355e17f90369aab0ca41ac4d5388ea0282648c1a10275323619a87350eb60e8a641c53f03fd0b3e16882cf0cf530f69ad8804983f1da423383ee96e71da41f84b6d8eca4c0a5b5d27104b12da60cd814295070bfc2fa491f8f2a07fa458c3db0495220e33d85e504b5205634c87329023014c921440f87a6103a253c4a704950b5e24780b685a70b5c33c82d2901f17643a9480b87f61794940858c8f2b202c37d47178f2a1c5a34ac6951c4d0ece1d98394901b1ae4405c6d10275202633688078ec60e92401c3430e7e1cca400c05124851fe63aa87b50a811fc6171827b0fd91fbe08f8e6502ad1fb6079804705621f8a3f3c7850ea91f960b287088fc7021c98f47d981164f6a3e9c2eb1b011f360438d9e8f97017493147c98cd249ba38cc0870e311f1602e825880ff019403f457f8c5e15fa2c0c62f0b01060e044818284d301a413440a3810e028a0c2c089030910460358410881f01ac207409f810e027a206c06b081909be034826e84d701a4135415380ce054a0a7c067029d05460338150829b019c0a64459811a1162050c087014111e62608478867318c419c43378c620cda19dc63106750cd631883348ca318b432846558c5a19522c1c62f0b0515ee317857a8afb18bc2be47bf80de4c6a371c7f90dc51ef63fc87c88f271fe43c947438ff21d0a3dbc7f90f791d4e40487528e432024390479b8fe21e6a368c7f10da11d964008dde8ec71d943b1474f8eca1d3a39ec7650e791c9e3b287268e271d9438946f58eca1bd23dac7b70f691ea63db87a88f2b1edc3ca47858f6e1e12379c7b70de51eb63f187d28f3f1f8c3e547838fc61e0a3cec7e30f7d1a6640a86988f1b20543e6477d902a1f123abc7570f3d1dd63ab878c8edf1d5c3b747718fb21e7237ec7d90df91a4640186908ed3200c3b4470390061c0a336c8110cd91d56407866c8ea7201c3364729901a19b2392c80b0cd918563f786148e2f1fb430a46998fce185200cc69900311a4634880188e1b01a49604709823a019c97a470580e24f2a374c63127591b9e32492a88dcb024c93f40bb811e02ea05bc08f016d117e04a845e88c70254231427580e209d2139c07104e509de03882768547024c151429d8126))))) (q (q (q (ReplayFast.packedGroup 6 0x17de02d80ba8be318c444c40dd8f6e1f7a04cc72525120cd2042c085013224c447e863b0ca2037431688b511de4e2a157c3ff0889037606e892510e22194292892281bb14844914099810a23f41a28687055e02642fb86610b7a249c45a80dd01b6033c447831d0616099c2f8914e8bef037406d86490a5a17dc8eb439d8f1e13da04cc50b068a1a1c48e88fd2452037406d86630c9217dc847814b106d02161a2809910561a24042850b0cc6037406d80d90c9217dc1ce8387236d02164158099010a25dc46385dd10e221ec195817d0a4a22144c948338b761632417c82f1f2211a47c6482f88da11c484c482b81320d1406e80db01b20e7429a838723690abe06d802f0dd5026604c8905121622bc867808f01221484157886306e6072448181f31066232c27f86310a8b39242a142af82fa242c29088af219e037406c80910a5e240c9ec87a91bda1d5204cc345120a21c4431817d0a8a22ba042c3451056021404c82af10c624140be854581260244863828d12250abe91483451056021404c863b0a8a210c15785dd11c60254047884d128a12641f58403105e25aa426c62d0cda1cf447693ba855f18b406d808f012600bc048852502fa0cac8638f9f20860abc336874f06b60cfc37590c2908720ac0429229068a02642a2832b0c5a023c00e80910b9e210c292817d0cda30f47cf90430e9e0aac1ad90bf067e4e148614843868a20ac04280990a8a25944218509109a40e42808950909b0ddc4a8926f0fe648322a2c86d0c760d142a2862d012a024c0488877051a1944863917d0fea144c3a9482f849e399a410c4cb0ac50e16907867e813321c4485832b10e20dcc0478091039604c447493bb0e664d6c4bf828d070e0d62042c82b010a0e1404c4653849e1ba21c2c62d070a21b441085210ca61fd43a985458bae21da1c2c62d011e02441b981cb02620e1429085450cda1d4c39e87f50ca64eec4174545812a023c2e785e3217621621c2c62d1086238c8628652813314e4431837310990216415862d0a52021486788050f4224140be93d9120502169148345105618ec294862d012a023c0428093012217743aa87530f6a1fd4329864f09fa256c1958529051a3a4486390771f7645f41c283830132067c73e849f0a8920ae4578345245222ec048882b115a21740be9043029622e2456c62d011e02441b98871039623040988653115a43163fa8735277542ee1fc8498a0830cdc81fc73d0ffe193a7f8c5cf0cf52516295852512893c262f3867a9c53142427449718f3a1ce24a6c327125b04d419b48f3864e0cda438c373011e024443848ef8bae24b2426c62d219e232c485884d27761cf43368521120923b6421813511c5235e94486e8919f40140cf8f6a9133493c3744345868a0d3a442c28d187921ce31693c090e3084c0e448598bae25321a2d22901b6033c04a801d005e1a1c92186eb068a0dcc85e83bf0762084c00b885910e2233c442887304b222b444c824911da23cc146867b11d2037406780930bca235c26984c1061645e244cc093113121ce1d883bf06e6024c4398e2890e302541b990bd0762005c10983bf0d0e023c04886310cf6072c2e7813110e221cc45a88bb11824eec46ec521249d21ce00e802f24c6179c12f48718b9e0c9c318801d005e0a9412c83370e721cf4944879d10e221cc336489f88a6171a44cd0bb11320d5c8838f0904fe446244cd11120c20cfc8814873812a024c2908925113e091c85d897f0a260a3488948718b9e18c444c8965048e1c9429389450bca25ac4b888698ad215f242fc4530a2d216647e88cb121618c4194884d066e1cf404a80170cf624142e7926a909b023c04888278262072a1a2c0db005e1bac3439229068a21644138833026a232a413c68710be20bc41b8827108605f44348827019e0074921802f01224104764826704fa213481f904d0b72097a434c0cf003a490c06e80d9012221a44388537218921c619f827d26f521a604780911dc63a5c19f81a51dd20ec4770485f826a233c44288e302fa217c0a588dc90bf024482082670dce23ba42cc02d003a050c06d802f0dd6218c410885f10b21434434814b1bea1b9c438825f10e60934133905e868b00b400e81432452024c0488ff110c62194410885f06560cdc399873f10d20cac1a24ff1805a00740a180db005e1bac9148ff124e649b441b52739fe200b400e814301b600bc37580cf248648a4047809124e6223c48e814b1fde3abc93f827f077e3fca939cff1005a00740a192729fe300b400e8143019e490c914808f0126024447e883311963fc419483370e761bcc940852512094a06946928103ee0594485850b1d894a360b39281835e05f44824ff19fe249fc1d88ff6868b191c0a58ff1068949fe7f48f65033e3faa939d22901b600bc375926d0656024c0489273066e1ccc9378ff102960cfc4a8817d20013fc67f883571fd149ce04888e311ba05f40a58fe8a4df0cac39f935b06b605f44a887eb8c8e1faa936c32b012220bc421833702fa1ccc7f4900126b60cfc1ad526b8a4219b285ec08f0122072285dc08f012602447cc90bb055242f2931c373011e024c04882d3077e0722915c4d7243148a606c802d02ad376639486a10bf130f6049809106be376461e520b8bae0a341af85c923db1eb43a647e18fc2) (ReplayFast.packedGroup 6 0x18d474246e584661b92533d0f704fe479a52ec1df020a4cba52cc4af0a6517be2f78a6714b2093452e4a67848e092453345ef948229441278a428bdb17b407485ee9c2f19fc40c87430f7a0d0c308859e8f13159c70b8e6a84db11d402484a107a61e241368d5c8f1311d402480f509fe0fb43c484c2a4e7022408e81d7260d49be10c8885042d48462ef857a9d0b484433e47078e0e09aa724ce490a911c769e9871d1d0949b64228852a4d709fc4535263826213c292ec30d075148a60ed8db88383070433d51e784fa446a348c08b044e1a42648c045192145f632f91798c3613aa8b3c58d229f18942774e5b9cb617e2051c2b1014535d62b6858c87830f046ba51498e7a0cea8a3c6390c9d44662f0824f0676160e4b88582a2270c34448472b8e061caa7aac16703a60812753cf5508e23a9a888c0e301be14da81fd03f2775426630683369f231cd44794f8d8c9e1a643f94ee18eee4ce492b933b001e053a388c33b04ce1ce438882849d3315a42e9857c928b25147914e978ace15ea6dcc2eb1b7116d639a833a8b6716d430c85b29cfb17a4058849a9c3f1fd461ec735066925ee4bd8eb31d2a067c758497b92f63a640d08ee092f706940ce8e9692f3093c2f08582901b203405049498d3e4eea04cc2470bae0262483c521256d24162ec8544908b1434422489b9e12097a422c905097601cc0368845088d225e0a590aa908b21142df85bd112e247479a4897912e241c44d884500e2006c0148e1f04be2524808910d077e0a048a5494984fa09fc84c83bf223d225e44b8904920f226c4228905097601cc0368897088e0384068801b0052241c41c85bf0642097c79a83111879241e06f80d1043a006c014901104fa3e4484c489b908a01b473e8f5c912f12ec039806d112d211648284bb00e601b442288979136110c1fc84c1112921164228905097601cc03688970c92111c32b89071c3e247244bc6870cbe25ec4834845920a12ec06f80d100e601c4036801b005208744bc8447129209342df825f1f1a435444b853f108925e641688e509fe23624a4c4bb00e601b422384430b7e25e426083f912913e3612680d101c20c8425d807300de01b422183eb1f1a3c148318169108a14ec9294f8d80e601bc036827f1d9a3e347854c8d864e3232885c3110751440e279905e9f1b13cc7c650f7a2120a048a34f1d80e201b478e910b05024522876c8150669433e12690bea18f0c4447f50c584f609f479950bf9cd642ee4b88334a1530f4c1f6509980de01b483bd0671e1e059486c50719d6a058c766505b84fe05bc80650399da6058c75d4897803600a412f901112aa225c27f889b11ca09344bc501180e201bc0368f1f1f7741bc0b290e29e6b20b44118071003600a412f8849049a4432780c07100de01b47808ecf02de3fba780c07100da05a40b18eb692ab01c4037806d1e01241e039807100de006c01485bf04be225c4838823105a2124126905f09e64422483c01b0052097c038806f09fe241c44d88e512f2052c126905e912f006c014825f00e201bc036883f112e23644aa824d1e033c046bdc16920bd25ee2de897b1e69241673e8904987b09f488f49058a1a01c4037801b005230f47a88d7b215645bc482827d23ee44ec7c8c5bf04bd35ee2868c3d00de3e448548fbb1ea201bc038907101c2037c068821d20b605c4411827f1af641fa7ddc07100de3e44838850d187a1a1c4bd8f9f8c924a9a4bdc91d09fe241c4bd826711352476411891d10613e462868c3d1ea201cc03884f302d2459c7c88687104620c413386e710953e460398c3d09e6479c2868f5102d2208c038807322ce038413f8d7b23353d46039806f00da3d7476ecedd09e63d4261ec50d1f2201cc07180e100e2225c480826712ae19242de8c3c9f2301bc038806d22de3c848388169107d3e3618889329e6b255c4808267112d39f607180df0a69387e07180df00de387c73e81690a6a422a73ec0e301be14d48e84e1f81c6037c03685351e79380e79d81671da937b60b290f29b8f3cf48458161206536fe70e87ae987b17cc2da497f8cd2371a4b2c37f2532256e1d189518ec6207a4a2c27b1e69249e1ba8e1e924b1cd419b48ef91de4a12491c33f21ed2476133884a92270384068832092170dac1e549059046225c0a58888920709fc13e911691fb006c014825e91df1e3c3d747d980421baa3bfc6250c5208f222cc36d06c90f1624f846908b20fb43b5877e851f43b413f90e48307039c06b821c80270b0418e400781ae0f12002c3570552001c0c1800500261af2003c6ed051e1c7435d87d9000e027a476c0b311c70dbc33d46bd85c21af2465c3b107760d8a463c3e70c5522ee010814284df0b9c13748b9881201742c948b58392073409092ac915f1ca43d685c6915b1eb43d34899a022404c2798fec911f19a46df48858d124972253c445094e112243dc50d253521de308833890db15a42bd486590ca1e742be86090c22194494e833890cb1ce43fd83390c1a1942431c1e11c8921662e888590c1e182c3e7c7cf0b8d21662e88e2f0fcd213633c81c9038e015c05b48338ada20ca3e0c7850f8111fe394878308fd155633a849b0aaa13a2421c5d90ad2380c2e347e78a42145a23cc5270fce11e241bc56b0b8d20ae1ba85e901620b62330c37f0749)) (q (ReplayFast.packedGroup 6 0x51b6127824d159951aea358d310a4a2ab2a35c5210a522a9aa34cbed0a4630021fec0ad07f9519e04a93db00720f7424d81bb09dd5196930836505ee0a72a31cc030a42302a995c62d26555186632852118b9517e1268ac89973517465c8523199951762908527196d516e30987e6a8b3093c56154578c264bd296dc73525b54fbe33584e909de13ec098864f27de1fd2492c64f09de1fd40988924a8ab0dbc27484ef09f604c40dd864f24c21fd41928924a8a705dca28c37706cd42663168725251213a427784fb02624264a044c97992e193aa27c72525eb4a243db833925ea1602966c327026a4b340d9544da446193aa25c24915a54caea0487250c1a4caaa24c6190c664b1c327823f26c5511e1238b32a88b50a4730544384922b6297ac3eb25e948261bf92090fe6483c94c544183f21982a1fc7a510324c246f0d29f02ee378243ec83710fa39da9a4d349053950f62e3887d2651398e2e98e6310d950861819420a87720dc43e937ea87309346464abd849e093455e5251a4a221b29a4c571269150de2eb87549f1b0c9c7c654359896259465e543382ee0d9aa18c24f280d50be08280b2a85b1df43f9542b864e191434c53ef8e6a1a5c9f78336a85325c419d54278c6a5022a12c763270d508e1bb92b6a807093ca01920891c719a4471542183e60ea2718ce310cfd1f0623e87c10b0118de31b8650a83f18c46fb541d849e506e1938334918f0f944635149a29219b25c5c5d31715506639e83389a07340c2f085df1719340e5d885e31a052e2e2eb85d51715505602c80b4a8270dfc404541192e20ce29c9c37f2725503e08480b4a81b08fc19a540b894a117aa04c6311b6111062208055088d387e70f93ce900f201c40f54078ad2174ca02d2510af9500e1938e1e915f15a42e988ae825b0f940969255264d120624084a509d24ffe26e9326a7fb4eec19b832718514fe669784fd1a254fd69b1864ea7df18442e653ed812a481c27484eb07ba4fae09f8038a7d34ae460e53dd8c7e4ada557d3dd155d4f967098540a7c74c9c252849aa7c3039c1cd53df806a4c9a9eeccdd1d1234829edc4051ba14f561b88e0ea7a313ec6eb53cd8242050a9e5c62d0c5e305a9e4c2ed05454f1e0198035054603a499353ab81ca039c9d553c3a78234d26eec7a31bb936de0bb8db6a783176498853b782620cda9dacda916094ece1938338a5ef1334075402b80564bda9d8c6850cf54e3e9c78c10a75b06340e452f781c64c9a949d2931aa9433631890cc9bd337a430186050b9a22b428e4de9900a37a43d092f6a7570a8c01b9326a74b0fec419539f83ca049c0c9539986fe2f1a9cbce1f0ca94e4e34f88f2a71f2164604538b8ea61c943fa9289213219429b9c5b90ada4dca9c2c5670bb246ba6bac5b91ae94dfe31e867ca6fb15a46d453759cd617ec13d859ea6e719242d75371a5120cea9b7c73306694d969218442a6c716d43fa5361a41e4eba9afc7a10f5d3a260fc8e88a6af008c12f535583ba0f2a9a9c0e504394d2e6db92930dd14d261168592a683132c287855aa67f483c73b43fd87fa126a992c6311a42315c2ec9324a67b4ebc5fe53378b964cc63d6881b0cfd101e203932f84ae164a996c7f7279d4cae9448336a64b1c9494488f2a64308fc19d4df78ea637da98fc5d90cd94c7631a88729b87172c2e88dc29b6736cc2e553178c5e4c5a98dc23305ea0a8a6eacdd50cfd4c5e2e99316a633184c19b53178ad237a298ac5d91a9d4c469c586549d0317642e88c14800b0b9400248ed8cd223b26adc0f11ab536260ec8d888fc703cc3f1459d8c7a16721e2c3d507891af607986bc90cb1764432468f81ee1a3a2d4c4a91d0112d625a85a89b5317646d44c9182363242051c04701451a4603486909c5f17447174d5381ea354a6cbc0451b2d4c3e26b851ea613148428d4d7381ea35ca11ac23504e929660f48a58a48307a40c9523f85e648fa730c5d31cc13a0e2e888369be70dfc94c4de782123a0a16bc10905ad1c6607787189bb71a14920444d811202346f3808b1bb611346f953058cd2065c01a92ff01ce4c9c0f38016a607037c03680e30a6e061a980c1e90db54be61ee84eea5ef183c28e511d8112022c6db4f31896e0be40754f0d9e623c3413f911c9e6309ec13e8f30a59b1bc419b4783a59a1e0a97ac13109dd4b3696686310b9e022404688050f42146c4b752f389764b62978c08d12b2480c4b752df849e0ae296dc13106754b66284855aa5a3084c2b052cd811a022c96685caa59f08ac37552cd8b9e18c46e152cba43e0ada6d7c08d0116172a6d4c24d0af923c633a88eb89d2186c33148e78d2e236e3ee85f891ab18fc33e4783811623843c188d511b61e9c3d68dae91b723843c188d50a460224046851d09ae236a3c1c78311ce238428485cf011202342f2929b11d623c426a8da90faa1ea428f4dafa44e23c23c1c8e10a4202343c187a725951e0e2e787830f5a36bc46a85e511d636a447852cba406236a964c4e90c36197a960c2490bc2386295fc2ef04ed4aee12485e1256b0a1470c87bb0e1d4aae019801f04bd4aa61158274a54317642bd40b9821202e20aac4b102a909be113826ea53b17442ed85d91a05037606e85faa51b04b4956528184460bac1344d95820636528f3c1e91c1943de29292a09d0b) (q (ReplayFast.packedGroup 6 0x118ca3b80d70962008c1f283dd0c6a02dc9f782ab1fcd21f643e8d3118b63434193833524131cf43ff920d144521f604d836f012a112c291887d06ee335c6dd8ce501d2135c9458e2f02ee147a66bc09b0bae0dbc22585e519ae19041f392c71c3e347493c84d71c5e147c25d817707fa2daa66bc5e5089650ec9d28c6690fb148c43e9477188a18d41938cd690fb17949d2887c99af19fc61e881690fb175c43e947118ce387c2b2943c96f7387c1f3c62507cd0c7e1b786310cd2112c18f8b9d16f617449048b890a461ca440287ad241e1e8466b52098ba21794201867b0d1635d4a1d8ba8863f0dbc318844b0bae0c7c39488050f5a483c3d09209199a4be62e58fcb0b8e0a2c1bb860f06ce05dc28e5209889618c42eb831f0e521eb440287a1241e0dbc66bc5cb1f960a2c1bb934899730cdc231813107ca4be218fc5d706de19a4225831f19720c3466b837f2659335e90483a2997332e42f284031aea50ec66b534986ce05dc1bf8c5b261e3142996cc5b0a4631142f284031aea50ec6335225880635d2904c75b0eb21a5c9078fcb8b8e182433f431f8056112c345867b0bca51dc6dd8463197218d407480d7096200dc01183e507ba0c3405b831f27da13bc9f78fcb09f604c415593f4904f18c43928729251216b419c82b9012e209a858c2472835362631d94089a7317745db4ceb8c4a18a41f287c908c617942c94a5f8c7a49e24c6c24f09db18d4912409b889613b404d898d1b76118c2528037004609847448a5f155e33ac5d18d35241233d2675ce890c62507c26b8d21173248246754a5f8c6250fc697498d87f213b404d898d14be13bc69c887b1a7935060fb85449a7304c4744844b10f614843188bb71a9e093c392880525121e84a2d833894bf3a2422584d514be2e8c69a8d13049e31845148327250a0cd4555c7350f21297e26a86310a42507a518c7a50f264a124c6c4ed01363a24318844b1a5e346c4c693c30a4a2aaa4c6c4ed013635046a4898d1a3613a42778bab049e4f6c09f8a3114be4c9c01b826118d20564a3d4a5f9462346c073815718d2052c845865d216126365d584ed0136350412784dd09be4c9c68d80e718d2055c51888658296096c834409b8136100c2dbc3dd08c5026e934844b14be16dc6dd846301d2127425284b1006e2abc318809b1a7a11ec9b98d3881370a74318809b08f7176c2ee8b8c8137201490787a12406026c9b9937f1a49026e3aa8785100a1e845db898d1a1613043f3930908f6461c30584db013602746c492b68b6f297c43285e50c6216dc69e8ba31aea177469cd32d1a714c6631e8e1c8b6f21942db84ef09d204c49a485dd26314d262868bb6a63318c440287a10e4a4a2422593190fcd23b63c987a48b6f17940159269012a112c26a861b0c4a18a426e85930b1a4c9c07480d7094a12c49a4849b00b202cc90388ed06de08ac93883630b6e05dc0dd83770a3a13c43d48659103a39dc6a848658bca1484a3e88651a79297e318844b1a5e2eac6a485dd14be50fe67e85231a364f0e26b922c94bf2eac2ee8d2f0bca297c55585251aea3514996c7531703205c9bf4a5f8bca21961b788e310ca13a41f386590b19219631285bf0b1913b652f84ed17022192904c24f098244e2744c5dd0bb22ec2432d20910ca13a427d86311d124262432c86524120dac318844b0c524f0c996943ea7874fe49e1541f8eaa1ea43f352098cd614845d18d35049e344c31c922490cb219452fc3dd07f2118a432c865253a118c55783e5213121963188a5f09de13a409884fb10ca14849958e89a78217745d84865974634d4127886494bf112c26e932701ae129452f85cf283e14849fc920894bf126c74480ad00ae13c427d8a5e9d13193474453638c72502295eccd3174634d46308c8d861a093c6464b8189da4d8ca2485e508060dac95e84ef09d204c427d8b8107cf100c27785e50056189c2b883e728ca4c9c09080e7094a519c0c952bd8bca100c1b586250c5213742c993270f9203a407384a50db64d2424d81bb06c64af4278536389da4d8ca24c463155e0f941f383dd272f13bc274813109f62e042e7932a97032e042c953638bca100c9b1932707ca0f9c27784e90b2604c427d8b81847e2e029b1c4030bca129424d845b01ae00ac04a936309de13a4098805709f6512447680b3027e06ec7458038a6c7100c2f284a50936035c326862526c6164a276c4ed1ccd48969e792250fea184461e4e679756350412785dd10ca04c473383eb272d399e12785dd1cce25e430690baa72f13c427d8d1b272e18e4308922489db2eac2ee8d2f0c6251542318cfd07ca0f742918725251231a4193863b066e36c409884fb09d951562f29455264e00dc01183e704b24b1aa2ac5e50c6a100c07480d7094a4d2424d8c691c3e18942779455284f015c0594e1f864e1794963823f1c3d4d8e02c8e898d1623b25c0d3630ca92abe293852119e9297ea3e942728fa2abc2f08b811746297c7448b98955f51f45578d34a8fb14a42908aa4a4131484669920918c106be0fb81aea8f7052c834544f849e513a678c5270a4233c2a3cc24f049a2b129c9c13503ea4e4aa3bd4770a46148467f54779a62149c67b4877a51221daa3acc6306fe3352a39c48709e151c6a38852110fa351aa38c87d1a7551be69b85211a85) (ReplayFast.packedGroup 6 0x2fd21f3c4d7250902b62b585c88137026c05684fb09d218942df85910cea1632096c4e90cea381a056c09b0a5a14342df91f68137026c05690d307ce3a2c096862d28d24c42745cd7513b214045fb4d758a0613f44ea48cb91960732313c36f1aea0d940f081c687cf30746048bf308a64e3a096cbeb0c5a4c42056c36f0bca02b41f3858d0b2a189c2b7812c87cf0c7c056932109d220dc0a085e506de10e4249849b07ce06ec32592c71d160962990c5e506de189431484dd258e04b63e481bb170902b62f2809b06de13c427784fb0c4a18a426e92c70b1a1f245c28439015a124c225812d045a0d8c1bb93e925724e3a5f5c5270a422faa97cc36506ce024c90452c98122024c1b35291819e036410e90bca44f0dbc9048039031e5192906cba527b22e6a904c32d065e00e2719c631252138762938521142137769ec89ea9aeb071c0e58105043934e6293852118852e169f1849896d718e431d8c5092db20143d092189187130429387f8813714b404d47e788a61f9a32cc45310b1164628685bf259114ce6ee92028a27019c991409b87fe026a23dc56b1c6639da04dc09b0a66144c43e847b0ba217745d1447b8b9e0dbc334867b1c3a0504461866b108a16442c685930cb20964274832d24e208b426a817703760d8c28c849906ee1ea423d881d0baa175c9d78b8490fb174469c451392da14cc289863106de19a45b592090c7e19f440b881b0ea61a84293947710fa19d46ba85fd0a76143437385ed23f135d62938b8706162c4243ecb871c1e35d465b85ed10f948263188ce31722149c26087290d4217f41858b1c96d7026c1b785e5063e49f424c84bb011e02b48f7884516d547be6318b8d8c8249e25b5c5911c3a4b1c0dd8b6a92db14cc289809b0a4218c41b78729100a1d543d6920f0f421ed44b68b8d0cfa1a0c3048d078c160ddc2e49217051650ca65ec5b90cc92e362908631100a483c9bf8cbd0982342c6838b8d1c3f1a1c3734cbd8a4218c440287a10cda1cf45d0921702ee1d543da836f0e6e15040f984fb038e13a40988629066e0d943069422971b2e3465e830d286925b61b785e524fa126425d854109f613a427886250c5206ec3e492c68a67144c04d85331c3e25b4869c5d108f525b62e784990ba225b270fc66b21a514ce28985331c3e18d43189329102e20643a987f70a4e193c27e8ce2a133083c1e54e1f8a4218c41b7866d100a4d3c39e87a106ee148484c8ba10c522e2490b4533813614ca4b6c0ad011e25b42c88e1f18c1434e1b786350ca21fd43f987350f46483c34083771742485c0bb83650c52189c9cb4ba189aa184c97c4b8982ee0d92289cba10a260ffc5c44e5b8c36138432f4b89971234c472d8ccd18b6434c19381310d0e343431f8631066e1ccc8f7850d09d147be26a861b09c61a6432f856b0b7234b2869c50d09e1396e5ce830d12ca316a672c95b0cfd2e265ce86351a1a316c1938b890262482419b4b89864e13c427d864f0fea1cd419a82471651164631285710ade4fac27745138a26100c5d085d10c620dbc2c884030a462e24672863f0cfa205c66b8735064e2c4c2b2c2470669144e5d093470136144c2e8863106de15942c8c729100a1eb490787a10b222354672459188a6489c7e585c705160ddc307836702ee48622b2c6310a4651dc672863f09ae19f440b88190e6a311419386e30aca15ac67d85b9281a1642289c63124fa179424c8e5b09760c7c2e885130376387493c863f1a39144e2898dd89cb720dc2f64513a3de144c8694e1d89e213bc32c8e069bef13542744cfd8fbe1fdc328481390261942675ce5d279d2e8604d8d2f174235245d585dd0c62346c31f8ceb19b21a1c18f8cfd0a46370e70e880499d72eac2ee8dc319fa148c67588049b870c342ee927d097617f43ed8ceba41e37cc6344ba197561774318853319fa148c6fb4a5982624c82299c63524fa194425d8e5a81370dbc04a809b095e29642998b7b81ca07bc94548378bca4e9218fc5e511c5026e04d844b24d20c7c5bd883719d636ec258937310b22e842e8943a906f2dec18f809b1b862e9441b8dbb170e129425884c123e920de2e8844b0bca100c9e787f50d2e20dc4198ba09b87112c42c4b7b863e49a41b7809b0c62112c2eb8b7b19d636ec25893730fce370c2938729100a1eb4907883718be469e320867c9b8750ec6794ceb86de19a42f2840307ce19ec2c68659090213a4278849b037633aa3f3c5210fcd2dee04d831f0bae0dbc318844b234e1ca433687ad0d421cf43f38dc316f6171c231861107ca0f74277813106720a9c2fd47e7900a1e8439487ad26121f9c0bb860f0c16173495b828b28a1469e01585270a422dec2319477188600dc01183e507ba18d419393ed09de13ec098904096f70dbc2f284030896469c5bd943b106634ea8d3cc63189e32e627e8e8490fb0c3418d91a6863f0dbc04d844b063e21f45af8b9d19722e4c26b8e2f0a2d32e65ce86690a462e242f28b7b1c1e2eb243ec09b0bae21f465c4fe78c76194265cc631100a1e84907866d0e7a1ca43d6836f08963f9c193920d19714be69db84eea41b0c9c2f2840307ce50342c94fe7a5f2316a43ec09b063e00ac1b7866910fa383c2f28463006e008c28693ec99af316c2918c4490fb21f41238b2910fa026c2258cd71b76)))) (q (q (ReplayFast.packedGroup 6 0x21a6911886897174e5c3994aaf902a0ce2389d09901d51b963e1871323fd05ee372817b0136302c6328327174e345c323867d102e1cd42b28b32870b0e143ed4aab866e2aac27b46e582f61b946078aaf18d20c9c3438bab049e42fc3738d44955f05ec3728bab181e33641278b5318d1219612794428fcf0c9c87646e58ad218bc0bd88650dca1f9c5a846e582f615a43728c5117ee0c9c12783350e721e746d48b1e8dcb174c31f8cbb02f6510c37248658ad2174c6008b9d1a1a316c1278aaf1032469a3f3cb930fce2d7a372c5d30dca2e2a3f3c63f09ae2faa36bc37f18b51a0e04a86d68a8f1edc735417b86de026c0bd85470d0614b43438cdd17de1f9c29094611a1e2e7c512814b04b62cac12390688fcf18c495e8dc28d07312c601454782f6026c1b787e70a5a1a0c29085471a2631845d1824f17de2194514454782f61f9c34185210ad2151c5c88c4f049e0c9c19a87390f3a36a458e45478c7e1a0c290866b0a8e2d7465dc24f1715151e34185211c5a15a434185210cd62abc40c8546955f0c9c3178cbb139f135497a46838c5e1a1c44785cf0e4a4a243418cc9139e2e64a0e8c56939f18bc40287a10ea6205c3c8836f09ae4f649018aaf02ee0a5c1458611104e273c9428b648d071a1c44785cf06de1a0c3178687111e173c3a988170a8d38b6126945899bb173c4714cc998c250745d14cbb864e191c37147e7813614b41b78cbb0a422fbc3f34cbb8dca18bc7448dc298df05dc0e34beb864e2faa625cbf91786276c26b93bc97df38dc0ac8033065e51925f5d037234d2e2e33e89d7a69a21a23f3cbf5177e275c28684ff112d151e8d38546878b38b42e4417b813605ec1e28cf117162fac6258bef0fce18c432c8c148fcf0dbc3a987e7102e37cc6374bef9716339c5f7863f0c624adc1bf8c469897343c31f8c030c624adc1bf8c5c97d7337465d8659199d0a5e29088050f421d4c40b863f275e4f6414b837702ee0c941b24a1f8612256a262c52109fe3a1c90143c5813605ec5c584c5143e0f125c3c52106c649841bb8177256e182c90b4a1f8a4218bc1b78a1f0d062e6431f92b706fe2d9250fc5210c5e0dbc18686830ea6201440b87a11be6312c260873703f6277c12792210516287c557d3d928a64eba1e2c09b02f613145c58cc90a4e2abc5f58ce3170e15a4127863f061a19f440b881b0f761c8434b86a11cc20aec2e383c50bf933263178753102e37cc2a344c597160dbca2e862f098a18bc341933d1991341e2608e4882f7026c744817a8d0714843178753100a205c3d0878d0ad21a0c683867c878b01241e25101862217ea869c7530eb649721d3c16120f905ee1d3809b02f605dc869910126624d845ca5331a202026c9b0933117f1440604d8b9f2662300a869cbe30c6244026dfc3eb0b01151e46a8c4e898b1a9c9b243a782f605dc1d384c51b7e14844e48b91174607ec27f863f0ad219f440b881d0f761a5c3da85c70a8e21b42be804d078936fe6df936121a6205c3d1921709aa21ea869cdf316b536fe4e48b9103f6150e27f863f1b7e150a262cb7726c22de21d3c62f02f605dc9da90d30a420c342628d13074e190462744c5861a148431f83a7180e093c5a98c60874f0dbc33e88171036207c34b86a10ec60e5c2fe828b0a7a0e9c1bb84c506c5434e40287a10ea6205ca18830d0ea6205c3ad90d311aa285a9dad4330a42334c9b28569102e1eec9da8bdea86718bc3a98805102e1e849b29431a42e182c33e536591aa33029b0c63f27b21ea440e867ca67b18fc6e153318c624af46e1932528c14af631f864118a544066628ccf0c7e14846e14827849e209a5a9cdf3252a506a372c63f0c822ef20bdc17b098b18a443d417b82f621ea11dd331072d05ee313836f28ca138c272936502f6035c07384c5043a124c33a86e704750e5e2b485c8847717b429691f5220214fc8fc417b8c4e0dbca32803709c6186c272813106ca0ddc930823b0dca0a2c014809b0cd250c40bd839707c651a425d92bd16a618c499e85211d124f74a19533d999e3174512832728792d4e5f18b5317864c961868964a57b519c3179471267a4af4290880526c24c9299ecc07267a148435354718ad2239c2e45455849a5152a34ce6508854d9601b802124d24c9c24080d726c93a262e88e88a8cf174c74452cb861a4b2aa2dc24913515156a0d945192e221a2a24c24f287f42ec434415b82b617fa95dc267257550f694b943b8eba0cda370c7350dc150d62b5859f8c8a099c2cf5433998a397c5ca52f7898a4bda456c8ad0b8d50c69938e45014e133424a5425849a508e19390be9a0718bca184b8b9716340a518c4d714624f621f1c3e30495507e3179406a81b1a843af4dab8c7236aa9fac12b02b123be4778540a7df23b49014ceb8bba33aa958c44b25614fb6186830b16094ef68d393bd25094fae0fd94250cd94fa62578dbaa7c70c2c2fd53b7894a36ea9d2c44b07d6124a9cbc7a10a312b0e1888ac2a71f016c0e54e05a4c238141b25373861a17ea9a7c77d0fb54d26186830b160d4cb63208dc2a64712bc22f5321a836091c5985227864e38ca869c1fb075136c6336873d066a18346d84ceb861633aa70bc6411c2d2dee06c8b7a804b024401292f891d348241b1409b87fe026a472c8e911ca489a703cc0909fa) (ReplayFast.packedGroup 6 0xcd21a5c66901360dbc1a586890cf617ac04d8509098d1f9e32384d708a6148c43288ed0a2d131e334809b06de1a2433d82130ac6157c24787e7098e0722220c4470882490a1a5ce8506951f2604d85cd87f2132c94d84f109ba173433a849b092606f4925855c8b9b158c2ad81bd249612522c0c28b0b99146630d84e8898f19d42c088bc869725ac74484c70696239431785190c520c9427584e912e604c41f58e49288a38cc29188268a330dbc4b58e89098e0d2c472862f12e614641a691290f9206348e88537096e236a1a5c34b10a21f9c29b84b723a5214604d8851099615725b5c4dd16cb0fd4274485190a218a494d485186de026c1058b651c09131e4b5809b0d0a131c30e8e4e898f026c342836f0cd24ec44b585eb10a222f40c68537098e158c5b2c1b51c15271e51585231429263e31e8d2692e72ffc604845117e525ae284809a91cb31dc670837f11c9173622585cc92cf0354069839a924b2ed41278c1a8a3318bc413824f173614645d248e5976e307463b8c8d19c1214604d836f0cd238145bd820b10a1236e1a691d2917b22f40da855e904f209c5c748c18ad2171a341c4b10d0522f6278848b0ab521a6178839a90cb135c9414851839219ec2478560904f092458d48218f76236a28cc5230a311f9e1b7818d16f51e469cb88048cfb18fc3208c588b8b254433f44cf8c92133a2c0c537098e158a267c6850a1e4a9a1e2c63f09ae394c33e42978d0a143c410417ba5da39aa066c4cf098e03aa04dc09b02f6033414b8d43078a026c066817b052e3a146a143c5945a140468b4297819a05ec04d82971a9e16041e285211a69160627e8d20878b026c06682971a42026c0bd80cd052e353c31c8c151d12502214bc3c50a421f9c1928629052e033404d8d0f19e2518c4b589671b6213f49ed858124110f1604d87e71d120c9414b80cd0f2218b441388510c6a193c26b87f50fe61e8c34b87e9241e480c2e283c48fcf033404d87e70a420a5c65c8d0e90a33434629479189fa1e42413cb9f0bae31746c48c028fcf0a5c066809b06de1f9c2eb8b95173e18d427e8de08fcf4c7414b47918a06286a2c0c3f512490cbe09884ea852f026c066817b1766305c31885d718e251bc99640cd82f603341928297065e303c6a48bab18d2093c19a873d0ffe3f9a197c297019a0cbc19683250c521e4427d84eb09d204c40a083eb0fce160445e88c1104d1f9e06686290f2213ec275814109d20a5c19683f311c91e463f387910ad20a5c317885116be2e7465d84d7172521462e9824f10d11f9e3c8829710c91e460bd82970fce304214bc0cd065e0cb4314817b052e1e4427d84eb09d205044b9850307e6213c428920892e7264c4c7882787e600e23c8c2970f22209c4b9852118c2500c5d14973819a0a5c3c88827064a026c744862f0cda1cf419a824f16c9209e3c88297019a18a40bd8d13176e34f429088268f230a5c317817b183a2d5c2f08e07180d160612794111cc10a5e14b80cd064a18a44b98581138e3a122c0c5690ba61e442908db10b02312c27e8c4e92e70a5c6ba8e848f2318bca2742978ad20334192862f02f60a5c5b38b9b174a191c26b87e90f224a144e8429782f618bc06683250ad218a414b85d3065e0cb412792f50e4a093c2e9852128ee25dc4b993db00720fd4277813128a20ce214bcbc917fe191c60484d70fd21e4474340cd97320a5c5c48e67052e026c7448b990ad22dac0668ac5049e2dac7344e6797320a5c0bd87e7975a093c6988d1d09ae31ac32385690c5e1f9a5c4c17b1a92026c733496d8a4625b24ebc5d313ad146626b875527ba1ea41bb8b890a3136fe1f58df6973336fc7458b989b7f0a5c6078b99052e21965a88bf70c72219266cc3f509dd2e6614b817b18210a5e1b782971b7e148485d8cd909fa47fc5cc86350c5e178490649c78a0613f44e3520d849e4adc392875506ee4a243d48365066a05dc3098518a3ff0a5c66c850309fa42ec6df8521138e174c27d862f049e1c9494487b70676398481bc1311f19378626b8de099b340dc85d8dbf052e026c66c4b659b122d92876c5e1104d33662908cd917323a249b14cd98c5e178466c4de18c9e1fd43f987a3241e378428c50bf98de4f6285dc2971aea36fc14b862f206e2d5c2f08e06a06f36fc14b85d30c5e381e29093109b7f0a5c0bd809b1d1236fc31a8e8509fa4fe42b480cd163936fe7038e84873b0e743f94581849e178431787e709aa093c31d8327066a1ce439e879d0ffe16049e8864e970f13bc1f589cfa1763982413c62f049e1c943db928906760cd409886111b7e13ba14bc9cf0a4205ec689862f06de0a5c39288050f422e1c145882702ee483490b824f09aa183ca2b48278c5e1d4c40b836f06ca0ddc9ee8681173618344134f8d87d613c214bc5211a2618bc60e8b5917fe15a4a1b87a9052e480a743d28513c1273e0bd8d13174a34f468a8c09049e318c31f8569064e469c31788171032273c3f44e49974a3354631824f16a536ae27e8daa9b6318e431d8c4e8e431c843ad4d138bc2174c5db4d0d9b122fe266ec49f260d1d1e3a384c299b3093c6d84cc98bc218bc3a98805280e1f743c685fb054e0e5a434c8690ca92fae113871d85c21c72432c5d310ca2faa65dc63b1f19312e1278bea97df18bc9e04beb8c9e)) (q (ReplayFast.packedGroup 6 0x4d8427084e700be066c994839f0a724f347aa51e785d61d92801c4f30a093d560e9814500be067c07893972006081437d93690f364d8c28284f308323baa1d5d3610d1207cc27084e70abe017c0cf819b01e24ca41cf8539111e479c35b867b272e1064933900307563d5437d93690f364d8c28284f31dd5499e0cd926687570e7c9cb819f033603c476493630d5e1bf410281d50756410a9cbc19f0336050c08f927f20050eae1d59045a4ce41129b1c03d1c4d49fe0b881671d91400e0788eef209200f40e9816525d20812270c4e11d63142427544e183e603c499481a5033e066c04b8689073e14e427084df0abe4c047589003007a05c471386af0dfa3d54102927f039e055a9b0c1f30d121a4257ec1ed26cd1a462848562889f0894153844e85cf0b9c34847958232074c0af81a5008a1e54102414d83a62bf40a652d581160b8415392d4a65307cc3449328a66310c42b14979a82225e2996d155067e46b2994c431086a158a35fc76f0d7d320e3428562955303fc64142f594e6293c1338aa8846708cc17a86eaa5734b3c02980d524854a7e324928b84ee03949b344ad895a0f7c125495b9cee0c444ad526d85e6115c91c470787ba4c8a348c6910e0d49ae17e827684c30184130498d8bba26328f4d329234e31aa87cc8211d314346651838718c940fe90384e89ffb1e7c40d4f918a4a1d4a473c8e70b8d3d460308d88992f190487c929896d30dbc1b3809311c617a494549898532026a385c0650e1508de11b82749303092c01b827491eb12842798d5c91bf024c17a80ea87af128c1eb840c91b3049c9204695807e1a521d6c3b7075a19ea419d32d0eb51bb60b2906689ef456c19f91b289eb0ffc2f38832830306044c4847989f63a121cec63f21f24eba0c0c1811d0a4d8c0c0c981030211e427f926c8303060407180df0a6a0e7423cc84512b90e76039806f108a3d448558ffd02c2214a0c2c5db08f1060607180df0a6a2604422818111b22574480818502624a7c7c88816830b24049b093308303038c06f85350302038c06f85351ea221144c080d100e201bc0c2885309fe45bc855816521f608741df926b23450616039806f2116474427991c08303009c00d8b6911be009c00d81430c7e260427e807122de01bc855807323d213d41ce8f510302059407b81d3108213f431f92b905d613da0c0c63f130213f4038916f00de42ac03991e909ea0e7409880df01a243ec10e81b5073e43440eb811d11ea061437692b9030240fc175838c91eb13f431f8521192d237e7a8863f108a260403788f511be13f429090ab105a059464b5363a6c626026d5c9511731144e293875289ef193c3fe87b50fe61e3c3fa87a30a42135c6d592030a8213dc044849f0a254dd6499837f120137b68458ded1e794d961b78364a6c713f49b0c503107d4cc6038806f22de0cfc855532d8e920d6a988c17d27b10d6e194835a873b4ae419f839d228d4bd607b81fd25d34dac7134989908a038c06f834f131214d49744989869e229c429895d130201bc036801b005213fc97a8ed5211209f448a908d20ca099c219825f0b0e20cc4c452f592ba052c48a52e980e24572968c3290d312e8639a832917421a624c0d347108a2602963c5670bb2205c40c881b0f761ef43509374a57b0ffc41947898c7a1e226c9c0b11b2523062e988c0872f174c1cb52a78d124b42203c5e9080d21b62e9886ca527179496340a381e6028a6cbc0f11b2d4a0e31893ca931f19a44c749058c5e2412398c0670e613b860338ee0a0b709f482d52178086389a709c5411c261a02906c62f0ea547fe18b831501d545ee2918724a1ef14242af50bb82264e52378d0f70de24eea818c3eb1c5139c61798e709f8f50ec5cc4fbf8ba2176c6854f3ba0623cec0b0908889330df467240d9811e025424c402586de036406d839b00493cfe08180b687ef15bc1fb858c800b03cc0024f078c6a062a745c37304260732743c37d13c5189e9048627007139a606a93529ccf07749564e618072063c97c4e5395ae114c5694e4f851a0ad2176c32905d914ce29085329c930fdc26e84ee9b1302546c44e0783de0d926f7cdef22f63f1c155911e9bdf37bc15382b11f7d37be7d782a922290bb61be835a853f0bb414f4de18cf64e840e44db1851a0d626a9c0491aa5368e0f392ac9b130f7401c4d7588c615bc1ee85929ac32a0c17f93589a1b32348048ec502ca3fea65dc119029d32366258edb02d64162625c15f02c23bf217bc2f705452f2e5e58b58931f00dc01992ad25d2039c22fd327002d0f961f2845e8d3f1a7c19a418b8c7e263a097c18b038e077c0974c2f8c8237ba5ccc37d0749189e09f818f0c4d2e4e5cc903497132e246174af78bc60aea38dcaf70e362b92481cb931e0e240c8824283848e0a0a61fc2470dd12f2e5ed828d18392e4e5e58b9295ef0dfc1c38af6985f32141c38c3e97970a0413d8f1897933cfc8ca8bbb84fe457a5d5d207007204fc2754ba38162125a356c37d0d592e6684981611e852e4e8a289031e592e261bf837d185d2dee3a1881892e7048c092862a8cfb18d433e496b8dd20df494948ed86520c9c61348e58622259246dc52327b922f65dd838717951f8618887e08f930e3c6b0434b869613ec3e448518966111a413c4971b46116c92544c78b06) (q (ReplayFast.packedGroup 6 0x4e5e5e08b5f049e3192523ca47272d248e82e892321c92c1e1be837f184d291e58381fb03ee291a583cb0703ea293a9cbc9b7135e07e44ca538995a22af4584538186fa48da4b6c5d512d94d8620c858c9a0f149c683532f8a1237d2994c64d06a512162428df2915b114c2ea88ad0a2d4bd62918976915f18bc457527f8bd248ca85bc5d11325397e2ee8e5e9fff00f43f14fc786523f1a467c8cf1ffd3e9e7d390b7034240127d4c5e711093a862f283fb01b13a7e0d08fa89d373a7c93f8e9b054e3a8293fc2a905563c1293ac387256d067e0cf81fea4cf0dfc79b4f2581260244781c36b06cd3a7e74f8f0305623c92928c32105a5488e2868e0aa29f17942c6514d8806453c94951238ba65152887d44d10d938363358e0c8e270dd438944978936125c1f5844b1085413643d83f909ba2e12204c5e708124cba822c107016912062b8825525250fde2f38403016239f46c98481170a10e41fb45c586fa17145cc483390662e62800d2231cd530f661e86110afd3b0e31d8ec328353fa656c8c0b04922d425d3d479288e2e9a7e5c61106691c4e8ff8712831306241eb4f9b8426157a7aad2ed0af53d3e98587668207111422381031e7f12346d241db83b632ea78ac0fb242d3c4e2ec85db19cd3ba62e99250992f0e1c64b4ee793c2093c51c41038212040c2234ed9809642a2738c32906bf0a341af49d793ae19fa141cdbd05051df63be87329cdb092474c4e3b85360da2329d2890ca5383612684ec9c0f17946bcc4030b1933f62f3858e9923100c2744c81896e39c24a2c1e91c0d1cae39589451e251cae395827f04fa448a395d10f05024532189c06500ce01ac76c42e181f20b841128041054e0a04189872b04a530ee33c81c896e300dc017802900420dbc4744b618456367a5a3c63924e92d1631f93be923f04640e9891e92a3013c79f485f80b237f242ecb71168e093455d485b80be13a23cac38706560d62397c4d710bd1bfe25b93888b2b17942ca46f9834a06747cd469b99020e1c61d466181de01fa270c2f90545122e2e8848b0f5a171c7e586030d4d122e40d87290c0219fa242c9510cc1081e7b69001033e401a101cb3d15c2093c5664191848e092460b412799fa17fa03bc0771786091c5b04077849a09245a240478082389a000c1f30d120e7c29c80f12652049c27084e70ac6157c3ca82071bd6380c0c883730cf6121400086ed008e0ebc762821f1dd21aec14086fd0406074c7a7404781e24ca427084e70f2a081c093819103e637ac34483730cf6157c24280010dda011c2b1848b073e14e41ff842f00ee17ac152809f0d761bf410181d503a63b5a03bc16510b900060f9868906e6162c00083cb0596096a000ce0303e61a242b180f1073e14e41d792c31d8a01dc15280010406031c0e98f4f007a05c43f1827f20dd000616282a51d8a03c437c93510002027c17082e3007a3c5203bc58b091617aa000c6ff0d361be49a886f71d8a03c404382a5013e0c4c0008077085e106464881671dbd064699484e109ce1e5410381f31bd6049c1cf853910b60a9444285e703221f2c376471584061bf4397419181e2011c04f86b50d761c5437e8203039e031c0ea81d103a6141c0908e0d06aa38ec0c8817120f20d8484941919dae0644768485ba65213842738795040e216c6bc86ec9c07380c0b881652111216e34481f309c2139c2b1842f0a720e7c994812709c2139c0f986890ac6157c3ca82071dce011c42d82ab022a3d540b281671cda3ca27aac85d1cda3b4242ec1712159216e078885b10ba027c0bf86bb0dfa080c0ea81d31dae05c48494ee7840e1e540f9868909c2139c2b1812726520e7c29c8ec51dce35e43768ee905023d3e2178ede9af3138402f8d789dcf03c499484e109ce1e54103805f024e0e7c29c81d304061be49a8821f1af21bb2762cec502e2059483e4ec59dce3b4a376cec502e21bb2774c0f1043e1fb435d80c70dfa080a773c1671e653b1678781671d99160e2c18338933b00f404f479b823a053a103c39f0a72049c07882070df64da43ca81f30d1213842738563265210bc20c93630a720e7c10386fb0f362672648cedb1e9e3d5c0e984a30ec9267676f8f5f20063d4a3cac1f309c21a2427393fb0abd1a461b981c889c34ca40f986890d2213840b685090ac6157c7738d0c890b121438344e181e24ca409380971d161a4429c839f0f2a26740f98689040e1bec3688c910a12158c2af84e11dce3b224cec539073e03c4348812702d6081c37d936926c51a460f986890d221a249948127012e3a2c0f9899d007a43dc1cf8ec103e61a242a58ee709c23fec7f4817103a24bd2760c1d302ca4bd24cec1f321ee152c773899d08323b024cecec51d5e059c279899c9dcf152c0f684eb09be055a130c58904c123669dc83128a0f49fc7778165209113862af930109d50eae98286b6824f0eac33c93610d1207cc270819f1eaa049c1e593810a0e10bc826450789c2017c0cd93cc824f14e41cf80f12652138402f84e70a0e3d541d585cf0d1207cc2af81a9033e066c09393630d5e4f341cf86fd040a075446c83af208923669fd90428a0f066c9e69396824f1a240f9855f0a72049c1d793cd1dcd049e1cf85071dd23b5c09381428a0f075410286fb0f36236498e850691b33bbc46c8eda9eab) (ReplayFast.packedGroup 6 0x14a448287b3a28e2ff23d7c5e911c5193e0ca8c0f17fa44943fd8195181e193c5f88527098215043d7920f26fe387c60c464f93be2ff460384d7178e2ff40a58687032a303c5a29285070e1e4c5ec87b3111e4a9436f8a688b4318e40ca8c0f09fa301c29091ed17e2193c5a387f509761e8c901844b24fa16828f6c195181e301c29084c1032a303c5fe84fd168d437e0a590dea34f16b415d48b1889222c42235147832a303c892c4ff13bd43c60ca852ca1bf0e1c195839ca1af07e42424e438bb6390a0cacbfd268e30740ca927b0b7e305456f84cf21ae30622d0cc151d0248320cad347183a192460c937f10321ef42f6819517fa2f1c319850f15be099c86a85a1182a16fc85a84f323f5256e324939912b6306286bc64321ab4b1c9bf509786561faa7c3c63f0931397628584ea832b4d1c60e819503da142c0ab812b823e04ac2754e1b8d120dcc70d87948f2314940be87909bf739743284c6f826231ba4b8c56d25251ffe2918872832b065434287fba68e30720cac5090ff62f947cd81951f0e2f1c32092f324f11fee6fd92f312e2307431a86510ff61ffc3508763240a2e645ab8bd906da19a47f88971183a18d432887fb0d424bcc84b497192e237ec97990d492e337ec9798c190c7a17145ec89710b9e17744bf8b5692b7256c56f50d58c92197c2dc8adf1d020c440ad497192e2056a84bc9710bfd3ff62f4897e8b3f159c2cf4f878b9e17744428b5692e30c4456f419594d219a40ca8bd902fa301a19cc57d12e20ce27c2c09d0a56487c15d4e55861639522cec56726fe3ff42ce48218bb220844364385870a17e27b7cf6f1f0a3e1a28dc5230a3541d6088821ca0c3052c370433986520ce26a0c5291a81414ea148e189feb50a47354f83849a50a46d44f81a1c241b40b28f1881970c4406542e7844e0b9a7bfd33f0f713df61c38b749ef709347bc47df8fbe1ef42cf46bf80920fb435f80a09ef318c4394866d0f3a1cf47e5857c9eef09345604f7589fa451a7b9c37d275d3d2e8829125067e4192754c16502ce3aa2723c1d303fd22ee0b68e468aeb31fc2ba9287117518562b386430c29131e19484c68b4b16949354f499e9611b47a44f71905e425a7b7c0971f0a418415890749edb469c9a6886c9ed71a244474f6988ba502c2214f6786ae113a7b2c16d15524bbc723469582361a5279dc1c900ae071a3abc28d0ead16362e491ed06b115be2c6856f17093bde09081929deb015ca074ee1824207740c94ebd820a3a5602b80b48dc304d40ba86e111e539d63568c329cdf39bc73a8ef504fa437a73ac28104f63bca737d0d71de209fc86a4e558bba03749604e43898217e267ac5df0ba633d26f2c631246d378e5978569165536e66018ad7169e4b046024d338a5619b263fc0350046050a5d1c095095e39ba4f2c4cb09351f960f492ac8fa73cec3e98ff502de3b523e9c16902c63af23cac68906e6378a28dc4531c5e146a3bcce031ded0cd615985c306691d5e2e880ac8e63186c959470da49e42c2385c3eb0896364a381c28d0f291b7e2f4809a8dbb17a45d145b785fe39d2282c4870b6d103e4f2837f070e27da180c373079509be2a6826e85fb08cc69982da857b015492142738942103a111c115044509be2579248829b0534137827282a7054c92c83d684e714dc7bf426f98fe3e0a111c2f32729073e07b81711c4d0546770840c829b09bc7bd81cf02a23de43818f6d1efe07b40f781e903c63d947ba8f671ed20cfc0a68e9502ca1f9492b8f810d5e088a0a6c1511ef209cc3818f6d04de3dec7bf81ef1eea07b47b2833f03c63da40f48e43039e14fc0b3814d01a603941cf83a106423dc2139c4291ef9088e90b841d1eed073e07d80ff1ca90546139826f1ef612843818f6d039e05447be8de51ed203fc7bf81ef03d23dd47b38e4305d60cfc044873102ca3a5421f8f8082a309bc7bd84a10e063db427981511ed2088c0ee81e11d2a3d9c7ba80fb0fa50546279826f1ef614fc0b381510dbe1d5c282426f84de3e020a8c1670e063db40a8870b1ee509be137843d1d2909be3bc82731f0209bc21c82fc84df1c0c7b6826f06023d9c0f48f7e84df1c0c7b6833f01ce039436e92e10e1a09f413f8f6b1ee216ac15e8f6f04de165c91c8f828e1b1c0c7b6833f039e03946dc92810e1a03e47b58f6f1ee20af42d54f73867e3dd272acf6904463a526f2c1e31efd1de67ba870b83de3dfa381cf8328023e0217ecf7d1caa05c40ef8f6884e73d940f68f7e84d30f84277425381f61c2a111cf8108563de47c1825304463792129cf73247e3dc203fc04100fd088e1398f6d05c601ac21f84371efa3ddc1e98f73071249147b5803b087a088c13d8f7b0942040447a92730ee61de47b393450e064b84134833f1eea094c1d88e351edd09ce7c182fd0b4a09cc01092449bcb0dec7b24c7f896e3dfa03fc0fb00fd1c5625793fe84a70894153825327a637941ad446188c20e840ea87149873414c61c838718fd414e1bf837d18511a6e34d837f06fa30aa77bd0f11dee05a48294feb986e0e1c63e4f8982d205bc0b88fea9d0f0db47434eb99d72058c7684f859f0a0aac1538f889f0b3e14154906282a3074c2798150a743008405a504b81de412a149c2931dc200542064e8786d2079c1b149e59d0e2792147c28f1dfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabc07080d1064218dc0df85bb00de0c44422835310960a3c4448ec490974c0c06f80d1043a224410b4845855e01c403680e101a20c8447e872a8c6f2254422884b24f606fc44a883f055e16ec32e85bd12260c4431b484b837e2254267884b0cae21fa49dc07100da3c82453c08d0112411a0e2c0b7038917ce2f39232855f060449d82af0a1e229a157c5f3055e228c49d85bd114d22561a981be8be717cc44a48a5829641622f9c0e100e601c42d980e30be5225645182af855e21fc15780e10b2e038c2fa806f23f6225485a80e101be0e6c036816909e64dd47a3489580e601bc0368f5302d2427a43fc0e101be0e6c2cb80e30bea16ec418837f23bd0abe49d82af114d196e037806d1f123b2c0b18eb2855f0abc0df930301be034432d88a10ace229443f889524fe085c14b8844914b176407080d10642208c2dd807300de01b4889893f1d8a056c3ad84bb0f76110c1f592a0912b225415788a1114a1764317807300da11bc3ee85f90976110c1f5938508d6210a157c93b055e16fc45342af80e601b4157493f8b7601bc036830d1d8a497249dd329037d2456038806d050209ec78f49018f761cd47e58da891f7428484a48c986ea02c42f482dc91230dd42f393b0907302fc713463781c60384039806f0bea22420dfc1bf030220fc2848839106106fe31b81bf09ee24544ae88398b76038406f837f073620e20dfc06f00da06fc3bc84f78a1206020dfc0e101be0344038806f043a14240df839b119213dc84448c981c2037c0df839b0b7601bc036926706fe05a484141bf81be034410b806f00da087428487d3036a06fc09881f30b76232431a8fc711f6381419290410a02240247fc83900e601c4996833f09e6456a41cc06f1072420c27991b2907301cc038806f1071234632486629113142c0c046378c6e16f407080e30bea034419088d11112431c8cb48d18b7618dc2de80e101be0e6c07185f506fe46da448d081233a13cc8d24839a65a42422ddc83901c20344038806d003600a42dd893f0c6e16fc448832104be240a31bcddb030116ee2dd893b10720384068807100da2244190863712061fd411f873511fe506c46845bb8b7620e407080d100e201b44488321179116ee07080d1003600a42dd88910642097c41c807100da240a499c5d10bf120e60c0883912660d4a49cc2811e3d24ce07180e1099e143c49d85f50c7a24e48fd4839907247ac49f48399266140441c51eb9266038c07084cf127617d431f807300de24e48f584f3216924e62df893921aa224291cc05f271d47ce19583291781459e2f2840322cd04b62df83ff0a1a04b432f4fe9a86a4d3c2fd4fa78c36143495947fb92e613943fd4f99974e3fa2467c8cf1f4e06940ce8f98820347cc7e981011f8547ce07980f5231d43fe3938c1c9e9f43fc29f91f2852711d402483d304e63d3c1f7415189e60a4c00881509f43021c0468fa087cb12bc1f2523786da0d8a7dec08b010e02347de51dd8a1213c28edd20709dd466e279919aa143476c27991dc9ee313cc60a482f905e3dc47c78475214147962f489e4961b128424f91e4959b2b341868b0ca453014c12f52258ac6078c2ad521f8a4615ac45646158c620934a0c861488df1eec34b875310da11bc741521780b2097a871c169245136660b490e2982b30546cc8d8e9e63024c798457f8ace09342bf520d86d60d8a8d8c395236139de18d918e9b7b36f41444807900e39da902c1e9095e4f7c9574d139a262ecc2eb8d4ea407176c40251ed89be050a648cc910c4a4a4a419c1771065203e317880e9dd318bc774514f862250e27fbc62d27153afe75f81691fed451e7c4816d1d5f059c75751258ba20652878c5d11c653dee2ec8f7aa133108c9b04b8b82fa2e2c9dd4f67849a131a07cc0f91ecd3e6e0ec81d721252ee61bf837d17713cfe194824d168d3b861948b469d7b0b4c13c872a9d1f176458a4e8185d60ba48a14e61833a2e62727c387275d374e1c392989b6b448c598419f83a2067a6b5c5dd26e535761b99098989717442e44c1d8bae393a397c5230e5d297e2ec8a5e869715dc1a545cd8a121732002c1d9000930663448f9a982b12846ae4c0f822a35aa603c08f26652ff607793628cc300f433048df80e2237a00ec03100392fc6342934097cb06f475e4bd9836a3b820f2c1e525b92f1e0848f3e96af0dbc730423b8ba608ea5a3c5d3287d1f062ef87c0968b078c0ab48658c7e219256fc5d7289129a62f092de804b058c625401d803a00921edc5271ba509a61ed826893bf0dac97c499d820a36924adc62d0c6230223fdc05d2499067e078819e8f37075c3cd47b385522672353c1e71c890be617c8db48c9f142c342855a8b430bec13b45918a824ac428b419597fa06542d08c1c832b16440ca8c0f0a42301a2c8c5910c9e176c7408bf10d4e17b487885bf23f91a9e33a92248c9f164432786a70cea4af2353d0f1183217b49bf8e8f0d4d193e0ca8c0f0f66193c5f28c15120a07ec4ef4591832a303c2c88bf10982176c293864f17ca14343fd895b0cbd1fee3278be50b7e2b7c60a83110c5e37fa2c8c7fb0b2230543178e8115be0654607864f17ca21ec603923513be14849f58b5691c71ebc04d459187f616423fdc7fb0b7e0fec8a7862510f51fee5348c150c9e2f940ca8c0f03f2) (ReplayFast.packedGroup 6 0x21cc3db86090c7218ec2bd8c529e43084c74581210d213c761c38bce9e2f14241a788e896f72dec33f4f0d85160da216ac6750cee0b52191c2c9064504ae09581588f23135c3c8418588a60612780cefb1e022922782c521151d3c062918a4c9df714ac2928b109de3314c28089ee9d3f420c0b48f3690830fe424d47c98802017427846f9828600e41f9890e840f081c37c8e9f217117de1b587c8817302e42fb455986ea063c43081cb06d2071c0528559076e060c4204795869e1e52621c52b0a4a310a772c177012e1a42771c21301353b56293933c9d8b1a249184ebb8792157c0bf85629d53035407484d299e714942958cf29d4f035c4584d4b81aa02d22fbc5f712a21122680cd011a953a8e1f9884e8a27177c2894e9b803e02da739cf3b016e1a42733ce2d15ad398e16a921705b1216e42d84ea9ba310046e845b385e616ca5c5c4d7171539162f18f84971714945c5475d8dd21d749c14e2b8bb645ea683c5db1a0d386e1bb828b246d1f263e48894923f057c48f4def86ea02c40e4439d82960e72640c17d0a4a32026e5c68904260c026c4c5d92639355e40b867e990320149ad93a291d3084c43888e918312eae8498f4302ca43d25d1c62f235d1b9637292c0872f0a341cb4b6583ee13fc8304b578f721e341cb4aab89e2073402d8e2a93bf1bb44abc95721b205a482749578dda3bc24aac32915bd25262b38f82927724ec4a4846d08d23f3a4a4d1b908ea3f42014c0291d4e11a423a8ea492773f4c8e384712375247683d906505023b52038c0710395245695686909227506c479823f0262244a10fc647043d244e493942111910abe1ba82ae8ff70c9c878401b80361fea487c01b23b523fe00d8f3091fb006c4ef46a780361a9a474c01b1c35228e00d8ba29143006c7a842238036088a2dbc01b0b6d1c4e00d8712913f006c6e5489b803640fa44ac01b11d1224600d91fe9113006c85d486380363202430c01b16ad189e00d862690a7006c6c447c980361f22427c01b1755033600d80cc9093006c97b484580364822421c01b25f1210600d8862907f006c739483d80363912418c01b1aad05fe00d817e81d7006c075482d8036485201cc01b0071208e00d92068cbb1a5c3e346378c6e428a32dc1f9221518de852865d210916ee22988ae8a2f3ff41a544f783ea04d44a4417b8ace190c0bd44bf87460a2c181882a874f17a49ea430f849a159c193942b26dd06060c08e98855f17a405882da830343fc3e140e388a6210a06fc2130d21034692e940d1ad501ce25f825280e3399c0e6406f83ba06d410b406d8036023c01c920716c900ae1b092fe80533d24751401b830200a4068807100de006c416883f1046133c48e802b00da13cc82f824d109216fc839406d81a2006c0c084cf123a13dc0388f350b7e45c2015c02901a201cc0389109049a21242df9168804f13cc77d401b89ee0604015801b004e01b40a19111183101b60c084f709e2034403680e301be10bc29b864e80db034427b802b0d0e197c324861b030200a4981807100de01b4013801b09d213ac0a183732762084c64184bb0e620abc395884505ae00047548f96855f228c52f88a0805300ac068868700510346068802b00de01b4013801b069e208c27b87d30ef20abc0a143058d120dcc9a142af84260602147c5d5113d09662348516837f44ec7ae827d22dd03460688180824f099c70b4029803600a412c802b06e24c0c00d802911350346068812710c200ac109806f00da0d3c41885090ef1049e1a780d11062066c037806d004e006c0a185090fa5038680b8ebb04fa4032068c34f0a120a3c0df8fe70fee0344316802b0d12158c265883d0bb645ec42040d1907e00ac038806d04260abc42480d111fa240a068c5d90c7600ac98180e101a201bc181831d076a0ef409385e9059a23fc427883d1f1611d473142af804e006c0a1932e851f214c0dfc02b003601bc03687d3004e06fc3bc421f82960c9c55541bf8426050a015c1bf051e243c448802a82a70e9c816402b80560abc03681531e1e24544898f3282a7054c157827f122622220a9c02b0c6e0abc0708071202244344868915229500ae31b82af01c2196c448890d0056222413f828112a900ae070865b055e2244486807100de01b40158ed300c73b3c13d8ecc8057038432d82af01be224444a890d01a2085c0de81b50336060431b85bb00e601c4036806300563c5c78d8ee31d3a255418783050112075c10f86b50eca128449d85511e3900ae070865b055e037c4488895121a034410b81b5051e06fc039806d1bde09ec7978ee509e600ac13383510b7a255a015c11d03ae01b40398f2f055e054c0158f0c9bdf038432d82af112224342dd806d06223c1244ac637055e0384037806d1e0237bc486889504f641c26f7c16f02d209f47f6495d82de05a47f9489580de01b481c48918052006c12f828f112206fa32dc28f0c6e06fc037806d0052257444a91470cb525764898637055e01c4037806d127f39bc762817102ce1bb413d8ece912b367c448c5bf06a5222631b82af00e222240b4911f04fa452a444c07100de418c43fc27d20d50c6674d8def02d23dba147c02900360a3c157807100da0344070831904b21caa425d27b0a1645e2422c07100da0c8686e8eff04fa4392147c07100da)) (q (ReplayFast.packedGroup 6 0x471e049808f05b146ee0f485369d473a8c44d51b9a53647b470551af8e6a1d2463749e587f22792823c4cd254521de3928877208d2a3e33f8385151e205a1e4d2fd0791469e08792a2a33b185c33d4e9b806e4d5a637d3bb18de0d6a739ce731d364ab28cbc3f91de11c5626583f925b2142471491dd0ac61c5497d84949de30dc4344921d1c51152677885290a4229c2281c5030a91383698e8e0d157d37d63168df50c1246ba48fc25101fa247a7a4c30b1e913e9e2848689076207bc2b184c90a6d3c164878f0491431484450412d9f4e04b28c4c66f0a5a158c26593b7002e13249bc446f8bbe11ba461c5db11853d563178f54a30318fc93a4aab8cf22aaa036c05700d905ee317817a861f18c41874f678bb23d9a709c63f1c253b0e1268ec2a2d30c9c1948ae29c8b0c2c72248ad89ae22b28a5c0971d15369e6d38c3a9523284c5488b8319cd451e18582baa227008413a5111849e2b2262bcc570ac5227e312889f09dd3a6e74d89149e43005c1d784549ce7084c1b98e728b1f163c30f867a9aeb35d400b491584263c8448a5085886642122acc845109e00e42738558a21310bc219855aa1ff469c39c447d8a5611f287ec1e901d543e660c8439254d2e0e27f92a4959b2e0c5664d4f9a4634dc6a7872f1a0943d6049808f019e036c92840ed897203b416c405580aa49149984f2f9456114c50a4f1b94ce3c6c13d8f2e9d0f13044d84b8386222e0a390c72105652d5e5ab8e9883cf51940f386da83273a1c0c9435f86560d7a878c23320dd439695f83008e2f191c38b432380b20c8a86ec5db19f12e0e1858b829d1f176c74750d5a1aa2a9c2918a94a1ab14ac2928cf6a18f17742ec8ac6948329042948ac4a18b15a42b58b388cbb3a0c32e94349fcf3f9ca169434a17720b42b147178e2e0f9a844c9292112490a85cc5dd0bb62e3a852cab50a523522850c5690d31427e2e89314a12b2ac42948d428a8f151c3925091804202ca428c85111613fae559852b1a113bd674a8ef501ae4102547c4bb151d12b62568492932f27242928996960f2c1c7f546d78dae3332838d071212207ec5564ef7a8ca079c77b5091941e41c4545508d934a14a451941e781ca0a740f35055a4ee35aa77ccef902e2059c76b4ef99df205a482a439b86c60e6c0f3c36303ce4982830d061134942262688562a10b10bc2b1508182de3cda73ac86d1d2e28ea63cc0e927c11ab673a83870d5a31e274fce9f236541c60fb81f519b541962ed85d91a09418651981f9141d33be2948ceea08f18bca0250418496110a81fcea90885405e29691d088b718f41c243c387861a421f4c45b07d136366c691609fab07440e986b725ae1b0257bc09d15ed266e1c3899a9ebf3d7c4bd4fbba0ee09f47dd4eb59d6a09ec75b4f319e6226f27afc8cf04fa081a7a4c2491c893cc64db89b10cb226d2468c68711a13c368ad816920d939867ea912b055646023a2d0fd1ebe059485647058e0a1d141e5493992724314787827f223d24e68a589392219392689d91a305023d720a9ce4904fe054a724d02102c241ba6c6d19719e709fc7a04c8781aa039410c4c578952157a37fc14b18d5157637f939b0ab9310e07493588227044c2694079879e0f2403c82f11b191f7e3ef8e42821304248a64a9f867a1572549ccf31525243e29385230a562a7a084cea1080617947248b8500b2243c24080b301ae0424993927c94f729ec295852314fd29ee643852514f52a1e62b8cb70a4a2a1a547c7bb0d2e21b49d288c0914314942918a8e90c323244158e7d0dba08b4049806107ba228443093c685db0bb473093ba94db310c536852314e13bc6539852518b511fe1f5847e99af34e466b4df58ca21fdc7a44257a29a100c2408257121d315e2958523151128361928f0c93e7135c7a348738bce1a2c91944ad895a110a31dc36d0c75204e2b4857b1b7e1a623ffc5691ea919362e887528c770cb414d92611d0e3bda1a6ce850ffe0d344f9850118ad0d3631d87ff069a283432887f3241e37ca1a6ce850ffe18ec27d864d025619443fa873509f60d340ca88f30262058c27887d3086e42323ffc8131bea27a431c89eb0ba21ffc43989988fff204c7428df513d213f44f685d113d618e42e687ff13cd37d66fa8e8510263bc4281850114de31449978131189e14942e88ff717793bc66fa8e85102614045378ef10a4a313a778cef10ba64c726face8509f6204c28085031e6231445de85cd1bea310409885d5189e148c7fb4f319d0a204c280850318a213ec7788bbd0ba617346208f310a46313a798cf31206e3fda409c63b10254046126941a96ef0c2c5bb500d85b64f2416e489f828204fc44f4ff384fe4622429ce7d10a61b7255ecabd271209245a449339d0611ac49941c5a6ce38dc50180d303be07127e8c82305361dfa097c15926ce04a40974f059e0a2a327e7c63125a13e8631e90d48f6703bc3d94d5f81fe357a7cbc689251d00ae0f3802a9f0b176474b4f5381123e8266cc4dd19b13d46972801f260a19cc334804f00a201c22c8c5210b212e863188ba09e9318bc39248e78ba2239a2b7c5e50add1a560b7869488c303f423048ad8a4622b27a3c6312855357e2508d5e9e87176487c4895a59222522c0c2af0b02364a79ac023015e017c5c248738a4a21ca798c62d0e4a) (q (ReplayFast.packedGroup 6 0x20ac36e4511855a02dc66f818b0a221b761868bb48a230ab411f830311921442156c0b719be0df41d187630559144605b8cdf06fa062c1ba85110dba1d8c3a78b990ebb07cc63746dd816e337c1be881f23fd0ab631880b719be0df41d1875d0eb608fc39a874927763554098828b0dba19b41568bb50f8234242ea8d508f830abc0c546dd851608fc0c586dd055e24948a68d4c8dbb34242c7c5231a751446684928909ef306c31885db22f634ea0c5c0b719be0df460d8ab309ee28f205bcc1b0b1e2acc63a8631016e262c0c585111a8e14a479d866d0e4a1cf43db8d5111e62d04098937d04ae3532288c18b0a2232c43348417016d062e60d858f0c6234247f585db249e163c5598c1b031631d21fec5e910920ff4429458f9aa21b742c78aaf1a8d163e2c787948dbb02dc63a844b1aa234ec2298d090dba12ec2e88b8c8b1f14446588377071e0e442c78d4d1aa217443e08ab30a2232c433480b70bce3b146a388c108962abe42c8d3a918302dc4c58d3b0cb2342442486dc8f8331d43208c1b0c6235f495b458f98ea19041bb8c1b1aa219fc40b87bb217d14461af8511156635f463a8f3b0b1d144660d8d5118ea0e1c31880b70a22179c2f685d1193e163c76290ff1a8d14466a68d510ba615a43178c75065619041c3867f102e1a5c3f488c11a7614443a9474b8c820e1c48345f38bba17ca35bc62f1e91062e4a68a3c816f2ed40c580b71566351c2948b411b260d7e3188c1a83171a2438a835f1a9a35442b4892518ea306c1938631176a02dc5598d091fd6027469d84530f820fac693818b23ba135c0988aae86bf354469d8c75183602dc5598bb50d6e32c40be835f247e1d2a35bcbb50bae02dc5598c1b0d1231d4334836b0d26342404e8b410be742c412387390b5a451a2c7c64124e902de60d8b7b176a02dc35b873326b62dec3448bb51aa2163c2f98cb08d6f1adc6a6941d18e902de6848c75064e2dec1098373176a354451e924d0f4a496409883370e661cfc6938c75064e1fac1bb9251016d49660e38d2724a305dc9158d3aa49b31d491fd28921622d025bdcbb518ea354404d8cb10c822dea87fc5211a7542fe9be8b409e7717446a847558a421d542a287a903e642fa6bec5251a751ade60d86891aa20c7c65883290be61d2c9448565168117ce194828d1ce20d640bb8377016d163e18f834b1a9902de6e5821306e6071c48881310392041c04b8f3b06061a242c78bb5016e17742f98d4d049e43fc19d45f3863e1a4c65886b71afa0d5c363458f9b96084c1b981c71222072434480b105920b3491f85f30b1e005c9f490f8a47f0e64762482189fe208291cd20f11a948ce2e89278a0af2e344f745938b2619c43154b89a68e2e2243fc87f1271379e9f288d48a9f013c16b854f0996379a6bbc0211aed080e07b80fb20ad06460c88202967b05044114191967a0644a368b589767505c9aa4b3d967a06445d951db83de20f265ec6491979468e2ee93e2a3370a6c04d4d8189ae360283ac32706fe50f26d5cdab1ee53fe609a81f70de10a0e1858267050642c26eac24d20e9170e18585c296f71c0c1c38dd4868719045bd83428b87091c60e85c3187d287e1bf8a1f1be5358e4b38d6296fb3fe4584830b16f945be38385310ab50bb63b1873d0e9e0bb27becf7d16cd266e4cd8998820b0414a0a4be38cea126a55ecabd27122f8c1238b7c86031a1c18051638cee19d418d8a77107e0b6a706c5b919f92d2e706944b169538364c68e0ca263059c0b48efe8a8f17642a340df812e037a2c0c5d30c5e3ba4a0f872907d608fc3d68580a207476c9bf507f928a14da83ac3110eb9416e3188247229140a61248af49acf093c6b34f898d121a4a78dc63122913c2e2848e0a9df327441468a048efb50d43be88f290bf01646f3885f05a2153a766c15926ce007c069924294cf299c8d149c586160c444e24a67a33641fa43fc87f14ce3b3413d8f1b09e63b3a766cf0b09e63b32533ca67050209fc8814eb38306001c9a985f49d5f05bc82d8d0d82d23fba012cd0d1f123abc012816d1d953abe7c48eaf1d6528264f6837f14113b4e89d91a304f645ba43fd07509e6418c43f8ed297573be45d5493f927e24e27a2d3f509d53afe8148f2902c241e25bbcb7715820c345814b7786222dda22bc0e908ad2e4e75f8b929daf44c47a2827d22c53afe75f816f02c63b5a733c1cd1cce072a90ac233257e0b4a88dcaed02962c7a83acf1b22353b9e77389d0873317041cc4ff986220c345634571934e0c344d744158ae2102471443e9882a0fa22b8c5e70ae209542c944098c4a10244114e6783ba41d26a0c4ff1a8137e62ee8b589b2717747fc93e291cf18c456d45138c5e144a410d3d926be37e2299c3f91cfa364c25d85328e17208438588e69c5b0934a0f4b55a8be2d52677c195049a33ba5a7ce671c5a09245a74cef832a093c56549c199de269c12689c09dcb298409a89d086b71ce439985ad26b60aec772835aa41305f4604520798fe33628ffcf070d0147b60a0923909dd3dfe7bf8f84a3d7216c75151df96d6213c202814109e114ce2258532a3b74d347c2490f8efe13a2450c90f114141062f691fc9e0b265429289b499df093ca2d44fd958a13f456048a19e0a228467748778c5e21da266c0d7099a410255ec5771579) (ReplayFast.packedGroup 6 0x4554250835f802a1efc836401583a6391c27980150ded0aa6050843122a5086607a843122b1028605080ef01e2055c78c40a18336106c29c80a122b6077c8368219087610a48ac91550942164a10cc19b0a7201fc78c8d7322b2155c87080c91c8d077e08f85b681931bec9b48bfc81430284836819b0192119c23a847122b24edc8ab40c9809201fc19e814f0f7e3c62050c0c909e645548ae84b30092066c20d853900fe077c23380a083bf12cc20d8049033614e403f82190143028435d86fd1c8e066487040c9883613ec47480490336077c3bb86bb019202848aa8467043311c422841df8336106c29c807f24ae1bf43cd8e47218606d487040c987a6012429c807f11ea104420683d722b245742cb80c922ae15448b090e11ab60a946079145055205548a1414f97fa03bc6b84015a6164bac2068015029d062607f807f007a2ff4355935101423934233851082bf0cf423384751d2a3eca051c07f17fa1acc3ba80a309e6457483693f121c2357c236932322ad028e03f80a322ae4c8c8ae40c78846457a051c18917f901fe0af90e1018e3c64051807f07564562063c07f22b210ec063415792524382063c15f21c2031c494901881b7050c09284e8818f01fc8ac843124c502fe8ac8093887a457a03fc35f0126057c870833d1c4608640ef845f1e32055c19e835f02be438410c81df042e036c05f80c70d120e7c711809308be0a9493782cf059a451448188d900fd077e04984b902be43840ef8f190a123c3206dc21906be024c0af90e1067a388c106845f1e32036c0abd2fb285e406400f816102ae41b206dce23067a057c870809306be0864106845f1e3203ec344839f01b64554250806b059e49bc88282c7059a0f4222fcd950b364e3210cc15f21c20cf41af821903c645721afc35f083714b48ae43d1a28a240c96a914286bf024c0af90e1037a40641af8f1902de456c2a6915c86bf12e404940db812612e4049815f21c20d7c80c92fb037a2f9478c80db067a0f440ef8a5d1de208621e8cf1909c23c321afcf1902de13848ad40db8126057c870833d1c46036c80c816f0835036e5f281bd25f6124493781df09ce3c32049c3d101b641b4049915306be3c621e8c09322a60be619e82bc81b70be406d8f1885f3057c87081df02ae007c33940db82be43849f890190126454c0b7850522b5028e8ad8f0d02de4fc480c40939f6611d41f584bb02be438405182f901b63594049890c85f3057c136c3d121c1024e8a880910126025479290c3228612541ab891a814709b478c8fb3228a028c3b5826d1e3245147d9845f014711d435c871901460a94154910505f2458222fd1451e3211d4024815f21c24da4330845f1206182480c90a922aa4fc42138f0c8c13057c870816f02c2456c8368609084e4552304c3d307de15dc95593f284db3ecc8af843f0856456c136915487a34584431915c82bf0cf41e88f190c1241b40af8801203119ce19e92428c4711d435f460987a23c6419e8d6f0b6f4fdc8ae43d183e601d41e8915c8b2711d43a38d5286bf3c340b0835e8b1f14fc0b892e7039d163624f9156867b0cf48ae45118e0e455a282c43322bd0f4687083d11e311386213915e89634fc4836407f9e32240c03f91048903107c78c445f9776198222ec40922a5114622e91568837106c8ad4409883a457a203d24121850fee82580a3054a0aa488282f985f2450a1e8cf8102d64fec80c43ab8872457a1bcd0c31c6e41b21afc4e720310d663178e0885b702c42f489e485b315a4058849709761c2a161c37f19c9095618582490dc9089e33583590b1a1d3c30482268487307446b872283030c2c124818084831a1c2df880a844f207c33f420183960a2c6db41d986f20ab2054c6490cbd002630f85e71af219a42f38009010209542c482c309c202a424d40818c46187c30b862107f6164a004c61f080e19cc1fb85e700120b6c71c84650a0a10dc04040098ce6179c2c4800905b2126c9ae80a9887a0f42004c201001210f434e4009840202a41fb82410bce162406c861f080e0a942498243248649a499a844b07561b1c36486d300124c4c36283d10942089c25885b70d620d5c0ec871c840302a430f84070402490c22f420187ee09042f3861f080e0d7c05482a5081211442c4849324d2112c121933524861b241d586c70d621b4c10080090d8a0d5c2508bea8487090c95c83d088a31624249845102f1117e7ea86c288a30bfc34144098d9610f400b939d07a10d7e2f3858901ce0d7c01a845f264e07bc249843d030d0d7e2f3858901b2095430f840707ee1be20c5c66927564aba05bc451031632c4334851106da0d7c90d80b70d160d7c288898b090210242018e2888a30d7c28885e9016e337c6a685d918ea0dfc3208a8f1aa10d7e1af8d511a12349c2288d3a8a2312fc5598bb5016e337c51e81f501a113de1bb8894897f306c05b8cdf097e0dfc63a44bf9a7612fc27b8d091aa2122e229848a89ef12fc31880b719be397c5da8f3b0c6220246f2866d03e60c0c39e892714b2232225fc4bf176a02dc66f830d07461d6490791fe897f163c68485e90cd60fdc6a68d511e0e2a3a156c2ad02624eec399873526b61d6c25f8d54855b02c41ba8927039607cc419418b983602dc66f82ad06061444374896b25120a2c27b8d090316)))) (q (q (ReplayFast.packedGroup 6 0x24407d404fa0da455404a9157008e406403f8f19007e019402783d680cb41b48aa84f322ba456c00590e10a9a078c9c89160809f1ddc3bd92570d6620e465d404b807e073c9b5868e801702548ab800b0946127c8aa80c722b1002e8b0811722a2075403e915b22ba02548ab808d008e406419e800b1e3200fc07b80651d0223fc0f490c3033a1a52005c093001500563b786d48017011c80c915d22c20cf408b915100f6002c0278e8111fe07a4861819d023607b483681d500fa456c03f91590a7e3d9400a9153083e4552005c09522ae019c005806b20da45540509159083e454c234804a814301ac051407ba2ba12dc03e80471c4603fc07880fd22b23ecc8a2854f1c1639fa027d15d22c212dc08b915103aa01f48ad809522ae0234023901900fe0cf499d93e70eca1dac9a886f700f63ecc047804f0142066c0ce80b52186119c0f480eb05e645141d082050a7e4564212843122aa3b648a940a183aa02548ab808d0eca1bdc03f8aa9017d01ee0ea8047203201fc0d280c91b2e02840fe82a5228a0e7c607406580ca4b4c0e7404b812a455c1ea80472032012c03f83ed0eda01ec09d819b033a4e7c861411980fa011c7c6411780fa456c8ae809522ae011c80c833d022e454c02583d5023e3c6407786ab0ed20fb42388118823f024c08f4117823e055c07b8047203200fc8ae81ef067a047c254883d228601f48ad81cf0d564d4408b8fb3034a027c3d982a5228a0bc42d54117867a045a08fd15d067a032408ccfb3022f023c07dc83122c103260239019034a011204ac0951f66045c87080472032069402280fb22a6012c092807f0192119c21d814f1e3102568ae8095023e455204ac11721c20464241915908ce011c80c80fb22a601fc710817f2186022408d81d1033a04e40c4915d02be025419e82df01d607bc8a88e8105ca451415f9091053906260239019022e43840bf90c3033a074408d808922ba057c08c848322b2119c07d9153012a01fc19e8e211cfa071c1b7813905be03ac0f791511d020a448b0413989420f4c03580ff00961d9499d930716da1b343b393390a7a04e41f78273048a151a0bfc15f237645720afc4af22b904669f4915c822f046409240fb824a011c80c80fb1f66045c02281a521c20466137915c81f70494023901900fe0cf4243805b016a066c0af8f19007e10b48ac80fb1c4e1aac909811882bf10d4092d15d008e04947d9947307ca011c2754125808e049429884f0824b011c80c804503360684861915d248200d4925411f89660f7c9934117885e457a022c0472032045c08f8125008a119c383915c808b456407a80472032011403f880c824b456407a80472032011403f915708da203208fd159008e4064022807f22a6354c35c86d1023304ec0239019022f046408d83788193129419e84d30a964572051c42522a9028607e8116808f011c05191551c4612d48b04047808e047c86180c901423c64028814281434384050915300fa456c023841b0a7201fc07786af0dfa067c1388fb2819302848a9807d008e106c19e8e2322ba154c0f1855122b2057c4948f1901923ecca138e9522c20b3c47f890f00d9047e8ae80a100fa011c98084e881df010c0e740a3814201f48ad8047083614e403f84e9024a077c83684f320061e64975879b080e4572050c0a122b210c478c8047178e3ecc204915500fe2ff435786fd0ee201f48ad8047083614e403f900320da047c9f8915d2482028a050c4090141028e861819f21c1028603e8047067a028401a83dd16d6455c6d28fb308da032417c8f1881434554023807f067a0be478c80a10f164da45fe8fb307f23a52050c0fb00fa456c250841b0a7202842618fb308ce028a064c07f17fa1acc3ba86af0dfa1aac9a880ef008e106c29c84c3093e45748b09157248202541fd90c3228a067c13640a1808e2f1c8ac833d1d2a106c29c80fb014101f6284841a808f106c29c807f033601f47d98057037a06ec87090c303a2011c8a980c922b203fc0ff86fb26d23c543398f188193011c8a9807d1f6606f487081bb2186074420d819b0a7201fc0498f19008603dc97481fe808f01f47d981bd21c206ec86181d10336106c064804702af10c478c40478a7201fc07b81ff0df64da40ab80472209055e2468e2310be4572064c07d1f6606f487081bb21860744044819b083614e403f915901fe07fc37d870126d21dd4064915500d612845b681571e321cb402380a1060e4414191914482af45640649155094201f47d981bd21c2106c29c807f033603fc19e843506be456a064c48100fa3ecc0de90e10376430c0e8841b0a7201fc0cd915901fe07fc38087750df64da403a872d008e44140508323083a2f22050c467090e1634261407d833602848a981571e3201f487080c922b206248ae40c98192430c03e90e102ae3c6420d809101de066c29c807f067a2ff435586af26a21bf40ff81d522ba454425486a702fe450c3d99144819301f487081571e32106c29c807f0192067a03ec1570142454c0cd841b036a082c10990c3096201f42a8915c80fb3c640778065010e45648af81d700fa128420e915483af3c6403f86a917f901f60eb807f25d601f43b287091c960b7c1c18355072645420abc1570552456420d80a122a6086419e843522b6066c29c807f083e) (ReplayFast.packedGroup 6 0x75a156c407055a10264df83ed17de26e2203c4fb080e04c4705440787da26e415689bf03ae17647fb42ad881226bc0eb83ed137218bc20389b70d0a10347fe89ad06fa0ab44ca82ed263d10360eb83ed1372269c04985e11ef1101e2048539080e291c4d783ed137218bc2ec9413135510260eb83ed137218bc20489a70bc219b439e941d1355102620489bf0d0e101c4ca83ed13720dc44da89bd0ba626ac1f689b90c5e32044d68669243510261f68d891371101e0eb83ed137226f42e9840701260d2c2f889ac880f0fb44dc89bd0ad216021ffd3bb03ad0fee32485b924f50fbe30c8e0687db04b41f4d347137d0f964d989b504b3148c26b8a5f26fe205c3dd87a304b23e121efd42907bd0e4e317839287bf17846b343dd8ae60fa21ebd2a924290f4e1ff841487a304a40ac43cf8ada383212bcea104ad0f362e9881287573aec1e743a180ea3eea0f3c62903cd0e5e028908885ff0bfc2ae43938ba61ffa1c7c5dd1b910e162e88384870730647cb8afd11d2084c1b9843d004a37ac09f8141070618a41c787e503923e9c139438f98323e5c254837320fd0e0e1098689210a13a20d7c1350a5206ba1bcc36f06c50d4e1b98e0e85ef00241e641db8622076a0bcc6691ac205e2147c56b051d0bc60ca8ad917820bc460882f718163f9c60684f506450bc617882f797824d1c6088bf706a61a1c323837917da15a417b43798ba20d4c19185e9111e0a4c1c38a8e86bf38bc397435397c22f044728ad883972cf40e5433da82e4d9a191c32318222d4456c830b032a175c2fd87dd0f7639b4178406b8d2e01aa191cb5119d62b62183c387022d0be64578dd908d22e8a17bc8ad18010bc60968c0a8357176486e41a985be1784127830d057618c40d4833b034a06ac86941a98e7a1cd4336875b0352497216fc24f0bc218c439187270b5a4a243af833b24ba069c33642d987f2132c284871517c6509c97d8a9e85af27142b8429d8616091c6de856485272bec14e829319450a769a3812d194d0a4e14e8ca70552387c14942bf8bb209342c1429d984e3b0c5e94289849a0c4414489010e1d0a4e149829c85530a7457d42938526328c6138c7d160e453c5e94293984e31f42b685b91be6287c40b8b6f0e6a0a4c67e429d994a2f4c47690ce852708fca0d8bd28523065406e829110da2f52148c1d7032a2eac06e886d070e2f0a10cc733241e1ce43ce8e7513de086450d42739f2e3b1416b8dca84e33dec598426f849a2cc2136c6ff1a3904be0978b6684c74fbc1f34245826a2ab2113c631145605fc9e140c98a1a11e451f80c90a12143423c8a33144213ec1138a2b02fe135c290853307f2026c4e88a05048a1f543c687a90f6a0d642c885e5147109163ab84bf106e0e5c51c422788f214342848a3310b228aa064c4790a1a1424510908d019228e42ec862f2679032623c850d0a1242345198a2109f628ac26b81d70c62230c50a80c90ba228fa064d22d01921fe210cce4f13fd08160eb82051432288c4fe8a2f23e6135c0bd42059c3a21da100ca2d13fe284c29385f083af075c4d48201097604b44ed820513b213047d089d313ba14342de83f90dce112425c8be2840b26a409689db1f42133c4ee4201840204b44ed42018bb227540fec63f24f107b6188938083bf3e5c25d9278815316e405441db8cda37fc3b184bb075207cc64141d7a68e27820e7c59f1c2a3a5a0cfc05d01b50676255936d0795062654b8a6514fa3b8454d417f9e5e28fa0afcfb11f7209f475641578a56178c392414f8722242a09dcff31e6d04e603b8acf1572093c57740939382024a097d02918e104962f482d8823f280c9fa84ee8237280c9fa812e8233381c2018ea1113d045e14682271d2103fe0958f9281f70dac14c838f06cd032625d844b24f9031e02b81210376050a05fc2670015028e80a902304fa3b1a050c3750162080415740958f3e50d2048c6310e1901f61888fe880f73664779404d8636096c03e804d012202544c6807b061a0c2c568409580fa01342ec8091012a096c18d8353222e0c442768b48812b13b455b4091957a0244186807d009a0c445608b4f012a14044e0409580fa19543fb80951f3201342ec928322f62fbc5a585250b9a17ba04acabd01220c44186804d00fa14e456084fd1eea1fd43f986390a720c341888095221e33ba04acab707d615e45f78a411742026c55d40918122013403e807f131a3dda048c07d009a176431c8dfa80ff2b541248b4c809b0c6c5be807f012217042cb809504b60d4c88b90eb01260134796816902de41ec9f8902a809b10dc21e842b0099025603f8b7d04b60c6c1a99117012605b40b8816720563cb43f7907a812727344ed82471371013688b918b231e4634026829304e60f4c7e18773183e2542048cb7d0636024203fcb7d063601fc2e0809186a6465203fcb7d00fe0c6c2cb8353232a464421984270872462c8c6918f009a0f4c1398b730ee501fe5be825b063601ea03ec31b04b62b340c8807b86a6445a035c7dd2345013e8d48f6305024502023cf4f23ed011661a943519a5002e005811908b9002e00590e10956455400590e1067a41b4027804709e645748ad8263033612e47d9843b008901961b082f6808f02548ab915520da0f5c023901900fe0cf43bb92570f36076c8ae90c322a2)) (q (ReplayFast.packedGroup 6 0x9e411a85a1241a3c7470b4179977a099c2cb85bf17f2095433481791e3a389212acbbd04aa2d34343927f17d2159c5de81d70fbe0e0c178405f87561a1c333805f077a16fc5e1405f8756075c1da83ab00be2344343825915aa395405f847f169909661da805f07561a1c33386630c3623440a583c725362b4c12c8ad6878f186c05f92a9257e4a7c2d8891c876b0eac02f86870cce198c2df8adb17f202fc0a585a5253e423a1d5c05f26fe205c39a83ab08f223ca1d5c05f075611e434386670cc623442df8437077a2bbc9bf881710361cd435093bb18520dac1da83c70bda17ec679800a877b017c1d583eb22050ed630d85d90bb64a6c62343ab8d0e23aa130c5d9244d017e34386630c36017c27440838bba024202fc08300be120423c86870cce23442df842f04b60fac1d58261175e2d8c5648327057d09861f583b515e2098459c43b58bba0fac12383b5223231b21dac3271c6644a429d91268757319c69f8ba904c30c9c1278978833334fc4eb8d4481071a1c1b886630c2e3c241f588d1077a1a1c33388d10bda198c30b8371086e0f1c02f93d50a5a020c1658d8c8107106c895827d1e79017e24086870cce198c30b861b11a223a472e84e902560fac02f814318fe0984019802d02420dc490d8fa9075616c4884819927d21f2c13a808311fa0ed448183bd95e22cfc7b68b388107310c04183bd15e231cc5368e2c877b3d2c1268f6d167d020e6368d010105098624086870cc6186c27486671cba23a402f814300660984090812b08f2185c468839704ea121c481908507d635fc1de858505b212346368a7518921adc5b1448d864e3d2c15f8247175d121e5298ac916462bc415685dd064e052c3bc8e3320864bec0d18f8a89070c2c57b44818d0e198c30d88d1178a13a41f5812d18263db40ca442589ae109223fc371078f168495f83c688f31a1c331813122f111d627f8e1288db394c0ca446b8c5e239a234cd8b0d1a3bb222fc43109d111761238b9488a34eec149443b8e6e1fe40f984fb039a13c404b847e886b0dcc0e38e3723ba14247cb843100490de651882630a2a1c5a129c311141507460e8825306f209fc0b78d0c86f33ae41ab8eeb09e63b22129cebf02a60d5c77741d183a240e479941d192ba054a031c0e11d5e07440b1806281c3038475a828104fe402a014c82f02d200a20e8ceaf2071059655f830d160104769a48ac480f701ec828406783a2022403390a71db6428c24f825280cf0744044806702ca04747ac8f5707aa337216fc12d05be319215ac50d025a31941bc85d9056a311421a83eb09e204c466b8876886b119c66b9252886710cc62285d90dce319c70c87b90f761e343ee8c6912663de2219c8e311da2d1c63442b5a68e31ac15a83f90a1a10a62f480b116d62e121bcc2f10c5e27b4539813506f20cec39e85d90a9219b21bcc2f1049a2bb216fc2b505e227b49a38c6b0d0e2bb4373824d18ce0b7c53981351fe90b7e9a38c6b0d0e31a474c87b90f861e3439e86e905261ebc622828f18b50ad6178857713da2d7c9cb82b5268e31ac3438aed0dce319c96087c30e7a30fc19d8293026a026c53942b585e22d7c2f08577272e0ad42768c6a856b0bc461b8577272e2d7c18682b5188a0de453982df15ed0de661b830d188a17843178c5b19ae48842f88de521da0a2c14983770c520de215acc3716be0c3428682f10bc215dc9cb8e0b16d604c47fa833b0352319c39c873514e61b9c2d6875b028219dc15a938307460a2c27b829283fb10a42ed84c103f910a621485290c7e10cc2e888d51b86205c31786310f464c446014433885214a421985d91a6a05f41e24433832a10cc3188d40886728a451b842d8c5e1e42214c12d085220dc65c80b726fe20743da8b83102e1e8c9888a2a84af04c412b4429885214a40cd842d1ba6205c40e880f0f6a2a42216c52913ce13fc0fb8905188d10a60968cb90a522854213c1f70a85109627f88ee88070c9c40188f287f74b1492140dd880e037409689fe81bb03740eb8f7b0559037606e82930a4227ea06ec407099e28044f182ad04ce03742df89ff07f61e2206ec40701ba278c2678a010a1e0ab4342865f0c2e075c1938283219e270c7d489fe81bb101c2678a01080627fc2b381d713ee17641568da906220372201c407033f143c34285bf0692199a084c4030212067c648440b81923a8a203c4070fe6483c46a89f8881339b41564407a79e281203ec5d100f9036e06d84f087f709340eb43ed8f76093461e43e995ce2bac5788e57115a2bca199c6850dce0ccc58b812d162a0f9628586852206297c2ce83eb0976102c278839708850cce2918b1d165e148c199856b1bc60fec59643338c7e19ac3e7846b24f10ab61f482ad07da26e419989b10a4e0f944db84cf13750cce1568f0507d20ccc34289bd03ae0fb44dc8517135a255409289a686670ab44db852113690ab619984fb07da26e415689b10bbe075c20389bf1fee40dc6fa440787da26e415689b10bbe18bc1f289bb0ea61f742678e43136d0cce4d983ed137218bc0eb82ad1362177c20488050e4a101c7bc83330f6e18fc4de8f31082b18bc28583cc88231d4c206c8171be5101e20389bf07da26e415689b107ca26ec32485df0c5e16f493d89b71d0e1fe2203c3ed13720ab44d885df2656) (q (ReplayFast.packedGroup 6 0x40c01284a1077e054a081c12d077902ce01a804f00c604b4015823f00fe099c02d92ab02b24aa43e58eb720423fbc0b483bc80ff2ef44f4849f1882314c2ef905280b708fc03a83bd253a016c5de849f1fea314a02dc267256a2fe454b8d21026a1df201ac12d0056013c3e58a9917f6287462a8d1f026a0c9c27883eb057d00ae0158c5517f604b468f91231a4900ae0158131025a018c03f80351882314c2ef824d20a500d603f802b026204b4343864504ce00d4494891108360dc41e58377080500d6133807f00be013c0158d7704ea016c09683bd006a038403d83bf0166106a070c6ed01c23c7c0b38ece8167016c02f804f005635dc13a82670d8a01fc098812d1d7a195c2ba89730286216c26a830f0efa348203fc05f009e00ac6bb827500b6018c09683bd006a2ef45f48bf904ce177c05980e100fe3a740ca865d08e2073a03fc05b025a013c01a83bd005635dc13a8bbd04ce01fc1b886871252244409383ca81c301d414080e112720efc1d040e182d205c482883bf20d502ce07092b480ff2fe403f80b301c335ec886402b80be013c02d8063025a0ef401a802b07620efc1dd8103020a2ef45f48bf904ce03840c4807f016611240b0c16120cd062602f83d7017610cc12a40e194ca053404e8b4d07ae03848128437087a10ac1e3410580be013c02d8063025a00d41de802b0762040c1dd8105152e314c673813504ce25340a68739013a1e7c5ca83d71b421252082c105284a29ba082c567026a3e0a081ca9917f631546748d1f026a09340a68fed201e027419f8b9707ae402a015c04f00b604b41de803500562a645fd8d1f026a0934252402b809e040c532805b177a099c0968063077a00d4012807501660f5c103837117f22fa43438105050e0c0c169802b079504162b3870f0f763e349084103809e016c09683bd006a040c24f8135284a2a5a081c4a508ba09341eb8c5304ce401c81081671fdd00d69b68e37140605642558ecd0066007c01a827511fa3d7c53e8a6514de2a6454b8267049a0e1c88340638d0e018c2df83ef0cbd018e031804f0f96382a031c04f00c6382c05cc051237102ce5de8bfb169a4aec5fc406380c64fd443d406380be016c03183710bd20b741df83bd0d0e37ac90d406380be013c03183b9077e0a5c19e8e0b25360ef40598d770c523bdc1da80b903ee255c22e824917f102e62f7818880c7016c05c83bd00c6280c255847680c7017c059804f00b602e449c83bd00c602ec49f831925360ec41dd8bd90c520d941504063806635dc0ac8062817309e413a92a904ee4afc1eb8021006603541de815924860c64059cb9709022d3202dc04f0d0e12e405c805b04f209d49548277257e008406a80b50b4602ca05cc5bf0cbe040c30c8e070172179c67e90991d4e505202dc4b9009e016c3e592ab02b2382c08284b680b7013c02d8e0b00ae46e205dc025077e0a7202dc04f0d0e016c0ac819d003e0dc405d405b8972013c25a899d00b6411449f83bc896b017c25c804f096a12fc1df893900c60ef225fc4b5096f00941de419d82b2067400f9044877b075c4f483bd143912d663f8ef4896305a482f827f20c511960eb824d142501a603491e684c31194654826118551196133894918510386070827904ea09dc1eb84650042352a11ac279046a1684906415382de054a23bc4771cdd1296802901302ce3fb2251c3871331128678f816d02c63bcc2558ece893f2ef409a8a6e892b1a1c78494351a4111de49c816d01c111260b4816f1fd90a76031893883bf084c14b404f809e1a1c0ef8f9f17f5077e027829d089216fc2de8d1f049a077c67481251a49077e62a864103bd112614e804f0d0e197c30b86330c9249fc674812d1a3e09340efcd250bb63d0c0ef84c11a310a760278687053a01d424a865f0c9231545cb830b0be6177485880910e721a842fe84bb08ee11241fc8ce8892b013c2df85bd091b347c62a8b97064e2b7c692429d809e12342de829c891b013c343865f0c920a7662a8b97064e0a7222ec24d08b90ed61788c511a36448c68b41798b424392027c179076a013c2df841b89020a0c72a8c52809f1a1c32f861b009e106c6e8924489032d6ca128b94809f017c1da86870cbe165c240848d077e1cac935804e891b106c1b990bd0d0e197c30c861d0c360ed42cb8481090e4afca0b82951162045441f823d23d5121e39585a106011206398825a88370ed420d88011222043c1808f9701364b1220dc68722f90ed634383b50836197c30d84eb0b2e200408780071f2e11fe92f91fc88f30b746d382d288370ed434385bf086604c4400891108363574093c377024d10ce21b84f0878f407c0a6901d182a406a1a2d2c906890ed61da85bf078e3e8462943c782f20ed42df9425078e15ac690441b8c7a05e43438c530ace176412685b50672077c21987dd1846238c7218c40878f05e431e8687024e50941c38c930f5e3c4c67381df0fbe345a1dac1790b2e0dcc1da85e7023617b485a8f6323f605a44f483bda84a286a1dac6870cbe185c91843ab86e6084c7cb81c7087a38dc0124259a2e6469413d827f227a0e247b04255a2e241cc0b1816902ce40947918929124505e60bc86870cbe18745de82670b2e049c1bb8387179e48349b28279031a45dc6c1917482f32ef4133859702f2) (ReplayFast.packedGroup 6 0xac4569888320cd01ce7fd9059004a069425c80fe80cf0ab40a58ab7026a01ca02dc019007e00ac343807f1aee1f1450182ad0296419c09686e700ce016c56e406794060ab40a58d770f8a419c096813100ce02cc55b8ac716ca23cc3708ba70ace1ccc0f98f47210a37da059c2ad02961b9c6bb87c520ce42bc00394271ad23e4c158907c80ff2b3c098812d02720cec39c879d15de3a645794019807e293400c8131007e290c52282ad0056135c10f401980be00fc5218631148a0c9c01582ad0296191c3438a4d09ae01fc09b81330032293c09584f1109637341f58055004a0eec707858514a20e4c52a40198296191c42b885507ce0de4131879707b21a943f5834705d608a400c92e104d6159c0968a5080ff0ab4522814b00e704ac7fd403f80560ab401f84ff0d0e04b4373846b008201cc2758e0b09e213541f58e5b07563a3c5998aed05e22cd42b3857b064e4bb2039c02b055a00fc34386e7008204b423584ff06e601cc25c89291cca0e5c6f08b3315da0bc459a85cf064e034a039c13100e600ac1b9811b055a00fc34386e709fe1b0491885cf00fe2b745788b35064e077c1998e3280ff1a1c02f802b06e6050409882ad007e1b9c09684ff00fe02cc1d88213036a0d1459982f11d460c9c01b884305524eec399873f070e1faa059c07f0d0e01cc015837302361b0491882ad007e1b9c020812d09fe42f40bc80b305e203c426b8b2881e32ccc2e783270ace050409880f11bae3d52078c3270ace13547a3817b0e6608fca3c93bb1fa20a4a069c56717021eec3f48dbf1d2d02ce1b9807302360ab401f8383014b3b7c0b8905c80ff00ac156803f025a13fc5778aed1f2e12ec52f407380560ab401f84ff02d2059c88d82131f2e134421a838310023bfa01fc12d007d019e8568a0320790106321864715e100fe033803f00822b4c1938b150056191c2358e8f163215a403983eb163215a47aa84d7162101ce5698327055a00ac34384e91622186c1bc865f07062c4a02dd11116710106095806700fe016c1b9819b00be0ab4015839f20b201041bb83af20fa03f403980a520ce03c425c8edb01a60b1c83c844f05c2425c8d78740814b0e7c02f807f075e41f405282a503364b0c408906f1db6034c17182d101650296152907d033603540528f9301e2419c967906f05c61f8c024803d21363b6c21b90ac81e33e4c83e823f0fe243c4169407380fe01cc25d825b20ce01041bb82ad005603c47cc852708e903c603f8dcd007e17ac762404180fe016c1808041282e0dcc85e8073044642ba039c25b20ce3e5c85384c11f31010602d8301062e01cc03f805b06020c5c02082a520b2066c76d80f701a60b347c9809f0d724da433040d380fe37341a940418076490c76d8041007a419c1648f9280cf01fc02d803f06e62b3c57780d302563734033830101e2094483382cb1c1d019e03f812b007e2b9c02d806715da0bfc85740f180fe016c0158373025641646e6803f01a60a9457388871116066c180909303aa383c57982cd05823e4c83c80f1013e0ba435a8765097a18fc91940d384b604e48338159003e071203fc37300b642f401f82ad00561a1c0a58ae700fe096c08180d501a6035c389806715da4de460c410380fe3a6c12d823f007e00ac156814b15ce2b3c0a2837300b642f434388110db200946cf805d045a48c41678c3b059605dc1e5837700ce4dec16f8ae318ae17da03fc02b055a052c01f807f099e0fa207cc1ef1c2101fe01f802b055a052c573814500b6446c033830100fe043418b813920ed01fe235802b055a052c01f8ae72236051c1cf84c11a0e066c6cd80731eb2134c2548f5c80e70af440084f080cf0ddc293802b0982384a02dc05f08d600fc156802b0d0e0e7c0f983b1077e12ac107821300ce016c152819b1b9a424c83e82e500e6419c1c48edb00fe02ce7ff8f9280ff0b440e0407385ca37340cd82ad0fda3e4c25c81bd036e07041638edb209203e475f4067895607cc0cd82ad04b6019c833909320fa0b943f68f93037a3a4c278406788d6016e0a5911b1a0e2b9a01fc37300be0ab40158687073e046c120805b24fe383c03383b1077e084c771803f02962b3c5778af315c6255455c403f84b6066c1569067212641f47cc82e50fda3e4c25c81bd036e123c2448edb00c6412485388a7007e3e6c03940678d0e090402d927f08d6096c1b98e0f0056046c156807f00c602cc07181030c8e052c833907900ce2adc5638acb22d223cc39c87330f3a0f32033c22520b2017c15682a7055641f47c983af1222123c063849109122eac76d904921360ba4101804100cd040e12d8af315c62ae409c828d2229038e971829f060102ce34381df11c501fe0988c8d09720732031c25b1ff6404c0a5813880b719c430b86d91ea2197c21b91a7248500ae0158ad515d20c9c34386e7025a2c8c590864500b62c3c59285670c62018c27483eb01c62c72031c4d50dc62c743e8828e80b700ac0968b210d0e016c56a8ae9064e4a6c592923515be2b0202dc02b15aa2ba452582ad026a23cc39987390f3a18c439e805b163e0c9c267812d16462c8432284151649016e294812d263e2c82027ca13145a28940c28a36805700ac01ac6871f3d00ae01a805f009e018c096802b047e01fc133805b2556056495487cb0166))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce3438437057a3e7c003802323f90156278802780a2036a011c52d00031a1c02a855f0ac604b4000825b06e246249ea82cb01f20f2a000c0b5025a01fc34380550abe158c25d802b2312315c02f8073099e00640009085004603fc43f83b9075e0f041a285cf09e204c40818891058207a4348836709d2135408280951756038403d827d1dfa009c76540e1800a006402f80e10a0e09f4093835714f6098407e41279da2059c794410593be075c82b80dd065218545a38a3a8207505c70840ff8d0e03c427840238d0e01542b184d1099e00140118179274209d2011c05f016a04b403f868700aa157c015918900e6001400c887f07820b342f54001816a008c03f868700aa158c268802b0abe462402f8073099e001400c865f094e186c275840101e221fc00083af04e63a52078c1791aee09d2000c3210002057a05ac68700aa158c1cb843d1095008e1f980230d0e01542b184d1248601fc01b8031088a13c463f8383081502560eb824d20ad01fe34380550ac603fc20c83e11c51015609682150426017c1dd8687005601cc2678005020601fc0338055276209d401080b507ae17aa03fc68701e201fa02ac05f00560064267868700e60efc081810501e201540eb83bb0762019c43f93b1047e096c16285cf09e21f2444a83eb01ba1ba4263873913de28dc04a8a34820b00dc0118e9b04ea491443f410381e209a407fc4cf0d0e03fa078c21300be0efc343802b00e6133c00c839718fe35dc3e5827510fe1cac01f84231be101563438073099e015405c80f101ff00fc12584c91be103c600c805f00463a6c92280ba817309dc074898080ab0854109805f077e1a1c0158073099e001400c80550972505405a911310fd015634380f100be0eec1d8820d04260efc0158073099e001400c83d709d613c442580b909aa188431486db07d645bc02a8e3f1fe20d945c9822d03a203f407f8c8b195e2a0464e845308d103fe08180ff1912073c6104103985a0c3c65540ffa43e30948918c9a81fb06545e68bd7243e2f42078c20d04b602e6343805f00e6133c00c84f1109601548848537017603a413b407f80aa13c2002c07f1e16001203fc07f000a0b640ef80058a5a1a1c05c837311c6001425c80f1039a01c400f924481e3010494d400580fe00ac00281d705e213fc05c824104b60dcc08d801901a6277c44b807681a700ac02f81d705e213fc00c83bf1c9102e6015805f000a075c17884ff00fe00647058a031aee1f1464880b901a60efc64386eb1271034e27f89df0bde01dc0fb88a4816700ac02f81d705e213fc00c83bf190e0e2492287d91da501fe015800503ae02cc17884ff074e14b47464005800a01fc059c3a70996017c3438df10ac6489429b83b1095e005a03fc6870e2a0012039c4ab15fa157a033c6d90d8213cc367405b8bde024c03b8b65174d00fe2598d590b7a40ea002c01900561a1c09686e71c160fe494d813109aa18841d3825b007e0dcc471804100ce0014039805b056901ce3188647064e4ecc39c87330f3a1cfc34c807300fe3a646a284ff147501fe51a84ff1a7d01ce193864704ce18542b58347029628da033c247049a01dc5d8877d175d00160029132808312e44948e65251a0722002c05f1406419c0cd8019073e3c3c0218ec121b20ec41df81bd036a44bc49c911f1f5e43041198005222900fe096929b0c420e9c12d86290c3600ac7058a0302620fe434386e716d6006405c8d77099a09d401f804100ee016c49c8295282e14bc89d405b89fe27bc7fa89f0808300ac501825b1aee09d4033804109fe024c02d4067803200ac02f83bf24b60f8c43f405b805635dc13a86870cbe280c00c805b1cde21fc29f8d5900c7108c89c405b852a505c18e82f30a5e44fa020c05f04b600640158939077e0a54a0b852f0082024c89d404182960e8476d403f825a096c34386e7003200ac7cc82b527661cec35180410dda052c01f8174808328bc14189ca807f0064015805f0dda052c8278173077e12c200cc02b0d0e0ab401f801909fe04b4373846b0082016c94d8621074e1c54178806315d9016e01582ad003213fc02d82f10d0e1b9c56e812d07ca2b6a02dc02b0d0e0ab43738041025a11ac01f805b064e019c09a88f30e721ccc3ce807316722cb459f84d7214101ce015812d0d0e1b9c0398b2b167643144f94073805604b434386e708d60104193856713e60f3459740679e020c9c5288a531492293452a856708a63602031c327149e2ca459a8b33026a23cc26b85671029016e01586870dce04b41f4401980c6016c343837100ce00fc63f802b14060ab400c8acf029611b423186368033018c09686870dce006402d837100ce3bec01581311d1e489c1f44067a436188443d40639e8a016c1b88019007e0ab4015868700c6052c0398ffb1b9a04d490d8ad700ce06847c9899d09e1019e0a590491462077417886db1cb9018e00c82ad00561a1c56781351ff605243738063004a402425c81f7029a446c00084f080c7017c57882ad00322b3c09a812d15de2bac1cf81f307620efc3789035205a2b8c1728235071a40843a8937725023fd202dc019055a00ac02d8f4500ce2b3c09a812d00c5019e02f802b007e006402d8f45055a1a1c0a580671ff604d403983bf077641f403f8f931b0a50ba03fcdcd013a) (ReplayFast.packedGroup 6 0x4c01184f10282017c922802b076214b406984e909ba06d447e800517ca0efc09686870c4248c42e7861b0cbe04c41b9811b00323da47a9803f10fe108c125849d00520034123803c80531a1c011801309d2186c32f802b09ba13c40a0805f004e49141df801b00320dcc08d8005000200d4096803f10fe108c49c8f690a5a034c5f284d509fe00a416f8cfb061e33e201fc07f207e09da013c6871f3e009a01ec2050401009e00d8023002613a4278814106e642f444d868702f21dfc000919b0036008c00984e909e205041b990bd11361a1c0bc877f0c4248c407182c1058e11e41e54013804600ac1b9811b0d0e004c21b80270b0a10740339230804f004c02f80270d0e001404a8265086e195c1f5801b004600ac1b9811b000200647cf841d02f208d413b85a100ce07cc0749231046e49242e784e511f6034c318803d049a43445338cf105023b742a2403d913201cc01e83ed098e1c3c149828509fe058201ed0d109fe44ea013c6871f3e017c00984370cae0fac00d802300560dcc08d8001000a0064343841d00ce21fc9188303077e0ebc2e78585217a2aac098814109ca0fcc7518239112a009c2f68291049a00f406e8219277500f65d590d109fe0e847b0402793be075c06e84c70401004e00d802306e61a1c32f8e5b0c3a1864324919d09d6216c00984b9057a244449483f3019e357461d8179109e0fec1b0823c802700ac00c80050002008c00d86870cbe19240968e5b09d604fc0988373233a173c42d863302360fcc0098419004e1cac2438265046608d42d0820917ca0b4c91d88fb01a618c401e803f19ae452201fc32727661ccc39f8347227613cc89b403d848e01dc1c3885c804f008c3438e5b10b60dcc32f919d0c32187400d8001000a017c1df8095022a42f42698295109e0b0411e401380461a1c1b9865f233a192430c861d00360064458844701d2035c92a807f047a004c395401b80460dcc343801b004e13a42c58589233a197a013c01b00461a1c30d86210cbe161c918401b804600ac1b9811b0336000400286872556096c74d917f003613a427884630c36188459e8b610cbe48c41678221045a0b2c01383891022010421e842b1f3e0f2c06b925f06aa2a0c533803d161a47d201ec03f00b600f402480470d7a461a01fd1f11fca011c8f14027800a1a1c2318fbd09d2186c32f82a51f3e009c01f842304961274006c02309e2017c1b9811b0032013c030800d1eb645b413f91a0801b066c02380f51b1e0ec40da86230d6a367400683d50eca467c171916a80c33edc755827f1f91013e7a6916504fe4662023c0f50b26188c1ea8e7a804f1a1c7cf802309d213c459e82210c420dcc91882a50056046c0cd8001004e0f2c61d8da306aa17b4296804714ce47e4027805ba13a13cc8f0404f81e6012404f86bd0d7243a4795936901dd011e296803d23f1009e000800508863aa47de802309e2017c01583730236066c1d881b5041248f4444811311f6367424e91f9004e00f67ca84f31fb5009e1898a6701e60b949f39351013e012401e8f4c8037017c8bf8e9b04b64aac011802b06e6046c343806104be08b41178231004e195c21b841d00ce006c16788cb00e1009e34380051f3e000401390410b522142013c6870046096c7cf865f1cb613ac0988373233a0b2c11f800100ea0e2440884310796497c1bb86870cbe18cc0008019008e0bc416f87110331008e34380270046014c09687cb01b613ac21b8e5a8047009c11f805f0046000400c802b0d0e013c1f5806100b616243e592ab04b6097c0ac8371045a08ac7cf841d030e383c2e782cb00c6065c03d802507622e4c2f681d1052613fc12c407b83ae01ce06e82190dd1018e117822d032649c202dc027009e1a1c32f8e5b0c2e13ac6bb87cb0f8a162c9ea404f804e04b43e584f0804f008c002801900561a1c1cf804f00b613c45018c7f004e01ec031812d03ae093403984d71449018e834913b226a436c78884f301ee074c02191370b1e3e7c03184a680e7075c3188465049a28949178a3680b7013c278804f004e04b403d802b14060064011807313be016c0988001000a22840df84ff05be06ac913405b9aee000400c802b0d0e1c1407883710152016a03dc05f1aee31fc0158a030002006434383bf190e496c3758f9f049621fa039c00100560bc427f90ab0296298c0fb90fb0166034a027c001000a017c01188a1003200ac343807300f60ee41df83af012a00d40968401208a028c0c3804f0262050c1e081230242173c1b280b513be02ec17884ff037d02ee318824d249e4ff205ac8a103ae433406e404f80e61a1c02f800500f602541df8019080241140158023006a04b400083b9075e028c05d81d7016a3d7c0bb83eb114203843d280f9009e1ce43ce93d7144a15fc51340f9800200ac6ee82de81c3075c94487b7009e27bc2bf89f0809f075c3189011009d02d64d0899f1346266426b830e814738dc50183d106ca3d7c76b899b037e028c27f816f05ea128204acf9f257d01ee039805f00461a1c095807b012a195c7cf86870056061c03f8001000a006411b82770b4208d427280d501ca321c47d92ff004a369406e8a67094625ec14088ce812b1a1c32f8e5b0c9209d46bb84ea80ff02e432485a70cbd01ee0958073003200ac395841d10fd)) (q (ReplayFast.packedGroup 6 0x18c44d2852b0e49012e4e88723147e08fc60e830b137d009651f81d7009628e402f802513a23b9c18681a9048626941a5840680bf012c51c8a3f138e05fc4574025809628e451f8a2b004a149409289a4804b012c0128a38809728fc2e88a2b03ae18c4025805f07ee269429287252512095c01f8a2b03ae012c02f83f7134a149451f85d104ae38cc30683250c2218c439487ad0ea6205c6258e1b0cfd017e02585e7147e075c3188a15138e05fc901878d1d06016e95e80b6809f03742e189be809727445108049a0aa2352012c1d71ef626fa00fc1310141005e0ab89a4802b03247054011944228fc50a8a2b02fe0d7a007c5d70159000e001800f0ca218d4001400f801e1fd43d1804e801f000c046808b1b664f3a001c00f0092023404580030e3e1e342e5893c800701240078893000622dc043808b0bba0c2c15b400f8006003c455800f0022000c0448087105207d409a81ad0de61d848858880801f0044043808b061a0e3c2d6875f075207d44128015001e075a00ac24703ad003e318830d010e022c1c785ad0ebe0ea439192890676069c00f4003801e0224046800312c6005437787a1261e254a00ac00f0006004402489370112021c4b18525036207d44234003804a1a140088089011a022c00a87d70faa1d3c3d4804f0006005c292804a802f0124044808d011624d44b4835d262e24842958ffd1285000e00880250d0a00543ea87a9009e1e143eb874f0dea1eb400b806300920224045805b126a0d74001892112860db4349405b802200543ea87a9009e1e34044808d0a4a147430285d110090056046808b002a172c027c089011a25bc9878958802b023404587a1002a172c4b789850a4a0d6200ac7ab0e9e009434280490112022c2f38daf127a0d744bf892a8023005c046808b00221e9c3d685cb10e9004600b886b011202349878866801f005c0078875002e0044435400f8a520224046800f1b5a1bbc37a87a126122384318866d0ba225ba007c04901120234469893526121eac37a800e8023023442c400f835e20ea001c5d10022003c0018089011a021c045852b08fa380498b81b3036207d41f880150279012e2e88de8804b016c00bc01712ea013c01240418a123a8a012c01701120234987895e803f021c0458024802f012400b801e804b1774965401f803e026c012801f0112022c020835d06fa1d243ad83a31732012c18488bf03f620a2025c89d252e2092020c01f052622cc043808b01ba233444681fb0612091c3909386804b007c45b89190112022c469934b048e224a00fc0410096007c0438041011614b47e0401f803e009429680410112021c7d1401f8082007c36f904c80970234043852d1fbd007e00f804a808302c400f8089128e25f428d8962803f007c046808707b601043c087a125e1012e046808b126e25f42e587ad103637cc484401f811a252c42c8942802f066c02480bd001e0304044808d011614e4342801f06ea005c9d8805f058e019486481bb036e409c873850b230a158c0b6804b03fe3c9c37d84310da222ec8c1405f8d0a005c93f806700be3ef2033c50b00ca02340438fdf010e02340328f5306ea005c9d882c51f5a0b047e282a50d0a14e40cd81e91c6a3f5c03a8fd900ee11840338faa80ef023404382811d4a10ac7f040759ea607a4043808d1fba14e40cd80751f6a4c6c0c780771f56315c2b1846111be0a040878ea480ef3d4c05e80c50182030c0468087036a2d140a68f8f02c6054203ac53903360234043827b00ea11847d540759ea607a4046808700cf084447f8fe280cb005c342927f00bf4fa49db864e804b4eac9e392ac802f0234043808b0cd2113400b8d8700ce364200bc44d131e19a4058802500ca0a8c00b80e91b750096226808d011638f49028e40803f1a1404680870116007c22693a91b0e38f49d386cb240a158200fc04900ea007c09685ea803f01d42878685276201dc264807b0abe46ec342850f0abe0dbc267807f038625446fe801f27ee009402f81d680ff0224043808b1f3a3d4c0aa8fa480f74ec43428089010e15440e081b91f4501de9d886850112021c0458c830ab6489410881c103723e7447f8fa480eb1a1438a405f810e022c41d8829106a44743a685ad071d0126024805f00e7142c0004067a78e062a031d3050899017e02f805b90f2022404689750a4a018c3d4805b0a39018e4c8808d01161f542e540618cd2221202fc99100be0ddc046808b122e190499b405f91ee0124045805f125e19a40308fa91152261c1268b57132101860248dcb06060224046808701162314454824705660cd438f86130f42147c4ba405fa23a1d343d6808b011a172c4c8405b89ae257a024c049008e25d4044808d2612013e4c8808d1c5d01264c1884712c6013c1b980490a4a21ba027c96312a6211c484814b00b6013c44e405b8cd2113429681e51b9d013e17880871c1e1e0c2918947074e17cc45f40498112021c1788909259a21ba023c50d00010106046808701160f6c6ef85ca807f075c9dd80dc807b114417840358c820e12016d20917b5008e017802d004500ae6388d431a6e1d2c65640298072211471d40279d364032011c0392522050a00dd07120c100663a291310149004e84f8fbf07ee21f2006cee516b100161159216800300d401380010036) (q (ReplayFast.packedGroup 6 0x2e9402dcd3d00c63022027d32118110116027800f00b601146508ba518120ca456f8d3c808b1f74007804501620d2a022c07d008a19d424b8d3c80fb176425d85f880cb0dbc10493ac80b7049469e404f9812030c5984045801e145c18f8d36801f013c00785d11451003e027805b03ae281c0229347001e019431882ad0a16076a032c04f00ca28940229347001e267c295850b02122842032c04f00b6281c9a38045001e15dc342899f03ae0ab406081a91baa265c29580dd1ffa2842027d347019201f4056806500b601f45ef8135009e2de402280c9099e33441278ff480fb01f42ec857700ca07d402780450192133c02d8b4f00ce0ea43ad87bb0e6a15f47e58db880fb01f406280c880fb01940fa80450192133c9c9837f00f903160968c5c80cb013c0648a5b008a133c551863d00b62a2418682c314e1013e02280c9099e143c02d819f009e2a845448aa30bb218f40628a7f06fa1714032845a818b0324027805b008a133c551819f154218bc2ec8a890d0a3ff45468aa508de1f748808a4c809f016c02284cf009e2f7c60281f5100e0dfc5df404f80b60114027819f015a4e4c62e40ad80b60312027c5d9008a04d426780ad019607d47e38c9d009e2be2065c05b19a2159c7c18b04815b18c4022868500b63ff40658a87196e02b466940cb808a1a147fe836d026a133c9c980cb06b238cc907878d064a317c23d8c60819714ac549804f1df50326604805b19aa2a9c9c98c6280fb201c60240458196033c0228b2905e2016c666807d1a561b5c8a7407d80b6333417880c9283642c411f8b9d079e34bc03e8d2c8193016c66687350eb61b5c9e24045819214a406780cb00b6034c31890d7160a3dec0418ccf16f20384668804519a619343e340e180b60f3c11f8cc12836035e91c873281a7016c5ef88e515ad033e064805b177e30d42a48c5b15d618c432d875b0c9a3182065c05b12b603241a68d3d18c63354698946b0ba207e4a0940c980b62a24526831112ca29c2062c12d199d030e126890081833dec51240bfa1aa51ac2f48f6a80c7170c598405ba68e011c02d8d3718c630246da8d3c80b7011c9a38c0918c62a9c02d8ba51662018c2f980b7013a20dc67b405b808e4d1c05f8cf70bb643542f38c6312b61c943de8b311a7a50d402d40bf84ae011c9a3800928d6318c60487fb1a7902f616c8f0a817704941a540b586fa2022059c30d093102b62b482f8814b0dfc1ce40a38c621042050c5db1a65027e31888dd283902663208387235e355a04ac78f0e7e0c9c4f9814b068e166427c408b848a0bc2044c1f702fa2082043c089010e04b468f408798aa021c6638bfb0116025468c809919d217a49a380b70d0a25fc64a81d915324e4c50e4099810e331c1bf8bfb0c5e176c04c88171032207c39a87530e861d8ca0d88f30a5630bc1d1891f074902660438df3198d02560438cc718aa02546748513081902560438cc717f637cc0438cc70116205c40f87350ec6244ca208a98811b206c350910081172fec246812d0111021e5918bfb1a4a021c046808b012a38b468f40959a323494044868705ee344432c8ce8811734940458bfb0c6202645cb408d80e60222043c0890002021c2908d1081172fec1938c5481134d1c05b40878a163462040c5dd048e17c2034c37718dd00260048fa88007000c034407f8bb618c429384c11bb1013e12685671ef63e0c73581a7009d01ee17d82ef02b901de2f380091ae901d6123848280cf4fb45618b7880cb07cc25d8c8280c7318c59882831749017e62c80bf164d013e06587c2809712a487e402586e603941c8818d029e071c0e48b691cf23c0a00bc68921ed004651f800f1466004450a85270baa075c1138a208023003c51f81d70c6217440088a39002e42346818dd91dd222bc4e884bb00c5005e0088a39001e28fc092809b1dce3be45ab4011801e28fc0eb801107ee274404d804e80230324084400f802228fc0eb800f05b6274400b8a390696012a00bc025141e005c00783730d120204349400f804a283c344800f080e3ff451f800f080e19a40128a0f06d63e2451c805f03ae2744773833b0e721e74204400f80be269400b8a3f03ae0d5403289d11df2019c03a87390e6616b43d6935b001e39c405b81a312e229a451c407580be0ffa033ca3f0bae43340eb4065804a465c507405f8262005200bc05f002217a400b8065080d01860588e8a802f075c1948025141e1a2402f8371002248740308131147e005c51c823f170d01860088061080e19a40128a0f082e017a031c44b07d60d02030c1d7047e28fc00b8a390ad2174c19c405f802e096a025c95501b9005e11f8025141e012c09880670e721ccc94485ad26b60184203866906d6017c7c489d1002e452c0314017942a27440eb8631002d018651f85d103ae18c403a825700c101d60eb832906aa28fc0128a0f13a23be460e8e711b620ae418183770342372c4d2406783ae08fca0d89f480cb00947b58a0e809708fc0eb9371004a283c025837100ca00247c4406583ae28fc2e8863100c3271c392405f804a283c2f3806080971e9411f8a3f004a283c4e8804b080e19a41b58f89142a017c762821300c6025c61d8177145648ac5104063804a283c40c8723147e174415d83031b9627d41bb929880bf28540eb8a3f0ba2) (ReplayFast.packedGroup 6 0x2bc27d91b8804b0bc45358bdb01122ffa006d09f00220234012808b001a04d404f8a78804b427c78d9227025d008e01186750bd21c52011cf0b13ca015c28491b9002b17341fc811f004613c400a802502320d3c21f852d1b8d009600d83f9004613bc26f852d004e0dcc03880b109e213ec00a93472506003c689802b004a0a4c8f9826d192e31aa012c7551ada2ffc64c86531735008e00d852d0046009401340238a5a008c017813107f2047c00d800f106e179444f92931e0e192c823834f0456204411784550c56138c25684bb213200c405b901721164704279805e806319443fa87fd0e6a1ed401f803d1c061484281402586e614b401183f9023e006c1a7908b004a19d42f4807904b624a48958f3d012606440b48e84804b0fe408f834f211646f41cf80370282066c82392431e7a010c760802521e5009e1ca80c080470fe402a802301b2477c42084390ade050427d813f097600e400d803106ea009a018d2831d0a3a2403e829323e6352463583071759008e0a0801b0cf217a403d8031010a008a03dc0550a5a006c2f482a10bca097494185cf028204c41fc811f001e477c20584fb1d0a19f403d807f120e1a0494a803c80ff07cc5c48f7d00fe0efc730407f9efa3dbc13685210a8901ee2f4801b0bca19e433a85cf027e22d461d807b1b462ecc5c4405587f2047c00d808f037606f40e191df09f601542e786750bca14b403d8377171207c403f407ba506003c742867d120e0a4c178809918d5015600d8141027e023c01c840b23be2cf419880a90162070c00d852d09f606f40dd808f07f2047c056866f00aa18ac463889f0ae6124c9418e890bda3a1425d807d04da42ca02ac1bd0376029c04783f9023e14b432581f108260f74075852d07f2047c00d80c1069e057402a807b0b6503061a88b89236902b633d852d03e201fc1a88e5881530504047840b003602c48ef81c3037a0e54054834f00f102a600d852d07f2047c1d991d500ab14b421f8dec8037006c02a80a907f21b7c66c80ac8153006c02a80a900360fe402a86df01b202f48ef8141027e238c42084390ade026c06083fd00ca1a2a060c98904be0aba05ec3f90dbe00dc056cb85015302c404d40558b9a006e1fc801b0a123c2c05e8e2923ca18ec26f806c80374d1c00d85e50b9e003ca358011011a18bc05284fb00aa382a052c7250ea61e4c3d8881723d24a9453c88651539015600d83f90bd219e42748d7703cd006e296934700aa0d4400d821b21e501569a38011240e0fe408f888f0a5a19a41a7908b23aa015421c843f17c637b46e38057018e0eb447e4055802214b402a901702d23cf2046cd431a462ac484a842680ff0d3c1e4407d801e14843fc407787f2324421c859480df2ffc54e8ff91931018612d831b01260b5c890405b97fe04d454e404f84261a241b885e91ffa018493f80b11bde3cd44c7825f201900960de8b84801f00940968025001e143c000804f00b62c14012850f0002013c2678fa119a1003e01280470a5a013c012800f1982333461a8a0709fe437c0a58c7b06de143408d90aa80b7013c0128047199d013e02d806f009e300a037c05b15ae176488087db241e23545fa406786560c1a031c08d1be5016e02d806703f60344031406780c60094033806f18ba316c342850b0152317c6b593190fb501be992806280cf018c1278577054a0e7c12d806706360d2488b406380de018c027805b00ee34ac594824d00fa030c19d82890eb605ac885407d8e721e7402780631a564df4697407780c614b41cf800f00ee0dd4948804f00b607ec03e8c4f1a1e0c9c1bf9075252e1a7c098875b047e144c67180b11cce232203ec00f03f60dd41cf84ff1b56121487d8c2518ba39a44828d3923be0cb414d839a80ef018c027805b173e2e742968b9109fe01bc5a7825b227501be286802480c7018c5c8806316ba0dfc193839d00b5018e027805b00c6317403b8d0e80c70094007806306ea33d40374077864e0292037c025073e01a430e800f0236143c267805b0692376c03b84bb087a134470187d30ef204c4037820b1f8e38140ad831115f101de0128c8303e6121462f8fa115d501a62878e5080c702c42f48bf10996209a02dc05b13924c944f5405b9452003c02d8a1107ee0494512405b9452285c2ea8631073e009476a8a2300b6067c512405b945218c42ea8ed51446016c0128467099e289c23787dd22020cca02dc5d5014627aa027c12d004901066e88040808b40049e74025a68e30240278d3704e201140078c0918c6016ca3b804f1a6e14240128cd528ea453c59840258d12084c60c8f97004a384202dcc091942013c69b805b0e6609bc374405b809e34dc02294771a7a15a468a863f181232841948fcf09aa38a41f5826f139d013e027800f00b6011467b85e70cd2018c7628d310982004c8f74063809e01144bb8063001e3354009895b0fc22cc202dc04519ee176c027804512ee016c031c3d328ed016e6508b311812256c02785e7001e0dd40228cf7100a1c942f8935b251208fc0f68cd500fe34c4442821300d201da027cba5009e016c650404f80c6318c320867f102e1cd40278ba480c7003c04d83770f2a51d2022c0451a6e179400783f7174a018c334809b1d8a33546b587db241e37cc63140639942003c0228d3707ee)))) (q (q (ReplayFast.packedGroup 6 0x2a426b863f11aa205c34b87e9141a312a053c09d004a029c0928012814f05dc05380a10a36004a053c09d004a05dc00980bb0026148432c83c501510196058806511c637bc07d83c3076e2124430409d8cd20274439809d003a0f4a04ec0270a5a13d42f6834f23ad0256052831100d901ce03980e3244d01ce03c809d016d016e06380690e060312016c0170b9e3dac2ee809700fa2e2c0344019805a015a00bc07302621a248ee85091d62137c02d8017210a158c00893f70862006202dc21300e604c4008805b00aa000499780e125064cf2049c5210a460282046c055007e015c0168f6b0bca009466481948117148c245406b80e63c5a01fc00f007e01ac009403fa24a00fc9418753102e2354060406b807e009402a8523024a02b2027c45306bd00fe00080ad007e0bc429384c10182004427f8de6807f033c1e9402d8026024c04680950116004c049803f0302009418580ef01d6029c0358611022e0ddc0598055009e20140168dc081671a241b98dcb282e0a7c48a84b9020e1b1c3498e7280d701ac62540a78126180c3038c4b24161f5c0bb802d0e4e013c06f82b68117004c191808b001d0236059837d0c02183408b40858a4e0212045c659000202b2044ce3118950206048806c80ab0004074404ba0623dfa022c5d3014a3b5405e40138112004c046804b01023e1c18880448097012c02a85e7002625fc345808b00aa0f4c025405580aa00040534055804a065402a8f7b0089012e0258001014e03640ca80890c62236c007404b802602341bf804a804b4d1c012405ba68e016a008d347002100b69a3802c81df4d1c5e540eba68e37e2074d34721a9038e9a390b881c34d1c83240dda68e4bd206dd347216d03669a3887c81a74d1c84f40d1a68e253a067d34711f1032e9a3896081934d1c4a040c7a68e3162062d3471931030e9a38d1c81834d1c5ff40bfa68e321205ed34719b502de9a38c4c815f4d1c5c740ada68e2fca054d34719d9029e9a38d0a814b4d1c65f40a1a68e33fa04fd34714ad02669a38a94812f4d1c5304095a68e2f9a049d34717b502369a38ce081174d1c4c94089a68e34a2042d347166d020e9a38bac81034d1c659407fa68e323a03ed34716e901ee9a3893080f34d1c5b34077a68e2a2a038d347150901be9a38afe80db4d1c58d4069a68e2e6a030d347164d015e9a38b58809f4d1c535403fa68e2b8201ed34715e900e69a38a9c803f4d1c53c4013a68e00e400f8d490012004c55a803d1966003c4c983d31a5210b4012401fa68e00fc009c195268e003c01c80271a921484009803d19660dc431887250cda4a243a793bb003e04c468584c1087500269a3805f0012427a01fcab5007a00fc659403da68e0004685800f007200f40138d490a42012c00884c1084a34a201ed347156a013c02b803d1a91017e9a38fbe80af4d1c3348039082e3efc0ca80bf244e012a027d347156a065409a801080974d1c63b403da68e31dc0ca803d002100fe0fe8d2880734d1c0ca8bb700720094689803f19662d0c7bd830b1ece030c3ee85ff08e6013a01cd347007221f40258213007e32cc0ca8329176e015c1bb8b43048e0c2c1ad856480af4d1c01c887d0096084c01f8cb3032a0ca45db8dcb0606505c5a182470aca1ce42d682bb012e1a449468dc4807300e49a38d490a4e013a01cd347032a2edc01f80391965012e9a38ab5007e32cc0ca83290c62004409a83370e7a0284027403fa68e00fc6a4836b0cd22edc0ca804500963e246858c7701060156291800e80974d1c0ca8bb7008a091c318804b156a3914027c0011a15012e9a3803f1a921a243348ec5008617aa022d3471685010e9a3834b063e009201fc195268e31dc5a193470a72026c8528083176d00f65b28d28807302045a1403186160c445bf402f88a6486430785c6805712e416e402387ea008a013c02710e20f4a013c689004e12e47458509072d009e0138073069e0c12013c073009e0c5401386170c3e0e64015802f254e43e4210939b0b5d00be9f48f208057084c8c48c18804f0c5418b887104260dcc44282cd039214247cb804b1831009660b800f00023414291863124061e846a74023880a156200dcabd15ca2c2456894231615005612783de801b00345ee801b004a330c01184cf002900962938bdd004633147bd8b02804704b400dc01b1995007e37493bb047e007a00dc001196a4f3c3fb862d1c56003a00acb03198a09340438015008a332a00ac087198a142c00a813109d613541878c32802b331412685d9198a414c043400d996a000600a800d0a1a000443d861b00d10056006850d00020d24006850d0002005400d839507f2047c91181410a5a21ec30d812d11e2199482385bd248610a403087791d3e3acc3568b0709fe474a00dc00d24460504286800110f6137405e801d0c4d0056006850d00020fe400a834911e10056006922310f6137c2868d7700da4132006d347001a006c2f2801507f213a470580db0c4a22e200dc00d106e02dc783800f003600540118011004a13ec0138aad18d634744a684d7012a1cca013c4fb001a003c00d801500460044012946b00de009c225927d097610e403b854122ce08fc96d87b0804f098c26281f714f10036007801b002a008c00880252506481ca3583f9213e00342f48b85014a) (q (ReplayFast.packedGroup 6 0x13cc02f402fa386471401785ec803700bc020400f801e006a018c00f006101e60078b7680ef003c08e4075801e0592039c00f10d101c6007916280df003c5be406d801e115a035c00f141101a6007871a80cf003c53b4009997a0022031c00f21e901860078c7880bf003c356405d8c9e002202dc00f18710166007869a80af003c2074055801e2af2027c00f24d9013664180088097003c4b34049852e0022023d3b1001101165f88008808749940044041a48e002201fc667001100f63428008807719240044039801e30c201bc00f072900d6007821c8067003c10b402f8b7a0022016c00f063500a62df8008804f199400440258cc60022011c00f1ac5007e0078348803304b40044017801e2ee445e40138012005c0099127239a16f42df81d7055a093401240138012004c2de850d248d004e0098e37001247342df8e9b210e00248e685bf004a472c6ac91bf003213cc00f401994be021a009c009002e075c15680190046004c152836d239a16fc012824d224e49c412f80530076016402e8f391fa6012c3e64025801e005c1568253231e49b48e74023801216f48e64019801e005c20791b08027004c00bc00900323ce400b90ef02e2007e28691c880330064877801d2392059c0b690870fde40ba00ec50d00110066494837b205e421c0b191c9087e473200bc017001e060c92491ca802f002428591c9002e40bc501908702ce05a479c892921dd005e0b6816f02c643bc79c837b210d004e00782d71ced004601b8845053648da007c04700110036005919304fe3cf2004c01f002200341e9800d007e18c4004801d00223a8406480cb008201ec06d863f06fa4ada006c009001e003400080a4801b004c0078009009e0032007c00f01b2000400b80190a4601240544019800200d400080170c621ca43508d6a802f01a402b80af09ae18c404840118002009c00c802500263cfc01180250032004431780290012005c1ba8013008a0384013806d011100a601280a90bbe002401180270022005c1ba8019004a18bc00680a90186149c0444023804e004400b83750032008c01480090cfa2e241ca83510d0246d440b8735235e4eec2a6832e805300040138019004a18bc26a800f0026024403c40278022008c013800100fd009e0088023018a0094317800f09ae024200cc019007e015a00cc2a50022008c00c40118012005c00e800100aa009431780e1100a483c008803f004e01bc012862f05da19b2013c009003a00e47b980708023002400e80e100aa01dc05f803f219a04d40084017809a0026007801f0052005c01f8027001218c402a933c802f00a400f802d00ae18c431f8017005e3dac02a85cf1b85005e016801f0052015c00b807d01ae4eea016c05b006600b4046801e805b00f4016801e807b015400f8017008500ce02a8033003e005c07180ad013202dc01e80730be5016e035801e806700cc0144043a0b600f2014c029003e01a42ee80c10c62031c1938043018a019c009404381821a2400b8e3300aa148c02180a880530304318801f002e0dc401380090026015401c90cd1f2238040628e33102e1eb4031401f8002003c00f805f005200fc318801301261d4c045881708a621648f440298026024c00c86310cda2014045874f0f42114c900805a803f000402f801f007e18c401480550cfa370a00fc00101c600a402a8081003e18c4060804f0025007e02a80810106007c0608ed505e1007e02a8753102e19b4393801f00ea0182041c0691daa020a030c8d500c101b6042806c812348bc009408b815202dc8c0807e81030204056404f809e003a00fc097003e027a040c0af010202da044c37d0cda02d439e874f0eb901e679f806c803f0154048801e80df3dec03740659cc608ac16a401d803a1744009401d807e007402a86310e4a4a24402878d0ea6205c032836d0026018c496801080cb015400f80a300ed00f6913803c80c71844192860d0111012e7e990cb034240ba020c0dd01a100d605680c10067013c00940238052008c019801d0bd5008e3348ec5004500ce33a801d008500be01780291f2e13ec00e8689008602bc00980790022003c3f38068805f004c00e8079097600bc1bb8034805f12ec00e80290d12010c05780130cd23b142e7821306de0f2c1818115109a05dc00785fd0fba1e8c34b802e8053007404d4023809a00760098023001e0194013809d004a007402780bb01490076014800f0046135c00e809d004a01941bb81770c5e25b400080270c7e02546724023813a009400e8377001e022c05d80a8803b0194013800f003a135c009809d004a176426a800d09b2136c309860b018e0dfc031804b04760d0c01f82e704a22d4a00ec065004e00a40078177003a0274012836f00820d8c5b88629064a19f401180130c5e15a437187a510324864019402381623ff40118554808301940138029001e06340bb801d013a0094145801301a615a402085c90faa1eb43d4881b24322354054404185360a642f480b11ffa0334011849a806702946f980b680530194013801d06de02848f68033005200dc020403380660102050c62900ca009c00e836f06d20a6c0e580ab1045019600780a706de02842f480b111c61a2c1e191c700c90286053809d004a024c00980b30b760282059c013013a00942b4862f0cb2) (ReplayFast.packedGroup 4 0x9430e923706ca0a64006882d0a6e0172006c03d004a18744a281dd001a017a008c52d23ad002600d800706da4b248db800300ce01b4004883f246e1874012803d0a6a475a004c06d00ce035408881150ef2004c004803d2175002680b8535005601aa001c01b0006019c036804f021a01cc41f84b9000e48dc30e832d004a009c03880292451001e8db805900d247640148fa100b5000e004843d086e00840018045009217a40f1930d0925000e010803d0a72002421e8013086e10ac0148007054a12e408082d30ac648942ad810b11fe00bc001837b0021000e0178013000a002c00b88a3161a24ec26180030f0d005e14c807d002e016c126912c805f01848ed400380060e041c58038805714fc8794021a02e002421b842b000e018c00d800509d213c401787ef00a23f4401b85ed00810026003803f0cea19dc01540078012009c30d845f00360024010841f00861104003847e80431464013400980a600a412f822d001219d433b80ec802346cc8d68fcd23563dc48414009886e1464012400580ca08cc03f801100760024012800505a90046032808f04ea168405c926b2516008400891c523a601068db8041211d01fe033806d180d019611983d70076002401286750cee0bf4032407d80d246da03dc1e103d6017e3bc82ac8083))) (q (ReplayFast.packedGroup 3 0x431c0008007222e259409c400780f201dc76a8074800b000c12d802d000a01bc88b813911ca0152002c003005a3e84018911704922d52001c0070006039c9b34003801a001c71b8003000a002c00d8afd02b24d9c501812901ca019c22c85f51b1a00248e8903300d24202006d36d000f000c00d8005000e0184025803715060db40118d8d00f6017c156883d006600d43e981b5007a498430e8024800f001c00d85ec80130ab402b813a800f475c00680090036001c8db8003095214b41b68455007a009430e9237008e001400582c5058e240c08091d3211e438c7a0400d8012001400d800706da4b240018011007a) (q (ReplayFast.packedGroup 1 0x40218029000a000c0008043005200f4012861b001e13ac274804d02620fac0f98485159e2ae4578801515dd000600c8003005a096c002800f08d6) (ReplayFast.packedGroup 0 0xf801d0006000401e8043004a10bc30d8e288003006c00040038036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34897 : (runProg 6 (evenMask 217) (s34897,get4 s34897 0) p34897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h55 h56 h63 h64 h76 h84 h90 h91 h100 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,Z7055,(R u1 Z3 1)⟩,⟨Z781,(R Z4821 u76 76),Z781,Z781⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5390 u90 90) u109 109),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u57 Z2933 57),Z6324,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4123 u84 84),(R Z7247 u55 55),(R Z166 u36 36)⟩,⟨Z982,Z4974,Z982,Z982⟩,⟨Z1951,Z5516,Z1951,Z1951⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6660,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4334 u91 91) u107 107),(R (R Z7487 u47 47) u55 55),(R u7 Z344 7)⟩,⟨Z1177,(R Z5116 u84 84),Z1177,Z1177⟩,⟨Z2252,Z5738,Z2252,Z2252⟩,⟨Z3475,Z6793,Z3475,Z3475⟩⟩,⟨⟨Z618,Z4666,(R (R Z7649 u28 28) u47 47),Z618⟩,⟨(R u63 Z1563 63),(R Z5243 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2585,Z6044,Z2585,Z2585⟩,⟨Z3671,(R Z6899 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3976 u76 76),Z7103,(R u65 Z22 65)⟩,⟨Z811,(R (R Z4874 u76 76) u107 107),Z811,Z811⟩,⟨(R u100 Z1849 100),(R Z5420 u91 91),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2959 121),(R Z6409 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4166 u84 84),Z7278,Z269⟩,⟨(R Z1074 u117 117),(R Z5030 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5564 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3335,Z6720,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),(R Z4391 u109 109),(R Z7519 u47 47),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5159 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3528,(R Z6815 u47 47),Z3528,Z3528⟩⟩,⟨⟨Z657,(R Z4745 u76 76),(R Z7724 u47 47),Z657⟩,⟨Z1614,(R Z5287 u109 109),Z1614,Z1614⟩,⟨(R (R Z2638 u52 52) u55 55),Z6120,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3733,Z6926,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4018 u76 76) u109 109),Z7175,(R u1 Z38 1)⟩,⟨Z866,(R Z4904 u84 84),Z866,Z866⟩,⟨(R u100 Z1865 100),(R (R Z5455 u91 91) u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6484 u47 47),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4228,Z7316,(R u7 Z308 7)⟩,⟨Z1106,(R (R Z5064 u84 84) u107 107),Z1106,Z1106⟩,⟨(R u56 Z2044 56),(R (R Z5617 u107 107) u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3382,Z6741,Z3382,Z3382⟩⟩,⟨⟨(R u106 Z484 106),Z4464,(R (R Z7566 u52 52) u55 55),(R u106 Z484 106)⟩,⟨Z1360,(R Z5185 u84 84),Z1360,Z1360⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5839 u117 117),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3574,(R (R Z6847 u28 28) u55 55),Z3574,Z3574⟩⟩,⟨⟨Z692,(R (R Z4768 u76 76) u90 90),(R (R Z7751 u28 28) u47 47),Z692⟩,⟨Z1650,(R (R Z5320 u90 90) u91 91),Z1650,Z1650⟩,⟨(R (R Z2714 u84 84) u120 120),Z6192,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3782,(R Z6979 u47 47),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4062 u91 91),Z7203,(R u65 Z71 65)⟩,⟨(R Z915 u90 90),Z4935,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5484 u91 91) u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z3119 u122 122),Z6580,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4283 u90 90) u109 109),(R Z7413 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2164 106),(R Z5648 u117 117),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3433,Z6764,Z3433,Z3433⟩⟩,⟨⟨Z548,(R Z4616 u107 107),(R (R Z7596 u28 28) u55 55),Z548⟩,⟨Z1487,(R Z5216 u91 91),Z1487,Z1487⟩,⟨(R Z2504 u110 110),Z5976,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3618,(R Z6880 u55 55),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4797 u76 76) u90 90),(R Z7800 u47 47),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5345 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2790 62),Z6260,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3829,(R Z7025 u52 52),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7078,(R u1 Z7 1)⟩,⟨Z787,(R Z4831 u76 76),Z787,Z787⟩,⟨(R u106 Z1758 106),(R (R Z5395 u90 90) u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2939 57),(R Z6340 u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4130 u84 84) u91 91),(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4983 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1960,Z5536,Z1960,Z1960⟩,⟨(R u126 Z3306 126),(R Z6684 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4343 u91 91),Z7494,(R u71 Z364 71)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨(R u106 (R u100 Z2279 100) 106),Z5745,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3501,Z6797,Z3501,Z3501⟩⟩,⟨⟨Z625,Z4702,(R Z7688 u28 28),Z625⟩,⟨(R u63 Z1568 63),Z5261,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2602,Z6060,Z2602,Z2602⟩,⟨Z3690,Z6906,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3983 u76 76),Z7114,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1853 100),(R Z5425 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2963 121),Z6424,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,(R Z4183 u84 84),(R Z7284 u47 47),Z289⟩,⟨Z1079,Z5037,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5572,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,Z6727,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4406 u117 117),(R Z7527 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5165 u84 84) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2364 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3545,Z6825,Z3545,Z3545⟩⟩,⟨⟨Z667,(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z7732 u52 52) u55 55),Z667⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6136,Z2651,Z2651⟩,⟨Z3739,Z6933,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u76 76),Z7184,(R u1 Z42 1)⟩,⟨Z877,(R Z4910 u84 84),Z877,Z877⟩,⟨(R u100 Z1870 100),(R Z5459 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z3046 121),Z6508,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4254 u90 90) u91 91),Z7337,(R u7 Z315 7)⟩,⟨Z1114,(R Z5068 u84 84),Z1114,Z1114⟩,⟨(R u100 Z2061 100),(R (R Z5621 u107 107) u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3388,Z6748,Z3388,Z3388⟩⟩,⟨⟨Z500,Z4530,Z7583,Z500⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5195 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2480 u64 64),(R Z5848 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3591,Z6857,Z3591,Z3591⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4776 u76 76) u109 109),(R Z7759 u28 28),(R Z702 u110 110)⟩,⟨Z1655,(R (R Z5325 u90 90) u91 91),Z1655,Z1655⟩,⟨(R (R Z2741 u55 55) u61 61),Z6212,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3787,(R Z6989 u47 47),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4088 u107 107),(R Z7212 u47 47),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R Z4948 u90 90) u117 117),Z938,Z938⟩,⟨Z1925,(R (R Z5490 u91 91) u117 117),Z1925,Z1925⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6596 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4288 u90 90),(R Z7431 u47 47),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5720 u107 107),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3445,Z6770,Z3445,Z3445⟩⟩,⟨⟨Z555,(R Z4627 u109 109),(R Z7616 u52 52),Z555⟩,⟨Z1498,Z5222,Z1498,Z1498⟩,⟨(R u57 Z2512 57),(R Z5992 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z6886,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z7827 u47 47),(R u71 Z746 71)⟩,⟨Z1706,(R (R Z5364 u90 90) u107 107),Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z6276,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3835,Z7037,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,Z7088,(R u1 Z14 1)⟩,⟨Z799,(R (R Z4851 u76 76) u109 109),Z799,Z799⟩,⟨(R Z1789 u36 36),(R Z5401 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2946 57),Z6360,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4138 u84 84),Z7258,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨Z1969,(R (R Z5551 u107 107) u109 109),Z1969,Z1969⟩,⟨Z3319,(R (R Z6708 u47 47) u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4355 u91 91) u117 117),Z7503,(R u71 Z368 71)⟩,⟨(R u56 Z1200 56),(R (R Z5140 u84 84) u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2300,(R (R Z5791 u107 107) u109 109),Z2300,Z2300⟩,⟨Z3512,(R Z6803 u47 47),Z3512,Z3512⟩⟩,⟨⟨Z646,(R Z4715 u117 117),(R Z7693 u28 28),Z646⟩,⟨Z1582,(R (R Z5277 u107 107) u109 109),Z1582,Z1582⟩,⟨(R Z2610 u122 122),Z6080,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3718,Z6912,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3990 u76 76) u91 91),(R Z7133 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z4885 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),(R Z5432 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6444 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z293,Z4197,(R (R Z7290 u47 47) u52 52),Z293⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5579,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z6732,Z3357,Z3357⟩⟩,⟨⟨Z440,Z4416,(R Z7536 u47 47),Z440⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5170 u84 84) u109 109),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5821 u109 109),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3550,Z6833,Z3550,Z3550⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4757 u76 76) u84 84),(R Z7736 u28 28),(R Z676 u30 30)⟩,⟨Z1638,(R Z5299 u117 117),Z1638,Z1638⟩,⟨Z2661,Z6152,Z2661,Z2661⟩,⟨Z3759,(R Z6957 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4036 u76 76) u117 117),Z7189,(R u65 Z63 65)⟩,⟨Z884,(R Z4915 u84 84),Z884,Z884⟩,⟨Z1876,(R (R Z5474 u91 91) u107 107),Z1876,Z1876⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6528 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4262 u90 90),(R Z7392 u47 47),(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5075 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u100 Z2074 100),(R Z5627 u109 109),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3415,Z6752,Z3415,Z3415⟩⟩,⟨⟨Z518,(R (R Z4592 u107 107) u109 109),(R Z7588 u28 28),Z518⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5201 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2489,(R Z5864 u117 117),Z2489,Z2489⟩,⟨Z3609,(R Z6866 u47 47),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R Z4782 u76 76),(R (R Z7763 u28 28) u47 47),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5332 u90 90) u109 109),Z1659,Z1659⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6232 u55 55),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3805,(R Z6995 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R Z7224 u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4958 u91 91) u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1931,(R Z5497 u91 91),Z1931,Z1931⟩,⟨(R u126 Z3197 126),(R Z6620 u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4299 u90 90) u117 117),(R Z7449 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5726 u109 109),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3454,Z6779,Z3454,Z3454⟩⟩,⟨⟨Z564,(R (R Z4636 u109 109) u117 117),(R Z7628 u52 52),Z564⟩,⟨(R u126 Z1541 126),Z5229,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6012,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z6890,Z3642,Z3642⟩⟩,⟨⟨Z754,(R (R Z4808 u76 76) u91 91),(R Z7843 u47 47),Z754⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5369 u90 90) u117 117),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6288 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3854,Z7041,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7097 u28 28),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R (R Z4869 u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1845 100),(R (R Z5408 u90 90) u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2955 121),(R Z6392 u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z261,(R (R Z4160 u84 84) u109 109),Z7267,Z261⟩,⟨Z1051,(R Z5024 u107 107),Z1051,Z1051⟩,⟨(R Z1975 u110 110),(R Z5557 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),Z4371,Z7513,(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R (R Z5144 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z5797 u107 107),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3521,(R Z6808 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4736 u76 76) u91 91),(R Z7709 u47 47),(R Z651 u109 109)⟩,⟨(R Z1603 u127 127),(R (R Z5281 u107 107) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2629,Z6104,Z2629,Z2629⟩,⟨Z3725,Z6918,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3998 u76 76),Z7159,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4892 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1861 100),(R Z5437 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z3021 57),Z6464,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,(R Z4220 u107 107),Z7294,Z297⟩,⟨(R Z1101 u30 30),(R (R Z5058 u84 84) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2024,Z5601,Z2024,Z2024⟩,⟨Z3375,Z6736,Z3375,Z3375⟩⟩,⟨⟨Z461,Z4446,(R Z7558 u47 47),Z461⟩,⟨(R Z1312 u28 28),(R Z5178 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,(R (R Z5828 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3568,(R Z6843 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z681,(R (R Z4762 u76 76) u84 84),(R Z7742 u28 28),Z681⟩,⟨Z1643,(R (R Z5313 u90 90) u91 91),Z1643,Z1643⟩,⟨Z2694,Z6176,Z2694,Z2694⟩,⟨Z3775,(R Z6969 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4052 u84 84),Z7198,(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4921 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5479 u91 91) u107 107),Z1893,Z1893⟩,⟨Z3114,(R (R Z6560 u28 28) u47 47),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4278 u90 90) u107 107),Z7407,(R u71 Z324 71)⟩,⟨Z1126,(R (R Z5081 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u57 Z2100 57),(R Z5634 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4607 u107 107) u117 117),(R Z7592 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5206 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2499,Z5960,Z2499,Z2499⟩,⟨Z3614,Z6874,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4792 u76 76) u90 90),(R (R (R Z7768 u28 28) u52 52) u55 55),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R (R Z5336 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6245,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3823,Z7016,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,Z4115,Z7234,Z158⟩,⟨(R Z969 u91 91),(R Z4964 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1945,(R Z5512 u107 107),Z1945,Z1945⟩,⟨(R u126 Z3208 126),(R Z6644 u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4308 u90 90),(R Z7476 u47 47),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5107 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,Z5732,Z2213,Z2213⟩,⟨Z3470,Z6784,Z3470,Z3470⟩⟩,⟨⟨Z605,Z4650,Z7638,Z605⟩,⟨Z1554,(R Z5239 u109 109),Z1554,Z1554⟩,⟨Z2570,(R Z6028 u55 55),Z2570,Z2570⟩,⟨Z3649,Z6894,Z3649,Z3649⟩⟩,⟨⟨Z774,(R (R Z4817 u76 76) u107 107),(R (R Z7850 u47 47) u55 55),Z774⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5384 u90 90) u107 107),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z6304,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩,⟨Z3861,Z7047,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7064,(R u1 Z4 1)⟩,⟨Z782,(R (R Z4822 u76 76) u117 117),Z782,Z782⟩,⟨(R u106 Z1755 106),(R (R Z5391 u90 90) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z2935 57),Z6328,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4124 u84 84),(R Z7248 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4975 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1954,(R Z5517 u117 117),Z1954,Z1954⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z6664 u47 47),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4336 u91 91) u107 107),Z7489,(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5118 u84 84) u107 107),Z1182,Z1182⟩,⟨Z2261,(R Z5739 u117 117),Z2261,Z2261⟩,⟨Z3489,Z6794,Z3489,Z3489⟩⟩,⟨⟨Z620,Z4667,Z7661,Z620⟩,⟨Z1564,Z5245,Z1564,Z1564⟩,⟨(R Z2586 u52 52),Z6048,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3675,(R Z6900 u55 55),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u76 76) u84 84),(R Z7104 u47 47),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R Z4876 u76 76) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1850 100),(R (R Z5422 u91 91) u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2960 121),(R Z6412 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R Z4170 u84 84),Z7279,Z270⟩,⟨(R Z1075 u117 117),(R Z5031 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z5566,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,Z6723,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4392 u109 109),(R Z7520 u52 52),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5160 u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),(R Z5805 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3530,(R Z6816 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z661,(R Z4746 u76 76),(R Z7727 u47 47),Z661⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5288 u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6124,Z2645,Z2645⟩,⟨Z3735,(R Z6929 u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4020 u76 76) u109 109),(R Z7178 u28 28),(R u1 Z39 1)⟩,⟨Z868,(R (R Z4905 u84 84) u90 90),Z868,Z868⟩,⟨(R u100 Z1866 100),(R (R Z5456 u91 91) u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z3032 57),(R Z6488 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4240 u117 117),(R Z7322 u28 28),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5065 u84 84) u109 109),Z1108,Z1108⟩,⟨(R Z2052 u36 36),(R Z5618 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3384,Z6742,Z3384,Z3384⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4523 u109 109),(R Z7568 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z5188 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5841,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3575,Z6852,Z3575,Z3575⟩⟩,⟨⟨Z695,(R Z4770 u76 76),(R (R Z7752 u28 28) u52 52),Z695⟩,⟨Z1652,(R (R Z5321 u90 90) u91 91),Z1652,Z1652⟩,⟨Z2729,(R Z6196 u28 28),Z2729,Z2729⟩,⟨Z3783,(R Z6982 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u91 91),Z7204,Z88⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4937 u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5486 u91 91) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z3120 u122 122),Z6584,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4284 u90 90) u109 109),Z7419,(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2166 106),(R (R Z5717 u107 107) u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3437,Z6766,Z3437,Z3437⟩⟩,⟨⟨Z550,(R Z4623 u109 109),(R Z7602 u47 47),Z550⟩,⟨Z1495,(R Z5217 u91 91),Z1495,Z1495⟩,⟨(R Z2506 u110 110),Z5980,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3619,(R (R Z6883 u52 52) u55 55),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4799 u76 76) u91 91),(R Z7812 u47 47),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5346 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2792 62),Z6264,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3830,(R Z7026 u55 55),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3876,Z7082,(R u1 Z9 1)⟩,⟨Z788,(R Z4832 u76 76),Z788,Z788⟩,⟨Z1765,(R Z5397 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z6348 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4131 u84 84) u91 91),(R (R Z7254 u28 28) u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1962,Z5537,Z1962,Z1962⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6688 u55 55),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4344 u91 91),Z7496,(R u71 Z365 71)⟩,⟨(R u56 Z1195 56),(R Z5122 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 Z2280 106),(R Z5748 u117 117),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3503,Z6799,Z3503,Z3503⟩⟩,⟨⟨Z626,Z4704,(R Z7689 u28 28),Z626⟩,⟨(R u63 Z1572 63),Z5262,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2605,Z6068,Z2605,Z2605⟩,⟨Z3691,(R Z6907 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3984 u76 76),(R Z7118 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z4881 u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1854 100),(R Z5426 u91 91),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6428,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z290,(R Z4191 u90 90),(R Z7287 u47 47),Z290⟩,⟨Z1082,(R Z5038 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5573 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,(R Z6728 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u117 117),(R (R Z7528 u28 28) u47 47),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5166 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),(R Z5817 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3546,(R Z6826 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z670,(R (R (R Z4753 u76 76) u84 84) u91 91),(R Z7733 u28 28),Z670⟩,⟨Z1633,(R Z5294 u117 117),Z1633,Z1633⟩,⟨Z2656,Z6140,Z2656,Z2656⟩,⟨Z3741,Z6940,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u76 76),(R Z7185 u47 47),(R u1 Z44 1)⟩,⟨Z878,(R (R Z4912 u84 84) u107 107),Z878,Z878⟩,⟨Z1871,(R (R Z5460 u91 91) u117 117),Z1871,Z1871⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6512,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4256 u90 90) u91 91),(R Z7357 u28 28),(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5069 u84 84) u117 117),Z1115,Z1115⟩,⟨(R u100 Z2067 100),(R Z5623 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3390,Z6749,Z3390,Z3390⟩⟩,⟨⟨Z503,(R Z4539 u117 117),Z7584,Z503⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5197 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2485,(R Z5853 u117 117),Z2485,Z2485⟩,⟨Z3593,Z6858,Z3593,Z3593⟩⟩,⟨⟨(R Z703 u110 110),(R Z4777 u76 76),(R (R Z7760 u28 28) u47 47),(R Z703 u110 110)⟩,⟨Z1656,(R Z5327 u90 90),Z1656,Z1656⟩,⟨(R (R Z2743 u55 55) u61 61),Z6216,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3789,(R Z6991 u55 55),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4091 u109 109),Z7216,(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z4950 u90 90),Z940,Z940⟩,⟨Z1926,(R Z5492 u91 91),Z1926,Z1926⟩,⟨(R u62 Z3191 62),(R Z6600 u55 55),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4291 u90 90),(R Z7434 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5721 u107 107) u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3446,Z6772,Z3446,Z3446⟩⟩,⟨⟨Z557,(R Z4628 u109 109),(R Z7620 u47 47),Z557⟩,⟨(R u126 Z1530 126),Z5224,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),Z5996,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z6887,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4805 u76 76) u91 91) u109 109),(R (R Z7832 u52 52) u55 55),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5365 u90 90) u109 109),Z1712,Z1712⟩,⟨(R (R Z2821 u117 117) u120 120),Z6280,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3837,Z7038,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7091,(R u1 Z15 1)⟩,⟨Z800,(R Z4853 u76 76),Z800,Z800⟩,⟨(R u100 Z1794 100),(R Z5403 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4139 u84 84),Z7261,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨(R Z1971 u110 110),(R Z5553 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3321,(R (R Z6712 u52 52) u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4356 u91 91) u117 117),Z7506,(R u71 Z369 71)⟩,⟨Z1203,(R Z5141 u84 84),Z1203,Z1203⟩,⟨Z2304,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2304,Z2304⟩,⟨Z3515,(R Z6804 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R Z647 u109 109),(R Z4716 u117 117),(R (R Z7694 u28 28) u47 47),(R Z647 u109 109)⟩,⟨(R Z1600 u91 91),(R Z5278 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2611 u122 122),Z6084,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3719,Z6913,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3992 u76 76) u91 91),(R (R Z7134 u28 28) u47 47),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4887 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1858 100),(R (R Z5434 u91 91) u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z3018,(R Z6448 u55 55),Z3018,Z3018⟩⟩,⟨⟨Z294,Z4199,(R (R Z7291 u47 47) u55 55),Z294⟩,⟨(R Z1097 u30 30),Z5049,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5582 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,Z6733,Z3359,Z3359⟩⟩,⟨⟨Z443,(R Z4434 u107 107),Z7542,Z443⟩,⟨Z1296,(R Z5172 u84 84),Z1296,Z1296⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5823 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3563,Z6835,Z3563,Z3563⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7737 u28 28),(R Z677 u30 30)⟩,⟨Z1639,Z5301,Z1639,Z1639⟩,⟨Z2662,(R Z6160 u47 47),Z2662,Z2662⟩,⟨Z3760,(R Z6961 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u76 76),(R Z7192 u28 28),(R u65 Z64 65)⟩,⟨Z885,(R Z4916 u84 84),Z885,Z885⟩,⟨Z1879,(R (R Z5475 u91 91) u107 107),Z1879,Z1879⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6532 u55 55),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4263 u90 90),(R (R Z7396 u47 47) u55 55),(R u71 Z320 71)⟩,⟨Z1123,(R (R Z5077 u84 84) u90 90),Z1123,Z1123⟩,⟨(R Z2080 u120 120),(R (R Z5628 u109 109) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3417,Z6753,Z3417,Z3417⟩⟩,⟨⟨Z519,(R Z4595 u107 107),(R Z7589 u28 28),Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5202 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2490,Z5918,Z2490,Z2490⟩,⟨Z3610,(R Z6867 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4788 u76 76) u90 90),(R (R Z7765 u28 28) u55 55),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5333 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),Z6236,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,(R Z6996 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R Z7225 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4959 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1935,(R (R Z5499 u91 91) u117 117),Z1935,Z1935⟩,⟨(R u126 Z3199 126),(R Z6628 u55 55),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4300 u90 90) u117 117),(R (R Z7450 u28 28) u47 47),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R Z5727 u109 109),Z2198,Z2198⟩,⟨Z3456,Z6780,Z3456,Z3456⟩⟩,⟨⟨(R Z567 u28 28),(R Z4642 u109 109),(R Z7629 u55 55),(R Z567 u28 28)⟩,⟨(R u126 Z1542 126),(R Z5231 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6016,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z6891 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z758,(R (R (R Z4809 u76 76) u91 91) u117 117),(R (R Z7846 u47 47) u52 52),Z758⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5371 u90 90),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6292 u55 55),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3858,Z7042,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,Z7099,(R u65 Z19 65)⟩,⟨(R Z807 u76 76),(R (R Z4870 u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1846 100),(R Z5410 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2956 121),(R Z6400 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z263,(R Z4162 u84 84),Z7268,Z263⟩,⟨Z1054,(R (R Z5025 u107 107) u117 117),Z1054,Z1054⟩,⟨(R Z1976 u110 110),(R Z5560 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3326,Z6717,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),Z4380,Z7515,(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2319 u47 47) u61 61),(R (R Z5798 u107 107) u117 117),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3522,Z6811,Z3522,Z3522⟩⟩,⟨⟨Z652,(R Z4737 u76 76),(R Z7715 u47 47),Z652⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5283 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2633,Z6108,Z2633,Z2633⟩,⟨Z3727,Z6919,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z35,(R Z3999 u76 76),(R Z7167 u47 47),Z35⟩,⟨(R u65 Z856 65),(R (R Z4894 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1862 100),(R Z5438 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z3022 57),Z6468,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,(R Z4224 u109 109),Z7308,Z298⟩,⟨(R Z1102 u30 30),(R Z5059 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨Z3376,Z6737,Z3376,Z3376⟩⟩,⟨⟨(R Z462 u42 42),Z4450,(R Z7561 u47 47),(R Z462 u42 42)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5179 u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2465,(R Z5830 u109 109),Z2465,Z2465⟩,⟨Z3569,(R Z6844 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z683,(R (R Z4763 u76 76) u84 84),(R Z7743 u28 28),Z683⟩,⟨Z1644,(R (R Z5314 u90 90) u91 91),Z1644,Z1644⟩,⟨(R u100 Z2695 100),Z6180,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3776,(R Z6972 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R Z7199 u47 47),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4929 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,(R (R Z5481 u91 91) u109 109),Z1898,Z1898⟩,⟨Z3115,(R (R Z6568 u28 28) u55 55),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4279 u90 90) u107 107),(R Z7408 u47 47),(R u71 Z325 71)⟩,⟨Z1127,(R (R Z5082 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z5636,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3427,Z6760,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4608 u107 107) u117 117),(R Z7593 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5213 u91 91) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2501 u110 110),Z5964,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3615,(R Z6875 u47 47),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4793 u76 76) u90 90),(R Z7779 u47 47),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5338 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6248,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3826,(R Z7019 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z162,Z4116,(R Z7238 u28 28),Z162⟩,⟨Z971,Z4968,Z971,Z971⟩,⟨Z1948,(R Z5513 u109 109),Z1948,Z1948⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6648 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4314 u91 91),(R Z7483 u47 47),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5108 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨Z3471,Z6786,Z3471,Z3471⟩⟩,⟨⟨Z606,Z4654,Z7639,Z606⟩,⟨Z1555,Z5240,Z1555,Z1555⟩,⟨(R Z2581 u52 52),Z6032,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,Z6896,Z3651,Z3651⟩⟩,⟨⟨Z777,(R (R Z4818 u76 76) u109 109),(R (R Z7851 u52 52) u55 55),Z777⟩,⟨(R u100 Z1750 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),Z6308,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩,⟨Z3862,Z7049,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7068,(R u1 Z5 1)⟩,⟨Z783,(R Z4824 u76 76),Z783,Z783⟩,⟨(R u106 Z1756 106),(R (R Z5392 u90 90) u109 109),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2936 57),Z6332,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z194,(R (R Z4128 u84 84) u90 90),(R Z7251 u28 28),Z194⟩,⟨(R (R Z994 u28 28) u52 52),Z4977,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1956,Z5519,Z1956,Z1956⟩,⟨(R u126 Z3302 126),(R Z6672 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4340 u91 91) u109 109),(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨Z1187,(R (R Z5119 u84 84) u109 109),Z1187,Z1187⟩,⟨(R (R Z2264 u36 36) u42 42),Z5741,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3498,Z6795,Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4679 u117 117),Z7674,Z621⟩,⟨Z1565,(R Z5259 u107 107),Z1565,Z1565⟩,⟨Z2598,Z6052,Z2598,Z2598⟩,⟨Z3677,Z6903,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3979 u76 76) u84 84),(R Z7105 u52 52),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R (R Z4877 u76 76) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),(R (R Z5423 u91 91) u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2961 121),Z6416,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R (R Z4174 u84 84) u117 117),(R Z7281 u52 52),Z287⟩,⟨Z1076,(R (R Z5032 u109 109) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5567,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3339,Z6725,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),Z4396,(R Z7522 u28 28),(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1235,Z1235⟩,⟨(R u62 Z2358 62),(R (R Z5807 u107 107) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3531,Z6818,Z3531,Z3531⟩⟩,⟨⟨Z663,(R Z4749 u76 76),(R Z7729 u55 55),Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5290 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6128,Z2646,Z2646⟩,⟨Z3737,(R Z6931 u55 55),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),Z7179,(R u1 Z40 1)⟩,⟨Z873,(R (R Z4906 u84 84) u91 91),Z873,Z873⟩,⟨(R u100 Z1868 100),(R Z5457 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z3033 57),(R Z6492 u55 55),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4247,(R Z7329 u47 47),(R u7 Z310 7)⟩,⟨Z1109,(R Z5066 u84 84),Z1109,Z1109⟩,⟨(R u100 Z2057 100),(R Z5619 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3385,Z6744,Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4524 u109 109),(R Z7578 u28 28),Z493⟩,⟨(R Z1364 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5843 u117 117),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3579,(R Z6853 u47 47),Z3579,Z3579⟩⟩,⟨⟨(R Z700 u110 110),(R Z4771 u76 76),(R (R Z7753 u28 28) u55 55),(R Z700 u110 110)⟩,⟨Z1653,(R (R Z5322 u90 90) u91 91),Z1653,Z1653⟩,⟨Z2738,Z6200,Z2738,Z2738⟩,⟨Z3784,Z6986,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R Z7205 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z4943 u90 90) u107 107),Z917,Z917⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5488 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3121 u122 122),Z6588,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4286 u90 90),(R Z7421 u52 52),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2171 106),(R Z5718 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3441,Z6768,Z3441,Z3441⟩⟩,⟨⟨Z551,(R Z4624 u109 109),(R Z7609 u47 47),Z551⟩,⟨Z1496,(R (R Z5218 u91 91) u117 117),Z1496,Z1496⟩,⟨Z2507,Z5984,Z2507,Z2507⟩,⟨Z3620,Z6884,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4800 u76 76) u91 91),(R Z7822 u55 55),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z6268,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3832,(R Z7031 u47 47),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,Z7084,(R u1 Z11 1)⟩,⟨Z794,(R (R Z4834 u76 76) u117 117),Z794,Z794⟩,⟨(R Z1787 u36 36),(R Z5398 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2941 57),Z6352,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4135 u84 84),(R (R Z7255 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5004 u109 109),Z1032,Z1032⟩,⟨Z1963,(R Z5538 u117 117),Z1963,Z1963⟩,⟨Z3317,(R Z6692 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4353 u91 91) u117 117),Z7497,(R u71 Z366 71)⟩,⟨(R u56 Z1197 56),(R Z5125 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R (R Z5789 u107 107) u109 109),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩,⟨⟨Z628,(R Z4713 u117 117),(R Z7690 u28 28),Z628⟩,⟨Z1574,(R Z5264 u117 117),Z1574,Z1574⟩,⟨(R Z2607 u122 122),Z6072,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3696,Z6909,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3986 u76 76) u90 90),Z7124,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4883 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1855 100),(R (R Z5427 u91 91) u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6432,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z291,(R Z4192 u90 90),(R Z7288 u52 52),Z291⟩,⟨Z1083,Z5040,Z1083,Z1083⟩,⟨(R u71 Z2016 71),Z5575,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z6729 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R Z4408 u117 117),(R (R Z7530 u28 28) u55 55),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5167 u84 84) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5818 u109 109),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3547,(R Z6829 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4754 u76 76) u84 84),(R Z7734 u28 28),(R Z673 u30 30)⟩,⟨Z1635,Z5296,Z1635,Z1635⟩,⟨Z2658,Z6144,Z2658,Z2658⟩,⟨Z3756,Z6953,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u76 76),(R Z7186 u52 52),(R u1 Z45 1)⟩,⟨Z879,(R (R Z4913 u84 84) u109 109),Z879,Z879⟩,⟨Z1873,(R Z5462 u91 91),Z1873,Z1873⟩,⟨Z3071,Z6516,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4259 u90 90),(R Z7358 u28 28),(R u7 Z317 7)⟩,⟨Z1118,(R Z5071 u84 84),Z1118,Z1118⟩,⟨(R u100 Z2069 100),(R Z5625 u109 109),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3412,Z6750,Z3412,Z3412⟩⟩,⟨⟨Z514,(R Z4540 u117 117),(R Z7586 u52 52),Z514⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5199 u90 90) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2487,Z5855,Z2487,Z2487⟩,⟨Z3594,(R Z6860 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R Z704 u110 110),(R Z4778 u76 76),(R (R Z7761 u28 28) u52 52),(R Z704 u110 110)⟩,⟨Z1657,(R Z5329 u90 90),Z1657,Z1657⟩,⟨(R Z2744 u61 61),Z6220,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3801,(R Z6992 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4092 u109 109),(R Z7217 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R Z4955 u91 91),Z941,Z941⟩,⟨Z1928,(R Z5494 u91 91),Z1928,Z1928⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6604,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z334,(R Z4292 u90 90),(R Z7442 u52 52),Z334⟩,⟨(R u71 Z1158 71),(R (R Z5095 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5723 u107 107),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3447,Z6773,Z3447,Z3447⟩⟩,⟨⟨Z559,(R (R Z4634 u109 109) u117 117),(R Z7624 u47 47),Z559⟩,⟨(R u126 Z1535 126),(R Z5227 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),Z6004,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,Z6888,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4806 u76 76) u91 91),(R Z7837 u47 47),(R u71 Z749 71)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5366 u90 90),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6281 u47 47),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3840,Z7039,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R Z7092 u47 47),(R u1 Z16 1)⟩,⟨Z804,(R Z4857 u76 76),Z804,Z804⟩,⟨Z1803,(R (R Z5404 u90 90) u117 117),Z1803,Z1803⟩,⟨(R (R u57 Z2948 57) u61 61),Z6380,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4146 u84 84),(R Z7262 u47 47),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z5010,Z1047,Z1047⟩,⟨(R Z1972 u110 110),(R Z5554 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3322,Z6713,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z370 71),(R Z4362 u91 91),Z7508,(R u71 Z370 71)⟩,⟨Z1210,(R Z5142 u84 84),Z1210,Z1210⟩,⟨Z2313,(R (R Z5794 u107 107) u109 109),Z2313,Z2313⟩,⟨Z3517,Z6806,Z3517,Z3517⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4733 u76 76) u84 84),(R (R Z7695 u28 28) u52 52),(R Z649 u109 109)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5279 u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2612 u122 122),(R Z6092 u47 47),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3722,(R Z6914 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3995 u76 76),Z7141,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4889 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1859 100),(R (R Z5435 u91 91) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6452,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z295,Z4200,(R (R Z7292 u52 52) u55 55),Z295⟩,⟨(R Z1098 u30 30),(R Z5052 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5599 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,Z6734,Z3372,Z3372⟩⟩,⟨⟨Z452,(R Z4439 u109 109),(R Z7543 u47 47),Z452⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5173 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5824 u109 109) u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,(R Z6837 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z679,(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R Z7738 u28 28) u47 47),Z679⟩,⟨Z1640,Z5305,Z1640,Z1640⟩,⟨Z2664,(R Z6168 u55 55),Z2664,Z2664⟩,⟨Z3762,Z6965,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4049 u84 84),Z7193,(R u65 Z65 65)⟩,⟨Z897,(R (R Z4917 u84 84) u117 117),Z897,Z897⟩,⟨Z1885,(R (R Z5476 u91 91) u107 107),Z1885,Z1885⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6536 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u90 90),Z7398,(R u71 Z321 71)⟩,⟨Z1124,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1124,Z1124⟩,⟨Z2083,(R Z5630 u109 109),Z2083,Z2083⟩,⟨Z3420,(R Z6754 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4598 u107 107),(R Z7590 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1447,(R Z5203 u90 90),Z1447,Z1447⟩,⟨Z2497,(R Z5950 u55 55),Z2497,Z2497⟩,⟨Z3611,Z6869,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R (R Z7766 u28 28) u47 47) u52 52),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5334 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2780 62),Z6240,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3808,(R (R Z6998 u28 28) u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R Z4107 u117 117),Z7227,Z141⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4961 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,(R Z5501 u91 91),Z1937,Z1937⟩,⟨(R u126 Z3201 126),Z6632,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4306 u90 90),Z7457,(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R (R Z5100 u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R (R Z5728 u109 109) u117 117),Z2204,Z2204⟩,⟨Z3458,Z6782,Z3458,Z3458⟩⟩,⟨⟨(R Z569 u28 28),(R Z4643 u109 109),(R (R Z7630 u47 47) u52 52),(R Z569 u28 28)⟩,⟨(R u126 Z1546 126),Z5233,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),(R Z6020 u47 47),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,Z6892,Z3645,Z3645⟩⟩,⟨⟨Z770,(R (R Z4811 u76 76) u91 91),(R (R Z7847 u47 47) u55 55),Z770⟩,⟨(R u106 Z1743 106),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6296,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3859,(R Z7043 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z7100,(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R (R Z4871 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1847 100),(R (R Z5413 u90 90) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2957 121),Z6404,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4163 u84 84),(R Z7269 u47 47),Z267⟩,⟨(R Z1072 u117 117),(R Z5027 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R Z5561 u109 109),Z1977,Z1977⟩,⟨Z3328,Z6718,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R Z4388 u107 107),Z7516,(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),(R Z5800 u107 107),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3524,Z6813,Z3524,Z3524⟩⟩,⟨⟨Z653,(R (R Z4742 u76 76) u107 107),(R Z7717 u55 55),Z653⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5285 u109 109),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6112,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3729,Z6920,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4006 u76 76),(R Z7168 u52 52),(R u1 Z36 1)⟩,⟨Z859,(R Z4896 u76 76),Z859,Z859⟩,⟨(R u100 Z1863 100),(R (R Z5439 u91 91) u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6472,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4226,Z7309,(R u7 Z302 7)⟩,⟨Z1103,(R Z5060 u84 84),Z1103,Z1103⟩,⟨(R u56 Z2033 56),(R Z5604 u117 117),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3378,(R Z6738 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z464 u42 42),(R Z4455 u117 117),(R Z7563 u55 55),(R Z464 u42 42)⟩,⟨Z1353,(R Z5181 u84 84),Z1353,Z1353⟩,⟨Z2469,(R (R Z5833 u109 109) u117 117),Z2469,Z2469⟩,⟨Z3570,(R (R Z6845 u28 28) u47 47),Z3570,Z3570⟩⟩,⟨⟨Z689,(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z7745 u28 28) u47 47),Z689⟩,⟨Z1646,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1646,Z1646⟩,⟨(R u100 Z2700 100),Z6184,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R Z7200 u52 52),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z4931,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u109 109),(R (R Z5482 u91 91) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3117,Z6572,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4280 u90 90) u107 107),(R Z7409 u52 52),(R u71 Z326 71)⟩,⟨Z1128,(R (R Z5083 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5639 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3428,(R Z6761 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4614 u107 107),(R (R Z7594 u28 28) u47 47),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5214 u91 91) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2502 u110 110),Z5968,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3616,(R Z6878 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4794 u76 76) u90 90),(R Z7791 u47 47),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5343 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6252,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3827,Z7023,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4121 u84 84),Z7244,(R Z163 u36 36)⟩,⟨Z973,(R Z4970 u107 107),Z973,Z973⟩,⟨Z1949,Z5514,Z1949,Z1949⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z6652 u55 55),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4316 u91 91),(R Z7484 u52 52),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,(R Z5734 u117 117),Z2248,Z2248⟩,⟨Z3472,Z6789,Z3472,Z3472⟩⟩,⟨⟨Z609,(R Z4659 u117 117),(R Z7646 u28 28),Z609⟩,⟨(R u63 Z1557 63),Z5241,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2582 u52 52),Z6036,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3663,Z6897,Z3663,Z3663⟩⟩,⟨⟨Z779,(R Z4819 u76 76),(R (R (R Z7852 u47 47) u52 52) u55 55),Z779⟩,⟨(R u100 Z1751 100),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z6312 u28 28),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z3863,(R Z7050 u47 47),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7069,(R u1 Z6 1)⟩,⟨Z784,(R (R Z4830 u76 76) u109 109),Z784,Z784⟩,⟨Z1757,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1757,Z1757⟩,⟨(R u57 Z2937 57),Z6336,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4129 u84 84) u91 91),(R Z7252 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z4980,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1957,(R Z5534 u109 109),Z1957,Z1957⟩,⟨(R u126 Z3303 126),(R Z6680 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4342 u91 91),Z7492,(R u71 Z363 71)⟩,⟨(R u56 Z1189 56),(R Z5120 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5743 u117 117),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3500,(R Z6796 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z623,Z4687,(R Z7679 u47 47),Z623⟩,⟨(R u63 Z1566 63),(R Z5260 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2599,Z6056,Z2599,Z2599⟩,⟨Z3689,Z6905,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u76 76) u84 84),Z7112,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z4878 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),(R Z5424 u91 91),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2962 121),Z6420,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,(R Z4182 u84 84),Z7283,Z288⟩,⟨Z1077,(R Z5034 u109 109),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5570,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z6726,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),Z4404,(R Z7526 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2362 62),(R Z5809 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3534,Z6823,Z3534,Z3534⟩⟩,⟨⟨Z665,(R (R Z4751 u76 76) u84 84),(R (R Z7731 u47 47) u55 55),Z665⟩,⟨(R (R Z1630 u30 30) u64 64),Z5292,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2649,(R Z6132 u28 28),Z2649,Z2649⟩,⟨Z3738,Z6932,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4023 u76 76),Z7182,(R u1 Z41 1)⟩,⟨Z875,(R Z4908 u84 84),Z875,Z875⟩,⟨(R u100 Z1869 100),(R Z5458 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z3034 57),Z6500,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4248,(R Z7333 u28 28),(R u7 Z314 7)⟩,⟨Z1112,(R Z5067 u84 84),Z1112,Z1112⟩,⟨Z2058,(R Z5620 u107 107),Z2058,Z2058⟩,⟨Z3386,(R Z6745 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z497,Z4527,Z7581,Z497⟩,⟨(R Z1365 u28 28),(R Z5194 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5845,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3589,(R Z6854 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4775 u76 76) u107 107),(R Z7754 u28 28),(R Z701 u110 110)⟩,⟨Z1654,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1654,Z1654⟩,⟨(R (R Z2740 u55 55) u61 61),Z6208,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3786,Z6988,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u107 107),Z7211,(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z4946 u90 90),Z926,Z926⟩,⟨Z1924,(R Z5489 u91 91),Z1924,Z1924⟩,⟨(R Z3123 u122 122),(R Z6592 u47 47),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4287 u90 90),Z7428,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5091 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2177 106),(R Z5719 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3443,(R Z6769 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z553,(R Z4626 u109 109),(R Z7615 u47 47),Z553⟩,⟨Z1497,(R Z5220 u91 91),Z1497,Z1497⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z6885,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4802 u76 76) u91 91),(R Z7824 u47 47),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5350 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6272,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3833,(R (R Z7035 u47 47) u55 55),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,Z7086,(R u1 Z12 1)⟩,⟨Z798,(R Z4836 u76 76),Z798,Z798⟩,⟨(R Z1788 u36 36),(R (R Z5399 u90 90) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2945 57),Z6356,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4136 u84 84),(R (R Z7256 u28 28) u55 55),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z5005,Z1038,Z1038⟩,⟨Z1966,Z5540,Z1966,Z1966⟩,⟨Z3318,(R (R Z6705 u47 47) u55 55),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4354 u91 91) u117 117),(R Z7499 u52 52),(R u71 Z367 71)⟩,⟨Z1199,(R (R Z5139 u84 84) u107 107),Z1199,Z1199⟩,⟨(R u100 Z2285 100),(R (R Z5790 u107 107) u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3509,Z6802,Z3509,Z3509⟩⟩,⟨⟨Z631,(R Z4714 u117 117),(R Z7692 u28 28),Z631⟩,⟨Z1581,Z5266,Z1581,Z1581⟩,⟨(R Z2608 u122 122),Z6076,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3716,Z6911,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3988 u76 76) u90 90),(R Z7132 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4884 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1856 100),(R Z5429 u91 91),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6440 u47 47),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z292,(R Z4196 u91 91),(R Z7289 u55 55),Z292⟩,⟨Z1086,(R Z5043 u117 117),Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R Z5577 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,Z6731,Z3355,Z3355⟩⟩,⟨⟨Z436,Z4415,Z7535,Z436⟩,⟨(R u121 Z1280 121),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5819 u109 109) u117 117),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3548,Z6832,Z3548,Z3548⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4755 u76 76) u84 84),(R Z7735 u28 28),(R Z675 u30 30)⟩,⟨Z1637,Z5298,Z1637,Z1637⟩,⟨Z2660,Z6148,Z2660,Z2660⟩,⟨Z3758,Z6955,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4034 u76 76) u117 117),Z7188,(R u65 Z62 65)⟩,⟨Z882,(R Z4914 u84 84),Z882,Z882⟩,⟨Z1874,(R (R (R Z5473 u91 91) u107 107) u109 109),Z1874,Z1874⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6524 u47 47),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4260 u90 90),(R Z7367 u47 47),(R u71 Z318 71)⟩,⟨Z1119,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1119,Z1119⟩,⟨Z2071,(R Z5626 u109 109),Z2071,Z2071⟩,⟨Z3413,Z6751,Z3413,Z3413⟩⟩,⟨⟨Z515,Z4548,(R Z7587 u55 55),Z515⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5200 u90 90) u109 109),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2488,(R Z5858 u117 117),Z2488,Z2488⟩,⟨Z3596,Z6865,Z3596,Z3596⟩⟩,⟨⟨Z705,(R (R Z4780 u76 76) u117 117),(R (R Z7762 u28 28) u55 55),Z705⟩,⟨Z1658,(R (R Z5331 u90 90) u107 107),Z1658,Z1658⟩,⟨Z2772,(R Z6224 u47 47),Z2772,Z2772⟩,⟨Z3803,(R Z6993 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,Z7223,(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R Z4957 u91 91) u107 107),Z943,Z943⟩,⟨Z1929,(R (R Z5495 u91 91) u117 117),Z1929,Z1929⟩,⟨(R u126 Z3195 126),Z6612,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4296 u90 90),(R Z7448 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5096 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5725 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3451,Z6775,Z3451,Z3451⟩⟩,⟨⟨Z561,(R (R Z4635 u109 109) u117 117),(R Z7627 u47 47),Z561⟩,⟨(R u126 Z1536 126),Z5228,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z6008,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z6889,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4807 u76 76) u91 91),(R (R Z7841 u47 47) u55 55),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),(R Z5367 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6284 u47 47),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3841,Z7040,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,Z7096,(R u1 Z17 1)⟩,⟨(R Z805 u76 76),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5406 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z6384,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,(R (R Z4154 u84 84) u107 107),Z7266,Z247⟩,⟨Z1049,(R Z5023 u107 107),Z1049,Z1049⟩,⟨(R Z1974 u110 110),(R (R Z5555 u107 107) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3324,Z6715,Z3324,Z3324⟩⟩,⟨⟨Z387,(R Z4363 u91 91),(R Z7512 u28 28),Z387⟩,⟨Z1222,(R Z5143 u84 84),Z1222,Z1222⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z5796 u107 107),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3519,Z6807,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u109 109),(R Z4734 u76 76),(R (R Z7696 u28 28) u55 55),(R Z650 u109 109)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5280 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2613,(R Z6100 u55 55),Z2613,Z2613⟩,⟨Z3724,(R Z6915 u52 52),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u76 76),(R Z7155 u47 47),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z4890 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1860 100),(R Z5436 u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z3020 57),Z6460,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,Z4203,Z7293,Z296⟩,⟨(R Z1100 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5600 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,Z6735,Z3373,Z3373⟩⟩,⟨⟨Z454,Z4443,(R Z7549 u47 47),Z454⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5176 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5826 u109 109),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3566,(R Z6839 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z680,(R (R Z4761 u76 76) u84 84),(R (R Z7740 u28 28) u55 55),Z680⟩,⟨Z1642,(R Z5308 u117 117),Z1642,Z1642⟩,⟨Z2665,Z6172,Z2665,Z2665⟩,⟨Z3763,(R Z6968 u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4051 u84 84),Z7197,(R u65 Z66 65)⟩,⟨Z909,(R Z4919 u84 84),Z909,Z909⟩,⟨Z1888,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1888,Z1888⟩,⟨Z3106,(R Z6548 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z322 71),(R Z4272 u90 90),Z7400,(R u71 Z322 71)⟩,⟨Z1125,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z5633,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,Z6755,Z3422,Z3422⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4602 u107 107),(R Z7591 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,(R (R Z5204 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2498,Z5956,Z2498,Z2498⟩,⟨Z3613,Z6870,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R (R Z7767 u28 28) u47 47) u55 55),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5335 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),Z6244,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3809,Z7003,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z155,(R Z4108 u117 117),(R Z7228 u28 28),Z155⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4962 u91 91) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1939,(R (R Z5504 u91 91) u117 117),Z1939,Z1939⟩,⟨(R u126 Z3203 126),Z6636,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4307 u90 90),(R Z7459 u52 52),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5102 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u47 47),(R Z5730 u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3469,(R Z6783 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4644 u109 109),(R (R Z7632 u52 52) u55 55),Z599⟩,⟨Z1553,(R Z5238 u107 107),Z1553,Z1553⟩,⟨Z2560,(R Z6024 u52 52),Z2560,Z2560⟩,⟨Z3647,Z6893,Z3647,Z3647⟩⟩,⟨⟨Z771,(R Z4813 u76 76),(R (R Z7849 u47 47) u52 52),Z771⟩,⟨(R u106 Z1746 106),(R (R Z5383 u90 90) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6300,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3860,Z7044,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7102,(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1848 100),(R Z5418 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2958 121),Z6408,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4164 u84 84),(R Z7276 u52 52),Z268⟩,⟨(R Z1073 u117 117),(R Z5029 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3333,Z6719,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u109 109),Z7518,(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R (R Z5158 u84 84) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5802 u107 107),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3527,Z6814,Z3527,Z3527⟩⟩,⟨⟨Z654,(R (R Z4743 u76 76) u109 109),(R Z7720 u47 47),Z654⟩,⟨Z1606,(R Z5286 u109 109),Z1606,Z1606⟩,⟨(R (R Z2635 u52 52) u55 55),Z6116,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3732,(R Z6922 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4014 u76 76) u107 107),Z7174,(R u1 Z37 1)⟩,⟨Z864,(R (R Z4899 u76 76) u117 117),Z864,Z864⟩,⟨(R u100 Z1864 100),(R Z5441 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6476,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4227,(R Z7310 u28 28),(R u7 Z304 7)⟩,⟨Z1105,(R Z5062 u84 84),Z1105,Z1105⟩,⟨(R u56 Z2038 56),Z5606,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3380,Z6739,Z3380,Z3380⟩⟩,⟨⟨(R u106 Z473 106),Z4462,(R (R Z7565 u47 47) u55 55),(R u106 Z473 106)⟩,⟨Z1358,(R (R Z5183 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2472,Z5838,Z2472,Z2472⟩,⟨Z3572,(R (R Z6846 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨Z690,(R (R Z4766 u76 76) u84 84),(R Z7749 u28 28),Z690⟩,⟨Z1649,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1649,Z1649⟩,⟨(R u100 Z2706 100),Z6188,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3780,Z6978,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),Z7202,(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4933 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5483 u91 91) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3118 u122 122),Z6576,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4282 u90 90) u109 109),Z7412,(R u71 Z327 71)⟩,⟨Z1129,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5645,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3430,(R Z6762 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z547,(R Z4615 u107 107),(R (R Z7595 u28 28) u52 52),Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5215 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2503 u110 110),Z5972,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3617,(R Z6879 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z7796 u52 52) u55 55),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z5344 u90 90) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2789 62),(R Z6256 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3828,(R Z7024 u47 47),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4122 u84 84),(R Z7245 u47 47),(R Z164 u36 36)⟩,⟨Z976,(R Z4971 u109 109),Z976,Z976⟩,⟨Z1950,Z5515,Z1950,Z1950⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6656,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4318 u91 91),(R (R Z7486 u47 47) u52 52),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5113 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,Z5736,Z2249,Z2249⟩,⟨Z3473,(R Z6791 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z615,(R Z4660 u117 117),(R Z7648 u28 28),Z615⟩,⟨(R u63 Z1560 63),Z5242,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2584 u52 52),Z6040,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3665,(R Z6898 u47 47),Z3665,Z3665⟩⟩,⟨⟨Z780,(R Z4820 u76 76),Z780,Z780⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5388 u90 90) u107 107),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6316,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3864,Z7054,Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34897 ok34897)
