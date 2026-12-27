import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 7305658332095684329492) (lf 57349)) (node (lf 14966595743) (lf 1117002667811340360) (lf 14966595743) (lf 14966595743)) (node (lf 12953559225) (lf 9150422824656682041388) (lf 12953559225) (lf 12953559225)) (node (lf 61029808136231) (lf 999873891919446024) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 94567060045835) (lf 6272631660065350516762) (lf 1138699)) (node (lf 11544076420) (lf 819740897712603164) (lf 11544076420) (lf 11544076420)) (node (lf 15638077641) (lf 1117004865827602484) (lf 15638077641) (lf 15638077641)) (node (lf 24696963120) (lf 7969660047360073564168) (lf 24696963120) (lf 24696963120))) (node (node (lf 10805715085) (lf 126450682626059) (lf 6494019616045590200356) (lf 10805715085)) (node (lf 97318390243469) (lf 900805694092541980) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 900822185827434554) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 1044931879700398088) (lf 3195139) (lf 3195139))) (node (node (lf 14564139169) (lf 100064618528822) (lf 972878686393663536) (lf 14564139169)) (node (lf 1499191) (lf 918836583665713192) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 9150566955237920948296) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 828752500785184780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335429) (lf 3375461) (lf 8191246162823429537812) (lf 1335429)) (node (lf 106113677910173) (lf 15033491542) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 1116987273641639980) (lf 1859779) (lf 1859779)) (node (lf 8781695141208057757862) (lf 936838890701586468) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 86321394720901) (lf 900805696709787676) (lf 7674611231267590848538) (lf 86321394720901)) (node (lf 1035927981531652230) (lf 7379472334386467536924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 126450683117620) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 6051225685288554807304) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 94567060389932) (lf 127555698196516) (lf 10403094675)) (node (lf 3154468903) (lf 8634058096983858167836) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 123157785378874) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 7969903241739952013320) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 864793392096739386) (lf 999907981276201030) (lf 102814874558611)) (node (lf 16577388695) (lf 109957874253864) (lf 16577388695) (lf 16577388695)) (node (lf 122060489244826) (lf 9150566957436944203852) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473717) (lf 828759097855049740) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 6493992586751244533782) (lf 1409392645)) (node (lf 2617548835) (lf 1053962166686400523) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 981884780365135924) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355992207350703931434) (lf 936857582399258694) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 253963) (lf 1116978478555529244) (lf 6125057710773940551712) (lf 253963)) (node (lf 102816082665643) (lf 123155771719708) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495245659191222346) (lf 1008916279908171830) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 7986667575) (lf 1044923083607244808) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286293) (lf 100059182432267) (lf 8191147093527231856678) (lf 1286293)) (node (lf 4362477615) (lf 94563771711528) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 8043699256020504772672) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 828743704692031500) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 1116994971498381370) (lf 1044953874094030918) (lf 51129505521685)) (node (lf 103916399583387) (lf 119853479051304) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 126458870415446) (lf 15101321423) (lf 15101321423)) (node (lf 3440961) (lf 1044943974596919308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3424633) (lf 891813891356016662) (lf 319495)) (node (lf 29140078338083) (lf 126452897726564) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 123158187737140) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 7305541231908302716936) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 105562444922920) (lf 1044931881311010848) (lf 1433759)) (node (lf 11068262641749675245580) (lf 8043618171436002656284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 8634058111277509328950) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 7969741112153366380552) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12416376981) (lf 9328951348) (lf 1044949473899970598) (lf 12416376981)) (node (lf 105564995944592) (lf 126450682724392) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 1117015865776078912) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 6493947545257412608012) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 1053947873035026443) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581231) (lf 918828887084269612) (lf 1581231) (lf 1581231)) (node (lf 7181475939) (lf 126458870415460) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 8191029990041315360788) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3391835) (lf 1044926382947483668) (lf 548869)) (node (lf 1302679) (lf 981896878281670732) (lf 1302679) (lf 1302679)) (node (lf 12953526433) (lf 864785693166534700) (lf 12953526433) (lf 12953526433)) (node (lf 131407277777123) (lf 693631316683603980) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 614411) (lf 85770966990876) (lf 7453223280784909303834) (lf 614411)) (node (lf 56628540153895) (lf 918820090991149084) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012041) (lf 126450683002932) (lf 15638012041) (lf 15638012041)) (node (lf 24696717360) (lf 6051207670890045292552) (lf 24696717360) (lf 24696717360))) (node (node (lf 11879456905) (lf 136348502523944) (lf 1044928583044513828) (lf 11879456905)) (node (lf 103915460010125) (lf 1008918477186629660) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 9150485882748046737466) (lf 5436465229) (lf 5436465229)) (node (lf 3350935) (lf 936849886690279432) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320429716) (lf 981884783653765174) (lf 7674737344151785357360) (lf 972878685320429716)) (node (lf 11437512780695877238806) (lf 1053944574500093992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1035937872303915080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 828753600296828940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3506533) (lf 8191264177221939052564) (lf 1597575)) (node (lf 10805813393) (lf 9328951382) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 8634058105779951190060) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915977) (lf 101166210834470) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 7674638252865355120666) (lf 95118293049477)) (node (lf 26940786663433) (lf 1008900885000323100) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 1117021358502264884) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 7305604282303086018568) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 981879286095626284) (lf 1044943976207532068) (lf 12013723795)) (node (lf 11879702695) (lf 1117015863360159772) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 1053944574500438074) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 1044949471886704648) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868947) (lf 102263641784378) (lf 972891881070067792) (lf 120409073868947)) (node (lf 16711622839) (lf 981896874993221672) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1035940071327170636) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 7969786150348663422988) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 6494001593950499291158) (lf 10000343173)) (node (lf 11208532131) (lf 1117012563684425818) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1116992771199516724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 127556637384774) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81605370723245044590002182) (lf 94560953106443) (lf 1044925284241145888) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 1116978477548339228) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432139) (lf 8043699250522946633782) (lf 14027432139) (lf 14027432139)) (node (lf 2023655) (lf 7305649318299359805448) (lf 2023655) (lf 2023655))) (node (node (lf 47830836371475) (lf 105562176487476) (lf 909828290939273254) (lf 47830836371475)) (node (lf 3288702993) (lf 1035922479140667432) (lf 3288702993) (lf 3288702993)) (node (lf 14497235092) (lf 105559827857472) (lf 14497235092) (lf 14497235092)) (node (lf 3293463) (lf 7969660049559096819724) (lf 3293463) (lf 3293463))) (node (node (lf 85837127537679366701088780) (lf 105558888153099) (lf 1044953874362466378) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 15033204776) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 128649974808662) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3539321) (lf 7674737329858134196246) (lf 1368199)) (node (lf 29139809902597) (lf 128652189450340) (lf 29139809902597) (lf 29139809902597)) (node (lf 1477229061188665352) (lf 109956934729780) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7449927759) (lf 8190984947447971807240) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 112159514787880) (lf 7969885240535582031904) (lf 1187857)) (node (lf 1351104630041640972) (lf 8633913981795782049820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 1053965470321688630) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 6494019600652427411464) (lf 1007675) (lf 1007675))) (node (node (lf 14563942551) (lf 128649974415371) (lf 828759099868315690) (lf 14563942551)) (node (lf 3557187603) (lf 864791188308672552) (lf 3557187603) (lf 3557187603)) (node (lf 189124053770326) (lf 9150639008433912496192) (lf 189124053770326) (lf 189124053770326)) (node (lf 3326241) (lf 7969687071156861091852) (lf 3326241) (lf 3326241))) (node (node (lf 846763051944411276) (lf 109956934729739) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1532087) (lf 94564711301164) (lf 1532087) (lf 1532087)) (node (lf 7181459491) (lf 1117021365481701482) (lf 7181459491) (lf 7181459491)) (node (lf 3490125) (lf 8191048004439824875540) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 7969786154746709934100) (lf 548875)) (node (lf 35736342749213) (lf 112156897542155) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557105825) (lf 1008916279237083180) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 101165002874900) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 85770967089180) (lf 7305658335394219212826) (lf 1663115)) (node (lf 88859811120682653817520134) (lf 85768618180636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 119853479051316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974947) (lf 828744803935240200) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 94567328546860) (lf 7674638258362913259556) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 123155771998236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448785) (lf 102261292974138) (lf 5436448785) (lf 5436448785)) (node (lf 3383707) (lf 1071957875511640072) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 100064618643510) (lf 8781541988576371720240) (lf 1269787)) (node (lf 12416639127) (lf 981890277923356712) (lf 12416639127) (lf 12416639127)) (node (lf 104576584825608357357895706) (lf 123158993223756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457325) (lf 7969741114352389636108) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1044949472692011028) (lf 1335443)) (node (lf 123705863938193) (lf 136348502523990) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679561) (lf 1053965469650599980) (lf 1679561) (lf 1679561)) (node (lf 136355080093896) (lf 127555160989744) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7526974222789667537028) (lf 123155772432412) (lf 936849887898239002) (lf 7526974222789667537028)) (node (lf 1400875) (lf 9150359765465805717532) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 7379562420672666271798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958565) (lf 1044919785072312328) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 94564711235595) (lf 1071984265669754916) (lf 7748434236364146507923)) (node (lf 1433771) (lf 9150620974244193681436) (lf 1433771) (lf 1433771)) (node (lf 1728595) (lf 900825484362317888) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 1044957168468213768) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 123157785698362) (lf 127557845844056) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 1117004865827602472) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 9150621000632472748108) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 909828289194442764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 7969741119849947774998) (lf 11074117765)) (node (lf 11476983971) (lf 15033524324) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 981886979388424244) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207851638955) (lf 5534653800828964536328) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433745) (lf 9328558120) (lf 7674593220167616217120) (lf 1433745)) (node (lf 8633859947400709554314) (lf 8043600157037493141532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 123157516828726) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583256) (lf 8191093033839028895752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777031044682629126) (lf 9328836660) (lf 127555698212902) (lf 10256777031044682629126)) (node (lf 91880723694654925561987088) (lf 102258474123304) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 1008926176184057920) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 6124994649384040972300) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 123158188318784) (lf 1071984269159415896) (lf 88521223397525)) (node (lf 12685107357) (lf 128649974808616) (lf 12685107357) (lf 12685107357)) (node (lf 123709622460577) (lf 1053965472737607770) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260743) (lf 8191327223218675843084) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 8191291199919214952470) (lf 9740061023700435124228)) (node (lf 55528894341157) (lf 1053968763756265483) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1053952271081603124) (lf 15638012103) (lf 15638012103)) (node (lf 131407411994831) (lf 5903624711100845686792) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 119856096297000) (lf 6272640672762163413028) (lf 5435957261)) (node (lf 97318390292621) (lf 8043645193033766928412) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1116992771199893558) (lf 7449862223) (lf 7449862223)) (node (lf 1933500) (lf 8191120055436793167880) (lf 1933500) (lf 1933500))) (node (node (lf 10805747849) (lf 136348770959412) (lf 127555698245674) (lf 10805747849)) (node (lf 12282388627) (lf 981884780365135912) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 981894675970048072) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 6272613637970259607564) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 123158725189704) (lf 2214846487) (lf 2214846487)) (node (lf 1499295) (lf 819749695953223724) (lf 1499295) (lf 1499295)) (node (lf 15772442819) (lf 9150639029324633423974) (lf 15772442819) (lf 15772442819)) (node (lf 3244369) (lf 828750302298767380) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 936849887495585812) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 1053954470104891403) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 1008918478260371500) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 101165405528090) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 819740903416971292) (lf 6494019610548032061466) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 774704901304713244) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 15033204788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 8191029983444245594120) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 864785690750451723) (lf 891813892295540772) (lf 1812111379)) (node (lf 1433647) (lf 1116978477548617756) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 981886980059775034) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260681) (lf 8191246156226359771144) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1053942377423388726) (lf 1044953872617635888) (lf 85232590831888008332066826)) (node (lf 12282388631) (lf 1053947873035026472) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066907) (lf 1008926176989364300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3391851) (lf 7969687076654419230742) (lf 1089541)) (node (lf 15101075617) (lf 119853479051275) (lf 15101075617) (lf 15101075617)) (node (lf 112163609395332) (lf 1116987273641754668) (lf 112163609395332) (lf 112163609395332)) (node (lf 58830516477995) (lf 122058139721822) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 139275) (lf 1035913685262712860) (lf 7674755346455666966554) (lf 139275)) (node (lf 90068884478223274941366282) (lf 900805692213329948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 864791190724673590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 7305631303900850290696) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243008891726479364) (lf 1053936877918584843) (lf 7305703377987562766374) (lf 1243008891726479364)) (node (lf 1958063) (lf 837764092583575592) (lf 1958063) (lf 1958063)) (node (lf 1794259) (lf 8486403099391829803072) (lf 1794259) (lf 1794259)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521691) (lf 1053944574500093963) (lf 7674755370644922777670) (lf 51129505521691)) (node (lf 11585104749883086422042) (lf 126450683002920) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913148743045081579550) (lf 1035947767908483158) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 7453376395475658784780) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3424627) (lf 7969786155846221561878) (lf 1351813)) (node (lf 15235113123) (lf 128657893703691) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1116994970222805044) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1062978719843958954) (lf 6124949611188743929864) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695883) (lf 102258474024971) (lf 828759099197227040) (lf 1695883)) (node (lf 26941055131685) (lf 8633895967397272535068) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480269) (lf 1116992771199778870) (lf 15906480269) (lf 15906480269)) (node (lf 136905775456441) (lf 828753600028393480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 15033491508) (lf 8191246172719034187814) (lf 12282159251)) (node (lf 105564995961004) (lf 5771788328) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 9150566950839874437184) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 7969669056758351577100) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186389) (lf 105562445217856) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044787617948) (lf 819749693805723692) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709957996704) (lf 1117012562409193562) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490121) (lf 6493929535256949604372) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205152083120300038) (lf 3506557) (lf 6051252716781923729434) (lf 9740205152083120300038)) (node (lf 11544076450) (lf 1117021358502264843) (lf 11544076450) (lf 11544076450)) (node (lf 114912455614601) (lf 123158993141812) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 828743704423596040) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 9060515880) (lf 7674593222366639472676) (lf 3288604689)) (node (lf 130303739125925) (lf 7527172387765978988572) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 7379562422871689527354) (lf 16040730831) (lf 16040730831)) (node (lf 1958111) (lf 7453277314084833198088) (lf 1958111) (lf 1958111))) (node (node (lf 14563844233) (lf 900819990092513334) (lf 1044953872214982698) (lf 14563844233)) (node (lf 1387172460461703204) (lf 1053942375476805672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2040025) (lf 1008926176720928840) (lf 2040025) (lf 2040025)) (node (lf 3326247) (lf 7674566187574735667212) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 109960491728968) (lf 6375596055) (lf 6375596055)) (node (lf 21475368992) (lf 8633895976193365557292) (lf 21475368992) (lf 21475368992)) (node (lf 195720855199780) (lf 891787500862357512) (lf 195720855199780) (lf 195720855199780)) (node (lf 3490135) (lf 6493992585651732906004) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3293529) (lf 7674593213570546450452) (lf 90117)) (node (lf 10671579287) (lf 1117002666804314123) (lf 10671579287) (lf 10671579287)) (node (lf 12953559217) (lf 864785692227010604) (lf 12953559217) (lf 12953559217)) (node (lf 65427854647335) (lf 999873892322099208) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 106507) (lf 9060401163) (lf 6493992588950267789338) (lf 106507)) (node (lf 1368103) (lf 837755296490520604) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 119852807929908) (lf 14027399305) (lf 14027399305)) (node (lf 202317522141232) (lf 8191020976244990836744) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879456909) (lf 126453166161960) (lf 828755800930730020) (lf 11879456909)) (node (lf 130304007577765) (lf 8486403079600620503068) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 8043681238323460374586) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 8781442887394336833544) (lf 3227907) (lf 3227907))) (node (node (lf 14564139145) (lf 100061329932299) (lf 999900284157935664) (lf 14564139145)) (node (lf 65424633159703) (lf 981886979388424232) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 123158724902984) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 7674584201973245181964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3391845) (lf 1044943975133790228) (lf 1597573)) (node (lf 123705863954589) (lf 15033090059) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1008926174841880620) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 127554355683364) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 918820095219302428) (lf 8781415875692177211418) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 7527046286976412385308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 128649974808628) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023635) (lf 6125012661583527231496) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 94563771711499) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 7449468971) (lf 9150566931048665137180) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1035951072080609338) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 1044946173351772168) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 864793387331960843) (lf 127556637884486) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 1035937872303685672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 123158993338444) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506485) (lf 7305703363693911605260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7305649325995941199894) (lf 2483134469)) (node (lf 2885984291) (lf 1053962168901124186) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 123157516566580) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407546245323) (lf 972886379418288198) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385055) (lf 1116978477548142603) (lf 6493992592248802672672) (lf 385055)) (node (lf 129204361732267) (lf 85768618278940) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249052440094493458444) (lf 900819987743703094) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2040055) (lf 6272631650169745866760) (lf 2040055) (lf 2040055))) (node (node (lf 1220741) (lf 102263641554996) (lf 1044931881713664038) (lf 1220741)) (node (lf 35737416605737) (lf 981879282806915112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 1008918479602548800) (lf 1777875) (lf 1777875)) (node (lf 3211543) (lf 7305577262904345001996) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521677) (lf 900825487650652224) (lf 7969930299621600002122) (lf 51129505521677)) (node (lf 12550824107) (lf 1035947767908483112) (lf 12550824107) (lf 12550824107)) (node (lf 15101321375) (lf 128657893703766) (lf 15101321375) (lf 15101321375)) (node (lf 3473729) (lf 7674755338759085572108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3449251) (lf 936849887629803542) (lf 581639)) (node (lf 29140078370853) (lf 126450683117579) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 105559827677236) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307833036972) (lf 7453115184498247565320) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1695903) (lf 109960223064104) (lf 891813892027105312) (lf 1695903)) (node (lf 1351106279510458404) (lf 1008908581581832220) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 9150566945342316298294) (lf 6376005711) (lf 6376005711)) (node (lf 136904768684216) (lf 8191102041038283653128) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14563860629) (lf 126452897726516) (lf 8781587019075087368230) (lf 14563860629)) (node (lf 1466419) (lf 128649974415400) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1053947873035321408) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211553) (lf 828747003226963980) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 1116998269764829248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581215) (lf 94563771777068) (lf 1581215) (lf 1581215)) (node (lf 6778806339) (lf 128657893703780) (lf 6778806339) (lf 6778806339)) (node (lf 3391821) (lf 6051225691885624573972) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 7453250299084138692628) (lf 548871)) (node (lf 14966579351) (lf 123158993625164) (lf 14966579351) (lf 14966579351)) (node (lf 12953460897) (lf 8633941012189639344172) (lf 12953460897) (lf 12953460897)) (node (lf 128108608643271) (lf 738667312957390860) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 85771235426332) (lf 1044925283838492698) (lf 1155211)) (node (lf 30239724199971) (lf 85767678656540) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107668971721) (lf 128649974693940) (lf 128107668971721) (lf 128107668971721)) (node (lf 1007733) (lf 6124994647185017716744) (lf 1007733) (lf 1007733))) (node (node (lf 14026940553) (lf 136347495235595) (lf 828759099465662500) (lf 14026940553)) (node (lf 130303739076749) (lf 918820092602056732) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 1008918479199895610) (lf 5436465225) (lf 5436465225)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))) (node (node (lf 972878684649324680) (lf 123157517230134) (lf 7969885249331675054128) (lf 972878684649324680)) (node (lf 12416639155) (lf 1116994970222805032) (lf 12416639155) (lf 12416639155)) (node (lf 50033349713947) (lf 1053952271081832520) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375405) (lf 7305658327697637818380) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3539301) (lf 1044946174157078548) (lf 1204363)) (node (lf 12953329821) (lf 126452897726550) (lf 12953329821) (lf 12953329821)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 101166479269930) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835717) (lf 981870490002604060) (lf 7969786158045244817434) (lf 112711552835717)) (node (lf 26940786647049) (lf 774704904525938716) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439491) (lf 1008908583326662710) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 7453178234893030866952) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 123156845395975) (lf 7969930278730879074340) (lf 14161207443)) (node (lf 1450159) (lf 1035913683048103964) (lf 1450159) (lf 1450159)) (node (lf 1008921229322190992) (lf 1116994970223149114) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 981886979388424203) (lf 999913478834339920) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 123158993141800) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 1053954470105088076) (lf 6241869853) (lf 6241869853)) (node (lf 3424567) (lf 8191147079233580695564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 828753600967917590) (lf 11074084997)) (node (lf 11476967587) (lf 15033204743) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 900822184887795764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 972891876573773904) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187979) (lf 94567328481320) (lf 6494001599448057430048) (lf 1187979)) (node (lf 129204361715875) (lf 7379517370382741323804) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082829) (lf 1008918478931460150) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023607) (lf 7453223270889304653832) (lf 2023607) (lf 2023607))) (node (node (lf 47832446984211) (lf 105557411659787) (lf 936849888703545382) (lf 47832446984211)) (node (lf 4362477609) (lf 1053936877918584872) (lf 4362477609) (lf 4362477609)) (node (lf 48934106587207) (lf 1035933474257289280) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231))) (node (node (lf 10478164982626875818004) (lf 105562445103168) (lf 8191327260602071187536) (lf 10478164982626875818004)) (node (lf 846779546229620890) (lf 128657893703720) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179345) (lf 136347495727190) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162439) (lf 7969930265536739541004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3187075) (lf 7969885235038023893014) (lf 1630343)) (node (lf 55528894308389) (lf 136348502524004) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229061658451976) (lf 981894675969933364) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 61030076833839) (lf 8781280757807751200776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 9060401192) (lf 1044943975939096608) (lf 1140957193)) (node (lf 1351106279510409228) (lf 9150422815860589019164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 1117015865104990262) (lf 7449731147) (lf 7449731147)) (node (lf 1007709) (lf 828755799051681800) (lf 1007709) (lf 1007709))) (node (node (lf 12416376969) (lf 128652189450292) (lf 7305703380186586021930) (lf 12416376969)) (node (lf 3959873587) (lf 900819985864507432) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486510664) (lf 8043699260418551283784) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178789) (lf 1044919785340747788) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413179532) (lf 981894675969933319) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1532079) (lf 1035922479140732972) (lf 1532079) (lf 1532079)) (node (lf 15772475619) (lf 1053968763756265572) (lf 15772475619) (lf 15772475619)) (node (lf 3539277) (lf 1044919785877618708) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 8191147083631627206676) (lf 286739)) (node (lf 10625612834976808796176) (lf 112159514984524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288670369) (lf 900814490185564204) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 101165137092630) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 85765396856843) (lf 7453232287984164061210) (lf 1155085)) (node (lf 88859811120685952419553286) (lf 1035913683047612444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1035947767908483124) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 819749699509993516) (lf 7969786163542802956324) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 85768618557468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416017) (lf 1035930175722405946) (lf 5436416017) (lf 5436416017)) (node (lf 3178761) (lf 7453376393276635529224) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 100064887078966) (lf 7969930285327948841008) (lf 50031738724379)) (node (lf 101717107859607) (lf 123158187737128) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 112156897624140) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3506477) (lf 6494019602851450667020) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3457383) (lf 8191327227616722354196) (lf 1597587)) (node (lf 123708011454621) (lf 136347495612427) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758963845) (lf 1117015864433901612) (lf 13758963845) (lf 13758963845)) (node (lf 16644907208) (lf 108864000188486) (lf 16644907208) (lf 16644907208))) (node (node (lf 7527046280383705464964) (lf 85770967482396) (lf 7453376403172240179226) (lf 7527046280383705464964)) (node (lf 58826892337187) (lf 819740897712701468) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634004080183119200394) (lf 864791189785149494) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958517) (lf 6051252706886319079432) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 94567328940076) (lf 828755801064947750) (lf 1220629)) (node (lf 16040452267) (lf 9150638988642703196188) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 8043681241621995257920) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 102261292744715) (lf 1071975470918910040) (lf 1286173)) (node (lf 1414197357163462698) (lf 119852807929896) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12913148743045081579550) (lf 9150639015030982262860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440955) (lf 936849886958714892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3539313) (lf 1044926383081701398) (lf 1155205)) (node (lf 12013854883) (lf 126458870685798) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 123157785034804) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458690250) (lf 5682227753418909384712) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695889) (lf 100064618266664) (lf 7969741125347505913888) (lf 1695889)) (node (lf 8633913991695816810634) (lf 1008906382558543900) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15906513101) (lf 100062269718582) (lf 15906513101) (lf 15906513101)) (node (lf 206716307161204) (lf 1044925282630533128) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256777044238822162438) (lf 119855827861556) (lf 1071957877524906022) (lf 10256777044238822162438)) (node (lf 106114751783085) (lf 105557411659816) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 981890278594658368) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 6272568601973985820684) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 123158187737099) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 136347495727144) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 1117015867520909402) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293511) (lf 5903633724897170210836) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 1044949472826228758) (lf 9740205138888510980100)) (node (lf 88253503491431971867082756) (lf 1053968765970890854) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 1117002666804314164) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 6124985639985762959368) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731785) (lf 15033491496) (lf 828753601907441700) (lf 2214731785)) (node (lf 130304007577771) (lf 1008911880116764700) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 8634112154473037873206) (lf 14027448523) (lf 14027448523)) (node (lf 16577847519) (lf 8781415865796572561416) (lf 16577847519) (lf 16577847519))) (node (node (lf 12416458901) (lf 837769595577647158) (lf 7453376411968333201450) (lf 12416458901)) (node (lf 12550824099) (lf 123157516566568) (lf 12550824099) (lf 12550824099)) (node (lf 1843417) (lf 123158724788296) (lf 1843417) (lf 1843417)) (node (lf 3227943) (lf 828750301761896460) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 123158724673547) (lf 6375612447) (lf 6375612447)) (node (lf 864793395251757214) (lf 8043600165833586163756) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15772442787) (lf 720650715021967368) (lf 15772442787) (lf 15772442787)) (node (lf 3260753) (lf 7674566191972782178324) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 127555698065428) (lf 1106053)) (node (lf 1297071879269629968) (lf 1117004865827602443) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1630403) (lf 123156845740076) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 909811795379175450) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 837755296490422283) (lf 828755800259641370) (lf 81000834017446539126980612)) (node (lf 819750800901554310) (lf 6715389547731715719196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 126458870415412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 1044917586049024008) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 900814492534374444) (lf 909828290805055524) (lf 3422724115)) (node (lf 3288719403) (lf 1008926173768138780) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 8486484160886587736122) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 1044943974328483848) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1053942377691824182) (lf 1071984266475061296) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 1116998268757737512) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 981896875664425036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 7674611223571009454092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3441003) (lf 7305631311597431685142) (lf 872488965)) (node (lf 123708011454609) (lf 119856096378970) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575549514) (lf 15570763899) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 253969) (lf 1035913683047514123) (lf 7969903251635556663322) (lf 253969)) (node (lf 90068884532267570048622602) (lf 918820090991247388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 8633941017687197483062) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 7674566185375712411656) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 1116987273641295883) (lf 7453277330577507614758) (lf 1220755)) (node (lf 1450033) (lf 864785690750451752) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8633977051981774651456) (lf 1728707) (lf 1728707)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 1053944576715079738) (lf 7969930297422576746566) (lf 15944730714125)) (node (lf 12685107371) (lf 128649974693928) (lf 12685107371) (lf 12685107371)) (node (lf 123710025195727) (lf 1053962166686400598) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3252619) (lf 8191147084731138834454) (lf 1105927)) (node (lf 8338730055520019054755) (lf 136354475335800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 900825483422728244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071985919098699946) (lf 6272523563778688778248) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302663) (lf 102263909990440) (lf 7305703374689027883040) (lf 1302663)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 1008926175512969270) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835801273) (lf 7305658325498614562824) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 819742003734659206) (lf 15033524276) (lf 1044943976341749798) (lf 819742003734659206)) (node (lf 97318457409680) (lf 119852807651368) (lf 97318457409680) (lf 97318457409680)) (node (lf 65427317907479) (lf 123158188032064) (lf 65427317907479) (lf 65427317907479)) (node (lf 3473693) (lf 6051225687487578062860) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186381) (lf 1035933476472012864) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953542839) (lf 837764092583641132) (lf 12953542839) (lf 12953542839)) (node (lf 123709555343520) (lf 8634112174264247173210) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162443) (lf 7305586274501646270484) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004101) (lf 3539325) (lf 6272613645666841002010) (lf 13490004101)) (node (lf 94569074278532) (lf 1117021359777448042) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 112156897542196) (lf 128107668906183) (lf 128107668906183)) (node (lf 1076488969238724782) (lf 7305577260705321746440) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436088337) (lf 6711214091) (lf 7969741127546529169444) (lf 5436088337)) (node (lf 103915460059277) (lf 900805693153017884) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 864793388808405050) (lf 13893198023) (lf 13893198023)) (node (lf 16510730462) (lf 7674638242969750470664) (lf 16510730462) (lf 16510730462))) (node (node (lf 14564139157) (lf 918834388602028086) (lf 891813893100847152) (lf 14564139157)) (node (lf 1387172460461703188) (lf 1116992771199516712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 981894676641169480) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408169) (lf 7969714092754625363980) (lf 3408169) (lf 3408169))) (node (node (lf 10805829787) (lf 1035937872303685643) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 9150404810258172526636) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 936823497136144392) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 7674584206371291693076) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 7969741118750436147220) (lf 155653)) (node (lf 1302683) (lf 1117002668079775816) (lf 1302683) (lf 1302683)) (node (lf 12953559201) (lf 8043645201829859950636) (lf 12953559201) (lf 12953559201)) (node (lf 13208400242012121219142) (lf 666609718516678668) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 221195) (lf 15033491467) (lf 828752501724708890) (lf 221195)) (node (lf 30239321546787) (lf 864776894657396764) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638143177) (lf 15033090100) (lf 15638143177) (lf 15638143177)) (node (lf 202317522141232) (lf 1044916486537379848) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14026940557) (lf 128651921014824) (lf 7305676355290286866468) (lf 14026940557)) (node (lf 103915728511117) (lf 8633977032190565351452) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1008916280176607290) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 891813890416492552) (lf 3260675) (lf 3260675))) (node (node (lf 828750302433935496) (lf 981884783385329718) (lf 127555698294832) (lf 828750302433935496)) (node (lf 1396180759362289702) (lf 123157785034792) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52233044189211) (lf 1053965471529648200) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244331) (lf 7969732107153134878732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3424613) (lf 7674755343157132083220) (lf 1204359)) (node (lf 15100813471) (lf 9060515926) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 981879283478380588) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266164902) (lf 792724802137096230) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479126669) (lf 85770967367708) (lf 7305703371390492999706) (lf 112710479126669)) (node (lf 26940786663461) (lf 774704903586414620) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 136347495727156) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 6272586614173472079880) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 94567328825388) (lf 7969885242734605287460) (lf 14161191059)) (node (lf 7449468967) (lf 123155772112924) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 1117015865373425722) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 7969930263337716285448) (lf 3260685) (lf 3260685))) (node (node (lf 120409073885339) (lf 900822189384204346) (lf 936859785516154954) (lf 120409073885339)) (node (lf 12953526455) (lf 1053952271081603112) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 1053965471798083660) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 7453277316283856453644) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 7969732112650693017622) (lf 2483200005)) (node (lf 3422855203) (lf 1117012563415990362) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 100062269456436) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245291) (lf 999907976779907142) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647199) (lf 1116978478823964700) (lf 7305649331493499338784) (lf 647199)) (node (lf 102815948431523) (lf 1035913683047710748) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495245658989871116) (lf 8633977046484216512566) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16712130791) (lf 6493992579054663139336) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 102258474123275) (lf 8781442903887011250214) (lf 10537312389)) (node (lf 3288703017) (lf 123156845396008) (lf 3288703017) (lf 3288703017)) (node (lf 1728661) (lf 918839883811356736) (lf 1728661) (lf 1728661)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 51129237020685) (lf 900825487919087680) (lf 1044949476315889738) (lf 51129237020685)) (node (lf 12550824091) (lf 1053962166686400552) (lf 12550824091) (lf 12550824091)) (node (lf 14967070927) (lf 136354475212886) (lf 14967070927) (lf 14967070927)) (node (lf 3506497) (lf 7969903243938975268876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3473785) (lf 972878684648833046) (lf 1122439)) (node (lf 24741763391493) (lf 126453166162020) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933703852041) (lf 1053947873035026484) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 7674476113383164837896) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 109960491499560) (lf 936849888300892192) (lf 1695919)) (node (lf 11068262641749675245580) (lf 837755299309240348) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 123157516943414) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 1044926382142177288) (lf 1007723) (lf 1007723))) (node (node (lf 10805764233) (lf 126450682724363) (lf 8191327237512327004198) (lf 10805764233)) (node (lf 3691421747) (lf 136347495333928) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248486510664) (lf 1116998268758032448) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413228692) (lf 1116998268757737483) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12550856879) (lf 981879282806980652) (lf 12550856879) (lf 12550856879)) (node (lf 7181492323) (lf 136354475212900) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 6272586620770541846548) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 7305703368091958116372) (lf 155659)) (node (lf 1826975) (lf 123158993141771) (lf 1826975) (lf 1826975)) (node (lf 106115557171377) (lf 9150449846254446313516) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 765688910319009804) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 774704900767711243) (lf 6272640667264605274138) (lf 1269899)) (node (lf 88858040197222780681601030) (lf 981870486713860124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 136347495612468) (lf 128107132035209) (lf 128107132035209)) (node (lf 958547) (lf 6272568599774962565128) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 136348770959400) (lf 7305703376888051138596) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 8633995046589074866204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 918836585276473402) (lf 5436448841) (lf 5436448841)) (node (lf 3482023) (lf 999900281473581064) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320429704) (lf 123157516566539) (lf 8191246178216592326704) (lf 972878685320429704)) (node (lf 101717107957927) (lf 900825483422728232) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1117002666804543560) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391789) (lf 7453232280287582666764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3359079) (lf 7969930269934786052116) (lf 1335435)) (node (lf 15100813469) (lf 126450683002891) (lf 15100813469) (lf 15100813469)) (node (lf 1646787) (lf 123156845854764) (lf 1646787) (lf 1646787)) (node (lf 16644907238) (lf 909820591472197674) (lf 16644907238) (lf 16644907238))) (node (node (lf 112711552966797) (lf 123155772399644) (lf 8191147086930162090010) (lf 112711552966797)) (node (lf 1333091880732508196) (lf 8486276978811053899804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314800843) (lf 837769592960401462) (lf 129207314800843) (lf 129207314800843)) (node (lf 135255098540210) (lf 7674539163777948139528) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 123156845395979) (lf 1044949473765752868) (lf 12013756563)) (node (lf 16040468655) (lf 1053928081826021404) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 9150620990736868098106) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 1044953869933281288) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 981886982677020730) (lf 127557308973136) (lf 8043492070650799079562)) (node (lf 136352328261814) (lf 112156897542184) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 1117004865827799116) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 1044931879968833548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122437) (lf 3441009) (lf 7305658333195195957270) (lf 1122437)) (node (lf 12013838499) (lf 15033491556) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 918836583665713204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 972891876976427088) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187975) (lf 9060122664) (lf 828753601639006240) (lf 1187975)) (node (lf 129205167022243) (lf 7527091322972686172188) (lf 129205167022243) (lf 129205167022243)) (node (lf 15906480331) (lf 918834386253217846) (lf 15906480331) (lf 15906480331)) (node (lf 16577781943) (lf 7674584199774221926408) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 109960223064116) (lf 972878685722574886) (lf 47832447049751)) (node (lf 3288670225) (lf 1116987273641295912) (lf 3288670225) (lf 3288670225)) (node (lf 52232775721031) (lf 1053947873035206720) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 1044916486805815308) (lf 3162395) (lf 3162395))) (node (node (lf 10478164982626875817996) (lf 981890280943468608) (lf 1044953874765119568) (lf 10478164982626875817996)) (node (lf 12953559227) (lf 136354475212840) (lf 12953559227) (lf 12953559227)) (node (lf 123710025179297) (lf 1117019159478976598) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211591) (lf 8191291194421656813580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1044943975268007958) (lf 1122313)) (node (lf 55528088969221) (lf 136347495727115) (lf 55528088969221) (lf 55528088969221)) (node (lf 14027399367) (lf 123158724673588) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 5534689829625983565832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 5771689995) (lf 7674755349754201849888) (lf 2214731789)) (node (lf 97318390292645) (lf 7379562406379015110684) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1035927976699265078) (lf 6375989319) (lf 6375989319)) (node (lf 208915397509212) (lf 7305676339897124077576) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 14563860617) (lf 136348502523956) (lf 7969786166841337839658) (lf 14563860617)) (node (lf 12550856883) (lf 918834384642424872) (lf 12550856883) (lf 12550856883)) (node (lf 189124053770312) (lf 1008918480139419720) (lf 189124053770312) (lf 189124053770312)) (node (lf 3195173) (lf 8781343810401557757964) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 981894675969933323) (lf 1302559) (lf 1302559)) (node (lf 1532063) (lf 1053936877918650412) (lf 1532063) (lf 1532063)) (node (lf 15504007363) (lf 1117019159478976612) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 6051252713483388846100) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 1044931880505704468) (lf 548883)) (node (lf 1297054836638056464) (lf 1035940073541779532) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 869298094524989600) (lf 9150485875051465343020) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805324288199) (lf 765696606900404250) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217805837) (lf 85771235524636) (lf 7674593216869081333786) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 1053928081825529884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1053962166686400564) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 7674521149379438624776) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 837764092583575563) (lf 8191147092427720228900) (lf 1204243)) (node (lf 8707709974640019669132) (lf 1035913683047989276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 1116994970223034426) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 7674737322161552801800) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 1035927978913873974) (lf 1044949474571059248) (lf 50031738740763)) (node (lf 135802102669479) (lf 105559827677224) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 1035940071327055948) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522861) (lf 828755799320117260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3539303) (lf 6272586621870053474326) (lf 1597603)) (node (lf 12953329809) (lf 123159932780555) (lf 12953329809) (lf 12953329809)) (node (lf 1646725) (lf 1035922479141126188) (lf 1646725) (lf 1646725)) (node (lf 1925227) (lf 114361558327376) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980976582794) (lf 85768618082315) (lf 7674737332057157451802) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 837755296490618908) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 8043645207327418089526) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 6125039683181291503624) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 1035922479140667403) (lf 7674611237864660615206) (lf 29139004465171)) (node (lf 1433767) (lf 94561490010152) (lf 1433767) (lf 1433767)) (node (lf 5839151171) (lf 1008916280579260480) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 102263910334522) (lf 127558248497246) (lf 18143888236565)) (node (lf 1414197357163462682) (lf 15033090088) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1576312102422429726) (lf 123159932780630) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3473723) (lf 972878683977744396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 7305703369191469744150) (lf 11074183301)) (node (lf 15235080355) (lf 126458870415371) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 102261292744756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690218) (lf 5903588682303826657288) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302667) (lf 100064886702120) (lf 7305676353091263610912) (lf 1302667)) (node (lf 8633913991695749628042) (lf 819740900799725596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432077) (lf 1035927976699150390) (lf 14027432077) (lf 14027432077)) (node (lf 1693419988264583256) (lf 6272640657369000624136) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044239291965446) (lf 119852807651339) (lf 7674737338654227218470) (lf 10256777044239291965446)) (node (lf 106114751766673) (lf 109955995041832) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 8486484164185122619456) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326235) (lf 7305586270103599759372) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638235) (lf 105562176782400) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 1117019159478976552) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976446263456) (lf 1035947767908565082) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342663) (lf 6051207677487115059220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 1044953870872805398) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 1117019159478976523) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 112155958018100) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943791) (lf 6272559592575707807752) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 15032713227) (lf 7305658340891777351716) (lf 3288473609)) (node (lf 103915460059301) (lf 864776897073512476) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 9150620988537844842550) (lf 14027448519) (lf 14027448519)) (node (lf 2023663) (lf 828759097586614280) (lf 2023663) (lf 2023663))) (node (node (lf 14563942549) (lf 864791193073483830) (lf 7674737340853250474026) (lf 14563942549)) (node (lf 12550824083) (lf 100062269456424) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 109957874368584) (lf 16711885001) (lf 16711885001)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 109960223293512) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1008906383632285740) (lf 1581121) (lf 1581121)) (node (lf 195720855199842) (lf 720650715424620552) (lf 195720855199842) (lf 195720855199842)) (node (lf 3342673) (lf 8191075026037589147668) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7674737328758622568468) (lf 1138821)) (node (lf 1297071879269613584) (lf 1117004867103031372) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1663171) (lf 94564711579692) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394310) (lf 101165808181280) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136398098442) (lf 837755301926486044) (lf 7305676349792728727578) (lf 81000834017453136398098442)) (node (lf 1035923583015338118) (lf 6862963500321660567580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 128657893703732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 8781325793804024987656) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 900814488306286603) (lf 936849888569327652) (lf 1812127763)) (node (lf 3288719399) (lf 981870487385358364) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 8634058113476532584506) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 8781541966586139164680) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1116992772206690358) (lf 936857586492899398) (lf 102815008792731)) (node (lf 12282290327) (lf 981894675969933352) (lf 12282290327) (lf 12282290327)) (node (lf 120410684874907) (lf 8486484170782192386124) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 7969759128750899150860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7969714098252183502870) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 1035947770123173978) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47833655337027) (lf 900819985864507444) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355992209000575549482) (lf 130854232744046) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 385041) (lf 1053928081825431563) (lf 8781559990880253329434) (lf 385041)) (node (lf 90068884532267569981440010) (lf 85767678754844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140427) (lf 900819986804178998) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986798679) (lf 7969714090555602108424) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 1116987274916986924) (lf 7674638259462424887334) (lf 10537312403)) (node (lf 26941189365801) (lf 900814488306286632) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728659) (lf 9150485886046581620800) (lf 1728659) (lf 1728659)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069845) (lf 1116994971229945914) (lf 8191291226307494019142) (lf 51129237069845)) (node (lf 12685107355) (lf 136347495612456) (lf 12685107355) (lf 12685107355)) (node (lf 15101321435) (lf 1117012562409111638) (lf 15101321435) (lf 15101321435)) (node (lf 3375425) (lf 7969885229540465754124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3375481) (lf 1044931880639922198) (lf 73735)) (node (lf 1351717) (lf 136354475212811) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 105558888153140) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 6493884492663606050824) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433735) (lf 105562176487464) (lf 7674638256163890004000) (lf 1433735)) (node (lf 24741897609229) (lf 7379535384781250838556) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 981884781036519478) (lf 1695823) (lf 1695823)) (node (lf 136905708339416) (lf 7453232278088559411208) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10805764245) (lf 9060515892) (lf 7969930279830390702118) (lf 10805764245)) (node (lf 864788446912544912) (lf 15032811560) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426780905495) (lf 1035951072483262528) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490077) (lf 6125012663782550487052) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 1035933474257109003) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581243) (lf 864785690750517292) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 9150621008329054142554) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 7674521155976508391444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490069641) (lf 3383707) (lf 7305631313796454940698) (lf 13490069641)) (node (lf 11074289796) (lf 774704900767809564) (lf 11074289796) (lf 11074289796)) (node (lf 128106595147913) (lf 1035940071326974004) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449747505) (lf 7453151213295266594824) (lf 7449747505) (lf 7449747505))) (node (node (lf 5436219409) (lf 9328951336) (lf 8191102056431446442020) (lf 5436219409)) (node (lf 130303739125901) (lf 8043681221830785957916) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8043645209526441345082) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 7969786148149640167432) (lf 3162371) (lf 3162371))) (node (node (lf 12416458889) (lf 918834384642424843) (lf 909828291610361904) (lf 12416458889)) (node (lf 11363716796102272647188) (lf 864793387331960872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 8486484168583169130568) (lf 15101272265) (lf 15101272265)) (node (lf 3457321) (lf 6272631652368769122316) (lf 3457321) (lf 3457321))) (node (node (lf 10805829783) (lf 1053952273028038728) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 8043618180232095678508) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 936823497538797576) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211609) (lf 1044925283435839508) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 8191102047635353419796) (lf 286725)) (node (lf 14966579355) (lf 112159246434380) (lf 14966579355) (lf 14966579355)) (node (lf 12953526449) (lf 1008911881190506540) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219110) (lf 666609718919331852) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 352267) (lf 126452897726475) (lf 7305649328194964455450) (lf 352267)) (node (lf 30239724216359) (lf 900805692213231644) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 6711590964) (lf 14564270217) (lf 14564270217)) (node (lf 202317522141232) (lf 8781316786604770230280) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10805715081) (lf 128652189450280) (lf 7969759141945038684196) (lf 10805715081)) (node (lf 130304007577741) (lf 9150485866255372320796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 900822186766958650) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 909828288926007304) (lf 3318163) (lf 3318163))) (node (node (lf 972865490509791368) (lf 981884780365135883) (lf 1071957878195994672) (lf 972865490509791368)) (node (lf 1396180759362289686) (lf 102261292744744) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 51133398212635) (lf 1117015866312949832) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260715) (lf 6272640659568023879692) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3457381) (lf 7969903248337021779988) (lf 1335431)) (node (lf 123708011454623) (lf 6711590923) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 101166210785318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 85767678558219) (lf 7453277323980437848090) (lf 112711552868493)) (node (lf 22542605918217) (lf 8043555121041219354652) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 1117019159478976564) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 6493947543058389352456) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 981879282806915083) (lf 8191246171619522560036) (lf 10403111059)) (node (lf 11879702699) (lf 1053965468576858140) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 1035930175722520634) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293453) (lf 8191291192222633558024) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820755) (lf 918836587893719098) (lf 127556906319946) (lf 120407194820755)) (node (lf 136902151184567) (lf 1117002666804314152) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 1117015866581385292) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359031) (lf 7674638245168773726220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 1044925283570057238) (lf 9463472261)) (node (lf 2886000675) (lf 1117012562409111563) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1053942375476805684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900334283) (lf 999907977182560326) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 647215) (lf 94567060045864) (lf 7674584212968361459744) (lf 647215)) (node (lf 129204227498147) (lf 1053928081825628188) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495245659191222284) (lf 9150485880549023481910) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16712130743) (lf 828752500516749320) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 102263909990452) (lf 891813892429758502) (lf 1237015)) (node (lf 4362477613) (lf 94564711235624) (lf 4362477613) (lf 4362477613)) (node (lf 1777813) (lf 123158187917376) (lf 1777813) (lf 1777813)) (node (lf 3277079) (lf 7674512144379207122956) (lf 3277079) (lf 3277079))) (node (node (lf 10477894764999764770828) (lf 105562176667712) (lf 8191327257303536304202) (lf 10477894764999764770828)) (node (lf 12550758555) (lf 1117012562409111592) (lf 12550758555) (lf 12550758555)) (node (lf 14967070879) (lf 126450683117654) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 8191264172823892541452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3506553) (lf 127555698081814) (lf 1237127)) (node (lf 55528357437477) (lf 128649974808587) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061658452038) (lf 1116998268757737524) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 7449960551) (lf 7969624018563054534664) (lf 7449960551) (lf 7449960551))) (node (node (lf 7600842271574581133446) (lf 112155286634507) (lf 127555698163744) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 8486340029205837201436) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1035951071812173878) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 8781397851398063046664) (lf 1007707) (lf 1007707))) (node (node (lf 12416458903) (lf 128651921014836) (lf 1044953871946547238) (lf 12416458903)) (node (lf 3959857203) (lf 837769590141796392) (lf 3959857203) (lf 3959857203)) (node (lf 189121973370952) (lf 9150620994035402981440) (lf 189121973370952) (lf 189121973370952)) (node (lf 3277089) (lf 7453178237092054122508) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228684) (lf 109960223178824) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12550856863) (lf 123156845461548) (lf 12550856863) (lf 12550856863)) (node (lf 7181459523) (lf 1117019166458445926) (lf 7181459523) (lf 7181459523)) (node (lf 3457357) (lf 7674539170375017906196) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 7674638249566820237332) (lf 286731)) (node (lf 1318945) (lf 112159246549068) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 8043681230626878980140) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726957799) (lf 127552745070604) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1400971) (lf 774704907143184412) (lf 828753601236353050) (lf 1400971)) (node (lf 88859811084653856798556166) (lf 123155771621404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 123159932780596) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007735) (lf 6493929528659879837704) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 94561490010123) (lf 7453277329477995986980) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 9150503880653881835548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388905489) (lf 9150503897146556252218) (lf 44535388905489) (lf 44535388905489)) (node (lf 3547567) (lf 127555697967112) (lf 3547567) (lf 3547567))) (node (node (lf 972878685320413320) (lf 123157517262902) (lf 1044943977012838448) (lf 972878685320413320)) (node (lf 12416639143) (lf 105558888153128) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825608357357961242) (lf 9150639012831959007304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440941) (lf 7674593209172499939340) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3408231) (lf 8191291198819703324692) (lf 1597579)) (node (lf 106113677893777) (lf 128652189450326) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679555) (lf 1035951071141085228) (lf 1679555) (lf 1679555)) (node (lf 15638249672) (lf 936842189236469802) (lf 15638249672) (lf 15638249672))) (node (node (lf 6346382602072256233604) (lf 123155771523083) (lf 891813891624452122) (lf 6346382602072256233604)) (node (lf 1333091880732491784) (lf 8633850931400998748188) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314768067) (lf 8633913996089433210934) (lf 129207314768067) (lf 129207314768067)) (node (lf 991349) (lf 7969687068957837836296) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 123156846174252) (lf 8191327236412815376420) (lf 14161240211)) (node (lf 11745452199) (lf 1116978477548732444) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 9150639005135377612858) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 8781623031379431981064) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 123157785665594) (lf 999917876880851032) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1053954470104891432) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8634112166567665778764) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 891813890684928012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 7674593214670058078230) (lf 10000375941)) (node (lf 15235063971) (lf 15033204747) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 102260353220660) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411765419) (lf 5460866824533992112136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302673) (lf 3489988619) (lf 7305658338692754096160) (lf 1302673)) (node (lf 6862972516324592599178) (lf 819740899860201500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980237) (lf 9150503894947532996662) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 7969732104954111623176) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 9060401204) (lf 999900283486847014) (lf 10256632915856606773254)) (node (lf 4362477585) (lf 100059182432296) (lf 4362477585) (lf 4362477585)) (node (lf 52232775720983) (lf 1116998268757917760) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 8781316788803793485836) (lf 3195163) (lf 3195163))) (node (node (lf 10478164980977407000588) (lf 981890277923356683) (lf 8781623070961850581072) (lf 10478164980977407000588)) (node (lf 12685107373) (lf 126450683117608) (lf 12685107373) (lf 12685107373)) (node (lf 123710025113761) (lf 123159932862554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 8781587004781436207116) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 7969930271034297679894) (lf 40134926016521)) (node (lf 29140078338053) (lf 136348770959460) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564270279) (lf 109957874253876) (lf 14564270279) (lf 14564270279)) (node (lf 16040943847) (lf 5682263782215928414216) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 119852807553035) (lf 1044953871543894048) (lf 3288473613)) (node (lf 103915728511147) (lf 7527136358968959959068) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 1053942375477182518) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 7453250292487068925960) (lf 1941693) (lf 1941693))) (node (node (lf 14564139159) (lf 136347495333899) (lf 936849888971980842) (lf 14564139159)) (node (lf 12282388643) (lf 100061329932328) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 918844281857867848) (lf 15101272265) (lf 15101272265)) (node (lf 3162407) (lf 6051252709085342334988) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 981894679258415176) (lf 2214846491) (lf 2214846491)) (node (lf 1499311) (lf 1116987273641361452) (lf 1499311) (lf 1499311)) (node (lf 15504007331) (lf 1117021358502264932) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 6272613642368306118676) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 891813891221798932) (lf 548899)) (node (lf 1297071879269629980) (lf 1035940071326973963) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 765696607303057434) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 819740903148535836) (lf 7969741122048971030554) (lf 80999653353768227677749252)) (node (lf 100617059360931) (lf 1116978477548240924) (lf 100617059360931) (lf 100617059360931)) (node (lf 99739700883462732043010058) (lf 1117012562409111604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 7969669054559328321544) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 864785695515344940) (lf 1044931881579446308) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 1053928081825906716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 1008926175781404730) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1035927979182309430) (lf 8191327243009885143088) (lf 85231410240267290920763402)) (node (lf 12282388647) (lf 1035933474257109032) (lf 12282388647) (lf 12282388647)) (node (lf 122610245066955) (lf 1117004865827684428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 7305676342096147333132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7305604289999667413014) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 123159933182042) (lf 15100813457) (lf 15100813457)) (node (lf 1679493) (lf 1053936877919043628) (lf 1679493) (lf 1679493)) (node (lf 61030076604459) (lf 118759604838488) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 85771235917852) (lf 1044943975536443418) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 864776894657495068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 1008911881861595190) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 6493974564656153624584) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 1053936879865249836) (lf 828759099599880230) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 819749693805658152) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 900825485301841984) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 5903624713299868942348) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 1035930175722176523) (lf 130857454469230) (lf 18143888236557)) (node (lf 1414197357163397146) (lf 6711590952) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1576312102153994270) (lf 119853479051350) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3506491) (lf 127555697999884) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3391859) (lf 7453277321781414592534) (lf 1220741)) (node (lf 12013887651) (lf 128657893941354) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1053944574500094004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458493610) (lf 6051162634893771505672) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433739) (lf 102263641554984) (lf 7453250305681208459296) (lf 1433739)) (node (lf 1417261) (lf 8486322014807327686684) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1053942375477067830) (lf 130306155323533) (lf 130306155323533)) (node (lf 206716307144792) (lf 6494001586253917896712) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84023517546408279781031942) (lf 119856096297012) (lf 7969885243834116915238) (lf 84023517546408279781031942)) (node (lf 864788446912544912) (lf 112155286732840) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 8634058116775067467840) (lf 65427317907527) (lf 65427317907527)) (node (lf 3375389) (lf 7453160222693544607756) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 105559827677195) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 1117021358502264872) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062240) (lf 1053962166686482522) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457353) (lf 6124994653782087483412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205152082650513412) (lf 3473789) (lf 1044957169407737878) (lf 9740205152082650513412)) (node (lf 94569074278532) (lf 1117019160754192486) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 981896874993221684) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911055) (lf 6493920521460625080328) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 15033524264) (lf 7453232293481722200100) (lf 5435957257)) (node (lf 95119232770189) (lf 8486367050803601473564) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 9150639002936354357302) (lf 14966989007) (lf 14966989007)) (node (lf 2023647) (lf 7305703361494888349704) (lf 2023647) (lf 2023647))) (node (node (lf 12416360585) (lf 864791188308672523) (lf 7674755355251759988778) (lf 12416360585)) (node (lf 837769598262853778) (lf 1035927976698888232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777865) (lf 1117002666804428872) (lf 1777865) (lf 1777865)) (node (lf 3309863) (lf 7453205258689818394636) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 109957874253835) (lf 6375596059) (lf 6375596059)) (node (lf 21475369008) (lf 819749696892747820) (lf 21475369008) (lf 21475369008)) (node (lf 1603345245797105700) (lf 792708309462679560) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359063) (lf 1044923084412551188) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7969885233938512265236) (lf 1204357)) (node (lf 10805829789) (lf 119855827861590) (lf 10805829789) (lf 10805829789)) (node (lf 1728707) (lf 1035922479141011500) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 792723702625468452) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136196747268) (lf 864776894657298443) (lf 7453250302382673575962) (lf 81000834017453136196747268)) (node (lf 1035927981061849222) (lf 7084324429206577840156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 136354475212852) (lf 113813212455107) (lf 113813212455107)) (node (lf 111830139851395718072385586) (lf 5903651732698609958920) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 918828887084204043) (lf 972878685588357156) (lf 10134659219)) (node (lf 7449485359) (lf 8486484144393913319452) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 9150566947541339553850) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 7674755336560062316552) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 972886383511928902) (lf 120407194837147)) (node (lf 16577388711) (lf 123158724673576) (lf 16577388711) (lf 16577388711)) (node (lf 122060489244874) (lf 8634058123372137234508) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424565) (lf 8781415867995595816972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3539307) (lf 6125057705276382412822) (lf 2483101701)) (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 100061329932340) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355992209000575352874) (lf 936857581996605510) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 647185) (lf 1053928084040663068) (lf 7969930273233320935450) (lf 647185)) (node (lf 96218878664867) (lf 981870486713958428) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921869) (lf 8043681236124437119030) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 8191075019440519381000) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 100064618266676) (lf 7969786164642314584102) (lf 10537312389)) (node (lf 35737416622121) (lf 918828887084204072) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 918839882871832640) (lf 14698569923) (lf 14698569923)) (node (lf 3326229) (lf 6493920523659648335884) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 1116994970222805003) (lf 1044949476047454278) (lf 18143888187405)) (node (lf 103916399648923) (lf 123159932780584) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195679) (lf 15033204822) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 8191246158425383026700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3408249) (lf 8781442895090918227990) (lf 188423)) (node (lf 29139809902627) (lf 136354475368568) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852103) (lf 981890277923356724) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 828739306377019400) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 105557411561483) (lf 7969786161343779700768) (lf 1695879)) (node (lf 26941055082509) (lf 7527109337371195686940) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8486484158687564480566) (lf 5436465227) (lf 5436465227)) (node (lf 136905708339384) (lf 7674593206973476683784) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10134659209) (lf 6711312395) (lf 8191291208715307974694) (lf 10134659209)) (node (lf 105564995960976) (lf 6711312424) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 1053965470992777280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522845) (lf 6272586616372495335436) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 1053947874981527616) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581239) (lf 900814488306352172) (lf 1581239) (lf 1581239)) (node (lf 6913040483) (lf 9150639022727563657306) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 7969669061156398088212) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 9060024331) (lf 6125057707475405668378) (lf 900799099506311300)) (node (lf 94569074278532) (lf 85765396955164) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335817) (lf 1053954470104891444) (lf 14564335817) (lf 14564335817)) (node (lf 24696963152) (lf 7674512142180183867400) (lf 24696963152) (lf 24696963152))) (node (node (lf 9731940489) (lf 126452897726504) (lf 1044926384021225508) (lf 9731940489)) (node (lf 103915728511141) (lf 1008916278163341340) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 9150449853951027707962) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 8191147077034557440008) (lf 3187075) (lf 3187075))) (node (node (lf 14563942537) (lf 918834388870463542) (lf 936849889374634032) (lf 14563942537)) (node (lf 1387172460461588500) (lf 900822184887795752) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 8634058121173113978952) (lf 16711950553) (lf 16711950553)) (node (lf 3522857) (lf 6493992581253686394892) (lf 3522857) (lf 3522857))) (node (node (lf 1319071) (lf 1053952271081603083) (lf 1319071) (lf 1319071)) (node (lf 175926222913568) (lf 837764095402262572) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780423) (lf 972852294557827080) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227993) (lf 828753600833699860) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p37985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f42ed531380324c4c04b533d822213d4073533b8a6647f299cc111266f13dc0735313a6261c8a384c70901351cf6421873ca66b04140f545578aae154c8fc53338f961c4a37fc05d01121bfc98d533190a61f243e383fea65f1d3c3e6532d88324c32956d2ad01914a36190928ca65716b48fc532982224aba993c7cd0fbb21b43ee52af811e0c9c07344b5812212d2395c05d01921cac435871300ea001c94747cf81924abc0a8472f81921cac397886b10b61c4c3e780730012111a25cc09109714c9606980e506b54c8e01d809aa643034c1af531f8e2e1e1298dc4df00ba106498d531d80ba4c6e2308448a62f4c5c06453198e12025a98bc72f0e2e01d298ac5d10a591cd639a80c8a627216c381531180ba0542987c0cf01c20d6a986c63709394c2e38b87f0a6131cac064528fa51e0a3a42bc87310ae1a7a983c05d054e00fc03852b981e60aa418e8776a5370fd41af477780ba4ae440d8777051a004c003929aa573017438d874925714ab69568292a60b0b5c1ab5303a5621d4294fc01901924a7c380478990361e22980c24b06251f563dd87d48e131c2406452ff849609da97ec72d01914bee97383fea5f3040c1ab52a784924a9a97bc05d01d6025c03992f58e2e1c8a943c069250d4bbe07092ee856f021c15b52f386860ffa3d8c8730f614bc64218786a5df033c1af52ed821a0d7a394c7f50f761ca2229c06b09ea106c22952eb8f12206c39352cb8116040c18092caa5d308e42ed52e790c21f02972c6d325c71bb442f887310e11df63d088510ef94a1e1949286901321cc404526d86960fda3d7d26d0f5d218643188608e671ccc06452e18d660d9c1bd47118e221eba96fc36706f14b7627c80e6a5ab1acc1b392d4a5b70ae4064929f0f051e0643587808ee7216c3b952d98eca1c5e42d8716a59f018415492cea5af017c06492af02ad4b561bc926307694b4e43e87aea5a31acc1bc927b0da54b3e01e80708e4321b439051f98d3e1bb48fc8854a59b17dc949c69f25262082965c051015d4af60438061048e4af415c92c98ee24b1e4368782a55b4ab43b952c584661052961c06125791dbe0f781b701920264384c72b10d61c7a383caad158a09c459546ff8faa0324384873484db1dbc3bb86ff0e0e1c4c3e9826ca5831cbc064426d84da01d295fc85b0f9d4af6123828ea57710642ac844ca57301c4002814ea56f012c90c52b581224ace27980e68f331e6406452b190b61d12957c745255b216c39747998e6248d40a747418e0e1e62136c009089109a6435874084cb0994136826917d14aae02f803f01e64aa6038928b81924a2c38952a7866a01a41c7829aa54b210c3a95297a52e1dba951c1f5029d4a86435876e8e9f21b43a747cb90d61f2a94fc86d0e594a763b082148eeb03249458760835f02340d747478e8e210c3ba529b829e01c494cc741252f21ac389529590da1ce2949c87d10a90a060478280a44b024491252918e0e1dda41cc87310714a3e3bb80c90e0e1cca140c33105a509e613c8021050106c604681b0a51b091c14641b1824e06c23cbc35101921e5c945c86b0e554a260348335250f092414d484f8d021c36386884ea50b01ac20d8456a4130134904486f90de1bb2941c10906b51eb604681b08e1f1c3c3d65263a4c61eba12ac25304aa1ab2927c3d5249d4a062ba927f8c521b7293ec5dd0c4d072e0c981caa4b349643d7527b90be1e76439879c8e17218438592798f820fda93bc33b07ed49d635e84450abd49ce29c8548a4e31b1c1d386e08f8b1f141fc526fa45200da388c7110f7949b638887bd07f149ae1fc838724d31ef43d3c87d0f4d499e1a59204a4cb08a40a081e48f3f1e7c1fc870b0f81498e43e879aa4c30dec915c6ed24561e7a92fc36505120e1242cc8590d3d497602a827aa4b7203c40f87b6900f21f4403525990fa217292bc2330bb51fde43e87f6a4ab1d64929c8630f3d4946052823103cd493e11780a503cd493619882ce8a5f15c436e45258a4a034c297524b849a092c1e552498796023c125833105a1491e12582f5059d482e211920aa48b024427d84230971490e1e783caa483033c06985c8a47f0f4c378523d88be3c6a91dc06b08a548e600480050002138422f8551088e054491bc7d1246b210c3a3523388aa182c30a86aca463036406f8036a45f1ac42fc922d8dda2094915c86310e948a6126824f0d59489e03584fb08a5489627e84b8a44701ac36e86c508b5488628280e6a43f13dc90ec2010b91204e4358812a437033406d823ca4330194246807ea42f1b0c37052158b9e484e27b852ca42318cc31786c50d59483e032848900fd4836086841306bd482e04884fb0961481e048841d240d4826032810b090601fa903c4c909e612c223cc4f508f2114a902c6ed07ee21c443987bea4071984900c3d70de147fe1ea86f0a3fb16a437384950b1a47ee376880723f321f443751f78c8a0ccc16951f584a20b3a8f9c6e7092a18fa8f8c6af0da617dc8f7c85f104721cc41151ed8dda1e444288876a3d7198437851e98dce16a424a8592a3cf146c29180e6a3cb0ea48f1c57f0dc1478609781ac8dab1abc35d86d4a3bf14ec29e8036a3bb0d1c34451db8dd20dac1d951d984a20cbc15151d79a8e158c69a51d599a2158c66046d18d5e1b428e9c50d1b4d) (ReplayFast.packedGroup 6 0x14929fcc32b080e4faa208c4110de14fde0ef86f0a7eb13d422a440388061bc29b6c30726d94fce1eb8314a7e30cac086840b06ad4fbe1209307252e0a329f6c263026d4fae088835ea7d311c422a53e789c6207a9f2c0670412039a9f1c40d0de14f8697a8098a7bf197432c53dda4d20fda9edc65d23fd4f6633986faa7af0824195840707220fca9a2c06726894f56205832b25d94f4e19192c0a7a3160c0cd53cf88160d7a9e6c20d07e54f2e195835ea6730cac1069338a443083491053c98bd619629e3c11f02b54d66104806726b14f1610a809927871c843b153c187420e6435653bf8a02116a910c33924414ef62808458a6174c2c28a53bb88364ee6280923aa64700ec0759322a76f0d9c1d953b58bf618ba9d9c38107e548660859218a76300ec03853af837604e29d6c4f524754eae1bc879d27531efc1fb53a788e248ea9d2c61108b51d1e0a8874705294e8e0a8923500314e8627a85268ea704043a9539f8db618ca9cec30b06121bc29cdd2d310dd4e6636d85fb0c614e5e20d923aa72b00d421c539388ca01e29b4c65d26d14e464238136a71f05441348736a71b15640ab529d903e4a729b0d36104294e2e10685c8a7134dc41f9473d82721cf400c53878836116a9c2c02704ed4e0e12392a10f020a3415e938187024dfe1d783f2a6fb0ebc0cb537ba45209fa9bcc71700e94dde2818458a6eb1e0c01e8738a6e71a7c3cd537186721bea1a4c34910a14dbe07283f2a6db135c059536b8cbe0c3a188c7c70dd90c3618886ef06194da613b824f0cb14d9e3f68514a6cb1974378536384264d869868764a6bf04740f787230e3e1c94958874d0ece053c0cb821307020ebc1fa83f2a63b010498e535d812e4ae695c8722a69f1c5c03c533d820a1354059532d8cbe0c4a991c09725d60ae298ec09726231c8c986c73b02714c2637687c707f14bde210841f0d594b56028830b09b202ca95ec1f7103d4a66038929925454aee3d3879aa5731c5c03852ad8fd221d2955c6db0c611d4e3a98528819307e4064470981061c22947c061251d48f603092ac8edf03b43b7523380d648ca37fc4e70dfd09b6031826c90fb07c4955487b81124c3243cc089265921de27492ba90e7020c97b487183e24d3a436c06b267921ae0f8931090c707c495c485b89c24c7242cc0832645214619092bc908f1ba496a484588ca48f203ac05d00e901c602e807080ef017403b407380ba01ca03cc05d00f118fe372863e8c831b94320463d8dca18f231dc6e50c75165637385948b231b9c2c8458d8dce16320cbc085032d0a36030828c8137020c04d409f8106027a15cc087057106660428198833702140cd444980c6112204bc083012d12660448498888f018c223444d80c61132225c06308950a460308290852b018414a428f80c20a3a149c0610525055e02f815682a3017c0a8415380be054a0aac05f02a9053e02f814e892f022424b449b8112126a04cc08301310276041809c86fb1acc1be437b8d660dea1bfc6b306fd0de63598378857b021c15e449d81121272369c6af0da50ece37483b28b271b9c2c9458f8dce163a1dcc6e907710ede37483b6876b1ba41da46d78d5e1b5a15dc087057517e635885f88beb1ac42fa45f78d6217da421c86310b120c643188308f57218c3d5482590c62092420c87310e11f8e43987e28f1b21cc3c6470390b61c0a3ffc85b0ffd1cee42d873a903f21ac98446fd90d61bf23edc86b10811f2643587da8f8f1f243e347b98f921ee23d2c7c90f491e563e487948eff1f243bf475f8f921d7a407c81f101d1fe640f87f88fd3207c3f447d9903e1f623aec81f0eb920f6428883c9067214441947e790a21f9a3ebc8510fad209e42888268d3f21f434f483790fa20da416c87d10591eee3dd8846903b1eec40e48058f7620123fac7bb0fe9206e40d88449033210c40c4801908620023b3c8430ecd1c0643687008edb21b43b646ed90f61bb243ac8790dd921c643886ec90ab21dc376470590ea1bb234fc8550d3d006638280188e071c0c00c47018e02006237ec6fd00314a36030928ca547047402f92a2a6ab07bc9aa52df8d664b7a940c6c525014936047924ca48f023c923535b80b2483a23cc06b08f1485608792148963024425840b7811602da059c08b01650a6e034829a8967024425944b7812212da151c06905450a7e034829e853b01a414e42a180d20a8216ac08f05a90b3e04782ce85a3023c16842d3811e0b4a8fac08f23e947de04791f688ab01ac22a415b80ce056a058c08b016102be04580ae816b022c05a407f80ca01fa8f0c08d23c106b604681ac835702340d5445780d6115a22cc06b08b1489e2119226a56f042c95b51d980d247629acc33925b91ce638a886d0e7204e29abc2d704ed4d560428119036a065a978c5f1006d4b3e26a8528a43f1e843c8c8510f211e0e07a92ce8ea7135c378474587a647aa396c5cf243d16c6042875281931e143c1885b10da1d1439680c902a1116e035845a819316c4064475383360af49788752a6a7043c29447e18f761f823a6c86b0e994d4604180ef05be010c04b534f822e053a9a6c31502060d7a9a5c3a506bd4d26046820726714d1e13591f0a68b07f4073413182b204c29a1c065009601fa2c5c58b0b0e47e29a0c5010c4d1cc639880c8a67f)) (q (ReplayFast.packedGroup 6 0x234a005525811602340f355238116023c0468f5b21020b6c841552187aa022c046822b03cd547e00e802d04ed211e4868971108e09ac537551d8c121ab2a8dc8550e1a19fa70ac6e9011e02341dc8e152735546642a9517904e17d27f2c08b011e02347af907b037e3f92a8ac01d005a09f2a89d4570c791c3e1c3870f0da51a1642a870d0d0954460c98a42aa1f1ba442054f58dd253d2a86c6bb2a1953f63d294fcaa1b0e1c368870f8e1e21a2a85c52d09b554261b39260a5eb00ec03992f510b14aee95d8386aa0f022c046822d03cd541619d8684aa07035c065835aaa031abc368885f29ff208c42086970bed53f643486d2a9f70cbc128829ca9f3014c05954f78d221a6c2af54f5856a21bc96983b2a9e7095c12c86aca9e31ab412c83caa9df021c18d8732a9db092414e54eba8c20f5c058532789ce10642269327093953a603082410df94fa620d93e8a9cf04342098356a9cb13ac20c86010899538e08e87cea9c30224274881ea9bf03bc07c8e54a9bb0a9c1208272a9b703d407b9110a9b3040c17880b2a9af0814a6ac3c70355534e08694d183fe039aa67c4cd0de153362098358a9970434a64c20101cd531e193835aa98b0c9c17694c384960b3aa60d0e322f652fe0ff832b08160fcaa5ecfb70082406aa5dc5f923de1b4aa5cc5e10bed52dea4e80e7011a0f2aa5ac347240952ce340941b8e1a2192989d41b088d3b9e02f80890c6e39ac78e8ee71d0e03bc02082db0832091c08b9312a963196c32e84b0a95f201438e54ad821e04047a354ab85b20adaa54c03b294f12fc04c54a58b12125a975c2db25d5528e18d831d1f0d4bae04b92eb056d52860fa811d032d527e19583f2a93b023c19880e6a937491490594998cba1952a4bc117023a3cd2a4ac4d728c1524e09687aca9231c0438a47cf80be1f3a981c117037607d40cb930302a14c7e98f82b6a91f0b6ca46c247056d522e02c827ca913016401b548784860b7415b54858bda1b3435654838636090c16c82b8a903080ca3fc12702b551f610283c706620fcaa3dc3c7249951e61838361820602ca1acc36101a20d62a3bd2530f8151d605681eaa8e751cc20a54678472519aa39d3390bb551c62ef85f6a59b177c966546f8afe175aa36c121035551ae2b89272a8d30eac37054678bb6175c99c8414a8cb209441d546390aa1c343445461820a02caa2fc3650f4a0de2a2ac69d0be9512604180872895511e0568e0d834a07a253ac855107a1902538c8370f15298e3d9925325c129561649242947f12a42cf4a2d834a168250bc8670da1277629c859e926b0694480c5390b410fee1fd880d107a24045318a7092030fec40688110f721e444ee89010cbe24d24eec0850106021c3788a17126a0b9c1a3944913b9285e0428087079e511a480c3fb101a1e44041808705ce0d1448049fb8112021c31f49b78da2259697383f8917708c411180e6910f05042a443fb94aa28b44438081010a021c4fd83fb12ca28fc7068a170b5a22ec29c85a1034a26dc1db89fb0102221c52a8a2d07f6259451f8e0d142e14e42cf85ad11761ecc3da88610f22515453a86f10c861bea53ac6b50d861b4c53a54558106021c1ea83d713ba24d4a25c34705cd383625485a31c1a167a4b2c0850106021c2d585a91176285c32e8964945b021404485af0b7a28fc516883f8a6616521fdca7128aa285c1fd86b50d8629d4369885f1072298a1fdca7114aa021404480870df6199419c863f0cf620fc27c87c70f721764a2583b7041e27744db83fb068e24d4a2ec66128b70f3c378545594aa021404385a90b5a28fc45d85bd0a7216840d289b7076e1ed441e8a6293f751544fd8a3ea8b31fac3ca82e89c1b1a8c10286fb0672197433986f101ce0ef42909407046217624fdca550b7a14e42cf8e0d0d6a1b0c53a86d310be1f8c4fd8a170d5e12a453886e514c6515e41e885494c7510453149fb8112020c26185070a1a174c2b789fa9c1b29542de85390b42167c0428083010e1bec102833909fe19ec32586430c9e1ab437883c5025a26dc0d586e9076e076c3dc8e0d0dd9515604280890b2614cc516544f859219524b2c6f107ae0f444b28935136e0d9c1dc944f0f69514e0bd81e4a8a31bb434786d0a89f1e441748263120151361e686f0a897021404383b707ba26daa24c3cd288f26dc4b2944586ce0ee2a21c24b05a151060448087287550fe430883aa87b4b8c368543b8bc21902a1cc4ff0cf550de3f3875aa86b01843e992bf25224b04007828ea8670224275881ea863022c08080e6a85f007c13b524fa49e0f54073808b03cd50b620d846f247550ae02980b0a853107425c542780aa09f2a12c0f701d603d47d3542388924ccc03a52378402043c99b415780be156443b923702ad5086020805f01da507c43882690e3d507e0df8096a83b17ac329541ba66601ca9f6c04527d93f267e486011f71506602380b0a82f13e433d5415811a17042de80e7004a06b2a09c203024e06aaa08c59923c1503e195835aa787025c9e18214a81b0424907c04d241d502e21c84850a91502609081fb03a206aaa03c1ab035e04bc2cf448f8096123c03f52ab89164aaaa02c11106b54bc62f992f0a807160c2e454018a7216929ffc3070821109e36586fa884b109c21286aca7fb4a5c14753fb8ba2) (q (ReplayFast.packedGroup 6 0x55ce22288eaaae30374066835eaadf0bb41ab556d80d201947949161054e44b2ab5c06900ca3b6489b82ab21e555a615482a72215559e03580651e0a0aa48bd55658036009c13e556381be033429655618e321f442308447001201caaafc31d251d09b6136828ea4d707d4935555d8d4e1aac12d555b84825566192828ea6f314549bc87f088ab48c422a55578a061152aaac5eb0cb5554e33885eb0c395546267954f883a12c2aa6c31f01de4b02aa5c5990f59552612a829aaa8f02bcaa2c3d10de1550e2c4819aa5d70c6c975554188561ab2a9fc0cd01961074a9ec057006d54ee2cd920aaa730c8414a55378256056aa9ac58303660ebc0c981af1d590d3607f807e8693018c30080890c6e091c1a68349251d0d361a282b9258e0d3497e553392ca1b5aa98c1d928d954b611d85210bb154a61eb952383ce07ac09087acaa4313fc325842b09654ff645d85d8a793215441e863aa3e747cc8f1c83d1019469e03380650472061a88dd11b11f2098c4ae511b84e2099c466508b80d20a7401680e69b5317842f28da89f031b2437d4f638a9214ec21c4a738bc217d252fc1ff2939287637781e703ca013c05948298fd220a24ddc8550fce131a4dad253104a26c6a2a837a934f04f40f5499f8cce179431d431387ae19840568312928f15cc93940b780a602da481c091011e4f2244cc84711321b0c48148a38d66228a481c6df0dc223562ba862e918b20ac3bf82ac913318b444c489da266452431b91529133222c1e988470122022c04788c51132227432f865911fa0c4c18a86570bba0cec12e86650d02236c2fb489d9206036406b89070cf6199c8db489991aa222c1e9884701b2035c048808f113245c48d386d310be208c44e867b14e618dc8db489d8122022c047865f0cb2299418a85dd04ba17da44cc0d7005a0a6c44583d3108e036444e8899128e19ea44cc0d7005a0a6c44e8899236d251e44c808b011e197c4c98313062a0cec12e868128e2236e412884c9133024404786650cce22644cd48c581ae00b414d884714ee267c486889d8512454244cc65f0cad1a0e44583d3108e0244045808f128e545418683150676198432f88db134e26ec4da85e104d617dc88d8f812206208c25f863710961a0a445c88b11322272455d3fd00e9226644588ab1361222e4238899111e222a455c847111f1b0c8f1488b91323854447888b108e24f44628a1d2a5224f470a88c506d6064c2d58a5f115629ea52fc93d0122022c00e808f005a023432e8a6f09b6196428e85eb0c5625c413f827121152876045808d143a0254a938f6314912266445889914bd3d8e0c98f62a6d31afc2f291f8a10b0b7c7ca498f84ce17e24c4c50d0cfd25fe2ef86b123f1244e048808d0b4522663618847112b15e4370488f931e211ca918e151132064c44a89129117211c447952111162264a93898903262256048808b003a023c046909b1ec60ad404a82dd133625fc9b490849117223ca9086bb11162254a938957147609c4a5d52e58d76265e35786e925c925ce28e85da912b0dac35d8193132d211e1d58847112a25cca96888f9226548444786bb0dd2549c8408928aa5f0dec3d288690da154b620390f0aa47549c4c4551f90be1b4aa88c6d329eb1784915c85f104617d2878c08b011e54541864fe58bee26b641387a092e70eac44ec84712e63f9444e86bb2a4e26b437390818b5623a27f7c36506f53f9670a89b094d3022c04681e8912b0eac423889514d225ca7b0c08b011a05040f44e1587aa022c046952c94d3236c35d894704c6290e1b292d0946f3fb40db8f38932f53d41da48d58d761adc4cb489588122252458c5ad11d1228e91592de912b548445188951162064ca938a36912b0b5c00e802d11aa54cc44a82772a45235606b82d70196022c047808d1ebe547c84082df06b6426244ac08b011a0b7416c8f609117222c44a86bb04c653f496f48a38802228a45fc8bf04c609c447e48bf91a2099c4b048ab856a3852451c3ab108e548437486f111aa22ac4518a690b560ad445f899b14131aec474c6af25c922fe0c982d701ae032c00e802d0cba09ec1ad95352a4623a41338a129147226435d8a09117e1974a9b88a294130dac35d82b52a2122ae1d588472a421bc446a8a091ee222ac52182b514d128261d588472a421bc416b80d701960074016865d04f60d6c7b889891476282435d95389ee3024404685bd0b4529a60478fe514d206dc0dd8fee94d33f94045808f1e7a06d47b848d5aa4e05dc01682d724ba035c14d808b011a29a444c88d51312064c878897f012a54bc7ad50f191aa035c016829b05ae032c32e899306b643c2534d52702ee00b416b925d0d760dac53495312a6654e445188e91412064c1339522aa73022ca9b88ab11e202541a282671efd54de37486af0b524b92a9ac08b011e02340c980952a463d8416c8f5eaa670b5ca815531805a0b5c92e80cb02ee549c06b835b06d629a4045808d142622dc47e8a3b012a064c1a28f60aa5f3d741538e52aa230ecca7ac7b3220321843694a6985ae1abc06b80cb0cba0d6ca7a90f1116e28ec8808a68a9eb1abc44588f1120e44062d594f4a1e3023c13395232a220ad48808ec3055243c2a88d511117d54b611981e6aa5712542c648479382211ca9088c5032654a652495278122) (ReplayFast.packedGroup 6 0x3adc7478ef91cba07c42a8808909ce03b41de83bb1d4e3ba419094e2abb301ac03380651cce39842a88e50abaf117431980dd01b60ea41f955d585b60b7c7614921938e0d1c49055d380ca3c34ae8c1730bad56b62698528a9ef0b6c38450e581ba03341ad5071a1ca11848715003a00640862a38534a007400c4c08a5b00d601a4810846108c641c45298a210d721b4442f886510461c34ae486c90c4e199433f5021a006260452d86af0a6a019c03290211e563a5c6ff854520e2294c51085550aba1bdc36891bf80d601a442f88232b92189c356866f06c6295c42b85e1149941c62228a20a00f117431950038a6a01ac03280272006141c2a38ff52042401a801c53501be033422e852d200540ce34a837aa04326048108a5aa00701ac0348065004e455478a8547200540862b18a20a00f3c5c801d427200e39c27fac06b00d2455c83891549ce3449423291228a6f46fc23291c08a6b39c403580651cf63fd480e9023202e119480f86db0a6e296c44280f700d2400402d8a210a6a293229bce7100d63fd4801901c8a6b1ae4368885f10ba208c3fb94f70abe17dc29a8537007e0904a489306a00701ac0328e7b08ca15cc80f4ff580ca01ac738902100ce3fd47f0c45d2ac539c6738845d1fc2558c8015029855223ca801c461200655947fd500380d2400c803c2a711e53f8622e8e7108c611847f090070ae640b2803c06700ca3fd62e58fe98b9e061a7f0c06900ce016c819902f200e3f842e88ff52b9e134c26490291fd256b42a1859eab9f037c0668528a05304740f880f30976132426a90291e96139cadec1b72b795736368869f10b9572e740845f1cfd39c60328e8300ce39b473c95cb1ce20604740845f0aa239fc2e78a20ab970194033820f030e15cc2b0806700ca39b40348e8300d626045108a5b088a157452986c90da2217c41195c90df2189aae4c5dd0bea2932abcc7d1257e48d4960800d02a11dbe021876e90cf55e477247d98fb2219aae3c443051d57162ef85f4ab8714b481846258f3a0dfa310c6250d4218828d8d1b108c6468aab5d5692ad557060f080aeab7f0c0413d55bd810600ec04c87230e3e1c5c958881f00e20a1c0a755bb837e567a83ed5bb20fa06ec7ba55bb837e06d47b255b990fe207aadbc30506ad56d6034806b00ca3b6c19286f91e3956ce120955eab63106424b55af83ea538aad6c0db004a06b4aa287acab57217cad4c79d06f1569e03480651dc63b441528efeab4b09ac96f55a3ab4639540dd8e9eab4706fc0da8e52ab4309c42fc559fa6220262acec8830f9d565e0328e84a847005c0039422ab27019c0328e9aaaff019476046df8d861b7a4c0c57913010e9e36383a70dbd457e36186dc9303260490b83ab11e60374066806900ca006c013827d2afe3b8476782a522bd55fe06e80cd00d2006c013827d2b2643ec155957eab27037406682a705520d7c889498191e62604abec3ab242d26064c0911b8d8e0ea437049819302141c03580650036009cacb959d092218a413e911b2b0a564c13580cd01ba0d7c0358067221a41042a8957ca7570d949d5559dab2e260406e80cd00d6019400d802704fa27c422f84651d920a941af8ef6ab370d2c1ff503f8aa240faaccc94904d62752acbc9810d9e0374066806900ce019400d802704fa0d7caca95971d163b5c2a88a2aab2f5654270907100d2019c07b9597207e15442b588012ac1565e0348067055600fc82480730aa21c64400856aab2b01ac03480651db6561e87a82ab227141c6035806900ca117c2328eda930315e4ac086c32b061b741d4898111e641c400d802704fa565406f80dd019a0d7c2969586ab2b006c013827d01be0374066835f2b0e10c4295558780d2019476f90f9055644f2838c01b004e09f406e80cd00d6019c1af9587054e0aa4886904122221544838957cab0f033406e835f00ca006c013827d2b0e3b1476690712b275624144834b13b556261a58974ab0f01941528efb20e2446c135958593220a24530511b927e0a244b14981ab020ea44c086c30af21b74ac180dd019a019400d80272b0e18a41af827d2b12446cac29591854a0a9c77e511b81be033446988cd11fe23e41b291cf0a56446cac7d4712b1b26b41bc511b81ba036c88d88c70cc2562ea2d83f2ab1301a4240915cab0b0194767912b055256128e7c06b2376180437c91ceab0f037c06e80db019a01a4032802900360d7c2968f2522ba464c15488dd068e231c1f983cf23d610e2ac2c0dd0036009c9f5827d222555fe1af913ea2bf0d7c77e507181be0334314852c930315e483891cb13021b0c24086dc930315e44c0957f228141de9f59196a0e315e44c0914100ce457c838957f00ce120483b5583875656028dec98b14a60a24479515fab020eac03589810aa246f42bc914111e601a4035915901ba0aa49f5918ca28301ac03380651e563a642a88f1893035604034898122be4fe48a088eb075628ae1a589c6930323acac089810756037406682a9054e0d7c00d802704fa44524c0c6c30af21b74ac080651e4e558c9fc86291dfe23ac515834b0512271c1d38980ab0315e490b557f80ce01ac06f80cd0a5a472c83891bd08c615444f3557d9456260414488eaaaf70fd4ab85579854a3c02abbc01b004e198413f547587ae51d2abac1170f9d)))) (q (q (ReplayFast.packedGroup 6 0x220e034806708c611848ae906f2042464a1a7c3490b5e019c1a78a2b1fc2220c2318fc52ba23f7a7e2c34911061564206834f14563f842318fdb1f8a400c8084fdb8b5e01a4ae8900491070d245158fe10b5e01ac03488832ba24002441c34914563f842d7806b00ce220cae88fda91070d242068a2b1fc216bc03588832ba24032441c34f05520d245158fe10b5e220c81e50658da649ec1bd503d80d6574480f503981ea0aa418e881f0f9e1c4c002807094570d3c035840d069201a40338a2b233e41948a6918120431564801c2a911d528ae035834900d2019c2319061228e559c441c54f11d50d3e206834908ba037c066806b00d2019c0328a2b1dea3c1476c8e911e1613b42a6831d03f23f8429484d51cbe063425d888300b608e44e38347069e1c2400287ce94573f841a48a2b1f8b16bcae84a2b881a0d242d7845d00d6019c0328e771cf639e4736855929be3f1451588ea9f8b037c066852d0de2103c2eb4f7b81ba03349f594df247e0d6a208c06b08223dec80f846520393dee2318ebd88c240b2208c06b00ca572c73d440d86923af42088eb1081a55c2208c6ef0b5e117406f80dd019a14b42eb841127d53af622e892129c63ac60358eb11d7a118c23091a89d7b467c232919c8e4b019429a872508be3ca2490c4072ae114d6231853491af019c0328e97118f1564510472580ca3cb229ac46123990d2606e85352006408439288d708c2118c1a488c7235248342ed48c788ba118c033806529be1bc47e2818d01ba22021a4c72511ae118c2308535200640841a48ebc8783091c94743498a6a400c810872511ae118c9a58fc50bae037406d806b00d2019c1e091b121de459c83a919903e2218c18e838108020fcc2de86f90776481c8e89179239213bc1a443c18a6a400c810872511ae118c9a58fc500d2019c01383c1207a4164828942705520c748228f7b12423d6416f88c69ef7019c231806920a2090407980db00b60f3ca989039010a07bc98387132542571c40f43c18a6a400c810872511ae118c7e2845d01b601a4014801b004e3dec89f90df284e03cc0f89113260e1c4c38c87810ece085410d83f507820f3ca9890ab087206dc26a8fa8878306cc034913f12420f647d483af036e42ac1e0916d0642521a7bdc5352006408439288d708c63f14034802701ea3dec869942703e243ec01f82ab00e21c643b3821504360fd483b83cf077a248484b81b71f2141de06e80db00d254c41f9909707024a627e2c5cf02e646ba7bdc72511ae118c81085352b8212ec264907709aa0b5c7bd92b901123f1283bd0210e4a235c15484630a6a117449095ad270a41dc7da82df223d4e1600d9384aba709c41bf90f5935a17e283bd07721e9570622e95ceab5b0aa44634f7b863a0aa423180270976132495c8f7b1f8a509c273887d1f094ae615480f500764ae29a5d34b08ba538ea6f86f0a697118c2308ebd9d7a46a246bc53520064084392806b11ae4d2c2328ebd23394d2e0358ebd233d3b5619092c291af400c29a90211daa173c0338065031a1c94801853520423b542e7845d00d6235c875934b29be1bc4200915f0759537e06f80cd2b594d2e033806b20da01a48ad838110c6463c06e80cd26953c8e15393ee91af033422e80df0a5212ec801853520421c9476a85cf004e509c26984d50de23c8c48b88d6a1eb0d1c46e48d788ba14d483b8027284e235a7c5c91701ea01ac03490f51f1600fc16f92b9a572216246bc6330752235a48bc33b0552565246bc33b119a237447c88d3068e245c4da83cf061a1ecc46b82b123b541de1d586329e471bc4200806b00d255c489c90db1f464434079803b260e1c54390885901320b5c16e81b3036e45ac1ec83c121493b5603595d123413b0683b91ca8e4b408480185350e4a3ac475ec1730bb53ac603580651e0a3c2c22f8f088e4b14d480190212ba6019c03285cf031a117406f80cd0e4a14a274dcea9079e06aa221c31d04820b7c2214921819a006cae044438e12026c22187230ee60a3a440c40d27d51dbe152955e8e4b14d43928027284d1c9629a90032042574c25d84c909aa134c440872501ba03343b7835f00ca3c023b7c53520064084ae984bb0992135426988810de2173c06e80db019a24841e894150edd248626a853501b6134c80190212ba61bc4a988881097613242e7876f80d20194a6f805b02823a6c4908ee11d7a3c847338ecf1d5e0c7404484e70edd3a6e035806900ca3b6c75c8e611d923aa415281b711112486034806700ca3a6c7728ec11e463ac42a8831d03e2022427394e28e4b173ca2689210e4a009c91f925c92430194378840d1e01220626989210eeb1004378472587ea0cec39283d3062d1c96aea806529be0374035806700b6009c16788812bae3b543928ec91d123acc76581f12bb2139c3ba472580d2019c032804301361c9439387670e820d441528eb51d1657660f8821a9dab01a4032831d06363b52aebc06529be01ac034806700b6398472a8e571cc6396472894a303e20a942738796abab0374032802705ae0b3caea8e5705b2396a490c0270a6a509c26984d50992400c81095d30b9e0374035806700ca4fac37895d7079e576c48b89212bb20b7c7648e890aa23b3a48bc9170696231aaeed4fd1fdd576e035806900ce019477b8ed71dfa) (ReplayFast.packedGroup 6 0xe04ac5440f80d6019c81d811700d24dd4867411b8692077c01e806b00d2019c207850b12421cec06181f120c24134834905508ca1e0c154906b20da1c4c38a86db25424a5409c801302360a34a86857314b51cee0ef834901e600f4035806900ce08543b287170e763ae43c18e8720993ae6035806720aa3a1e08b8138942f01ac0349567228d24860c2845d0692077c285892108ca285c08b957b1d0d285e0358067142d3a1e079803d03e24d8a490c40f00d624848ce450b881e077c1a480f301b603340358069004a006c0d981bf036a142c8aa8fbb216a02bc0d582d7075e3a1c96582f1224645d4983824106424c7a743c02501b606ac1d7806b00d245548c48eb90f061c4c3c094d7291a45d2285c1df00d6117403384650a16418450bd06b273e41b2285c40f00d61174034850b1fea451c9cf915a8a170d240d981df142e11940df806b08ba142c7d78fc1273e3ef2285c1df0692033400d80b1015e198428590050309142e28580cd0036133c058450b9d72036c01281ab075e01ac782850b1d0d3c160438089078e45ca75cc06b004a0c741908e9ba9ae45aa743c0cd003602bc16b81f1022e03cc01e806b00b6207c97e87990e264b1c0388783122e0a1477682b722d5285e0da81b301e601ac066806900ce016c00d907d212242bc81b80b103e2133c26c90b3200a022426f90a50f060c7494547f98ae6176a2afc6b90abe1fe450b4185869204cc03380650309103e22e80df019a103c2964917922e01acaca84d7854e4432207c3490266019c0328573030d077e03580650692117406e80cd00ce3c14749811703be103c75c81f102a24ac43b28f191e2a3a6c07680f91cc23bdc74384d727c656da74dc06500d6019c74981f1042a3a6c0df8e871cc13c66032806b00ce3a4c0f8811702a24ac43b280cd003603ec10a8e9b036606fc73080b123d602ba2adc1bf0ab53bb6066801b05ee02ba49bc087048e1c022adc0ed0131103e0358065081e060478b440f80ca01ac03385610266036c0128469081e39842ad8ea9035a074c0c3455b80ca01ac0998469081e3984066801b0ab602c40578661114a287c0c9945b1351156e032806b00ce3a4c08b81f502a21d0c94a840f1cc2158409981b3027201147648187019a4b549fb440f80ca01ac0338e93022e156c75481f5271e103a2adc04100ca01ac0338e93022e037406d8025035a1eb40d981390e6e1cec134872302a202ec0f883c7012e3ae477682d705b6539c77b44698ac249ca0efc34900ca01ac0338e931e0a1174234855b1e2a3f6478b854f0ac63c642ed81df126d103e02093ae83bf3d8c207806500d6019c749811701ba036c02d8ee71d5202147ef83f3070216f4ada86f91e3a3fac27281df0f3203c47304feb87522914460819313793f7e377806500d6019c7498117019a006c1d783cf2a8e398402081bb294204e439d87509dcf036c0128ee69ec7019403580671d26036c01281f51d523b9e0ea83bd035524de2ed806900d6019476d80671d2604cc06e80db019a006c01386f1241a3bdc7b1831d23d61974a6784d91fbe0b447898e6103ea3bb475482db0df2505449b81b31dcd3f7e032806b1e2a04cc06e805b0036009c2ed86f1241a3bdc7b180fd23d612ec32e94cf09b20b447898e611dda137c02094f69fb315cc2344e9b80ca01ac0338e9303e2037406d805b1d3608543b2876325621d3c438838108020fcc1d783bd26aa3aa274dc06b00ca06fc73080db019a01ac0328025003606cc0da8e9b015d3f5e0df93c49fab019403381868ab70d24032806b00ce3a4c234855b1d72045c22e80df019a14a425d84d51cc23f4e02087d981da56ea2adc06500d6019c74985cf0ba23c642a78f1688d3019403580671d263f4c78b857900ca01ac0338e931fa61f642ad846914b51f66035806500ce3a4c7e9898114b61ae4234c6d10fb211a27e9c54f0ac6260452d4e878de2135e06f80cd09ae14a2742c31d06423ba2739c2df0135235e2e895629103219436b44438ae6149a1a4c45d0052006c1a48438869f39cc3008e8686930d3c2a38348881b1f1c1fb434989760d247ef84ed11ae11741a785af01ba036c066806900b63a14801844303f21564440959720624024a6f84c909aa17448158f4d1fee1bc4044840d20723fac80a83bd27c60d74a3a940691030d3c80088d6888712ec276845d01ba019c7ee94df09aa17447998fd30de207cc22188811fb1110e03380651cda03ac01d80691fae016c00d802705520c74221870926ae3f52801ce8511ae11741a79001200540169f19570a007037c06695c29d0b3f7c23088d700ca3a14800834e9fbf235c1a78fdf00d6408c800c6db200d3fc6120828c9fbf151c1a74fdb856a476a7e2c5731fc139e606d80250f5a0f440d6440d81e61032515c7d908cd235e46b845d069e037c066854714564c547f84a2b80ce0194107818491af0d3c03580650a8e39e480b84612031220e3a5881d0b6d104635c86d0881b0474ade434f869216bc206834f1d6210444418fc51456174c46b4a2b9f8a16bc2a68a2a9f8b01ac03285af00ce3c5c749854f145728ac51048839d6201ac03388831fea3f1423290692312153c8014fc580d63fd42d78067004e46ec8c5906b09c60aa418e94271ce228ac0b990e9110a21f2515c1730ba9)) (q (ReplayFast.packedGroup 6 0x13b41c1c5591106103a188c45d01be0334296811b03be118423183490266037c06d8a210ab2472c93985c883bf046c0ef85511442046c0ef845f06220d242a8813308d204cc06d80cd00ce0194012801b143e061c11688a5035a54d475689a926063994057945d01610c461a481df023615440998383041e3f842e791a7045a271c4528413146211a450f86e70b560fe435783108827154408b80dd0d9e23ac2b487fb04d2103c9f595652b4d0e0e0998fd483bf0d24099806700ca061c03281df1e4a0e0c2e986f90826143c77e441388260612287c0650cfa3cba1c1c1850236077c3938349022e019479284e10812037c06e80db019a016c11e81b30706143c392838107e60ebc3a987310f9e4a942ac9141294248740d28eae8ea71c940a68a208e4b061408d81df0e4a01947928349022e1384204850f01b6033411e83830e4e117402d879903f22604319472780d2019477080dd063a483477e450f80ca143c07880fd1416399c77e84d920090e0e04180851cce074c75741df82360d2422e80df019a14b408b80db019a0194012801b0b9e3cac0fc84ed0ab2103c3a5822d103a22942d98583035a3abc0dd85891cce3c8426580b0830b046c1a4806700ca006c01381df1d22045c3938f0909c20e0c0fc8559126e3bd40c28041008a397cadf8ec6830b01940ef834900ce3a4408b87271d623c2408d84e1070607e42ac89371dea1d4c3a19295030a01940338e91022e036c0668139036615cc205823c926f01940338e9100d23b6418e80fd2b390e0e0c281df00ca046c3938eb10ac201a476c806b00ce3c342e6838313161be437b8f1107461804354862714a50e0e4c08a5b00ca3c340338e9100d23b6403583830da2217c37c86f710463c443008a532b92189a3a9c18503be019408d87271d6215841a480671d22045c0348ed900d6103c78685cd1302296c37c86f71e22180452986270d5257241d18827131621941c186d085170104041811703e2156c07687230e3e4ac4381881f0516053a2e8c0df019a4b3a0efc1df01e603d4075811b08c211742e8917f1f421d4c86c45d183be03cc075811b08c6117406f80cd126e14a429684d51ee617447da493780d6046c23081df01d63ecc079893720e1285e014801b087124de06e80cd06be4ffc1ad41df8236118403481df126e452c9839565223924de1a4803d03be01c422e8f7b2aca55aa39dc4c90a51077e38982690e2a046c230834900ce06143938eb120c6045c39d81df0b9a103c8d541df8692046c230845d0e4200f4014801b0872036c01284bb099a133c7d98099036606ec90d81df21611cee1a4811b08c2019c831811700d2452c38a92950e2600f422e805b0052006c8d28089083253a449b911d22de10e409c81b31dda55dc26d4727830a117406f80cd262a01941a481330a17019c0c5440f83f20ff62ac815083bf51340d5411b8a1601ac20781df00d2451c08d845d0036009c46b919d01ee0ff4389930704fa44621fec40f03be0d24033806b20c2045c22e811b0a16235c8ce80f707fa17348d081f909c6083c066801b04d21d340a783810e4e45eca60840b075e1cec3788ee707a20f3c85780af294206ec7d7472780d601a48a3805b05520c74adc43fd83be103c035845d0692046c03390610a16235c8ce80f700d2451c02d83fd234207e4271872722f6285c18e87832b721c4a393c11b01ba03349e743fd881e046c28585610b5e260452d872700d645ec107840b13a20ff497386d68e4f077c035840f00d240a48a3450b8692019c20780650266062a207c11b03be0d2422e806b0052006c2098e87081e462c2329189087201ac3a98fa301d601a489c84bb0a161c5498395652219142e075806b007a00943908099013655940d981bb221a429416e8e9a881f3a1c22e811b0692077c035850b081e1d4c7fa82a9063a1e0c38992a12aca39c412093b5051d103e03580cd0036103c29b872729d61bc248bd273240d142e75c80f5082600f422e806b122e3fd43c187150e4255942858fbb08ca3ef2285c0290036142c78c491781be03342948f052aca245a782c4c9097603d401e80710e261c5439095651f160c7478c92151e093c6603580270132026c0dd8e7305ae0b6c843947b22093c16035805b1f7e3ee40fc94e09d7303d401e806b08ba01a4033801b004e413483582a908ca41a403887150e421d4c7aa95cf0976026c16b82df04f6410a3a9c0df019a006c3a984d529d53a1e0c0811a92430d1c1ff473b81ba0334014801b06ba198421c472788ba01aca6f85368827104cab8440f89aa14da08dc1df069201ac08d90e3081e436c39390e5060e4012393c06b00ce40ec08b8069219e00f47ba80eb0e4e1cec391809705ae4e148628739260d1cee393806b00ce40ec08b803d26191c9e0358f75036641f401280db03560ebc06e80cd00d6101ca6b90d5260a01a403590cf048e0c84075845d0052006c15b87890e4e2164285c4bb0871103e1a4806b023601a486781df01b600943c1831d0e261e0420781b30a163dd483e94d7035643541d7948e8a170d240ef811b00d6438c20781b3026601a486787830e261c6c3a092a1063a0aa407a845d019a006c05780b105ae19841a883f521d601a403590cf00ca019c28590c505ee43540c393992585142e06e80db27de) (q (ReplayFast.packedGroup 6 0x1a6c7c085af23fa28e42de8a4e9e13249c2de892c9e0b1404a164eed8dca1acca2b4ee7a3da0b9a473c8e70d66020c0438a110cc219744988a670dca3b9c173834713ae515c37280850112021c320869d10de4b4c1dc83dd13653b9e37291ec94330ba4538944091cf3bb4773865f0cc22864a2085e11076209446788e69ddb021c041827105d21e3c92987950d660de434c86ec9dcf247c32e89392882178441d88251192233e13585f685cb0b9446749698a0e176a172c2e5068a243c32f895f12d25104772c5e110763b0641285f49d731fa426242e5919e3ae44b4865f05ca243c4af878f04ce20942fc4eb99d7220ec4128a7312bd3afe133895e85cb020c043865f121e257c13382e49d7351044af4eb18f1a0b9a74fc26728e13a6e19482a09d3300c400f827c8e5f1cbc001801126253a461c6829e9d0f092414f4e79a87e1b42738c0c70895397ea5886549cab1a24a0d86d69bef03d41364df58d560e8a6f9d3c7031d28c627f83330c9e19ea136d42304d9287e1239538908b04241af453787960bb492445358a6a3ca44228f2c8a6b14d429b478380761e0a50bc5f911b61a02505c12f2a9526a607f9418926f0bb497f48ad840e51b20e5c5ab0395221635692f70fb317bc01b47898c22555a17ac05904f60bd417c86f08f0703ac9ae476f825e16743d64727840a0e44a3f44d7ab0e0aa426b4427884e0fca392c65d0be2129c32945d18ba21c9454c826b15551c9613182671585174653e8a9104e229fa2aec2c9061d110e02980ae887b021408e81f5253d061635b85df03090d261b291f8830b48ac369411b8c02556202dc18500b6046c1a4806700d2110c23190512aca4114120845d08c241bc7bd9059063a0aa43c1843d0e25110e033806508ba01a474b8e8b08be3a547bd8e8f1fc2110c74c854d2aca3a2415288ea8887019c03281331fd106162b9806700b6061408d845d08861184ab1939f20e5155697186d68887016c22e8185273e564a21fc71300e110f69509573051d104e0e980b08623168425c430584821dba0efc5bd0bb1016e0c281df06221174034806500b64e7c772428b89b21bc202dc1df0ae6016a143c70b0dad016e02d81df030a0604188811b2afe1b6c2a180651be637d42b08a2114b611142ae85550da2294c36491be80b70d2408d818503be0c44209828b144211142ac855d0aaa143408d8349030a077c1888413051615844c08a5b0da221a43e3885f0f62150c529888501f607c4270811700b62934143843d08860c1410d94bb069656ca21ec98114b61b443578065063a0c943928df71e06183c8df42878692046c0c281df0622104c1458a0b110a060408b813300b60cec1828287115a51d48724287864206d41db89af07d2262c14388f2860b03ec0f8844307ee086a145c45d03020194014801b087215cc25d828b087a0c1478f8ebb1cca136421f80f90ba110fe08b8065087e17468028efa887f07c420c84e70112037c06d806500b60c74393843f0ab21f743c48f26860b11740c08029003615cc145843d087212ec08b80df01b6019402d85d11cc6395404484e708320c140f88e5d01f20c74393843f0ab21f747348789a806125a21ec06900ca3b7c2e88e588517006c22e8029087212ec08b806900ca010414587d91d690a2e00d845d005210e425d80df019a019402d828b0a5a3aea145c0410106045c0f880ed0516156a209c01b08ba00a421c8185099a4014209428b8e461c84958843f02a2031c21e828a8827077c20985731109104e26784bb08ba077c2098311030a060408d83490266036c03280250f123aec75b8e5509c203f449b81f903ea3afc74f859b1cf207ac0d64937808201940348eb5063a016c38482df2aca3aca3c4c4cf097611740ef8413062206140c08349022e046c06d806900ca016c01281f10f12399472c8e5d09c203ec18e87270886156410a8e690366568c441c59b03591e260f88349008203b47eb44138992104a3a9c3bb248d1c9e0f880f90f9d1c9603480651e020c74772443f8e8610fc97e450f856e1e24a774469870251f2221c7650ec24ac440f843f88820542182c45d273e060406f80cd0a5214b487285cb0cc2037406d80cd00ca00949f186f106ba0f5c18283cf0356568c45285591e61104e06f80cd08850c461888fc503bd0c4608d84610692077c0c2818108ba01a42098311087e4e7c8b0443f88ba55949cf80f308c200f408b845d00b655b4896807104821c4c38a8a1704d2133c43591c5087a02243804311aaca03cc230803d022e01a402d843f20024584188912c887f03cc23080691f1e3e0c15393070e2609a4950840f10d63f34222955b0df23f3a188c0830621104e22e8461007a045c034805b21a2104c7bc808301d65594863831184820c44983843d2921104e2099565218d104e03490d1007a016c1208a1709b2133c80290ed21ba022420c94910f050c4612082a7010603ac983871304d24a84a748151087e030c14741df8692045c08d813300d2077c23184610622104c8ae91a72ae2464c3c182a9063a1c4c13492a12aca44ac120828f081e473c8e54413869204cc0338065030e0d240998311234e173c22e811b03be045c48b85d10826046c2308349007a118c06e806922ca3f448e38ec1010610643c1871329d25594897441383f2) (ReplayFast.packedGroup 6 0xdfa85ecceb212230ca859c3652b561b42858c20f07fd42be36186faa1571bec332863aa14b1adc36950978472175a848c271210f0d941bc464587a2191283ec4292a8141dea2f86eca0eb1a8c2d05073935a0df2838c4f30ba541be28385d2a0db15040d485a0a0d709aca38506989e612ca831c6b32879418691685f6a0a31b942f093c8a09b14e425c50458d8a189a821d2e106f60d94656503d8122477c2a4841d027a00da098c13b026140ee4da8704a06f00cc25c50338d5e1ac4652502b8ac6370a500c05b1401270e02d89c293fb016c4fe5029864e0b52811c03100660b5407284b89fef03840718ff6a0430644a2250178322079a808c51f01cd403697d86d0a013087c0735007a4c64eda802c6e90d665422801c4ff06663fda800c6c90c4d3fde16a8035097139e635b8e79133d3fd6101812703593faead586d68f3f1e7c7f74fe990821c1442f925320661b4a7f0c5df2a313f7e2f088ce9fb31e6c1bc4fd784d62f5a7ead2e70da53f46011827c9f9f37cc0c64fcd804e037416a4fc586aa0c5a7e0d44524c64b7a7dac4450c093ebe313861f0c5248ea7d1c7a506f53e864b286d49f371a741bd4f93a4a60dea4a6c05b12993e2e1a594629f070c9c1af4f7ba4aa0dfa53ac6b114e93de6128832f05a93dd623b86270c593dce0fd823c94eb1b942f08a7498af1ba43728c569ec703dc9bc4f5580b2502a798c0ed27853c6607b95609e1b03bc9754f098106553275cc0f3042916de27185b682af07e40ab46ff81ee1bfa2aec65f0ab939ce0218e729d2307dcaa14e2d845a51ba70dc03f29b9385e19594d29c130104a0f4a6787a2511a43dc4eb10f521e6273887890ef018c43b4873807621ca520c2531d2124de02c89369433081c441455b8082156a505c32d241922561d5889494070414a7549ff820a4db2438c05f10e12166075885893ef081c505475386621d4a1a6c047069924e61039410923b0cbc8fa48e78b5a283245ac8b50106021c4968a4f1432296245ec41d096522d64968271149d1fae300826c8fcb06942d14645834a168435583ca8c7f021404394448987141419980e68393072476582a9221d072615282a71df102d617280b50c8a18fc04280890b5e1f940e4859113ed072631f88e7010a0224041880d10221f9c3af84c31d72141c48e85db041e08cc0e4464585ca22d437387eb05ca191405a47eb8cbe020c0438927147209c4a2c87ea8c8b18fc32248b585ca1acc95682e50fd7022404184c511cd1f9635987e5116a197c3f586ed10ea1e54a248f088fd718fc47387e5116a197c75c808901061b9c26287eb0f2a512478c48b5916a18fc45e89390dce27de3228a40927318fc47386b3010a022404186ed10aa1d7c3f381cd0986083c75c8507123a176a45ac63f11ce1acc0448083116a280c32f80850106021c37386e9148226e40d28e1705fa382245ac7e50c7e22d449c94490f2219144ff48b58fca239c3598089010627dca2488b5140721544f0c7e7098922d637386e913c2249c0d288b493ef18fc2d786b3010a02243c7878b0f2a209440386ed0b221a5c75c85bd124e28e413885f693c3021404480871c36192470b47e58c7e16bc042808913c2197c7b9878b100e16444e786458b7a3ae205ac2e5016a1914501863f11ce022404187e50fd61f9c3ca89f68fcb130c5338eb88c8b239c04480831ec63cc47aa865f0d66022404387e50fd61f9c43087951ee62154a248f0d0df6190c3228e2c9ee7020c043891905d2275a7b1c63f1d713d5631f88bd1d72239c0428089010624742e985d70a0e083c26194370399280e49a863f11ce12ec75c8a030c7e3ae447386b30112020c52086e710aa1f9c798c4c314cf141c48e85d2940702140448083010e280c28385d914ce190c3228f9903a6427a533ca030a0e1764118865f0dde020c04386fb0d4a1a841f5835d1e620f2c5338f9f0cfa3e4a798c08501120f1c32490bd0cfa429a501c65f010a02240418a030df63e0435286a10d960fec1f58f31078e19248ec8f67212642e485e860128c20414859801b143a13d452f4f3187f61bbc04180870cb60f2ca4d8a671f363e7c7cb84f30c0252c47c380350545299e32d865f03a617642799461004652c2501c65f010202140448083010e190c32286750ce645dc7cc909f28c204140ce801b01cd27fe3598a410dce215205ac2e50c7e02d475c49f793fe27dc32f89b893ff1acc374885493ef1acc42a86e9116b020c04389b305d2245205ac2e50c7e239c0428089010624742e985d70a0e083c08782270466130c3f5875f016a07260e688bc816b022404188e70a0e130c3f587950ebe12ec04280870cbe02d44fb8133039222d444682e984e20ba24fbc0850112020c2a4927323c2481c7b349e994ce24c248ec5610c7e239c04480830ade15c44ff89f70cbe247428684c30fca21844128f30923b280c4f4891d0d7209c4a804f318bea17e434882710da224ea4fbc089010627dc5368a270a1a1ae42618f310da127fe044808313fe29e428684c30dae3cc643087e494cf197c5334eb991ce0224041808714b2197c4968a4f04e20ba475c87929e5b15bc2e94f098b5e0214044880f0b223c2278cc5bd124d3c3635a86c30da624ea776c2330bb118fe47386b30112021c77694410c7e267c320866507f6))))) (q (q (q (ReplayFast.packedGroup 6 0x32649238dbe996f0d949b692c2925704cc2a44197829624ac1b1836d032e32746f48c3119d209c41bc87a510d222d635d86d2832f24ac3559399196e42cc9a585e112560db435883af116a53c45fa8c23032e306aa78c27126e54d2e0a58c9f269630ca9ccc561110d4db62b091f9a3f215229a5c92b06c65402859c92b0d560f4449a81a50b4a17140a081e9099e22f283bc5a91b4924ae9b6892b186209c40a58de922ca0fa46e186b919d241dc859902b0862361298fc6e50b524c7a8fcc13324c142f68fc85f6925742f49b685e12696306c35c93471689065e299892b0dca06cc0cb90dd1832158c2188c10a6974db413890bd0bc20fa49a591f08fb317b43ec50bd829645946e9936d0bc21b946e2853307d242f29b6cc9d2a9653c435886e522ca321464785330ac631b421891af26da06448fd9398aa97327465bd4f117ce321435c8cb6a9e3052c64f4ee58d623b929b9c8810bed45960d283d10a7224d437b94f09fd71ca428a4ee584e23faa440c827110118f6772863c894b129436b450f8636143a65bccb70f79437635d90dca17b1ac467593732179155635885548f7b1b44252d1ef2971052e1ee83e9094a052c6d18de3149e292c0d983af19ca1ef46e78c991b7e065e37285a906ca498429986c1032d1ef629c9538829712940a5873d87d233920a5c4a51ab630b46f1834722ca373c64c83650d661b945278a4b036636fc29986c107ee4eac3df87bd04c209bc3d3879d10ae0e1c1bd85e702961cf2a69d167210d45962528d5b29a63262252d54b094a357c2528c31068e327413883e9275633a265bc27122c912961ee84a507d232dc2f086e50d622f9c6118bf518360d9429986c10d3e20845394cb7996e0d1c93c8a72996f178437286b1196e35446a38c610a661b04ab1c27106ca1a7c41094b8aac32eac2d48bbea6e71b041b29372aab714048575559904a51c28cfc26b233d43ae13890ea90870d943608842aaaf09c4a60554d83220792aa5c8950d4654e2aa3c5df10ad550e1a58680aa8321043df8920aa7305042bc85488c7b178431e550b84d6542aa78d4f1235554d61318bcea1c71b94871552f8f2a20aa773c3471dcd5246a488688aa17421c4d694b8aa131b9c3728c28a9a7551436183d1034a534c35583630b4a13440f381e9041e04cca7183f8aa0309c4a7bd58d297153be3829253104a53ae1bc94e98d3a17da998d3310d11539e1a391dd29220fda46dc8db0d1152c637386e51bad1296a5886c3034a14e449a95270b4a10dc2d784a513024de4a6954e3a8ee0deaa6fc5e50d7e199ca6ec2890c0d534e1e891ab079614e4a79501189fa172228bc5172021478e8f1863aa8030694a005279904a49e2a67c26b29830d94ac754b187a2198c378549b884a116a343c3450d0d524638687c2a91f16bc857548d8a0a1722a43d41b0d1151fe1a38345172112d627e84b4a8bf13cc25a4685868e1a12a2cc8070b1d515e1a58b42a8a7014c0f45451868e1a02a23c18128a521264168848a88b50fc603834b168950fe1a38345172550f627e84b2a86f21944198606a15716bc855542386ca49820cbc6b30dce1c149299087008a0d9443a880f069217a400cc6e723fa210c8f481f70bce04640cb92a50031507e37386e51ba1506634c8378a82b0d1c38542e3868a0b8aa08c3650d760e12a05c34307ed4ffe045809101960364a8553ef811a00b48d553cf8af2457a9e4c14124cb4994a7c81e8a78b12d4924c4fd24914f0e2f286670c794ebe37386e5192930fe35d86b9187d4e666478c7923d232729c7c1ff03c94e161a39278a6f30dcc1ba8036a6eb08a40f580ff030d49863599260a6db05041e881e92356499401080b2a6c71b9c3728ddea6bb1b9c3728ce0a6af21a4a284feb8dae21847f586990e094d561a383f685a30c9c168534b8d721aec668531f90de201c8f4530d8282437a982c50d09814bee13183788c47188c30f92eb8a0648ea6c8c5a91b214b9e66d85a919954b3e1319086a5871aec83152b98f7e0ffa956c6b70d7633ca94fd5a111b64772945c6c91109382e04a8e0aa4f709c4917524989fe42ba923c6b920c53e4e7c9868f0d3254ba916d1f110be1a74ad4522b84e252ecad091f98d2a56328fac04f015d3f5e7eb9086a0ef1acc6e88c311bc6369467486e704e216a483b47598d661d643af9253239f1bb434c837aa39726b4a3851c984e209ac5a251c79ba616a46d351c58d9a46fe2f786aca37709c41358b4ca363374c2d58b28a35f31e42d48c8ea33b1a9c351919ca3570f2c19882d0a34b2b042d58c8e9f271abc7c951a19b4616a46e7519f84e22d0a8cec2990c4d45fe357943ca2f320942fb5175a3de1b428b9c133039d45be939841d22d7015c21c4f93a0c61c1434a8f92a2cf098c5e4516584ce2d727f2cfe506fd1f163ae87c4a2b72ca42d68da6a25f15848978feea28315dc2a4512f826649ca6a1cd430b5a2bca896c5ad151d447e6d185ad164944763668884a23331e42d68ac0a21f31ec2d68ac2a1df0d0c90250ed86da1b1c35650eba4a6421a385c70b0da543a619d90b0a1cb09ac9d54b3b84e209ac59d50e3a45a29ca86fc22b03d5436e3d290daa1bb0d94ae650db8d2a0de27cdcf9b0c75435608080aea1a7083c1fc50cf8bbe1adc8f850c786ca1afc34f50c5935a) (ReplayFast.packedGroup 6 0x1b42af6c4af0b3d57a602c8f9ca4b7496c2c755df8b12423a6fbc31d1bed4ace0fd808d021e4acaaeac1fb03554c5e02e9316ab1b095414f5579811e022c18688caa9ff07e42a795b4a66f042c032820d266d524608385daa91f023c19780e6a90f139c20c8446a89f11b49dd538d823207bc0cc538385a60b3c12c8652a6e3049c50c5369880a1bc29a3c1f9271946f64f887bea28309ac2fc4a5b84d6563a52bc5eb26252936249865293cf016c4f34a218c9e12ca4f8c7b1135d27460a09140935f0d9c1da48f38dd20d9c34f48c7918e23ca4c5c55910d525661b58384918f25644638a5b149a09ac4e88a570bc252e49a3882b0d761e944c592df07d226ba4e8ca210cde2742463c05b13e22564510806b00ce006c01389810c52293413e826b208e231c8944a538676097415295949443294c4ac8a4d0bbe09ac467882b0f4a4b7c4d783e9210e262a4e8d37113a2288452986b70da621743d383df131646f41c2836b07ba26ba989c65f289d2886034806b149a274480083df0bba262c35d931293a301a403589d1200217ac52b8a4d0c42016c4f8862914b628848cdc6b92a2127464e8834b019a03741af8a5323364da4316537194b64da6a478980a33701ac034919b231e18048a15313a68e256278cc4e11e31400e32790028abb0f3c2ae4e7381de39ca704c0ed1c1140ce3599032a3cb1b1c8f243498d660d22956c6e526d11e6602f8798a4d707bc935524f86424e0a064c05f019133ce02f957899af07c4ada486b9e32118491a886b002a0014989404b809649ba662c6b1108132ee35894fe86a70d541a980e6995f16a438249a7a49e039c3d680a5134d311e413898e97f317b491d49b78d864dc24ccc9b7133217045bcc5730bad266ea4386d29333266465d8b792bbe141c1a5949107ed266666b8cf316f20eac67b92ad198a311caef899b13321ae42b186d110be1e743d883dd2bae101c65781052b1a4b7c5fc93b704ba0ac418652adabbe266c4cc85232bad33ceaef89b7133626649568cf3198a15f428d95e899e715cc4478cf719ae158c22e89b7255a577c4cd89992baa33cc22295ed08b218c48e055ed936e57ae2e085d6abab1b24af485c12ba957a61f195d702163f3a956c88f19ee4ab442688610da61ae466b52ad9976577c28392ad0d11577e4db87f895b3170c2ec49b793362664aef8ad90df607fc19c89b72bcf043c96e49b7936e33dc56c935d8ae2174a956c34b16f126deaef8ad903fe1bec19c82391976083c4cd8999046e039c27c86770ba615844db4ce18b56210256ccad9047232ea56cc5bd19c24d741168ad90b56083c62386b3261126de95689b6abcb08ecaeb55df8d8633dc36495df19e5578e09995e18ae61522aefc18519dd25964b286d2abb70cb4a6555d787c60f8407350978ae6425aaeac4f90df53f160518fc4ab9f195448e8626ab9b023404885a4ab9703fc05955c98e9e1c52ae3c3d5046607aaae1c5390a7a1eb2ae0c1fb0f5956fe0ff81e2ab7b050411685730bae078c4fb8548ab6f2d6c24a8b56a8ef05044a3516d84c651da883c2d907ed440e046808f079542168b4908522053e7604895b69f0b3e148b68fa905ba444a7c2cf8505b20b7c7ce4f859f0a0b6c883545983465162addc327065a1952adcc2050f5950be018942eab6f107401b55b5822e0542ad9c33105a9561eac38beeab5f18dc15c55ad885212c2785cf0b23020aa48a655ab866a0a72ad3c5592b5d51dea05947725bd56762a081a32b3a568ea1e85a4ab3b167c2d084b3034648c2acbc19f0b4155ae366957f0d5955a601e80729d8f55ac763956921e5564e13182acab1b098c96f558b82561ab2ac3cc59056a32a2abfc36f2afd4cf6029933caaef082c0c6556baaee55aaabfc371006d149e27b8526aaf7016c471503980c240e2abbc2ab054a3b62ab9cf0f230a55c61549150827b477c01b813d0a91087e0f581e9043e1eb2ab6c22d0ba955ae89b95691de9559e1bb92f68e5f018c39755658246049435655638b021b72804c2292011552e2869462aa5f2f341448de6a9e3028c0f354699176039c0519528a8b315042d053ef8cbe48029ccc65f247d4db629f84b2a35709c47f2449f89b650a424f9224925714c449551a9a1ea0de28b2c3ff041e176a3c1c2df0f0527f68c091a90cfa46ca48dcc3b04e2329a269c3d10de2198c9b684d30d56221a269c3ed07d60fa400c83d10de24fbc9cc80272356134c0e885490a6210c448d44d389a6176a48dc94d00b627f44bc89e712361b948b2539982964e162e985db0b8222ea9b6c57300314d2e2f0863aa58716a496152478d721c2a8fcc5bd14593ed63338fb4a2cb1b0465b50b3a8b221ba81ed52f05d5292e3628a4a996f17843589562949715ec93f49738af625ca28cc57f28d109869499470832f147499f414b8a42146407340198296065c6f28a4d003209842b0873d1b4616a46e78539034a459493985a506e6051481e473d9b7e158c9234261832e36fc0a58de50d7230b4368886107ba4e146ad4019a16615840cb8de30dca0064355836323f2326200cc19722ca373c8598de3185a052c6f283af19321cf435786e50dda1e9443788070e0a293c52581b30d760d9465b926106f214c4130826f1b7e00642b18da3248f10c46c150b3832e378c372814b1bca)) (q (ReplayFast.packedGroup 6 0x4882a44d2f729115ce67a083931e655cde33e97358df23d3ab98c39d1e754a6e94d821aac770c6418d831d063e3cf479d963b1e9d5c4618e84e100c603f428284ff1e963d1404497111e6e07cc96092bf2e625cce22f96fcae63521c2ac854d1e665c4e0b68f48ae23022427080632e2a5c4c95f92c103f25c42b97d7151e7e03f4155803f00ea1c4c3e5972b1e9e141427f8f4b1e8a521c2ac854d1e665cb60b48f48ae5719f479f5729880e3d02b93c15b1e655c96b9280212e4601fab92c0d32e425c8e23e8f4cae4300d491d571fa476034c03f533789da4cdc7a5571d8cfa3d3ab8dc67d1e8d5c4ea4397110aa25c4ab8cc0f700e95c5e0be8f40ae2b118422f8e4f2e2705fc7a4571182ca3ccab87c3931e815c36197970b871e3d02b84cf79078e4a8c79a570788323d0cb82c4732d9555be06983312add0f0604383c0ade33cf4a3e8f34a47b01640f681f303e207bc7a58f331e6a13dc2e58067011a049c2e494810dee16641cc92292de110fe149923d2542000c21f5703a56e3d32b80c2a505523d3479c8e4f0cfa4adc7a356ff8c0213bc95f87730892005c08d56fd9e925bee0c18f40adf303f419282a908c21faab0dc4c92c350b6615282d910a14cde27384e11e8a3d1c04893369157000c00788aaadef18447a656f59e8205ac0b78e4f08c63d22b79c1671e6e07bca408f34ade34bdc01b56ef82d63d02b76ca63135d5bae1dd83d724995476307951cadd311c43c456e787ae028c0f556e5828251b2b71c549110e51b2b70c6e50dce1ba468e56df83e215440aa52f581d64bd25d3cba704d631cab6ec50308b55b6e3e78cf32db3005422356d7a24245441538f0eadab081492156d3844a175ab68c12d03555b3e5a98b3b17295b3608496cb809a01fa92cc6d524b2476a8f1c49523c61632aaac57522bd41e632f8902a0a31ac48284fed8122023caaa4fe387a60f344454a37946e3f8a7b7cf6f20f206ec7f656c98a66163ab63c08f011a0db492156c58116023c761cec32d8a395c16c8e5cad8b0b6c16e8ec4ad87035c06a888b07e55b060db8214ad7f07d408e855910ee1f4491a8150a65f21dc9978e909d87396c76182df1dd1187636485eb0c395af61af830cad7700d401983768c771b943598533092a210c41d863aa55f1b942d68840a37f1b248df4fa394e6544441586951f453f3618a83171f9a4abab5cc6b922e95ade2d296110b3d45d68ba8a729a2f0f3c178832b079608140734ae39a2e16ac5714af395e616ac6a856b5894216ec2cf56b38b5a2b8a83bd0771ba15ac616483cf0aba0c5408180b0ad5f0f2435656ad8dca45faad4c4a30ca547be8f79470a9d3208ca7495a8ad57166c90e56a9822e054a148c241054e0a42521c6bb148547265ae8c9904ce2f9a8b3d1c922ce30b2414c4c7105217e2b53c69d06f150663e587faa45f17e441587a5283248bab52d333290d58c626581052c615a8e97190a4ad4308cc2eb5293a52617d2b4fc2412d3b0c74147569b89aa50aa4b2c6bb12c95a6611b85daad2f0d9cb4ac2b507715a4e32f85eb0ca9537635f94dcad231df4ac9568f8bd65a36337865486931b942f08348ad1710a42cb84b8ad13219436948ad8b4a22b42cf43978d5a189c12a8396ad0f0b14921461d8cde1872891cecd08c6448a9cac02127290e5e19a839705355a1619a838f2a915a0e13590bcad03143434455db8a0a576ab3fc66f215d59f646d85f8acf712a43f256798d9219bc30f511daafe4472433d67910ce3b4ab3cd67905520a9c88b5679a1fe0aac8a1567780ba017c0318e92aceb017407a831b0e6159ce37781e6ace30924a1341318a720db40d48130acdf4ce48575361822e07c49b055cb808e572ab36c2f306b154ae299952a8bc70b7c077801700121dc4390876d012e39cc13a85ad0bc65462b35c121024a1682b34c08f0666579a3f5c4ef0fd5599e0758074accb0ccc16a56638d7e0a244ac566189ea1162b2fd121230a0a948a8565d8ba6043c2eb565b97a62d941388b4cacb3098c1338ca4acaf595c622826317ed595e135826717b158b601f962cacab00fc039439585420a741ca8254a0b34164747846320a9594e0178438aca300ec04b564f80ae58aab26c11d02a1592e9149426ac9304740cc564787aa079ab22d4f3059d590e27e859b2a9d590610283c7280d58fe2c185b4ac7b13f4aa7563b84a2184c14e56398b0606b2b1bd4f3249958d63678632ac67106c21c563189e614a2b17c60d0d5958b61558070ac57559c21c56298aa2159ab13c46d08a5589620c84e7089153f6a7e92e0ac4700ec0394cbd8d761ae465e5621819e038c294561f8ae6063c2eb81870a920e94b0ec20b2a6d586e27988bcac33083c3fc56178356583600f960cac2b00cc00f865d0871584e1b583b4ac23081c0d5560f810e02147af560d806610e2ab3c0350066559ab05c08706360b643cb5609a412176ab03c65f0de1581607d8214865f0944197829aac0713ec211845aac0350d422495ff8022005c94755fd88be1452afdc5a50b4257e620e943c8713017c0308388abef12a42d255f58b7a168292ac337054141c62dd90710b3d48b692a81caa17b48b434890bca45b48b436950dd8d66437213fc05904fd57ce35385a10b4a10aca1e55f189fa12c2af7c5b303321d3c40a4a2b9456) (q (ReplayFast.packedGroup 6 0x59b626e81150062140c28284ff1e863d2c7a285891d221064b365763893a1064bb15755aeaa3d2c2769763adba3d0abaad6dd1e865d542738f44aeab19ecb99c64b0de71bcc356570f804a00ac03780e90412039c27c8f46a75b13bc27597628a2f00cc012802b00de137427284ef09663d1c7a185172759262eb87898aacdb12741d79754a653507432f966d07b60b3a4c5c03105350dc61b8831900620a6cb8583708eab1184b998e4e86e302f418c81150066007c012802b00de3cec192831d06423d3c79f8f3d2f0e5d4c7278371075e4de41e383bb1e6a1d5429b8f390df219ec7a5898b0a8212e47a293072b923a424c5d51d1e991d5679d83251e9e5d9479d83211e7a0c947a7864f1e8a18d41b883c71e6a0ebc18e8f3f00de00ac18c97872ea6393c0128e171e6e031c08a80330b123a443a887550e2e1f8424e800908323d0c975845d10a10dc679d831d1e7e01bc01583192f0e5d4c72780251c2e3cdc07393291e8e0c8479e83251e9e031c05e803300620b54926835507e60dc437c864d0cde3d2c09596dd1e66262c7a157879e760c947a784ff1e8a14147a583211e7a031c0618319022a00c433982d5075e0f1c79a85891d221d5440e85b4a6530c947a7806f09f24ca2326c6f50c9a1ab2bc2c6fb0d42194ab79c3912de55e0e0fc81f31e665d1c79b5781806a115cbbcc4711e995dde23b93aca33b0dbc8ce91c4ae63017c03097311e655dce27284ef09d63d1c7a18f45012221b2b86d4ed2ee558b63089602ac4348247a3867d1e7e50347a652dd865a4b72a66c2a52e063ce2428c0f300e50c9eb8b8e4f1e760c9c1538f411e72533418182ff85fe1bc2193c6651e7617ec7a0920d299a0c9c16b96931e7a214431b961b1e8956be19195aea92f1804b9a4cf399e6111a037c06f1e994e9e30893e880df01bc7a180e307fb106c9d3420981ee03ecb16406fae1a01bc2ac977880df01bc7a381ff1e6e138407d886b1c9e5bf42a8806f1e8e117c1fe874b100a159a037cf4d0412393cb8b8f3700de3cecb108f3f063a03e4a4b5621891a033c070835b27d61d14b1054978412393c246820d1e965df4a4b80852eed5df6276977d1e85525e1048e4f00de3cec03081ed0e6248d4b778f332ef25e041029496af03082472781ed02a2153cb7e42099e9a120410484531e855df627884e91e9e5e047a24209840a3cd404281ff1e6e03cc1068f4b04123ccca4b806f1e7607b407084ed0ab2103c81c95a7246a3cfc19087191e7a4c1cbbe8f38af03108c3c4577d85da5012bb3d4f305a95d5e3898078a7a30b5425c83af27a15c96b018f44adf703e407a962d9e6e5c5c72743fd83da0824102820d1e66525c1fe8f4a90fb03d4b16406f841201bcb7d972480df21f40378f3290fb07fc79b406f9c9e01bc079887d1e9e5d5c1248f39007e01c4389826903da0814bb3949702a121f6727887d007e5dd6bba8f3890fb01bc079887d25325dde1028f34ae4b5c5c0c4838f041a01bc070829b019e0084b928f4304123ccc03f8f4103063d242a89717176a5ddc2ea406faefa01babbfc74b0faa112abbec0cf241e3d32037c0e100de5deeb8582a080df01bcb86c2091e6501be7a686131e9e18647a184ef1c9e5c340379779841a3d2ab86ce4f019e038414d82491e720aac79f835f1c9e3d0415584071e7d01be7a185591e9e17ec0f6838102aa1d2c3ea9779089a01bc00880150f320c8cb86575781c25d5c14e447588ea489abbcc55908954c56245931490fb0e041978f3d0646021c070829b04923ce401082a103da033c7a0887d00fe5c940c1845d1e863d2427785512db603ec7a39777891a3d3243ece4f10fa3d3427786191e855dd6124948aaee758b479c577187020a6abb7c0f7262d186e30c8f4c8293094479e808704923ce4799861b066a15647a5820d047e17ecbb38f4f09de5dbcbb88f4502923d1ca5681111e6e3cfc155887caee3034c12882530bde00d48df968b8b2e397cb45576f9e723ccc2a88f490ab23d2c11f802d004e039c27b84fd1e8e3d140a496fb1c9d052620c8063007e4c6c37f87cd02921c02bb3d757006a5b74bb38f428c37094479e82491e7200d4016802706463d3cbb092211e9615647a1861b2db95d861918f4f06363cfcbab9760aedb08240ad570dae1a3cf2bb5c32f1e795da62a8814f1e9207c40c08f368e8f04349a2400f801a003c3a357678ab25d9637c8f4aab170e740ad81292b154a5e94b8074aec304447a397650212393c0888f47021a3cdcbb08f3b01a25da47a1976705395da60868f370212393c0f8808700ba04447a380e908c221ac2ac96551e961c4c40f83232e695d9e01a80d308b55d9626f84e12ec73d14b018f42aec3021c19082a72dee21f2bafd7351e955d762ac9726aeb707e40f98f331e6e0594b978e4eaeb35c2c8ec97578c263d32baac63505a95d4e032810901cd5d461c0839d25463ccaba7c06d2e815d3679e974b85da0d62ba4c46108c63d1c2e58f48ae775cecba197412e8f059c7a056f789c2137c2728f431e8a3d3cb7b9602ae8705bc7a05329863a0c8479f93291e795ceeb9d8f4707320e84ba18f4309de4cdcba2c3391e9d5d0e2128478ae77019c26f973b1e895d061c8818eae7f4eb4b9ec4771e995cee26e809109c2138c2728f431e963d3c211923b00fa) (ReplayFast.packedGroup 6 0x3d0c1938f33022a0094015806f01d208240738f4709ee13cc7a581571e89155e27b85cb0b9114de01883350a2f5c2c14d445b864e3ccc04281f5022a0dc43cc43578bfa393c22d85fb0aae0e041938f3306e200cc012802b0c063cec7a08357017607e40f881f51e963cdc79a8501081251f470b8f3d1e7e091c154828f25421c4c28b4357864e3ccc2ab86031e763d042fe8e4f06ae116c2fd838100be0dc4019801f004a00ac037861b0c723cfc43684071e8e0fcc10486c926f21bfc1538f4d1e72182c30886ad1e9e04bc79a80850e66206c336863506b20f3c29b46ff806600ac2ab837108b617ec1ab85fd1c9e186c1c0806f1e8218e479f840710da3d1c10483c11e7a51f479a8085251e1cac120845d1e7255bc91d46398bfa393c1ab845b0bf60dc401996fb055218e4281923b08ba22ac39546399e9a3d3c019867d2eee3d1a30dc32b06623cfc79e96fb05520f02301c61b08b517f6b918033003e5c7a1abc3572dee3d1a1abc03309ba0d5a2d8c02500564ce222dc03308b60c9c7998371022a137428084fb09ea3d2c7a28f4703f2022410487cf064e3ccc2808f4b0066153c22b846f1e91155e2ab85011e960c9c79984dd03f213d47a38209022a0dc427d8f4501121e622abc0332ef248ea2a9c073000e0a52146c075000e0a321abd73d24750c9e1939745064e0d5c1958f3e86af0d5c79d8031025204ac7a68f4107260a7c30b962e86af5c041ab4305adf618041828f390cfa5c0c7a3451780f2117491d435780660d5c27284ef1e8e5cfc7a14357adf60d5cb108e4e86af0d5c03081271e6a02141b892c1064e039401985171e865bd4b7f451788b648ec2fd845d0e550d5e19380e501a2049c79a812b02520dc40198025005602ec0fb81ef1e963cdc91097171c2e0cd47a78e4f1e7e3cec15485b11e861facb7c845d2e9214b47a3432780560094037832701ce0d5c79b94ad0aa63d3c3a3972a86af155c7a185fd1e8a154c7a7898b00660d5c27293ad0a2e3d1c2f597772cf10d5e0938f3503de180c2fe8f450aa63d3c1ab802b004a01bc19380e701d2262c79d8061010a0dc408a803300621cc439992a510360f043368f3d0c6a4f42301c5571e8617f47a285fb2c05155e2a98f4f06ae00ac012806f064e039c074898b1e76049c79a83710c0213bc2ab45fd8aa63d3c1ab802b004a01bc19380e701d2262c79d81271e6a0dc427585fd1e8618042abc6031e6e07bc2ab460381d25c5ca5697150fd6393a2fec327025604a401985b188b61b24356860b1e99155eb7a96008aa70d5c015802500de0c9c07380e913163cec03081271e6a0214095812906e2045401980310dea1be43568f4b03ee0ec47a284e90b121cc439a92a50fc23a441d7855305aa3cf41e085fb0cf5154e31a85eb2ec50d5e193812b025200cc7a683571e8611c4919435780560094037832701ce03a44c58f3b00c2049c79a808506e2045401983571e9e1804b8084ef1e7e5d4c70b81111c9e3cdc7a381ef1e821cc439986ff27ae4a9440d8f45075e066c2c1866d0c6a12e21abc3271e9a0d5c79e812902565474326867a86af00cc093812902560c9c015802500de039c4c58f3b1e9a5474baa80e900c23cd40428371022a1bd435686f91e9607dc3988735254a20643f083571e8a0ec6325831086af07dc7028e0708321624748849d092e06641d886390b5a155c2dc432793163cec03081271e6a02140948371022a00ac7028e0701a61374193966d1e7a4cac2d88f4306ae3d3c9ac850509fe3d1c7a58f4503ee16243aa84190e624b0439a92a5257e1f8474881992e26521c24b83b10bfa180c2a94357ae023cfc7a093d7080e490c1ab45b1a656262c79d83272cda3cf412384dd01a601840938f35010a0dc408a850109f6140c7a58f451e9e07dc2c486370e6a16c43f083af10f65c1c72782a91e824f5c79f532b93163cec193966d1e7a049c79a812b26563d0c28084fb0a063d2c2d38f451e9e07dc2c486372f0e2f12995d3f91e8e262c79d83272cda3cf412384dd00c2049c79a808506e204547028e072de63d3c28284ff1e963d140fb85890eaa106439892c10e6a4a3c95292bf0fc217f43018e910332521c24b83b10aa7154c99556f3848e13740938f3506e2046c300877907821f540fb97131e96106427e8f44a7f30c9cb368f3d09ba034c4c58f3b024e3cd41b8802b09ea4d6427b8f431e9e3d2c30081f707810c9e4c58f3b024e3cd409582092e1e3d1c7a784f509ee13cc7a18f4b0b4e3d14300858927f25bcc72780f501e63cfc79b81691e9215341938db8ade73cd41048f4709e63d1427b8f4b0b1213d47a797171e6e03e479f96f3281a1882b79cf3b04123d1c27a8f430c022f0a9fcd7011e7e4fe47a0566dacda5bcc7a0566d89ba034c4c58f3b00c2049c79a808506e21cc439992c10e6a4a9494892bf0fc259b47a7978909f613cc7a18f470c025c4c00b811b2e023cfcb94835eae271374224885b08be5c4c7275789824e3cd4042837109ba262c79d80610e624a9439a87e12cda3d3c96092bf022a00c47a2978705aa0ebc7488f4b0a023d0c30084192dea1122bc3cf451e9e1374042837100c21cd43f092c1257e18d4bc385891e96140427b8f431e8e180420c84490a1a1262bc3c4dd0066007c24e849b083212ec7a197790871)))) (q (q (ReplayFast.packedGroup 6 0x1c4c3c085371e760cdc22a460b821e13e498a45b9ae2e393c27c80790b63118c9d38f428a6f01bc9508ed50bf60ce4204867b0c6a493a28bd7171c9e043c27c806f011e0cccb34934500d6016c7998f430a6e3d242a880792666145a29bc48b11ad145ea438f4508b7193cb0d445580de01a4309948f29da19ec79e8f390c6a520a1e0c41b2dd10d6e7a684f902220cb424085291e8204449f593e30cc20d6a1cfc54d2e590e760c08f4086af0ca428b4327866a0d5c79e83271e860dc630c978105390d5e19a826909d61994249825106ae3cfc19794fb07020e7499497091e650d5e128808f066a0224007833b2df60d5ca7691d9073a5cc4799881f03ea3cd4a6b83c728f65bac16a865f062d0d5e19a80690f96022403785fb0c32183430b8f4300c6106440f84492b163ccc43b81f11e963cdcb8a92371e8d0c9e19a87db0f0213ac31b832729063ce41ab94ec864f13ac3e4863710f2160c3ed8f3f064e0d5e2fd866c864f18dc19a82690f02003c0378e9b053a08fc15e83af0f5a5d4479a43058f5a3cd2142c1f329c1055e2768f4308ee5df208dc11125b90096007802d003a00bc0488f451e9a139c7a1861108ee1152007c03306ae3d0c08d8f35025a04bc00784dd09de13b42738f4f1e963d142cd97330971003e0128f4f001e5d92012c00f1e960c140ab828502363cd41ab8f43064e3ccc1b88115004a00ac037839f1e7e4d247a383c11e6e07c44358e4f2ea613f47a280890f9d0f061828639073f0d5c7a185371e7618040078f4b060a055c14283271e660dc4012802b2e02066c0f88f372e2e48dc72796f91e8d0c1614285371e760d5c7a1830506723d3c300832b06623cfc79e97010cfa3b547a387790faa53949038f44860b5d1408d8f35001e3d2c2cd8f450b060a1429b8f3b06ae3d0c30093270c6e0cc479e4285801e3d2c14282092df63d1c2d88f3e850b0d5c7a183271e6615447a485371e76003c7a5811b1e6a0454012802b050a07c40a68f372e2e173437c8e4f05463d3c7a2860108320c1491b8f4710b61f4491a97691e810c162e680d101ca48741f081a31ee50a1629b8f3b06ae3d0c142832b06620ce479f8f3d1e9e021c12386012e02557a142c28508b60e7c7a74285864e3ccc29b8f3b0b723d041c083571e8615447a4800f1e96046c79a805f06e201bc97e92c7292e0f0414283051e7e101ca3e83f31e7a0ebc15b82d706b10c161548304878314dc79d811b1e6a0c9c799805f06e200c41e0928f1e7a09041e3947b28fa3ce4a6282d707ea1e5c79f45b9801e3d2cb9a83271e660dc408a8799073f0d5c7a185371e761804332800f1e96046c79a8033010e02241fd8f3d1e8a13f42cd84b90ca24002151c4fd2d55055e012802b00de03a410480e709ee3d1a007c031001e3cec19a9771001e3cec19a83271e6607e41ab8f430ab2046c79a812f025a0dc408a8031268e1d2c3ea815725ae021c04480111e7a3d1422683c70bf63de41518651073e1ab20abc03102ae17ec14e400f8dfe16e479f83571e86182c7a7860106560c9c79981f90ab20dc408a8157001e4b5a37fc6ff1e6e16e479f83571e860cac08d8f35064e3ccc1b8811507023d04203947d1e7a021c39580f3108a393a395c1f90ab21f3a37fc5b91e7e0cac2dc86399e7e48347a0460b8b723cfc1938f3303f20d5c7a1855906e20454196970f0f9e116e08d8f35006600c404380891e7a116c7a245b9864e3ccc0fc83571e8615641b881152df6182c7a787cf0062021c0448f3d1e8a16e430dc64f2cc9182eb7d83271e6607e41ab8f430ab20dc42fec6012e02066a2dcc11b078e3cd222dc4ff0c9e0b540d484b8833750d4aff844c8237046c0cd43058306393a08dc11b1e9e0c9c799808506ae3d0c1b88025005601bc196970f060a039c0888f4709c2569cbb2430582363d3c1938f3303ea02141ab8f4300be0dc426e84ff0a0a13e439a8f451e963d1c3ea83048337046c7a783271e6607d404283571e86017c1b88f3f2df6116c39a87d5033613fc28284f91e8a3d2c7a38305883215643aa844683373cfcb7d83271e6607d41b8808500be116c39a881d25fa4b1c1828f410702066c08d8f4f0df23d2c2fe8f3d0a6e3cec12383571e860c9c799855902363d3c0fa8371006601bc2dc85830b123d1425c86350c860af41d7877507e517f61ab8f43064e3ccc08d8f4f1e7e1be47a585592df607d41b8808500be116c39a881d006616e42c185891e8a193c25c445b82363d3c1ab8f4309da5d92182cf3f033614dc79d83571e860c9c7998025005601bc18284dd09c24cdc07394ad1c9e218c79b43059e7e5bec22d419bae8a046e29b8f3b064e3ccc0fa808506ae3d0c1b8860109de046c0cd8f3f060a186c727419b8656046e1ab8f430a6e3cec30083271e660454012802b00de17f408d80e904125bec0738f471e7e13dc2798f411e963d14203937f265d046e1ab8f4309de14dc79d83271e6607d4042805f06e21ccc948819b1e7e5c04182811b1c9e180e00392a883370c9c79985371e763d041ab8f4309de07d41b8808500be1cd43ea873310364bf43a785fd0c020454019806f080e0fcc1d7866d033618d42c188451c9e0d7c9f580d31e8e12e498d8f448bfb0d5c7a184ef0a6e3cec30083271e6607d40428371022a0e043cc815786ae) (q (ReplayFast.packedGroup 6 0xa3c22e84450bf611647a142a380ea3ccc01280e90412393c043808501823cf479a84690eed0a4e06280751e66009407482091c9e043479b81f10eee3d041c0840704da021c04296f084db01d47998025021a3cdc0f881111e8e03a406982091c9e017440f871300f24e4c13640c580ea3ccc01280e901a60824727805d05520a9c79f8f4d1e7204440868f471e6e07c4062881f25821c4c95f8293001200143cc828910b60ff47a14293804a03a406982091c9e01cc232826d88c23d24a168f4282af092401280d10535051e2e682a2818b021c49b8f3c80eb5d0c007806f02b600941048075295a5d0203ac0c500ea3cfa062c2091c9e003c037815b004a0434ba740758412141c012833b2e8e044a012c0c51e86009403a85012f063d2a03ac025028e3d1c0628f4300d6122c03a8f3303ea07e479a8f4b011a4884b8e4075818a3d0c24580751e760c741048e4f0552003c037815b0702055c38992a1052617ec9c34157818a3d0c1048e4f091601d479d82a92df601e422e9396804b00940628f43091601d479d831d0412393c15496fb00ba106c0ab92c101123d1413685fb11560c1622e922684db03147a180892e49055e0628f4302ae48ec0a38f47018a3d0c24585032e39055e1048e4f091601d479d845d02ad051e0a3839d018a3d0c21f826c857b07c479b426d84da3d147a780c51e8613d4037806b073a0dc4a4e8f3d0c6e01d479d8247004a122c18e82091c9e0aa40078ed50ee24b1c3ee82bd075e14a425d849b0b060654182437184da3d140448371018a3d0c1ce843f8bf659821b8c025091601d479d831d0412393c15496fb00ba0dc21cec0c52e7a3d0a136c0c5033709b47a14025833600947a3419b83363d2c0628f4300d6139426f8f4f1e8a02449104025818a3d0c0128f4f09d63d14136d73d244d00960cd8f4b018a3d0c03580252441066e0628f4300d601bc27184f109d23d1c7a78f4506724ad2062c00f00de066c06285372e76056a0cdc00f00de17f41c09727087e0824727848b00ea3cec154831d03363d1c2dc96fb04da118c7a481f1073a3cda247c4f3091d17f603a8f3b03363d1c2dc82091c9e122c154831d087e5bec13684631e9211747918f39247a3cdc0b48f3303f248547a5443f80ea3cec0cd8f470b72122c18e82091c9e0aa4b7d800f00de14dc0ad8381087d16e630085b08a6f066c7a385370b63051c7a745378412393c24580751e763ccc0cd8f47063a0aa4b7d87eb09de17f422e84630ab23d247a5839f8b96484a1b8c603251d066e21d848b00ea3cec18e82091c9e0aa4b7d806f2df2066c23084e11e9e0dc479e808f0666039c0338f33073e21fc193437180ea3cec1048e4f09160aa4b7c8f4f0876066c19c8371073e3ccc9f2808d1e6a07dcbb2439f83f25d921b8c0751e76021c27082091c9e1184245831d05525bec193c05d103e5d5a0b7c5cf054501d619a806909160824727806f02de3d1c95a8f45064e3d0c03a82ab2ee90c9e0b78f4700d201bc27a80e7005e3d3430c847727e901d60b78f4700d2122c1048e4f00de0c9c7a584f7291e039c79e81471e9e18dc1b8845d00ea3ce4a768fed120d0dc627b82091c9e14b4ba488e4864f05bc7a3848b0412393c1938463028e3d247a7837103e607e479b81691e650dc618f841909ce0224b7d82091c9e0174007806f25824afc1b88877073e11321b8c31f2df60824727805d28661c4c2fd970c864f05bc7a3848b2df63d340a38f4f063e082472783272ead05be7a6848b02de184cb8e416f86e23d0c245833b00de5cac14e816f2115122e2458f3e8a2f1d14294448f89021cea245d729279511f6230971888ab0a4401f9296873f5ce4bae420984123d321adc31f258108261ad8f4f04123d0c19bc47d051b106c3c44209a81a3cfcb1d96ef1e660cdc7a397171e6e0824b7e84e103e2117c2a8828d00225b6a1add40d1e7e0cdcb8d428d88be0a3219bc04d24310a360f8855119e5066e7a18f3b051a3ce40cd971c851b0c74031820909ba034c007806f0cfa3d3c27f85051e8a3d2c04484190eaa0cdc399881f25824a4438992bf1e9a111cbae854d07023d24146848f1c9d0cde0f981f91e6e3cccb8b839f1c9e521c3ea871d00f1066e18e833b09fe3d142828f4b0eaa022410484dd2e22393c01f972f262e07cc79b416f86763d3c27f8f450a0a3d2c3aa84190112018c10484dd001e01bc12482511e723cf418d975b25824afc223975d0ab25ce20abc2a92df64d3a03ac03f063e5bec3f580751e761c4c034878100de0c7ca4187eb1e7a523c79d41479e9a3d040a381571e92122c9cf41579e9a18447a185fb02de042c727835b1e7e13e40cd8f3b055216c46fb81572ec9051e0b7810b1c9e0d6c79f8f4d09f23d0422a819b1e760aa419b92ab09022e8c318818707522d540a38b6b06ca0dec35f92ba866f11742d886310db63d220cdc0d10c265dea0b7c4f91e9a01bc28b835b1e7e0c747a683371e82115479b96fb09f214dc7a4848b0db614b431885cb0bf618447a58f4302ae07cc0cd855902de3cca29bcf4d06b63cfc19b920f1c9e13e42d8848109f201bc472957b0672039a19bc4f900de0cdc79d82a9299a393a22ac4f900de5c5c0878e4f08aa0aa428bcf3b066f0cdc309908a88ab182c7a4810f2df613e428b85b91e7a) (ReplayFast.packedGroup 6 0x12e032804a9ef31abc9ab4f738d8a3eba7a7c57328cd3d3600f959c90871acc4214f4b86de47127a4c10128553cf635786b3192d11b623693a08827040420942cd8b360b32799c05524dd3c8e07696c09dab07d4b264eb585b659426fac053083a133c21c4ca989e61cea651c3330c9e510a64ec5b510261d8264ac6a31be9322e19a82a098ff1abc42a8841104e217c36986910be9319600c86612a89131e2638c9c97db217c3d8961296c714e44434ac7a70e12424b3c1910b491f8e29c89d08a330a6412d44c796c61f8c2638ac712ce32a476a851918ca0d2c2de93af192a16ac1fb87bf198a328a3f1c9670d8632a2263c22d098e1bbc5f644c78fc608b437884c703ce1ccc79194950bb51f8e3f18ed50b7a170c4b38ca913ee1eb40908f4498e325a434447e387a23ccc263c96719521bc45b18f4918ca0d2c76a8c8b0b7a3254299822d0b5e3cf43308c7f1d6a31c4286868910961f8c40484c70b1e024c80b4f4992ce32a47a3c6c30a312fb6378920117da0f546328967195215c42ed850729cd3c8e4b38f229e8b15c42a44f43a3ca056a7a0c57123ca3cfea9b93c70a913cee1ea9472934f15cc443496b8b56064c85949679daa16f464a85c10b86259c4b58f3f17da3cec6328f410b5216ac63f8ac71946134c1f083d50466269a7a0ced519161ae42de93af11d13cfe76a85bd192a322c35c93af0d5e1b4c42f88411e7b16a42d58c7f24062b1a79dcc8b1e731ae4a0a4f37a9661b4a79ac1332a993cce2698ca29e4715c46544ed58ae6175c76a823918c93b562e985d72cba259c4b581491daa42bc6544ed592d6259cb2e85d70ba6052437d86b51faa3b520a4c4f902913b5686985d69d6f1ac47f04eb592ce25ac2bd85db0bae141c291851b0b7a4ebcaeb8b6319461ac47c58c64893f029c24f4eb38a7201649bd4e918b7a42ba3b8d65d0a52174a2f1c5db2412061a139c2712b1d04d6152824100c20b7c02180830ee2178c390876d0e024d44739827306d216b409a92609c9f171c10285a29c0f168c2cf94070d4e0f741f4947d0cb5381604a85ad23da0baa6fbc66f283a196c32f891c976717ac2f782d49747021c96d498ba67a176a49bd0c528e1241e1d4958091cb1974aa248d784d622ae35994ee90ff09c4a74487b82ae1a9cafb487984d62d0243bc1eb03c60f44ae1486b89c221aa436c1f10429206e1b391a88fc3184c92a47db8d92170433b86fa8f331adc968479781260b6c8424789884a48ea3bcc33527991dde276854d088e50642b347738f9a1c5422380bf00e51d5627494a48e67079c02781e48e57032c06a823c8dff1c1434b85f48ca304840d64639824207ec0d646318202185e02780b08c1b1a4c8bf46038cb20c5427f95508bfb16fcacb45b984d63f922d8c5f302ad14de29b85b11d6e0a9c86545b185560a9475a4537a1863acc15490c089e30f1c4fb449ba07a17da245c65f05920f3c18a44698d66481222cc69723e110fe15883b286af1ae46db86b906ae5a0c64143fd8b5a1bb21cec3d703c90dc62d6870486b750a426d43578d722eca176c09109fa5322166c20720210af610387ac854717ac31542938cc214a2147c36704e25a5c15a82e903760df213bc2e1243e0de2136c6670cfd09461a5840c8413197c1648658833700dc2f982cd02af12a49ef414986725342062c0f906b501d610295be80df132ca30802320d100e607d93e6804b014c7ce400f82060bc4a63400d89461974a0e4005801a0e040628f3b00ea3ccc0028025001e4a1c79c97612ed5003e104806f000a003c012400d841201bc0028025001a003e79f8113063e16c2006c0c51e76001403a8f33004a003479e97611e7209241ab400d818a3cec00680751e660824727806f004a03a4007825102923cd494c8039007e3ce417682768293535cb73947a818b3d0403a8f330412393c037802501d2031479c803f000a0c7479f840706423cf4006800f06b20bbc7a680c707024a6479a81eb29ad031e1d686db030d0316002831d1e7e101c190974c801b00141048e4f001a3cec18e8321054e3cfc79e8f391e82101cba5400d800a031c006406f800a00940868f3f06363cf418f8f4f063a5d6479d4005804a001403796f7295901be002820900de009408981491e8a03140cd414989d613a4baf406f800a03147a1802501a6034403781112ee63d1c7a784df1e8a108c9d28f4c818b13bc276975e800b031479d8005001b5c2c03a8f33004a03a406882091c9e0a6c15092891e720aac79f8f4d0222043430c8f471e6e3d0c0a4886a800b01d47998005057a001403a8f3303f23d2c0628f3b001a09b479f80252e6e52b2002c0c51e76003403a8f33004a03a41048e4f00ba4aa4002803f0f323ce41c08156801b01d4799802501d203441048e4f001e01bc04380850182000c0068f3d1e6a01c412883c729ae1c4ca3d8f7904d2197c0a796e726d24eca062c0751e660094074829307ea031438c82a30ece576479b40c5818a009407482091c9e01c41b88003051d0a8e2048f4085270a4c79f80c505460a3c01280751e6607c479b94ad03f25cdc7a54371804a01d479981f11e6e52b40fc8f4b01d2082472780792e2a11947a18f051e910a3e1498f3f018a01d4799802501d2034c1048e4f00ba207c96092a920721c4c3b9800700f2))) (q (ReplayFast.packedGroup 6 0x544448243a38746016c4bc894d00b6238c34f834b275609ac4fa45818dce32ba1d1c3a30b02036c1d68973118d142e1b292b487470e8c285858100ca019c06d8577030e04cc1d6928111120374066835f00d222cc452895d141e23e4ac283650b5a389493048898b02142c1d180db00ce01942bb818702660eb494088c1112222e4a6788889183231c2ed8507118217d4ae28697142a23fc4b185ad11ad230634f882b10461e944258fef0d120d2c466458181b6230428580db02e6060493984310b0222e450a8a6111fe28f42d686e711ae258a2c0c50b041e10c406e80cd06be01a42c087bf1046571445988a512ba283c47c95850b5a1acc71288408b030fe434f450b8a16160403380650282061c11688c691834a041d648a58d3e0d2c47c489787ae02b433083168f3f02ec03943a38746142e1d680da8747231c5258995127e234c34f9589132209ac0e5c5df24f217da06dc1cb12ea036c066806700ca15dc285818d028208f20e5c69f0f3e1abc4ba806700ca15f4285818d0266083c11681cb129e10c445283f9140e1efc3e385ad0f3a473a0e5c06500ce25d42be818d045a083c28581330d3e1e7c06d80690746224444b893f192a0fa4b7289432bea072c4a94897841e259434f43a38f3e1ae4032806712ea15f40c6822d0a1604cc34f820f00d2019c44b86cb07460fe41b194e2912f57744ba889711821abc79685bd130a1b4c37385ab25c5230644b89750a3a25ec2d684811c761f123cfc9752b02019c03285770a1606340a0820f12da486c46081330d3e56043cf899c91830504460896d0266036c0348067192a0fa4b7289bd2bea4b849168a44934307cc10a49758d3e016c0348067134232544e189f5118e083caf08133129a0fe43df879d12ea0dfa4e1c06700ca26040c649a19302016c4bc806700ca062c099958114021aecaee894c930315cc463497584d655ea46ec50713351a7e06e80cd0036009c46e835f04fa1a7c03480651d8d25262ef94368d3f237434f89e3138e1ae44ea9599297520b62d5950e8d3f271c4e1882d1302275452589db01ba03341af86bd134216f44e686e70a6625242ef86b1119e208434f90c706ce25d24d0c06900ca006c013827d2b32445476882a921f920b646e89d514a6276c2ef85af13be278c8578665129256644678821105620b43d294dd25be25d64ba83e91341294e4e189df2502278a4efc5af20de276ca2989df14a619947c0545380d601a48f8c5eb0cde4002529c9d511ba17844e3806900ce019435c91f11e6e0aac1528a530ab23a2a837c5af138641bc463856f0cca1bec35195d12bc141be2d788c713861adc36988650e1a15f4837867ea86b0aac7705433845e53c2a0cc05728a50a3e410882b25a61e543d2828ea3c314e48f043dba8260f6ca4053f98d5a0f24b2253f58b8a24025bbc6b70d762dda285c0650a15471619891c4a7cf0dac1b38c42a763442c36d9112a697537c424c8490d014726ab285451e65459e25f88589edf29cca32934a8093012403f4cf3a2ce472251bccf3146d3d6e31b917c99e73dbc0df81b51eb505562a893b102a90046b6d801119e53d9e04180891ecd4f962cb84fd2b594f8ebbf8150a7bb13bc225472989be12fc28a872901354f5e043808301123e628c6c5510a9e46328d9c5410a7e00da8c0d1b30cfa46029e8c6b911d14f2e5a6834717354ece02081bb294d4ec6277977ea68f4fac0729346a75f176c10085d2a3c716a42f2866723c505262eb81490ba54eb64118a72a74f082427f9312a74b08dc08953a1848e0c8415c539f8c6257249a753938cbe17cc1638654a65b0f3c164932c944313fc510538d81160c3449244c3811e130a95ec08525794d9e26f80fb050a4d9a9bfc205078a5b429bdc0f500ba0c7c27792a88a5b033c071852ca6b317c42f9911ca0a7017c03090529adf35bc2d68b00a6af05c40bf92728c8f1a9c32385a4a69f00f40798070a693021c18d92c0a68f04442964f97810e020c7cb477d8efa0aba8e5c26b239656929a2c50703bd4cde12e92dea66709ac40d532987ae4ca4597532f8f12189a994c3d715920f3c5758367152e09acad287a10f36209c969958f119e4ca4598532b832246f2994c3d715920f3c57583670bc210fc5995327858e17cc12d531b81de1f3a98ac6e70dd2314296ec6b12a1d4b6e9ee9662a5af1ac4871435b8dde0d6a95dc207035d498e7f792632c251ebe3d79612a1cb0d2c872460d8c1a25aa95ac6bb20c94aae57f8fe98b5635e23e2c6af1fd1072e3e281caa53319bca0e5297803a594a21fc66f087e5a4a8ded1bd07f106261d68188a51f13fc2585287841e4c22937c1ff2711496e045830ca49f1d94791521fa43e1d9291ed25b2c25487e9588ed4a43303ac9d8521383720fe283dc367206b09aca7b4863a13241ec846903510c63a928f6c2d506194766a90859ea38b1a943559766825304a4bb651a98a1a366288ec13b2a79434e0ac911c9e4707bc7914df78bd637da0a4c10f029131964728c64a19707c40aa50c58b5254aa860c0872ce9422e11c961e9e9b00c47a64fc587aa3f12842c4e72b6140f62f59678a073093c13f501781d6588a7f2c03b2ccd18c60da938c83bb0774318463983a218e27eac0832c1d06c610181b09f5f0414b4d4f759eea18ca17ac24b05e9) (q (ReplayFast.packedGroup 6 0x4aca5cfc01b2bb529ae00d900894c3006c7ce413d803604f20a5c01b0295297e00d957e94a7006ca344a4580364de251ec01b2515221600d8884944b006c52f4a158036532a507c01b2939281e00d94b69403006c70b49f580363d3a4f7c01b286122ee00d88ba93db006c91b49eb803648824f3c01b2671039e00d80e693c7006c8f34037803600da4efc01b23bd0e962de83a493b74a1c2ec49d58f564c4a4e6c92123ba083c9a249c78b7a28fa4e1c01b270926f6a2e88e509a526962de95f526da168a130c5df0d7a09824ced4070b45016e00d8eed0236016a189c3f705620cec189499598da5a0c5cf47718b7a169c3b886a320e1264600d87db2bad261613585df06ca431c7ec497b92f6304a4c0c57f045a176a4bdd16d174125e62f595ce92eb1974b46496d98da2e7ca858d8492c7197494c495da456303a4a9c6b91ae9253e33080ad0629253633290509287187481e920b1bed24fe35195ad27ca4f62484c5eb0cde196a482c1050a5123e6add92f891a71f941e395f68fcb197425486f90cad1b5651f967b0d4e055a345c0951c1d19b6425945082af12a40ab96410b45192e00d91b32bda00da322c5bd0d4e1a842cf864b0f750e963f295450c9219120cdc3d11c1904c600d84392bee06a40cd406591a6019433685392bc249cc2bc8561074a1bac6c38d83026201640298c6d09163b94608413191a6019433685392bc2549c1d2868b19821b2c1b681310f561ab2345c0650cda14e4af08d8324e615e46c385610dd61a2c47c86d491a7019433685392bc2234a47cc85f10c2208c37f40658cda0e94372806511c63614475c01b0d8615e429c952726b223ac35683c50b4923ae254916e91c71b0c2b885a68f57006c97840658cda019439dc5390b7a15ccb2e907113ba1cec2e940658cda14e446980650b4a006c336952711a64d641d285390f560f1435647ab8cda019437b89dc80cb19b4254806502f645ba2d3c01b0b7a3dc40a487ba80cb23ac37580650ac2169c7bc87c707ee0fe43d58e3903e603e41d283ed07d219b4471906d120227740ad947d244e384c7158e3311f20c6c27680108f5723ac3758f790f8e0fdc33683a50dca1be42de8e3d0cfa38d429287ab1b0923e671c89dd0ab2489c71945a780ca19b41d288f9126a38e46bb86e51b1e0e941f683e90cda2c1c2d38e130ab238cc9138e070cde4dda2d3d3c7290205a47088e19036a3872032c3a507da0fa43368e3700ca35dc47c85a71c7123e633685bd1b0d019647c866d0d321a3c03292728b4f153c2a68e131c665204a9b92270b4d23e671b83a507da0fa43368c6918da16f479f8e390a9e384a475c8e318b60e941f48cb10dca34ec33686990d1e23e4099837b0f361e9c1c2828311fe34f436189052cfe19bc2f590010b8a23ac3c44905996234e41448b8c91ff1a64347906491f319b429c88e32bc234d2475c8e3074a19b435583c52bea34d2424c66f14ad1eee2de86fa8f5712a432e865707761bc2340c65f28b519b63738d790dce19b43618d810d9235f40c28d7a8cdb1b9c3728d7f074a0fac33685c127b119b637388f91b0219b437386e51afe19bc6be866523ca1b9c4718d33197e2e7434b834b10925372336c01b0dce23e46c089ef215e170c07380e90dce0e941f48cbf1ae2238c69988eb0dce238c69989ed13d61b9434c868f07ee1f043e187ab0e1a0e1c1c286810d12053419284e50e6a2e743dd82890cd923e600d86e711c634cc3728d7f13de0e9434786d310d21f1c47c86650df6083407383f706760d1c607865f05924cb49898657014e17c4af848f98d1e1b9c4718d331e6e23ae1a58b9c91c70f741d248d38dca3612466c4a90cba28fc2d191ff0a8206aa1d2c6e9074a312a200c5bd0bad0e9646686e908020e9468448cd8dd23412200c6e70dd2340c375853908023e4c2b08d05118f16f4afa96d32dc5100637386e91a0604cc4a38d04874b006c37386e91a0616f44d28e910ae2052210ec01b0c8a28b416291b2842f19bc7c040dfab8207aa06ec5ab2165036e317915e819b04347c140678da2506c4c4401b8036036c1d5898100cd02c62f28fb480cf019c463406b8d760d94032c13320c9006e00d890900ca15dcabd406581b6231c03391a7119a0e9409988d32bba1aec469405b87aa4b1200dc01b1402006c4f3801b0d72231c06d806511c6422c1d2813300b62534aee89788037006c46340699dbe3b341528efa8053197c32a40278dce23a200dc8f901b60f744758401080e037c01485bd0472065c258845d07ea0374066806900ca006c013827d10ce14dc31685fb28a60b543788663061a02c40d9806b042e1d9495f96250393072487b913b05563b7210bc21d0176085a035c06b00d2019426b95951dee0a9476448f9a12e036a475c57d00cd238e2b9806781b6019c03282390319230615390489173199ca2848b389c2111a448c5830961222605981e28d3f441c8ed43a383ca280c0f140db81b60e8c1d4869f1112242447c818511fd2226013801b01b60e8c13e869f07520374066806900ca0d7c31688668d3f036c1d183a90d3e222453588f906961c2c35c8a2491131a7c444834b1112036c1d183a90d3e22444b6826b07ee1efc452c8230f3a5a9c46748918d3e2224b419247129d222606d83a30752242447586b928a6) (ReplayFast.packedGroup 6 0x2ae62be89c30ee2278a550c5bb0b3e5ad477684ab095a41a2543c6790cee039a4fcc6e51a51271e3d39410938b0f5c05681e693231f1c74841b98372259206fc0df015a41b24c5c2331c2a3834b50496daa1e217a4b3c6712aa613eca0e495d8d6254624a9c5c7040a2402475c5c92711228624989668ee3170cb69437787a2262a129c2532b0622843b8825306ee23ac4b685ad12a625746b6495391420ddc129877111d625b42d5895311c636024a9c5ab212e16f463589531ad525b65838ab90d7648ac550923f0cbe544458248eb9142094c1bb88ea92bb1d147ce48eb87be23aa4a9c74512b923ae6608cbf11c716f484b48a184a61dc403286b10dda1e9445083df198e31cc1b28ba706f122863b8806518fd1dc6129837713f22c046c688a10b5635bc6c18d7b07ba14e42de89c713ba231ca968d8b092615844c88e791b11094e1bb82530ee234dc0328c5b11ae2e323b8caed0b5634d439d8d3284a7094c76e83770ee2254c47189070d8627142d39273198223ac4b649c5973a2a1a471cb010b56360c4718d7a92a73b743b8915f0c5e241c129806512a61ac45b586ed0f4a499c5aa9091167a21248718ba492a701946378ba10d66499a3b8c25306ee1dc44a989c51596434c6c3945d1c792b2e2d5873b1b0235ac635945d12b92716819895304a63b74032870524a60fa44e24a3dad32039a4e2c9c5198e35dc63990910d823b3460a853128b60d2432f8d8e938b019465e88e892a71dc445085ab1b061cec6bd48a19b1a01944a988e88ee30ddc5838b01157248ac5508aff04a63b74a2e877106ee01945838b0115722bec57e922b0d722a8487488e884a73b741bb825315da27144838cb1114234d24e2c2531a6a094c69e837715da3b7403288c71a62420469948a199f227144638f2d1a622b74699425386ee3b74450915f120e18bc57c89070d862b2c6828d83160614e4a9392730276050cab38a3d2d6e1f64708843904a6124c92484a91ee619947b78d8496073fa45bf4af986ee231c5658af916062dfc5cec5ab197e31ac8728b9c96ff1ac4032886f25a62dacb09926703262e725b5c065187a235c5b54b0380ca312c5bf8d0311ad2be64638d0713f235d46618d7b1e5a2b7629985ab032616bc91e4acb96022a1e55c8acb21ca2a1a502c9df0a91228676e88a11b0e3b741bb88a115fe281468285ab1ae635e435c9273026653f46364a0580ca23a435c8d729143231c1bb90fd114228142d58d8118d65a0c5ce4a058d62019443792d315ba34245028d771b02064c299896b2c2616bc66386cb0293052437d4add8d62019443792d311d21a5435c83571a02064c1da48a18d62231c0328add160e228457d8afd0d7214cc47486d30b52217c57c879d15720d9c91592e110ae2a8409985e10bbe15245828b03086e19bc9c989dea1fb231c1bb8065160236346ba8d7b21031ae484050f782923e02463c539118d35ae2d585ad1ad543a6a2e85a915f13b762bc85731dba360a30ec66f0c39437e21b8036997f2b2c2d58cbe9a072b742d58d02a1a72bfc2d68d6c8c3b1c9491d861ca16715e4319506f837621ca49fc57304790dde1bb83dd127d41b693985490a7a087a1bbc93f06ee3cce0a08f32a0a30f7cb618c949e670f5437883d509b2437a1bbc93f20a20f54378866302820dda772cf3316a90dde1ea822b03d60ddc35093951bea53e406882cf0dea196a1bbc3d5045607941bb85390a7a56e21bbc3d5045607ac53486f1272a585402987ab0d5a0f7c1bb40dfa4e6152429e853b08723b9402980dea0a3050449f83d520a208ac1ce81eb015237d421c80330dee2774adc5051927e0f5411581eb015210e41ef9566a07b1eb4b234f83a8c2176a4cac5c10b8625ee1f08a52927f26544bd8f8318ca55141e8903d0cc615e4a9c915f201224fc9ca93c90c5e51ec484503d9f0625ec4ca8c6507a215e44839539028214f429d939529160fb41f5815b08723b949ba8053078e5af2804d16f28013e0e4bd83d113160f447c14fd981ce22ecb734fb58d6647ea4cac99512f60f444c58d831f3b38f46c3498b828208b42b9898b03d526564bd83d11f06361c1e88f83132a360a7c9c1a528024fd434088bc9f0705041168f798de215cc2eb85db2dce17041494f4f8952500279dd0871fde09740998e909d9b01942a48c7f02663fbc6634e258a7247e24bdcecd120e54e40a08e1d0a7638944bd8cf91a6e316c59d881a92f731b44bd8f3b1a0925ee4bd8d069c4b0f5c9018e2513ee3b9279dc81b26663cce1388b3c9e5b05248574e258d8638949c44ecd9c3a3b747664ee5a83210e276ec9951b0d258e25489629d9b38746c14e91a8ea43a444b4e3d98da48ac6084e3999e64482252d0bd094a131a71bc3d7015a087a4a7c3d7129d01d603a93889c6b4d341874e33ad761e22715c6a70d564cba6becd7d11764cd40734e25840a4e3a70ed5bd134e05042b9822d0bb6175c02984d513ee0e8a70cc23b0bb5006e00d91c88987006c2614e17803646ca0a4c01b0291384e00d8f329c23006c88e4e0f8036434a706c01b1e750bb600d82ec9afb006c9fe47d980361f62012c01b004935c600d94889a77006caf4411b8036046a68bc01b1a2d34e600d956a995f006cb37435380360d4a64ac01b2bad31a600d95e49827006caf34c0f8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3442f879d0dca119c2b9876b071228245278cf902663fbc5f48ac3117216ac6c18ca099f31aec36989471d9a2aac2d58c24949f0e24233892b86ee38721c4c76b08ce15cc35d8a030da6218442f86e50d9e1abc3de8389097a2b0c38285ab28ba231c64843898d765ab435d86d310be1e747f78133128e0b5c42e87a71a06517492383888f7b05040c481968bd305041e79103245a3842233ca030dca119c50485e90f7a326435d86d310d21f1c42f879d1fde2c948f38c2c8f7b17a4233801919f117a62f484678ed6326450186bb0da621743d3885f0f3a491c501876b0dca119c35d86d310be1e747f79063164a0704a99446ba6f611aa0a6c14d070d119e52186bb0da6217c3ce8fef008a0d9443487c710ca1c343eb87b10dca3cec6c587e304a6368c52789890a1a3954233846b1f264dec690926b2c251dae35d91748bd31aec67987bc8bcf584c0da8964871315cc35d86d310ba1e9c42f87b10f3a1b941b28a431fde24ac1c48133008a179c2f4894704ea39e43b596130c7e046437e492b9fde24ac86e50e58d763de6a888edd9ef236fa6a2c6bb0da6217c84386af164a12f48ef8da299f3348467c8c2c9a871b2484086ac9a6f16b450444c5892a131257ac3cf2459280e6a18a0315ea1aec6a28133128e54446a48d371dba158cb564d458d761b4c42f879d1a892bd635d8af49a8b54449334af58da6217c218951118c62bd48ef8d449a87350c8eb90e51ab5350e50184310d761b946a188e8a45b0dcc16283cb2daa1942874c3d11c39280e94381410d9e06240cb90e914063de62b1825294071aec0a086cf0312065c368885f10461e749164197845a0f5c7bc4189845a15f40c4948103ca078c0cb85d70bb6082c501801f02b54a1e35d92872a3d4a2e29c95a312014a1e4118a731ab536d635d86e511d12c4658885ab1b6943a662e8c0321d23522933cfef18c5421e35d9510870b47ec14183848d3f421c9238b4b0d3e2e2261bcbd1259e30da930c26b210d495e6218ce516e617841359372a48f1aec843870b054a504291bc3451805033644b80cd129d40a618a9029062d48b69168b9518124b3c631522da9722cee59d96cf04ce2f72910d119141112f656192af18f509b64cf84bd04d9360e6c18c90a437028c0734fdb983a3f6c68851fb93be0b14aae51f999a648ac5f851e783822482444c5731111477e35992ae91e71acc4794ba187aa2e82828c3dd20a10876489821ca3b3023c9c651cf87a650ca8e4c0f127653ad60758eb488b31a3c22c442989fa10a21d8c6a70761441e07d9106a1fb03ec87e486b81e621aa639d52718e5471637284c69e9b00cc7a64f67810a3d9a1ccc3c3238904a61cc8128a3671accb51496b8dd225aa8d3c6e52a25180e30186548dff1ac437f516f80ba4aa268bc08b1a2d45b60fb95ee996f1b9465b479786761e5a01cc1f3007110a6214968a88ab0a9c22a513bab865b8a1d8c42b076144b632f96b0a23b158cb5c47eb864a1faa863c6b3218d441e27095fca1fb07cc10c48a38dd2228a058c6bd016143a61b29500a1cb53d436b50d38b5631da715c6a31c5522b683b8a732341088645684b301c651b411050818d564dfcafa500d917607927f4c67719293e7656a85ab19b93b7657a85ab1aa52a7654e85ab17f93b3643487c726a939e657285ab1a3138f65048ce4940f0fb41f58a069c33367c59085a91619367e2d585ad1b3d383659385ad1b49367646396e09b1f1abc38288e9104a1a4435c86bb0bea334a03dc57d045a01ea6c6c2332b8e0484b23439d82820e726c5cc991b464b0c6e7419f819e067a444c14124ae4824845407b8312063ca40807b00fa0e74444436186020d825b7c6bb16dd340e6818d018b5a34026c4c239032d360e36485a69af735ec54485a9151935ee2d68ba98b562ea26b9cd73164935de54885ad175935d666685ad15a9146e28d8523192935ce2d58dce9adf1ae435d8cd29adb47849214d6b831e047c0c64d3d93be2b762bb8add0a9133b635d86b719d934d696f9087195934ce37486e51711335635b8cd499972b4c2d68cca9a6344b45d5405580aa00da694cd450b5a2bd2684cbaf0b5a2a5266ac6b90d763352663c6a1198d341e45692729a0b0ad40c98fc0999316b42d58cc89a072c742d48b0a9a0316ac6cd4cf9856a49622afc5330abd331e35385bd23b21eea661c5c101cd3306b6e93bf0df532fe028805503d52df653581ea947b28f42e08148950b2a145be8193172132f670b859e927f277c49f4329865250121cdc38d0736062a658c019047924fe70895e08bb3038c28285d3127e176263fc5ab0b5a3672639c57715ba49ca637c42d027909ee01a802304f527e637489f898d70f549864221920213f4456419f84420f540cf87330166591a62dd3830cad312e2b992e8987b585c48048ad8a7222b260ac6a70b3d2fe61ea81ea974f467c5ad4ba580a607aa5d0c22f03c92e7614c89de971b14e43564b7fae82061a5b5c193263d2c06580803687cf0fbc07343e587ca0f9c0734b5588364baa59ecb070a9210bc7084b07886e277a2f6c5ef0d4e17b470885489607083c80646218c42187c2808bf89603015c2a44afd89ea1e2257dc20d01cd2be64f18e1901cd2bb63ed83ef147b15f43b889e314792b762168e109597270c2eb85c313c5) (ReplayFast.packedGroup 6 0x167c1f784ff117540ae56681df07de505a394c0f10e512e9609f8ba4949b12b44ee498993124c143328a4c9b0b40ac6c241a9835228aa479c53311e5194e9f286529e77135c76d8ec89a0f15bc79d42219a0e49cc20e8220828b007c0a2821ea07b08ac20a4e43a476189a28cc36f0a3136361198d8d207937fe61f88e899971b4c42f879d259e4bec665869911d1320e6418193157901960328dff1c8611847264ae18dd22b828b4d12d00a6122a642cc850ac631b2880c68f2201342eb598d0a8c070b1c3014c0d981a4f2a892cdcb1bb237bc8628dac92eb022c5cc9124921317ac4ba8908a2af15ccb2e51259f0a55e286ed0dd0d5924262f589090d5943ee047808b0196035cb5e50e59286114431950dd84b6277a484c21727ca2422869d28d25924e82830c17d2c113b6e26b8edb054a3bda606c34b18193f6e6d68dd9092a37ba7e7d6d503593ece33a867301cd3e4e1b5969486c301441b04451842e11449c54f5ba9e656ca387c6bb06d61c3a606c3451819350e29c8cc71a852c3e7ad8b230b522c3a7adc5ad0b56368268ece5f00cd2dbe35c8b6e88a319bc2f5845109fa37dc800444f889e347279dc9e30bb53c460c98b149e0f14ccaa34d9f8802367c2d34bfd8dce1ba45fe4eeb93be578272fc66f2d26085c1618e5e9dc3052c26d4ed1aab21c12767cb310b5a36c251ec57d14793b2e27f86fa9cf31b9c3748cfc905314344144e5f8b860fca72ac6e90dca34ba727c205035d381e7278e0688fb00fc23e4daf8d721adc6e34da58d22357a199c5dd066526761f885bd159a0fbca1c899c9b3f1a8ca0495f490f7584c43d91da8c8b0daca8641578b7a19140ab4d998d92187a43dc2b1032221ea2fec5fd01cd187e2f59499123a187a6c8c205079530c66188e669b1f55dc7e74d8b9226385c2d04d87834a14fc25785a4866719749ef83330ca5360e8e98d869abf1ac48304d458dce1ba468f4d418dce1ba468c44a7894e4f7a68ec4510bd6397a67cc30d062e197cbb344bd897a2272674c4bf0c0236ba618cc311f9533262868baa986f3bf48c9846123151fae15387ea986311942308fbc9817302c76c4c2980b210e260bd76f262e03ac7d94c0ba28e11848a5433386660b3a3d5c6550cae02443d54b999732564476782a922252e6689f943521f52cb6767912b08c2449216ed0f31f120b7489944bd965a0aa425e4b2da2d23d6c8c34b27964e3b7c22f8eda964f118c232915496433b848ab846122b9185630a878896373a247508ec91d965afc7684b09807a00ec0024af181e6086a577d1d1233219f48e64ad3a77a4ddc857432d865a19ea28dc7db0a3631a42ed4ad195a216a42d68b1a95a32c242d58d9888cf119c2d690d295472a8c2d685a9154d2a8e55185ab182d1dae3b58d410b562bba567cd0d0b5a2b924d2c3f10d960fa42de87bb133a13fc25989a5006606aa566c6cb0f75065e0a08196955f549c45b85ab1475293e35c8d9106ad28ae29c95fa8f7b2a3c2d58bbe88d752143ec8d3883130aac8b7406780ce06244cc8067031233a21c2ccc9159a16a4568418983120e1403387bd1f3a0624033846b070a28ac39dc4310e751ef6033846b0312334c35c8cb90d9e1ef4a0a8bf6945733346ba85a928ee33720c4c06703120e1423580670d9e15cc3de95110d6a1ae456785a70b560d5a0c4d4f50311280e56985ab19b511ae235806724ae10c48ea47d784ba42f2235c067070a332c0a08cd10d724b9c939856122ea33921c2c6e51b1d062636986b923f230fa033c6bb070a019c0c484c706ca419409987d708d628ac59689472962280c6eb4a2b86ca1aec832813324562abc4a38c292a12280e2d58d8e88d711ac35d86d310be1e742698c368faf062403384c71bc61a7e9158c3088d71aec369885f0f3a1ec442e87a710d21f1c34f43858312358c0c48067181648ac26340678312019c3eb8385145506f6b0981bd2a1d0e1635d86d310ba1e9c42f87b11046131c1b2906502662184521825d149e11ac4a395e1086e0e1450185ab037a584c68e43858d560f3c881838488d71aec263836520ca11ac0e0896494b31aec37fc6d310be208c43086fe949f1aec369885f0f3a2cb49308a949457131c6b186bb0da6217c3ce926117311f5e3eb86bb0da6217c3ce8189098e3fbc0998067128e1aec369885f104621843578a2b1b3e280e5018d8e94572c342c08b2094071bfca5847d780ce06246d2846b0b5a2c9a235c6bb0da6217c4118a090d2e17d46f1406783121aec52786d310be21a43ce87c700ce3cec2634067940606246d286bb0da6217c3ce8189098e3fbc521804506ca050442e87a710ca1f5c578907724e61f8c6e18de314b21584129814d24c2019c2868a2b08d63952578c6bb0da6217c411886114121bfc4fc8f932961293e0c48d5f14071b3c3de48b9869a3b62114c2292dcd1dae2d685a915e112f67838f110c6e3baa233cabb0b522afa1c4c533218d062635d86d310be1abc1c484670312421c3b584bd190e158c456c43104a51dae35d86d310be1e743728fef0266251c4748d030862094c2b18377962616ac6db41898d761b4c42f87b10d9e05040c487bd04a6158ca8883771fb5119e2338d4508624392233c5610d761b4c42f88230dca050493995111dba10c445688e887131aec50186d310ca)) (q (ReplayFast.packedGroup 6 0x16ecb418a890d9622645d486748b77313437486cb113231d423393d0895b122c8968a550aba028400f8205035a4e9c2dd84ad1829234e93b855c8ed7234c0de86750b5a16a43b5896d22325a0c547496d8b5225b23b5c1bd0d96016c8b4876b223248ac554476b91320d5c3b586d2930b1b9c3728dba92db26941ab95111c31242634986cb0d5e26941ab8495215647f2469c1bd11a65a0c33a85ad0b5234c43658899151923fe2f58d3891a706f433a911908ce0fc446385bd0ade30f244cccc721022e323e2c583241506f60de96830bfb19d488c84671a8606142fe46d59092397a0dec6d516da1aec02d8a8900ce1abc369885f0f622d5c91595dd167e45a40de8b808dab1b5433a8d310b5a16a45408a8d0d76577437fc5392bc51b5633a85ad14fd19d635786ff0d221a3ca8c467384e2382a325c5dd0cbe26222fecc7d0b5a2b122f8c8ff0f89176636489088a3317bc28c44298d4e10a21d8c4ff0761129e2f884a681bb1b9c06e44598d624a4a203c0d30bb10e765348b7c81bf0f5c06f42618d62098211cc6b31309077e3748eb6833f244c325418391a61b52050c1031a2d016e1ef823907aa016c1ee819f297e1b3c0508183080e0d5437c83e303660fd42c19399122619cc08d8fe909ba18b48da90e7235a07cc64e90fc833f028402d823921e2077c33b819f1929077e11c805b0d9e43c405086f907ba0f8c31692550bfa077c64a8fb309f25b847768459014208e402d83dd0bfa0f8c1ce45fd8df20f849cc867b09fe2772050c23907aa016c1ee80a10bfa52fc0c1467387ba0f8c1ea8c95011a022cb398fcc83074804183818303cd17f611c805b07ba02841f183d5073a40f222cd65f08b10e762048c6b073a02a4adc913b006615dc21c41df87aa08bc7e280a32ce6060e0f581212b7102861ee83e300b608e41ea86cf27323d340ad80a106aa52fc0c18f810b8a549464a4183a97e101c16b81b30c5a322c44c905321ce44848a891b720ce0d4c8ff832503e21374179830722e23edc043804301da4c62050c23907ba0f8402d83d521e202843648f810b8a32548e780a313ee33e2050c23900b61b3c87883e307c20f74050862d1916335429c819f192a4fd40c881830da6217c3d88b85135e2d720c1d65f10ce060c443419f814631aa050d399046638543dd81df0b7a1a8c4f1859f0bfa2a84259963106aa00d48f6405b8472265c02d80a104721b3c33786750c5a49541ee898b14b2101c4f888672ac22ddc53e405b8472265c11c819f01421b3c339866f0cea0f74b6186f920a2016c4b68b7716ba2d9c369906510be04cc3d88ba1168a064443f83b5170d25b63168bf9080e25b202dc3d52cba016c0bd8d7c814308e4050899694b31b3c316896d1c761166ab08b7711d102863678239014211644c583dd07c6172499290e519aa2964ab08a7d96ba38146654a598c5a2fe24f8d5cb18d5116611c80a11316085c37d86b508b125b6645862d12da4a0cb2f445999161b3c31683dd04720f5422c89f12ac238145ae49f184720f541ee8459045627c41359121080e219cae5817703d527c68d78c6888b3326422c81912791028611c80a1132f198c8ff496d8c5a45d2050c23907ba0f5411580a10dee25b2050c3dd2d860f841ea82170df6516464586a30d4a1a842cf91ff0c9212b412d90510c96028409f8b7c92db1f8c81544598da6217c4f88d2084730f7c11c83d308b225b469883dd132e581c699499796de23a24b6c23908b225b4b418459188611644cb83dd18ae48824cbd399047125b688f83dd273227e46b788e888b308e422c896d07ba4e646998b6f11d25444684496d9aee2dd41ee86bb132e2e1a22cc4592d0608e461f8459273222d6a8884c6916348246254459847211641ee8d6f0da6217c3ce904302664e644fc8e2311d111663578c45221e22d442f950f07ba315211cc3df159e08e422c96831a6248ac52c8b3688b32d7488c8be704ce369211ccacf07ba116411c88b11a8648ac5518b3925ca2cda11cc3dd04722d445a78b5714fe1ba469b445987ba2b3c22c896d24562ce45a48b3f14fa1ba42d691b292db1164458d683159d11661ee823916ee2d445ab8a7f0dd222c211cc3dd159e30fc4b6826708b208e42b9840108ce23a24b6c6af17b22f6c5f08a99116a16b44b64b6786ca0d9c5b34e05a45623a43738b4298d3369447482670dce2f92567c3df159e31a2665cb8725ca2dd2634c6af18d21a3c35d8ccd16ea2b545fb9657068a3812634cbc91932332c6164acf87be2b3a5ffc53312d52b3e8e98c6907ba27e45ff91d7159e28245ba4acf93f2475456751d79a86340a8eaca092cae228a567cacf195b28246564bff99da2ffc6bb88e898d30f746348b871aee1ba447486b9176d31a61ef91d307ba1b3c4458bff07c21f6c10b8d430b8631a44a18d070c652ffe367862d19da1b4c42f879d208604cc5ff8e23928e340a5ffc99717fe098c71188e8a3a7443c1ee8c550dd223a435d83df188917f670a8aa10bf9474610493a70961369622c8da511d147365398bae935b26b4ad0498b8ae6262a8ccc34505d540aeab38ba50871262e0a0898b2056422a8bacc8b2dad2fe61158c8b2cbe219cae5817717f140aeae581772b8d32f6b5d907c8ed71dac7668aa294c3298465e4acdaa4e14e456685bd2056) (q (ReplayFast.packedGroup 6 0x55a1ddc15700b606e49ce8c6a870f197c8e8821f05ee196432a84ff2b590dae01a8fd0866708cc70a96a108020f744ca42d9a5c23cd44d741b984f2016a0c1c65d1f6656a20abc36d0666019c0c181b905b20dac35d86d30a1648ac521825d0156055c33a85ab03822594602415790be208c32e815709524a64ae28c2e826310bc29c843702610dae1b286bb0cba1ac4369922b1486217c12e882301560dac55386e726ca2a9429988570bbe2ab41dd968e86d7197425492992b8a2ab216cc2d90372060c35d833300ce0db4369850b2456217c42e81330f620dac1c385e70cea1bac2d58ae3153a3474af08d1b0a621a2a1c3c6bb24560ccc73c88e90b562bcc6028d1d0d3d0dae35d86d310be1ec4285865d02ae12a494c836b0bce0614691436b830a357216cc1b903061aec19980670c6a0db4369922b1486217c42e87b10f4e129c1c388e906d6128c571895923b6061416c870a894706e4199922b00ce18d40c186bb06da129c1c388e906d61bfc68e84a30d761b4c42e87a710be1ec44ac91db0e1e259438593a101f21e1c3b3886c86d70ccc54f8af31a3a0daa253c6bb0da6217c3d8865d09524a6443d84a3830a2b9a1b5c18515ed06e60c186bb06661b4c43487c710ca1c341b680670cba06e41b584a3094e16ac8d28c5f28b62f948ee89210a0e5862253c6bb0da6217c3588da51082097437380ab18be50545f244a390be208c32e815709524a64ae28c9a86d706e40c186bb06660db4033865d156e516ca0a8a9883730ccc0c1806706da0dac35d86d310be1ec4251931511d216ac6288c5f0372584a251c6bb0da6217c3d8815710f6314a1b5c1830d760ccc033836d156e2ad436986e910be2824a0a87b1153221ec8d28d1d06d5060e199861f2456019c1b687070eea42f412e818301562fcc2d58674815719741e782c9091602ac05384a7011629146c88a071f66128c32b4183a4560ccc033836d02ae060c5fa477586660db4033865d28b62a6a383c3330e0e1dd43d486750b56280c68e818519bd1ea6199836d00ce19740ab84a925320614673477586661ea433a8a031a3a1dd23d4c36d0666019c32e84a925321dd60c28ad68e0f0ccc1b680670dff19741ec86f08c3f0ccc033836d0dfe187c62086e71bfd1bfe0ab8c428d3f06146aa468b8bbe431a30fcab30b5631022fec66f1b311556450943a86670db43a28333210e1554199836d245610c4129911d17e1155661f951106670db43a28332870f1b9c57043338aaa17f434f922b06da1974a26838709520ccc94c882719aa5a221c3c3870ce917f62aa836d098e1974a26836d187e1b4c42f8823066646942fe43338a7212a4b5b8031066617d22aac61f0aaa48acb418b4a8aab0db432e944d02ae4d947f1922b17fa15542b086ff19aa42f447481850d1515561b6865d289a055c9158bfd0aaa0db40ab93651fc61974a2690bd030a1a2c2b986fe8d171c1c2d58c268c3f131c1b6865d289a4d940ab8fe30c3e158437f8c3f0da61a2c42f46ff842e19bc36483e125321f6c2e1897915f2489a30fc36d0cba513436b885f02ae1b3c34585eb0cde5a3c364929912f2247430f877508063dd4913847b13f91a2e98a8c3f11d20dac2d5818519250dae98a86b1156a2acc55f8ac5157a0dac78345fd8d62210465d931504e22ff22ddc2c101cd12b63328a56830712a410486a703050e1e61185ab15510db62fe82a38fae01ae0de82a31b4606f41b68d030f5206f41b68d030a720a8c63d8ccd00d657821b6c1bd054631ec2f881331b26251c35c80271b350a8e0de8387223e12b435c88e90dca378c0de8387223e12b435c88e90dce373c02d81bd070e447c37f8d5b193217c409985bb095a1ae447486e9164a49cc36586cf1a4215dc1b688d3171a30b405b82a30d1520de6d788e88dff06f41c386ff106e1b9c6e74837837a35bc88f88e88dff06f41c3805b223e019c37f8d6f106e1a6437486d310be1e741bc8d2122d233ca41bc6af0e0a45fc929912f19c91bfe0de8387193112b60de8dbf070f06f41c384ad0dfe269468146ff895a0e1c41b93d10dfd20de0de87a929611bfe0de86af1b921b9443788e9106e1a4448444ad870e06f425687a91a0512b60de8a59070e16ec25686ff0d721b4c47486e70f52350446989cc8f531b2c44c46ff8d5e28a464386cb0be225b40998573128e08dc2a481491b6e176c29885af0dce037428381bb137512b658986b911d21ba41f48ae4870f29641c384ad00b606f40338d6f0b5a1ea450486d30dce1bfc6a08997139b3b3461246ff8dfe12b23d4c1bd11d2278c3738133128e3372256c3870b5a016c0de8a5900ce35bc62281bd14121b4c2dd86e70dd221946488c550e1a420425689cd17d10e1e0de8a5915860e1c68186ff8dfe278a1c3c1bd15aa35bc02d8067070e2b940de8a090da616ec3738865163a1c3484084ad139a2aaa1c3c3650d5e1ba445184691082508c022930901f21ea49b0838694b3296402d81bd1a921ae469486cb1132009c6a94a5980b606f46948d4918c632e41b286b911d241943738133128e354a4f8c2891941278e0de850b1aea17c24cbc4ad225a1aa401191d092db0fc43658fb30df617041f3476b8a723d2c63945bb8d5e1efc3e09101108106f63b581bd18f25a0c6988674837b06f41f4876b037a) (ReplayFast.packedGroup 6 0x37721d9cde716620ecc67a8401112e584c0c881931bba16f4480440196623b3c2d5873b1bb90ece1d783b308022cc433985ab1bce26746ee4673994e1ba45f044018aaa480c1d98db10802379c2d48acd1bb9100613f8d670aaa0f5c65382d98d661ba437687a50f720b6498443b38ce60eca189c40102664b843cd879d25a61efc18993b6880302b41eb947503d2083c99543b39662155432f8ca714ee379c4b682370ae61fe420091570a42373437c8ddd1b623b3c1d94897994e1acc374939a8ce74fbc2aacca704fe359c61d8ded12364b7c3ce87bf26a90b6610782d88767064c29989af0f6e203c8f4858f0b2637c42d784932f090df68f58db084ff37b41d98ddd04fe0f4c8f58db1194e1ac41ef8cf506fa16021d9c8e31bcd0df6929926117a909fe6f3827f1be237b461d83df19ea329c6e6837d1bba15541ee8d2c86fb1b042998cb684ff09fc4718ddc84ff0ecc5988ca704fe34b435990971b9a16bc5ff427f879a09fc9b28db084ff0f3453b827f026615cc4fa9061211509fe1d98c3b1662329c1ef8cf506ca37b448d80950b5a12ec1e6837d0f421e8c3c8875d05d2073c158819107960dcc05b827f0ce6225a4c5d2cf04c61e843c891988f6715cc20043b3994e30ec3d9898b0f364b4c9ed8c3b1be22eec1d98d2c931737b41ef909119e91ece4c58de68aab30ec15a85390bc2246c8bc87b3107615547c94be19bda235c5ea43b386ce0ad41d94bbb89a637b25d0c4c9240e32a429293952c1a54fca354b2d81e64a72593d15d23260aa479242ab85562e62590c57b1e592c6e2cd95f095f713dc57d4ab398c20d1c5f349498d6e25248524aa5810e4f4a53ecb27164119b6b2d866d2cb246ec5f7466d97a6596461c45d98d5e1bb486d88e889af401c9704461868a0a24b4892ce85c721fc336422584d60b8c3c79253104a4bec34e88ce803b007429d86a70d4607fc940890707e60cd43ba406588c22e9a00ec5792236089400e8064826b29f426b40658af2083c2fd853d0a721aac35381ff22be5604940815b02fa0fac1298ab325da176433286770c26304c3378a6b23c22a94a2e924315c62b4415888c100ca04d458d82ab179218f45e54b1b963618f4263826b17752c6ea5893091a9104d635886b3193101964608065186e30c45908b99026a33247254aa584a609e467988c1965a448c232845f1d9117660ff9001215e0cbc9449241061a17646584225803a1aac35386a3149614bc8f28225046e2acc3ed8a8701ce40041f58aa4911f3af480f47899d5e117c754472ba16a118c85f44d7972a0d1460440d99d8a035688684632225007606c80d50a721a8c00e872b243a3d841e889072711007644783a90d4614bc00e802d04fa43ec2b88bd9111e035c90680d51e824a0412980d90d561e2404785fb0a761a9c14d89751ee61be42e9926f0a0e0ebc4608b1b1742135c5efc8e129ce55e25d0d6c51742249258dc54d08c65b148ec48c1812202344608bdf08c638047348ee31636380c09a4bdf9c8a45647df8e47026a449a5edc7db07cf0fc41f348c78b7a14e420088c72cba41c411283eb01cd2f66083920e9753395c72e82a51cb12e9e584807297433c5c2a78e92970303cc03c4b7d80c6022427392c096ef0c741528ff0826b090409a82a52d392cee59d96cf18c6098c6044b6f8fc22a925b6c3bb00cd259e4b38ee496cf09e428c4b578116024426d4b51886e23fa460cfab2026416c460930321592ce66ee8ce305122f1a57cc5e123d23b044054af784ba228a579ce3324752b960a090e9045a07aa571d39529152b8606880cf07e52b5e0779348959f0f14a494a9b84d21f2c2ac84ed2db2103a460d197231a416c2a69054855723041558a9b054a3b6c2a88e8a95373b242a88e888557135c15582a9207d10962128cc091832a6c2a8904111823a3a55bd2ef293d0c0e1818358956b1734aea85a095671b14308955b0f112ab62a88e9495572a9c5a08347171d2a9e1a59236954b1de48574aa381ca4c82550d07d09612a7e0859490953b117c77d4a9b9db64432546c50d18312a06282934094ff451c276914e94fb0d2c1a38b4694d30b1428c4a598b5e052252bc57524e1281e8f086512bc1280e2d684311b59165e2cb85c893fb1ae464349e38d662d7a4e6c62d222d26962d6954a932b0d644ca49978a62578a4cac633222d25e621891c692cf09ac1338bde92cb16bc4b54113814e044a469c4c704d6234a484cba7233e099c5f248d3898e09c45a548a1a0fa12da44cc6ef082904f6217843702791f8e13887e2912f1ac444b8fe11875225e358927b1fc2329a43dd0e92a0d1f8e35892cc8faf0b1c0cf47a986d601aa301c9670c390e1e32f814107ae1f8c4e88435085a1a9c29e89df070e180a0a2c0a902890c56046808f011659cc18a4229828208a23bac0e50672390a387d5cd2d6a039a383c08f24b51bfe116933e8d3f1e743d882d88caf0eec03381570cae0f5c9b246578cae24ac0ab468b8862065a066c0ad07ae1974066894f112e51d40f382c3058e4fac090835f2a7e136a32bc15709760eec0d986cf075a195c16b83d7015a050421881e9290218cc8338fb7203652f408b9311013d195e13c83bb0d9e0eb421886331c71187e0c0817b28e9067ea2c819e894f40dc3d644a385da3b2a1ddc3bb1e66)))) (q (q (ReplayFast.packedGroup 6 0x451c8a783a1042111f633e91528423453c8a48419020243340f98103226e018c0b1914b09c61664074821122664d2495f844722a215348a6848504a50846029914902024334081913701fe058c8a58211050a0bdc97f42859db23b1c23e90f2842307cc03180e90e261c6410882848743040486681f3020644dc03181632296138c2cc80e907421c4c38e87170f961fd49a484b10a2a19f48998417097628848a943a1820243340f98103226e018c0b1914b09c6166407483a10a2a19f425d915122a6183c89993490e6a4afc258460f944228c4307907c8e6b040486680ff1db216640048850896316640b1914b020644dc33e915309c603a428a84bb2a42040486681f301fe3b6406980cf088e216c2ac85fb209628c489990c1103216d42c195ad09621ab401986cb02b50e8608090cd01fe3b640b1914b0b3203a44478103226e034c18f831b22a644cc32784cf09661bd483e4055a29e220c3eb914900aa3e240818735226d01568a788830fae45242cc80550e461c5c39a913702120e8202ad14f11061f5c8a484230196204c76c8109020e44dc866831f0636454c8998a210c9e12ec9228e730ab643cc7ff966b04960152409c7d72292030c0b1914b09c6166407488970e261c7440987f50a2a12ecb1f920a923706dc84748978b32405a3ebc1632296138c2cc88970fe21c5c3eb9137020604241d08f88918b55c47f248978b32058c8a580e90a2a12fc7c48103226e1f5e18f87d69107058c8a5800b1f12040c441488f80ba1fc43f687170072000c039473582c6452c33e91532c5a4542005c1632296453c271859901d2034c041800b2096017c0fc881f0e6a1fb440e8515097612fc8a4920b0b0616cc2a78747a85a4532005c1632296034c06880cb001643343a38883a26e19f43ebd1530782454203eced90076017489b81632296138c2cc80e901a212fc39485151ec60b5c16d87ed1d8e44cc95e94c3078e423a005c08302c6452c8a784e30b3203443eb87c900720174000800b1db2042489b807d229212fc394849905ae0b7c16d863521e6510c899407d80ba3b6403e92268faf16640b1914b01d21c4c3f68515097e452491384732c463b622ccc1632296034c22e8599229a117c9cb91468e373ffc339c45b2291166622e8475a166454217ac16d20950a3620e843884f7013413d84bf22921074339427b8ab605e47ff42118ece0d0410d416381d20444082810f021644dc7c490cd1db2020c01d805d0422454c0b1887d00e64864879845d0b3211d4ab88f0b051a451c13d82f50e4218cc8998ba10636452427392fc851b08448a98111226e042c76c81051f12058c90c9571007603a4039845d0519058e108915302163b6408790cd020a3e2407481630b3211d48a6871b0b951e5ea6b908e8a3f4bfc899447588c645441e0914682c708448a9810f219a16640b1445b836606dc84781211105058e0889137020a3e240858ed90e2a1c8423a851f02c61c5c02e810f219a03a46b5845b22664d2475a8a7f036606dc50c908e88b7084422d91528e834bd473982d705b643cc39dcca32265147e0b1922708461c5439087130f0208448a9810b1db2043c86681051f12044489b80cf0a3e586c510863522660c6c75a82db036606dc15d908f075e35ac0d54475a29211d42abd627228d11d60b1914d0e261f2c1089153290e15342ab41638422454c08790cd020a3e2407485990e363ffc0b1847522921cec782914e88eb03a40828f89021e433410891530b321c6c7ff847502c51cee08790cd0422454c2cc80e9022244dc0828f8902163b6438d8fff0e321d9c389805d019e0a1418d91330e76084c0d981b7211e0484a6a473b82220d0489b471b8e321d9c0df82148b3307cc2abc6f9229d058e8a3821122a61c4c37c914f1536058c82543a1a02e3b621a8c3c7226508460889137063e042c76c805d020a3e2401d8083021e43340749627228e13bc2ab914d08c6214438987150e36207c390874103de07c4847904b074243cc9a882df04223b1c1a843a18216043c0c781270216043c06780cb1be604a41d08d7125ee093c00d4557ac4e451c2778111226e0c7c332810b1db201740828f890106043c86680e908fe155c97e87210b3209ee02c867304f60b5c70485cb8a8e3ffa2ccc0831db200ec763916e8aaf043c86681051f12044489b810b019e03440f981ef03e2453c847904b0b96155c16694810b320e849e0816307d2504c0f596e70dde591481c8c5b0f2e22747638b4a8ce710e42a384bb0ab63ffa2aad3cd215d10064628e9e83d307a4158902087675a0c5c243a59e9e00621bec65f07ae0c5c9b580a90fad0c4e13c8359222d09fe4478e80843b0c4c696821d079e329c359827f1bba1b9ca2e96071b9a36c46f88ded0b0214cc2f0884307d233d213fc27f14ee231c6f3427f8ae6379a10ec21d04fe10046f3427f97aa30ec13f8d67281630ec65386b30f7e1e7497d8699108108766f38ca704fe359c35983131a5a0f441be83b31bba06941d294b518764c2410787330b7a08721d2c3131a5a1b941d28df087671b9c13f8d6706fa11a41a58bd486fb0df41898d2d0aaa0ecc6d84555862634b41e8936517750df61898d2d07a219cc1be43b38b5238946ee431384fe359c653855507660f5c6f383131b620b64339c5a928ee) (ReplayFast.packedGroup 6 0x34c25d84bf2a9e4522005c001229e015406980cf01a227bc0868f89226e002c7ff80170ea2009416b82db066e44cc84781f704ae0b3c0dd811926f9009600b8723019e034406989ef1f12041c76c803b000e058c8a580e922ce026c8a484bb2a9d005e06780d101a627bc7c481070e6a3b62005c0070002453c02a8639211e07dc02b855b019e034406989ef1f12020c0838ed90076043489b8163229600048a784e30b3203a476390f31fca305c16f8715063e0c6c39091532266459c04d87d72291001e00085831202001c0d9937f00a9001e01290cd021a041c0038f890002453c02580c3001601f48a380172291012e074816322961664000914f09c6001c7c48025219a041c76c810d226e04a402a85b300960a12094c03b102e205438b87211fca0d1404b404b8002453c06985590a9e1d1c8a340258002453c0f980e9042a00048a781f302c6452c2718c9c800f01540948163229600048a78101219a040c89b80ff0b3203a4069904b10da1d943b08717153608448a3867d27d218448a9400180aa116c866847b02c6452c07480251db2042407f91371f12020c000914d1e0a451c03184e1000e012c0bc8fff03c6010419b80970e3e207c18f81b08097116c86680251db203fc7c48001229a001c243805502c6452c07480cf01a204a49bf904b211e4d7c13d4007837e172a000c0251db203fc7c48109226e015422d90cd08f616640b1914b01d2033c02581b3036e08648479149066e5b4426f8729075e0f2400080070a1e44ca025c0251db203fc7c4805508b6433423d8163229658143b487f508fa012c20d841d228e452425f910688fb058c8a5845b219a015423d96050ec61c840128ed901fe3e24084913701d23cc404c847d097e10748a4447b83e20a16094904a809703fc7c480550d4a1aac0658043008243cc7ff81230095009622d806d092e00940c64219837e0862062c55110d5009622d90cd092e412c0f8806d00ba01540b1914b01d23c148a384e108f6040c0299137050a1c5c9a4913304ae031404480852292423c0968024818b01b422d90cd1e0a451c23d8103226e017424b904b03e2058c8a584e100a60a1438b80c503610a16036805502c6452c142855b849a09f224bc12900a9116e06580d301a2285489b80cf13de3e240838ed900aa1a94355859902c6452c80b87130f02116c25d84bf2292107458d943d211e18d423e887303763ffc0918057006e384c12b90f3290644ca23ec05501a2032c16b82df05b643cc899824d00b22914167433780aa1aa435286ab01a20b5c16d93f92265084676c8599202e2e047c481032ae5015602a82111f110a3691d809d88e2454202ac3370196034c02a80d1051a433450a9137013a3b6422dc59925ea0b5c16f82db21e644cc02c92fe867b137c8a443378196034c02a80d1051a433450a913702c6452c23e84bb00aa058c8a584bf22924f9424b428d813a3b6401d80550b32058c8a588510e2a1c6438e87210ece1fd4791908f051a12ec25f833c851b16640b1914b01d2033c2ad80990a2a3ffc26f86728433116c7ff409d82c6452c04e9147021244dc33e9153066e454204ec0ff1f12020c08390cd021244dc02a8163229603a404e84bb097e452420e963d1636160c84781b703de086431881991ffe04742da421989c2018c952874d0e621d841a08218813b058c8a584e1020e433407f8f89013a453402a8599220e1fc43f792bf0fba1c842ad8fff051a002422385510b6b057c825428d81fe3e2408390cd0ab63ffc07480cf01320a340d981b70b0611d6328908e813b02742438474813b08447c4809d228e3b642da8163229613842cc80e92616405a2dac0550422032c06980d1013a451c23d90cd142a44dc25d82111f12058c8a58055097e45249f2867d22a6125ea9086f288f73e2476c8163229613842cc80e90e6a1d943f885151e4612ec25f83a1a11e0cf6b219148851b03a4067855b0132421438d421180aa040c89b8163229619f40d8c6f922a5027602a80d322a211ec30a93bc80ab058c8a5914f09c6166402a914704223e2404e90cd020e043476c91370076005c8a484bf00fa1ca419e8f62802f041c76c803b021a44dc1d081632296138c2cc80e9002e14547b187ef1d8e1c8442c82d705b61cea00bc10d226e041c76c81632296138c2cc80d309761f5c899841d2a9e12cc31a801709621e1200bc2db0636107403182b9290608fc00b90f31a7615040d88ad703ee07e48478127209506c695f8717088e23142ac8f5502ba412a04ec08300c6058c8a584e30b3203a40f9809d00724b043f687350a2a3b6425d84bf229201348a88489051902761d081632296138c2cc85b51db2042489b831b2266183c3f887ef257e1f74390809d2292106425f94870eaa125c2ac908f0b06412c1e381b0813b03a4068864f0fae39cc879824b2886186c16b83c7123602723ebc4bb083a2882307c59902c6452c0748515097612fc8a8860f229116d60f981632296138c2cc80e901a61cd43f888170a2a12ec25f91492c7e553a1d0c1632296138c2cc80e922a60e8489b81091db216d48a484bf0a2a1cd43f845b5a2a60e8489b810d219a07cc0848ed902c6452c271859901d2034c39a87f1102e14542da84bb0b06553a39ac59909631c5c80b43a182c619f48a5421180aa)) (q (ReplayFast.packedGroup 6 0x132c0f141c7a29a45240038fff1db200f40b8914b08ca01cc38c8801038e07de8a484fb03ee451a0e3d14d02e2452c76c846509c6001c7ff803d00e61c743fa8515097649ccaa741718002123c8a8415fad4a01ca032d3951dd501260249137038e3b640af8059000e3ffc0328119211e045c825817110e60b5c10c41719db20164046914b08ba302c232841b229a115ca4085431c1d01260e3817105ae012422e8c0b08364c9491d4049838e05c416b8ed9229601249f890cc838f057c000935b22a1057e8a8815f0002483a0afc15f042205c676c80071ffe019408b904b0232423c8a5809310e6117460584650836453491d8169264a2a8c1ed83d703d501968a580071ffe0104032914d02e206dc0e38ed90e72405a10cc2db0a3d084616b80930002057ca6382dc838f0004b8281c683c749cc90541c7a29601948a68171036e001c7ff8041228e071c25d81390e6e1cfc3a6880503c6453c0fbc54d0acd078e20e80071ffe2c6cb1e908f0b0618c49ab90cc838f452c07880071ffe0104acf41b788be0c148a34171a29603c40038fff0082452425f959e80cb452c07880071ffe01040b88ed900ca452498894a880cb05c476c914b01e2001c7ff80410126058c8a3873900c905c68a580f1000e3ffc0bf90cd02da412c0209360813702440038fff0082405c04d84bb24162c6c2c18129211d058e237922682bf3b6487991371d8e1e0a024c0071ffe06fc0244129800e3ffc0dd81190e261c543a687210332001c7ff81bb000207dc8a784fd144a2804094415d822e0e0a092c007122d048e0038fff023213b42a6916d023f160c9034043a096045c20740258a9a156417a914c8013487c79140078a8e45340a08025000200248a3800722963ebc7c480432292047c0918ed9202e01f438c854d0aa21d9c8a7904b09ee173c10590cd1b1e3c8c847808d07ca51b2091c11f000e452c2418252823f00248a380072296151c8a684630361010e003914b0012451c2a3914d24123b6423180072296482476c81411f5e3e240049147202e1c643b388010a8e45340a096290ace412c2a6811f02ba453c50c8042822b133c30b40078012001a021d08f1e464332003c1410002010c019841d085e4524a158f89097e001c08a8ed88087451c2a3914d08be050400081151db2010c3f887170ffe454480b856d1f121b3c30b84310c65010e07b8547229a117c27081250a2a3e2425d8042822b451c2a3914d08be01fe129848922a100262a3914d00123b64239807f2296057c129407f80123b6420d847880130024b13914a801300247c481150836001c25f914909f60a32003c547229a119480b871d0fea1c643b387150e4203ac0a0851509c6139426f914f22a6452450c80910e82423c89b8f23000e4332004c547229a050400091f50c2e3ebc26784bb2296452426f807f1db203dc23281250fe21fbc38b87dd2caa01cc03c90f300124b2c17b84992ae60f0425e407f80ae0004239807e822b106c2a3914d0002045408f81212096423c0fa81231f1202740b181510e961fd409296cb1db104960a08faf2296000430b8547229a03dc23281788247106c04e811f2096048484781f5024a048c08a8547229a058c0a892b1246a1d9438c8f23219a05c476c901708ca452c8a884f5246506c69048ed882f312ec267833d0a290126075901700921c648a78767134104a68998eb5226d041e0fa82690e9a207c95194a106324e0204dd01701d64f8200ac7cb04d2111c00a8150809303ec01d90170e2a1c643908767013252a479184bb0741009609980252296151c8a6809b020e451c094904b02be012476c80f7083605040c68c6d15fe083c0b185670ff6200413487191daa405cb2a8f7b038d058e2a793b9229d012604d80010091057e000846500923b62094c547229a00948a5812908ca057c76c41298136041c8a393bb0282489c8a4914f13ba35e47fa95de820f151c8a680252296117c129809ba2a211742a3914d004a452c00084310a8a10b424484711db2451c0218f8913a2185a021d0170e321c743b387f5008615342a8914f209605748668f23220e423c25f8b1b2291010e80b87191002159a012c0250002010c279852a8087010c22e8025000211b48a38547229a452404d914f018713dc295409b88321dda021c525004b00948a3842f2eee4542012c547229a10c4021815f004901f6231804a808713248a484e709aa3e2403e80630a8e453425d904b0aa24544866904b03e203b4000813b028206349ad940d21e644dc0218e7305be1c8c38492b106363b543cb913280fb151c8a684d509923e248a4817102ba3b64825805588c61544025d6a5202d009676c801788c6094a005c3f51db203dc9b4805300024b5426c90f329f251e417e91371d8e582c899400789ca138c8a98b9f229d000600b8f8901fe3b6402e8103226e00048a7800b219a07cc0b1914b000e138c02a859901d2033c0259133004a0bdc7638b810e261c643b38acf0436423c1a092bc809701740f984e321824d243b3871704360d2c5c0402580aa034412b83c3059d005e000914f001643340f981632296138c2cc80e9002e14543f98767042a00947ff800b219a001c06781b3036e11d2012c163229600048a7800b219a138c2cc80e9008206fc00b8feb0131005e00381632296) (q (ReplayFast.packedGroup 6 0x453400a845d242a302a00ac00f219a173410080071ffe00f40239149228e10642738015229603dc03987130f961f24b129085004a126200ad147001e433402391490e5a00542c184d5210a3e2425887de804b199c2c1948d22a5005600790cd0b9a000406140138fa21f5491a871d0f3e56d2005d04b0016452c25d9147001e433400080131f12005476c84830072453c0fc80248073173c2934025801e433400a8ed902fe45342a88483000e3ffc023914909ce018c00095b525624544a0691370a523c2427c9152802b011c8a4801500aa453200ac00f004a4332009d04b0016452c25d80472292451c273800f219a001c7ff8faf03a6423c0fa8013226e482476c803d01ea00548a6802588fe4fea00ac4630aa201cc00a871280273ebc02989ff27ed002e25d80071ffe045c0239149228e1064031800f219a022400084bf1f12014c7a494f9082606cc84781f5001603dc07e8ed9226e05fc1788301229a44cc87985512472090c9d1400b83ea001c7ff8117228e003c86680472292002c3a192b10e9e2df40cc83190b12453c10089ef0a0a454c18f8323226e0bc4899400b83ea141c0038fff022e011c8a4914709ce018c00790cd011256d42078551229e4534100817f1db2302c01e80730016041c389400f800e3ffc000801303e6003c8a5811f01f63e2401284bb285606cc10a8765256200e48a380bd008500e6007811f1f12009425d8053013658ca012c00f023e3e2404d802500ba22e2012c013001e452c07d8047229213a40f98089000e3ffc091936700724b0497e929d0ec24ac496381b3036a070410d908f015e451c05e8c0b20960094aba40af801e452c7138e29083602bc825815d22a619f490240af8002003c08f8f8900a602bc16b808b024e504c01b83af078e08fc15b91328247026c091904b02e202f45aa9153063e05b489b40bd801e452c8a3818b1816117c05e418b808e452420c8717257e003c8a580fb000e3ffc45980252ad23b620b8c00f023e3e24029808b0026452c07d81f30b5e011c0038fff00021d9410a821b036606d41a080af211e44dc1788301024e3fd4530955d0b3d048e18c800f0026452c07d81f30002048c89b816d22a605749588765253505760038fff022e026c0ae801282db0c64007811f1f12014c00083232266536417884d908060d72091c00f229619f4091915282bb103c5aa91468247001c7ff81170026003c8a580fb03e60d048a8821b07821d948a392b1081d026e04d809d228d026e22e800f023e3e24009914b01f607cc02391490002106404d914d0a9a22cc3e892bf0ece1fc40919604804b009400940bd82da4532007c01303e6001c7ff815d001e412c0d88cd7256248d43b2871903160c6405e821307ea482476c8171269d06c62ac855682f30234000831901ce13e48a9832306a1003e9048179211e083c007818b808e45249048ed900ba057400984e903e60224596400f824e080c046800700020c6407384f922a60c7c191913722664faca6b83d5001e07aa0bcced901e6001c7ff805d02ba011c8a4801309d207cc0448589273e18c4952874d0e621d8418c821307ea05c619f93eb226d05be01e816390a24b6475c415d800e3ffc0d981bf028f3ebc7c44013808e45248a7801309ce137c8a3944f2295048e0d981792855004e0a381b1028e048c8a6801308c6155a009c0f3000e3ffc01e914f041a00040a384f7141e44cc42887150e42004c7c481bf012e3ad416b913706565012009c715252a1c4c3c0871701e6001c7ff803d00ba083400084f7141e44cc023914901164cf47d789eb15f6279c16b81b322a6227418c91372b5e2a9415d9483002607bc9c84147824645348a780472292001c7ff80012296047c07d8f89011627ac8a981471db200f423288510e261c7433e80530f021fd489b8179016653641b082d7226643cc12195ae828f4544244811f028d048e8a78f050136048c0ae811f028e302a0aed14f013600041cf4147869a3e22091c09b04a5047e0038fff037e012204dc48522a101fe2c184b8808f011c0038fff00fe3e240b1914702e2452c02480f1037e06ec866908f02fe3b646058ba70e2605a48258a9b028e453a03fc0470aee37d2023d14d008e001c48b914b036e01fa023c15d229e011c847809b1f124534249811f2296078c8a38faf0366048a0aec09b1f12133c9f28129800e1522023c09b1f12011c8a784fd0b365542092cfb313a9011e092914b01363e248a68493000e3ffc08f815d0252074c86681f3083a03ec10a876525621ffca7f904b0406049c26781b703ee024400080e7008e12ca094c09b1f12124c092914b0252047a0aec09b1f12124c092914b023e06cc094c4cf1351047e76c80f7038d011e02395cb006e0ce49c9409b81360864866409ba29a02440038fff04f63b6404d914708c6405c0ae908f037604a408f804882bb09ec2498211229e166c396849304f608448a7809b228e452c02481b326e2057204dc49304f608448a78ed9000e026c847816f009206cc9b8818a8137108c0038fff03760c1404d427b84f60004b82427b800e245c8a380071ffe452c02481b30376423c0b2815da096001c7ff815d229e166c50c92bb006657c491283bd26c9057627081f902b908660038fff037e245c02442119db203ac0e341e3800e) (ReplayFast.packedGroup 6 0x1514707404b84f20e0435d83ad0da6442c434840d1675012602384890c65011e0218135007209e41ac9117230a38c459d83ad0702011c024804b00aa417402e817700a2405202ec279230a015482e911704ca083c2b08f0110ce061c1c6829900ba05040358aaf1679017607983811c620174039871304d24f44865405d8d9a11742328463232a2bf48c74055872605ac433405184ca40cc08b88710e864a54028920480970e04718918504f2445c2b08b4716be09bc0258f0102ee05ac80a905d022e21c43a19295176e1ae44748051838204e2025c20f0702461403680f3072201c40c3905d0e2604cc0f882692196053c35c836920c901261ac8135230a43840b3905d075a00e413c91171676011c2fd838102fa3c041ff87c110c21b4c35c8173202a045c0a9874925220a441c79142808f09e488b804707fe1f0443086d30d6e30d4a9a8ca0808f0e047189185008e3c040bb816b202a417443881f125621d940248bcf0d6e23a44cd81c12c09012613c9117009230d41318ca0809346147808177202a05ac82e88710e864a5408b8279222e38c435b804928423eb41a684312b9501269f681c111d1011e8c28279071e01b44338bcf0d6e1c2a021c1350072010c1438b3a808704d413c8359132a15dc889403986b209e4606866d132a27348198039008e30341ac8e1f0092012c02188ab16c9010e70f88ab0086319a025cbef11ae2d32024cc0d06b2442c1d68049127a2bb2024cc0d06b2442c1d6838108ba17ec0248b9b18ce21fc025877b10964a8415786890e2603dcab495d2809301244868aec809315f4889838108ba17ec02485ab0ada200c948804b0ed6325a025c87f044a1dec50f82ac809301244958ac8809321fc3df940a808f303413c866d06b2265401c903318722f4c6b28043140624ac59740439c3e43ba01cc35904f23034336910b132a0eb44e6804300723792021c76b12f100e61ac8279181a19b470f88ab193d009600988ba802b0fbc9c4401386721eea007cea120fe0aa4841400b85421b24aa44007a81e2262000c007013a0002003c001083648ec9759285000214047c04001801e43340058165001e433400591471db200042318169229900060038fff007a005400981b30002011c8a491470832018c00790cd0112012ca4387731f121f5494a81d30e3a423c03b9569023203d43808137226e097c9fb90f300a227fa00ac015001e433400581651815005600790cd2296002c00a80f70071005602391490002451ca4387d50e3a003c866800b000e3ffcab48038802700040059147001e43340239149000e3ffc009914b02ca3b64605803d01ee057a009c001001e433400580472292451c0b28ed902d2453403e81468003003c8669147000e00548a6854d229e00048a592730e59000600a800b001e433400381fd000254dc2a44001a28e00548a6800b001e4334009802502ca3b6423180071ffe00f407b80730e261c5439087c9000207f411e815900863e247a4805309b248fc86a4043801e433400581fd228e011c8a480071ffe472425f908f2c724212012d147002a45342a6914f0026003c866800b008e452427385cf2296117c012803982ca3b62012c00f219a011c8a480071ffe00f407b80730e3a1fd428a84bb097e3d247c44015801e43340b4800a8027003c866800b02d2004c76c81b3228e4534231854d229e009400a80531f1100968a3914d0a9a453c0098ed9228e4534231800f219a002c0fe81292a6e002c09580071ffe00f40d9800f219a011c8a491470832018c04480151f12022c0e98025211e452c08c80f700e61c4c20f86fd047e00da012c3ef13d9005600790cd008e45248a3841909ce0004024901709ee1cb43898a250b061be43e4889d0939004e00790cd02ca002e8a3800f219a412c009800b0aa205fc8a6400b8026002c0038fff2096045c0239149228e10642738063001e43340448025290e00543a187dd0e42421424c85830c6a00e48a78589211e010c0d981d31f12010404c80ef013e1c0489b82d7047e0acc16891328087003c86681fb03f2001c7ff8117008e45242738089035e05fc8a6845f22964544a068faf02f244dc98d8f8880731be48a3804722921064273904b0016009422680150e861f7424c85e5210a521c22e8013000e3ffc08b8063011200047138e2922a622742ff934321e6011438082450072162c847403980c6011c8a48089000e3ffc08b8419008a1c0411f84e70fba126431a83c72b6500560239149228e412c0058025290e117420c84e70026001c7ff811700c6003c8668089000256d4b54840f1daa07b41c0914f211e4d0c8798045002a12643ef8703047e090c89984f128fa289419883c728f6102c20285c50dee06bc67c82fd27ed0056000808d13d6011c31a8014804b001c7ff8117008e452420c84e700021f343e887dd246a12642078ed50c6a453c847808d13d6005644e84f1078e1bdc7ad4013a096451c0239149000e3ffc76c803d002a00940099486804b00540038fff1db200f4005904b022e011c8a491470832139c031800f219a022422e8c0b08c645348a8860b22a600948a781f9081e4e8c3a1874b047e1f743ea8499089a18d444e866b0f9e03d407591371f120bc41684025801e485486640159db2002c8259147001e43342ac8551229e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4c0a289de828f32643588169193601544ad81470d22178436984c710be19bc4b188492726323c05f882d027a2b020a3cc990862051a0b6cc9902da195c64f416d80aa05a464d8661017a053e2638c61029e326205ec66f2d1e212405e4169993231845ae81658696057e93c95c482b31ba41f480be80ab01546308ab317ce059464d8b5d24f23a7c64c405596ba05a463680550506059464d8be7068a3264679840080ab056464f805514ae310a02ac15f02ca015464d416984f233cc22e816517ce0d140b4862f222d05a622e816502b2327c0af81690c5e0e9a0b4c45d02ca3a6cb66845d02ca18bcb6b416582b2327c0b6862918da05a40b2416d82b2327c36f83ab02d9059664c8ab302b2327c1ac8cf304f205b49d8804902c905b6559835919e609e488b416982b2327c362889482cb2d745f38c9919e60abc3bd8823131d057e0ac83ab193d05764838c9e82b332640ac83bb18c2310c35d941517cd056636783df00710556337872482a749b45ae414f94e620ac1288b5c828f321444085f4826f064cb76412b825609c41a382eb0d6604dc1bf81bf038a550209bc7a50f3a1bb43df81c3124104ae13886b30f1e1e543c892530f860dfc1bc89210d320704376412985da37dc5404123a3e6431208fc9392d5d04661a282630efa4bea083c26b20e617e207dc5b90d2e235a07bd0190db640b2076c34b2d0103a6748813313610316135834b055e22943bd40bf9a42314c05f8cab170a030e13590f524c102fe05f89071a4902fe62983b31a4102f61618554804b14e42d284cd1455004e3d98f710b7a251c05e823103a257d42d186a30026128c01240bd8b7a251cb3588e3017a02fc9378d9f0d462ad205fc5bd017e1a8c2cf95f50186174c1f58c0e818705d44a340bf928e05d42d340bd8b7a251c1f883e928da240205dc26b178d02bea118cea813f1bb4a3187c70a0e459204ed39904f1026e358870481330f7c1dd409180823c32046d657169e2cdc1388b7480fb0efc378407b8cda4482038c42f1601018e11d822707c21f6c073405585120002028c3d7015a07a44a7404f8696235c93c8697119d0126232967c808f09ac46b86992b1d00f6333834b269500e61ac8279008e012401c803d2456012c88583ad0702265422e9117219e17e4a5d8a172cfa20ac23884890d7213943bf910d1d8a2d6422580f7055a1f4c3ea832525221c742a9404b868e0d145a94049808e00f401c804900965a0c5f3404b84f200e401e80470092433c02583ad217a2f745f5834b132a24ac3b58a9917ca16ac6d2404b84f200e401e804700920d64885834b217a2f72024d0bd1669011e0278279007233cc59d8047068e0d2c1ac9579007a40cc025885f1046012432b842f086e10c40c28a730bea18cc5a488d30bba1b3447f8b9d0c4501260248b3e80971b4c35c8b40809321842c088c71211011e023803d007201249158878808f00f401c86b90da6217c4118051008e04cc025945520c9012e01c803d00aa012c59a405580721ae436988690f8e49b459d4051807200f435c899b0a0e3cdc33283590c66259c2b18aef009f15cc679404b96763ce4024cb5904ce2f8a023c0390da621a43e3803d1e6e1994430899b08ba40cc13c8359009218b44e691851c62405402383ac809340cca5d8049075a195c0ab807b19e5012636988690f8e3cdc33288611336117402591851c624054023c045009205f40b590e120ba03ec0234049a02a46141c085071e0203dcb2a83910e264174024826915de21c40c090e080972cec4cd8f370912012c0288055009e2c0c0c3405588ba121433291811dfa0e4c07b87eb227d014621d86cd0da621a43e3885f10463cdc33282790ac2012467981590bea54442ee88d30c4e3fb41c9839b0532063c97b822d006e10cc0de404b870217ec36988690f8e1174025804908e20e0477b917b01ee0e4c22a913880971174025804f8afa33ca025c5fb1dfa462c07b861908aa44fa024cb3b0ac242c40c34047a6c207043824043a21a1544820403d807209e41ac81350086011c31686330bf6012402783ad0702012c861817302ce05f47fc90411d8a00f42a88070807b045c01e845d2d5248d438c8073017602fca6d93e308ee4432025c0390086011c3198049026a2cec679804b0ac225a4998404f826a0d6486c8279221633cc025c279045a0152024c0470c6611743168043026a00e413c83590092012c02883ad009e3b14031807d0722410203ec45d10a21c4c13496df00e311c48864063807a3fe4240847102c2444488680c52081013e0278265168e09bc5af404f88ba01441078561009e0e440c34055886201aa027c05501d203ec07680f31df63974679804f0a3a02ca02ac45d00a205842fd805500c601c47478f031dee184cb6f85511dae1d243a5824125221f54738829480e317ec42884550e2609a4038861323225b7c82f4071a0925b7c89c40638bf6184430c8f0308aa451202ac45d00a205842fd80551d1e07c40aa8ef7041e158423b805d8bb633ca02ac45d10a21c4c2fd845d08aa05842388055071e44e202ac2690f9619942fd96252dbe415c048841d233a3842028c20f0bf6158413c910b031a063c77a803f01e6214422a871300021f2c3098619230e45ec9ee84ef089258942a6841722fa460c04881431b1e) (ReplayFast.packedGroup 6 0x12ec2d490091471009604080850112020c0438a1126ca512c012878b1472201c108883e85bb020c04382e9137a1e3c804925305ba42441f4897c85bb020c04382e90f1e20942d4898f11dd0b4649889bd123e40242d48926857715c416882bb134651243ca879110a61f0c1a38921041e31c2168c081010a022449189150c7e0a543db8133101e51ac2a489270d46296441f42bb810a020c043863f1f821ed413187912896237a149c79128950a461488f4705a224ec16e8a7905760214a26896f137e0a4cb4b42d1857648fa150c2a10b250aee16e8a790576230c377896f016a16b450d91eb12760b4453642dd92de0aec461939912760b7437883cd137e18fc149c7b50f220a4a16ec0b50cba16b450d42d18106021ca208a7105d10b3e17490eb0f1d0aee4448290856718fc4b742a18a6628ca14aca630c7d0a4e041808705d229b2148d58314b9078e5b681e305174fbc0ab41e3850a0eec1458657180e2fd460886bb0da621943868a8d0d120d2c0f1423d8d4e14f429c853b047a47440a280368517055c32b8b6d05160eec146c6cf00710a2e1eb8f61070d067e1eb837d197e067a143d41914890a16915814e84f709e47fe426f95ee01aa0f9c1f3029d02be057814e84db08f413e4267883645aa132c8c114fa0a941538b99153a3cea12fd301062d08f601a865f0be60b1c11e4245806e2914b434221a206088401b423d8caa4a3c32c423b86f2053a113c04d14090886126824b1f9e492a10ac2152771086e1978e9b061d08663618424842b14049df86292445084e3738388842316bc796420386164fda100c9ad212107f6135893683f74a1429a402b805658320f2ce971e56156478b41a99d6e08720c5d5b7098d062635889e280cb158403281890352062c6ce93d083170f740c541a98312062c0d483cd002607945b683d3111237245898c871b6e2edc6888c1d04c634120fbc25d11d2176461f41e587be062a0d4c189002626140c59097189613dc4448065035210c4291806b04ba32542ec895083531bc484b8c4b09ee06a4065829320a106a644481a9085e1ea20d4cc4b2412422c0a1909709ee222449f86f7192a066403585452451062e0c58065035228bc96b8a288353062c0c48013130a06242b080670d9605242d780130316019435788e910ea1a4c35b8357101e163c0d48bdb046e06643fc810515ca01ac12e83e90bb2320c62741a987d2344c70e8f10833308dc29087f88317019c0c4806527a2004c1f496e0831306245b6818b1bc61b9435c806511d1062e0c4806519a236d46e14189831204cc03285f1029d0626032818b04ba06240cc418b829e1584939941f00ca17620c4c43103121584939941f00ca01ac00c96c7086a31bc5348675106d06260c4856124e6507c032814f0352062c03541a980ca10c40cccd8525ae3b720c4c56124e6507c032819927a219d40c48c87176e098c60e41998ac2221c29e9273283e01943578e3707ae41b4049885527a219d43f38dc91b6e13146c941898bb227f447440658332004c0cc81a903ee16a40c481e5045a43a443d8141174a061403281fb0d72544445a9683175d07ee5b68aed1b2907960c48561033206a41168ae521d2269c0a0868b09aa079426989f72ad906260cc81a9031207be57290e9051506260d48199031208b4874887b02822e94032418983ee16a42b081990352284c11690e9134e05045d2853d03de2b2c1f5818883ef06640d481f71112019a0fbc1f706ae544445a9683178907de0cc81a903f621ec1ab86d310ca1c3442f88391bae366c0fb826d15da37520fdc43103ef094c2b18db6835307ec0d481f70d72158c369885f104607f410094b904ba22b403542019c3210c458241fd8ac616ac8cd8e19086235fa0fbc1fb035207dc0fe85ab06ae54420fec1fb157a5a0c54541fb83520ddc0d48563115a340a0fbcb170b5636ea0d4c013033307dc0cc8ad11622158c21892aa833307dc2b09273026606646c2814f1f463b720ccc53924e6549c218842d0332383403581a9223e384c35a951083ef15845b181f71b0a07ec5278f7883f707dc0a0814f1b0a1cf41298b6d14e642f4915856307be20ac12e8c1b1322351a0fbc43120ee293ca8891a083e74b8405f41ef8746176a0f6ca911506077c54941c997323cec15585650ff61f2ca4381c8801f003c75382a51d4507a630893b9215d078ea1f8b4483a31b0c47541cba5be02fa0e3cbf707762fea07ed4b9098d03bea1280fd01de3992015c03100562cf20e1d1e10a9106f618d8243295506de362927e836309c40e541afa49212ca0ccc4310441063e3728eb6804b0694012418d87a214e4a008a2d034a063420e943d0d0249920c6ca670749062e12e85d8801b003430e414587ae05120c4c0132b7105fe0fa964882f30f5c18a4175840a2b3a006c671001905b601f8188811f023c4ba414d8d8205320aec4f9080d05662bc927282ab54bc67541538e1a1f9c41385f50bba26220a7c14f07be051a0a7cc99028e0eecac18c9e828f053c0ac80bf028e055488c8c6102a6326496e87be82b305a464d884900a905569f78054828f05b40ae816d028e158436b885f104621840ac8c990d6205a464d805512b6055438291a512c605c20aac6d710be208c0aa817194e6131a0aac96307ae19bc0aa884916a2)) (q (ReplayFast.packedGroup 6 0x53c0428089144614cc2c988110f7218fca2d80be824f04fc001812702de05d64aa85ab112505be04080b30d86049c2b881490b5e04fc001816f02ea0f3ca2e96071c32340ca2085e1107620944678d7a82eb226c2d589aa82df02cc0018291010a022431f82950f6e04cc4078f450a62165445489cf03821ebc8f28986824f02cc361813f000602040428089010602d42b8945b029216bc09388110b2222a44aa89ab0c7e0a543db81330eba07341078074824f02d4059945b027e000c042875f0f72049c31f961323ca2502093c0850106226c09381cc827f04fc0acc013029d04fe059801302de058c0ac8085010602fc1e781750f461d7409f91eb11ce073a0bac13f1fdd05be0ac8013017e0fa44c641638006004c45741598166004c0a78295027f04cc0ac412f8b5a21ba059c0b300262972059c003118602140418a470b5602cc0e68a5d024f083c05cc1cf026601d2059c003118616ac04280890eae201c15040758ff215ccaf08faf240e175c49c8f668007000c05c878b100e01d452392d3056626fc059893b0522279409385a9143626f453641278dce0214044806f0d1a164a03ac01300e902e600180b312760a44a2489e4816701d400980030172286c0448083148e02cc2d489e1101902e605c800303664ca403a829113ca02b45368127148e02cc405880d104a20f4386944114f2122c12e890b28e2550c25683fa824f02b404081a524a227147b38fd5044612842dd40b9800626fc001807505661edc40780b30026291a059c003010a022451985330b2616a49018a1a80eb000c52e406f8106021c77340038522000c03a8a3500de319450685a9016a551203ac06f034a02e400c8d8707a2020436186f10c8e0a1c5c6406f81721b0c093924900ea01bc85789b7076204bc0598cbd027e4134188413f9faa0214043864311f242644e98347125902ce1f880b2825f193c14040b38102039c1c08085010e3f5484d89ef01fe040c1c8838f10c501be042808700ea02e4093812f1faa02cc03790a10df2428c10692490d8602042e4813f2be60294073832b0cfa426209fc429010a021c356813f0716426a09fc087010a428cb5d8779211a3dcc1fd96030c024272059c127017201d409786f90852021c04290a3041a3f5492486c301021724afb84af027e195435686ef283202cc52f8ae0827f021404385eb0be60fecb01909d0c0256ac846412fa4921b0c10685972c6d01d609386c3017201d4140864f215e13c4b1b4075827e049c09786c30de20764166816f00e904fe093812f059a492436180810106021c85789b7040a190c1f9876f094e068c7ca838b20fa06bc21b846b0cf504be92481db0de2134445e8643059a42ba093c127040a570ca9c41278172049c36180850112021c84f8281249a58dc1988021025e42bc62d865d016614e4920412f81120214043909f01724934125908904b224748498281024e47dc47c90a7054a23d2093c6c3010602240438f9905023d9c926963704ae13c47e3967f1f6210943938fb906b23d5c2ac8fa5154e23b205cc0890106021c05c812702c604fc0cd8f991ece42bc4db95b902ea00c4097864d05a9066e92481270172066c7ea86c3240605d4550419b827e058c0939003215d04fe106812702c602e480886c31ece1eb4a4989f700621ab42e480830112021c7cc80e50a0a14045d9813f07f5058e632816282df020c04383a91f29058e09380b902c61b0c92493c515420b241e28fd482c702e40418089010e3e641e38f66827f3f2414e8f8c824f02e41eb8081010a020c0438127034a066c3408f6703ce3d7c16282c118ca3d34535813f095648c2093d20301720f5c29c8083010e1b0c4a996071eb63f549eb82cd035e4e2483e838b1f2902e61eb80ad0172049cb038a2a824f02e405683d7010a022404392012c0e0bf49e2909e824329541ba83ed024903064d1863f129502e60eb80ad07ae1bc417e80b91bea1494044808722ee283428689f2817315d405a9273141a16a451a400383660a4406080850112021c00183d724061bc409082fd024e427c0eb81d32016435c2b880b90bb611740b784831ddd049e9f792032bf238b2090d3ef240604849eb8013278904862b880811e5a04847b383d70de20be417984f1066251f41e386c719f104869f79203024257e49f7920326ba517c834853f0b4104869f792030242069425a945f26b904869f781210b3a166c7a2940928dd04867fb90230f59000e14880028173074c2ed95eb120900960ee8f82800726040938211004a08b4291857b149606cc2eb8a1d03aa075c241845d0006166c58d842b006a4f94a9d81210172020c04382bd096a1924321925d21da396c7be8f971f3e0a7c3f58f868007000c060808901063ddc0b18e6283ab15ec2918a1d0dde07acae59461003e175c1038f43030d049e1088025149615ec37881d50462175c0f081d9040e049c0c3848d22bd049e0938f4283c315ec2eb83d114960aec0f095cb28c2007c0c3820b1e850aee1fd80850106021c7af8f67123a28c47ae8f6d0c023d9423b8f6a846302042e78b2083ab1bc41e883fb010a020c04385db0ba64ebc11893f703aa3d7c7b384c3123a3db47ae86012c063d92108c431004b009417290e90de100962b890e90de202d415d86f105a20b744eb8a27004a) (q (ReplayFast.packedGroup 6 0x1a649684003800605b20bac003064d032600180c882df000c39841658006207a0afc0cb2d9504fe378939d292904662e08a0e81ab3a1c10d40c1aa2a05e205cc6c303fe170c2ea86db0a5d027e01e845d0172027c56987db272d02e60248f4714764bbc55180b8813f012404f91e519b9027e2bf803d08ba3d1c36183810a5e18bc3ed804919220d946db86c11aa62f041a586b31476030436a94b12756097406a87db06961dc404f8119150e039c19a90451e762e6493685dd0a96215c3df4119846e176c290810515ca340a06ad217069a05f418685db0ee2042c50740c1807a2f046488c2504f2098c06a8118817328043fc80b3823632ba027cf170db63c6a024c6c3007a11740598049120e22542bc915f0c5e030436a804f172232d4a858d56809f1b0c44a803d08ba065c48386d50fb615e43b8915f009e51740cc8b6f15e602e447885ed150e411205cc26b069602e2027c13f009e0e14a858e18827f2f146bd92d6818300f422e857922be18bc02480b3018204fc8d48bbf04d60d2cb3e413f8af2457c3618895120e00f422e91eb0cc2517421793ff017a2dbc0f485ed208a19dc0e884b9019e14b497784db2d960c241328bbe81831b0c44a8d50811321fc9d4404981661b0c483889506b201245c88cb5180a424462387a0809324243618895011215e413c9113007a012493c95a1168502ce01e86c308ba22542bc8c5f22be2d6c317834b0166242405cd2790bf102ce361889518be2d6c1a5857922be241c4ab803d0d6211740a787db032e1b543b885ed157e47144d28c770332517421780e716de1dd2023c3e900cd00f6060803d008e02cc12980b9027e42f412e8431027e0a8c1ab815e82c703440698a5282bf0f5ca8386ff1572141c4cd833b07de019c161936a827f04fc68c84311c3a340c137413f879e0fa4b0380668173373c0599683177d011e05980b904ba0f4c02340b9948642f405c4047a3d6016a01ec0c1007a011a093c57d066500f601e8d81024e04fc218857706662c3a09fd39926c629242bb8dd90a3606a2093c3d323d600f4059939926c6377c79e91c70e0a20946ec8fdf178d011e01e8d81018202cc09f8bc70cbe376402381270de1011e02388d7043a21246a2413f807a02cc6ef8dd91ab22f1c7ef82511055049e1eb8431161d031635d94148183030401e8038818302cc01e8253018230ac5e38dd9068a0894158887f0ef6564c14183df19c62ce4a858ddf0cde113c8f840c18182242485e40c1978230941318a4301730f7c66e40b3807a325c5ad80b318be0d5c369825110d102ce64b83df0776324201ec253007a4a046498c910aea2d6cabe816518bd00f62ba957d250200f419d808901662f045e1890716e20d94ac7825d01720f3c2ae91eb178a4eb40c78667109635ecab0867f0a0e260205cd28117862f042ef8b83086202e46bd8e1d2ac102e6374895c81670d2c6aa8d5314b60d9c1b280b2811351fca2b8c04807b15d4abe9281007a022405c8d55180a11844838cb481734a042ba957d007a022493c80b9184e375413185f8817315d493c92812afa00f4044906b184a11844838cdc811302245a1403d8aea55f4940803d17822f0c0af8b90807b15d4abe9281007a37546aa826b009e49e4a5c8ddb27de2c7c2188c7e807b15d4abe80b91aa6241c66e92db007a34643408dd68173296c835836706ca49e4059ccfd07d232d2044cbc1178606c45c84049869609ac02480c4810f0b6c16f9104810b1324259408388be094a040c66717ad01d66f08bc905123392037c0131bc9014609980508007000c037885f01021b4c35c87bf24da23b2037c08300de01d44a28085010e1ec41db408380ea1e340408083010e512c487407580ea1ec400180b3217a0222059c7b10c7e01d4044826b11b101d6037808100060fd4146406f8d0202e4001807500de510203ac00301020fd4033807510be1ec41f480b280df20ec430806e817301d442f87b1000602041fa806707d2022205ac6e51081020600180b501021aec35c89828103000c04086d28113257c31f89b28103217c0408003016a0eec05c808905ae27a491f4089907202240438641278627ec34d869d07f6199440487b1010a02240438f810b5e0f742ca83b91356004c05f40b980060eec49880030776217c3c68083010e0b9c1a288fa816b0f7c04040b3898e18fc4dc40818166217c3d8808107d20302059c0030da61ae44e44081929625dc05989190102275a059c00312ee1aec03386d310be1ec434080c08103020c04382ce80eb000c037c0650dad000e001829111be000c148894b00de25dc05a89190106262a037c9070165000e05a8003121e02d4001892d0006020405a88c90026249c37385ab11ae24c2001c083010e01bc05c820f11ea000c149875a8007020400180850106004c47780750b5645ca05cc3472572020c0438eb080df01bc1318ebe80df0d0c0408083010e0b84093806f0171049e3c887c325e502e604083430106021c17087930eba000c042820f029e004c0ba80b880df1acc1a38083010e512c3c887c307fe1e3c929827706fe1a640e0806e810302cc09385710522000c44f80b5111a020404280890106021ca25878b100e058c45486c30292229c2d7883e824f000c45740b58006049c4578127027e28d42d580b5024e) (ReplayFast.packedGroup 6 0x1acc07e834b28c60fa46a24127816205a404f8c9681fb030c05881ab1ab102c6058815701ba217c07e806b04ba53a42338da481fb030c367803902d20d5c058815701ba217c07e887f217a09740d48823030a29cc04e81271bb506a649487070cc20cec46e8b5681fb02c40ab895702d215cc59e80fd04ba070c64981af0351070e0c280b0835f0dbc4ab816905324c9c09340fd8162055c4ab816901ba217c411809d01f906a6061828c8163324458e80c30d9e00e40d48a3b02d206bc06e8865106636dc01e809d1bae049c0588dd483732cf40188021085e17a416282452daa070a0d8c3cf044106be0358d0102d906ae04f81688353030c092815719b905a60d4814f017e1ba46e780491ba60d5c0b488e8835306a40248dce83530fa466d8dd3018604920c1c26b114905a6b4187bc81870f7c0614095992e09c45918b0f1b42025441440c38032560c6ec8ce3192e030c5e341258702055c06281251a5201ac0b68c62824b0e040ab80c51ab60e04062815713b2019c04ec573167a17cc01880210cba1dc40cc81831f66027407340c5835217ec367862d070206a409280c50862055c64385fb04a64a142228563238215cc64c40c58d760e040ab8067024a1b4c42f87b11486142c12e81691626179c68880ab018a30720b4c125086204943678381035210bc2fd825308ae11141d691a2824b01ac12e83810352055c35d86af024a1b4c521885f00523244009816883530e040ab80670d761abc369885f0f6206a4521850b04ba01ac0d58a651656179c2188d27026200a46ea41ab8702019c521825d00d6197436786c9086218cc30141a98d761b4c43487c707ee0e040ab834b16bd0676367819c834307e42a785b6833b0b5c01c419b82820e7209fc6bf24da49a492f40bd8cbe02f2092c15715aa290c56141218d02038a051c08b014602a409081a1033a0492094c9f91081049e3ed83ef0cc20fc40098bdb014e50a477040e38032019a060ccc904a5016e02d82350d9219bc1ee8fed042e17ac1f081291929029666c8c212aae372a04ec2cb0f55016e02d8409013a00649cc807b84f201ea04ec05b0c59018e0fd825280b755f420488d50dbd00a63738ce0804f1abc97180dc80330f8c03181b9004e08ac013802907aa016c031809d0032548c26c91fe813b009c1ea93650372018e031822b004d018e1ee805b07be0eec01383d527de35bc03286d110be053c34f80be80b7009c0148e1500c6027402d8eed0b820f744bd405b804e018c04e802904660f74a9480a9015a0f5409f805a813b08cc06780e315b2049c28b4063804e385401481b907c60f841ee814b1b1a3bb40528cc2804f0f7c1dd802900c60f74060809d08a233b46b9845d004e00f204ec0c100c6362404e806a82df33cc0b740c187ba00a403183df077610c468181a880c7018c571806a80c71d141ee806307be0eec67686d310be1e74060802903360eec82181a3826622c4845419f9f3a1c12060c06307be0eec76e83bb19da053c6168ce50da2217c3ce94d280c70f7c1ee80290776067c33794b100c619940d180c1035606c40d78cac836328244cc41af8d5e0ad48d3869100ca45fa0d5c6cf1412071a060c88b00520eec68180c11895067e1dd80630d9258d40148f8107ba18846b7819f050601940d48f9d0da2217c42e89c7033506a60328d411ade45fa031c1a30fb60f84364963500520f4c1ee83df077606ac0d78f810b5e170c31081b100c606a40738415254e01ac330800d0182127a0d8c3bb1a821abc83c8683147622dc032860c83570f4c01483bb035606be8f58d0283570eec014866f296206ac5048992835700a433783bb29621be40d187db192a54b40fb806a83530d5464a41a380520f7c1dd83dd1a8235cc71e419f8bfa250a0cdc6af19222b0c4168c5481831f6c2908c948053066c1e991eb0336030401483dd00d63a641b5961127324a2a0cdc3dd002606e41ef83bb086235bc76e86d110be1e7405f93e719e608ea060c0290b8e1714115819b01823ccc0dc40c181820d4a0cdc02907be08ac1ea85c507ba10544238c95045206e40528c6a80530f740d1819b019e23340d18029149a066c0dc822f019e244c1ea865f06a6028c12f819e833729344898c948053068c1ee802907c623340358eb32732068a014c1a30d4628fc03586a107ba0f8c37a81a920ea00a40cd41a983461bd470386a3147e01ac3a986490de1068e29c85a103220f7c1dd801307ba35bc03286d119ca2fb4690419ba85e06aa0c7c1730a9105be0e5814e813331241448b648113371c6e080131b7202243738c8911ae2ee2044c0890b5216ac6ca9203162902266448dc7183e02646a5834701110266ac1821d0132371a0b6c25d02d905163b3816e81bb1b4c36b80dd00ca1ae434a86cf028a0f7c1f48d491a2200e45db926d0e2210fa0a2c0dd1b5e1b4a06ec6d700ca1b4c35b86b90d9e0514644819b0da61ae436b80650d6e32241ef866f12a21a4c36786af189e00e40a7896d07e2004c7c0835702c6320c2d780dd1579051636b80650d9e063c0a2819b87be212401c4145ad061b5c032818f0cde3fb491585610da61ae434a868f0d222d049c9819b06f604cc4ae8a050a9249cc58381451af5066ea8b87a0831f1b4c35b86b92d062ee20bcc92f050a29420b6c5d90d1e)))) (q (q (ReplayFast.packedGroup 6 0x3e607c90b920de409207cc0e701f20aa489a909522aa413c18d81f509ce154439740f9a01e41bc85440e79af6062c91788a3170d02a68e18fcb217e03dc5938587037607b2030c571001e485c022951500b209f4126824b06d6094c218824f0d86006c9ce80c90bb64d742e08a0101723d04009826d1142092411f8e9905ae018405440c987ae270c1f5906c8153004c0d680a9284a094c009803d147a0c64064887301f102a67338e8101523c82064d67701fa399c07380c881fb509458480f90e5242ec0dd902681f33e447d48f691eb23ef415481f509c205d2030c571008a003c02c921706d6176c13e824904960934127823f1d32545405c82d7002600f436186cf04da22849ae801b1e824e742d785c12cee280403081b3035a15b43fe8801258e1c6407c9425174d03e606480e71cba394c72d94a303260ada073c1bb00821ca475540c9800a39bc73e8e771cea39b407881f50326137c2874061808a3d04b3b806081870d3c73d40a980821ca2030c6cf0ada1ff43fd8801258e1c64007939d0ae2094c009826d036e1b0c13e92290a62092c126823f1d320daca8a804504ba0b5c01e822d147a06b40d8831900c2030c0548b0d15122aec83d8b0a81872b1440d8b2a8153142428891e302ca2e9c15c81951d4901865738adf23c62ba2022c00f0ae2485c8af817d256e176a007c571001e0114088810d0bb50116007832b0ae255f41af400f8d861c1c022830d001e013c2b88148809f170c08c400f8ae22a7c2b8915f008a1c1c796957d01a60c3436186cf009e0184087852323ca0cbc05486d50186003c71583990bda1ab2007c3cf0daa0c3419782530b5e034c06780d10562004c33286090c2200ac0ad819b030e047c09980c9173214dc79d82ab08c615a45d4800f0ffe493a064c03d0dce35ec073863d01922eda073c18917a240ec26340c98c7a048c5d640c380c2013c2b880a92afa479436a8045061a148c068939505a902a603085230ae2036a030c0452749013e0228521274901162b887071e5a170c2e0804f07d6011405487071e5a170c2e0804f01a2283c4a7915f00c218bc24086fe80c31b0c5258bdb2c5501163838f2d0b86170402780d107d6011412984312855013e4f780e7020a176a022c45d069a47943838f2d0b82170c90b915f2afa004c3618e4f16de2bccaa88faf0bb6099453e88c1041e05cc0b389ef06320114030804f0f123ab2027c03d0dce2a14061845f1e3e37ec02740c38dce3c4c6fc804e80c300f4373846508c61cac71f91b9150a013e2c39308808b0904030845d186e09fc022804f01ea4c1c38992a1276a5a7a027c04f1e423c9474b8eaf0832139c289843c81774bdc8b540b19a8e35240618c5d016234fc07c8b8f04d6060c05d877b01922aac13c8359055e0c4c036910b04a64ec436d846501b2114c88840c984d6517467d907b06ce4b7c6a6879b25a610fa061c0c90163317407c8d470162292c06140b19a8e094c05885a9014902c66a48d4701621ac4662927b25ae21d44ae884b180635343f4864a81f303e442f8d4918ba060c5c740f981f2353c06e809481f3353c4e58d4901f210c407e885f01ba019c0f18387125503f607c84311a9231744e5882310fe29cc60183871a99014696f92e104ba014207cc4311a9e35240ab80dd10be1e744118c5d00d60974a7540c9886234fa061cb8f0177352413580890186353c3cc8365017632ca061c0891a9202c42b880c3026615242988239120e32ca061cd4904d624dc04440b18dce0296009803c813f029464640958d9e0064033808d02ae4fbc01c408d803202346ad8019011a32e4092892b0032023465c81970249023600c806704a602546228993013e334c2b1841110be1e74046865f27de516c69a825d013a01aa046ccd30ac610444308013007a019c35780b1011a23942c08ccc811b31142b1841110be1e740468d348163004c01e86e70d5e067a04fcce5012b0064033863504a6049435d81b3012a027c0588edd0da249643228fa110be2174434805f03e21ec43d387c72c2625641fb811d063a091c9d080f90f0a1e1c5d192b1254a05fc0a880c90882157a058c09f012a02fc0908c2c813f00640ce40958032049403393ef125501262df81a71b1500f601e8049007a027c6e7403d807a117404a80fd024e02c40cb8dd0816303f404a803d08ba02c40cb8dce816302c4061812700ce53d406e4127812a4fbc07ec0c3007102ee8f780dc8163325c6ec80bb1bb202c49178c968163325c6ec80b11b4203f401e81271856143494f83dd1ab1049e05891c7007a11740cb809481fb02c404a8e1d238d02c60588d1f012a480c6158c9706ce00f422e8dd904e6540410e8ddf0c6617f2058c095137a376204ac1ab016237640b48185016206ac52480fd1a8a00f404e80950d0230aa07ec185035602c459181270d6603f40958c2b0cbe070c5878da110aa054c01e41c3835602c40b48185149202720c2c127035602c40c28ce306ca292459180fd02d24d8c6ef85731bb204ac2f08c2b1b7a1b040dc8b0f167a070c0998af51fde347c3ce92630f7e484a0e1d5e10a6211620dcd423132e0d220d7c50d04a506a60dc8038830b02c40d58a49024e05a40c2809d07d2377c5e38dd920f6347a0c2c0b103562f1c01e80b1035636842868b0f024e) (q (ReplayFast.packedGroup 6 0x7c5ca93ef0189007e037801f05162db200fc01f010e019406e885f104600bc53985f5098e1a4434b826b20c616a40528bca803f007c028802900d5021e03284a480a3037442f8823015100be00f836d00de0f5c017960716d900be06e885f104600a40b880dd10be208c00f8183239900a69f7806e804f033c0b1401f803e5174037401f8cae037442f8823005e007c01496e1004d007e00f865701ba217c3ce808725be09ac3d8806f00a200a441185f5007a16ac2f08a94810f007c047826b00de195c06e885f0052021cb708027007a16ac5414027804e195a047d0bd003d021e33083d7015a021c10f8031011e40a2043c8230266189453980868053007c014865701ba217c047c25d29d100a603780ab0cae037442f8823005200be365802e805301bc00c801f0092023c32b80dd10be1e7401e86e700524b7c1358cc5013a1ef2014c01f0cae037442f86af030600a4541408f80de0064066408784d62e2200fc019003e051a024d51521f5007e32b80dd10be208c054801900de02cc047865701ba217c35790fb003e4e4c163836f0be6096c05c86650a320a0c01e894900522b1200fc06f010e007c2a08049147e0b0c3f240b9858e16c2059c019011e195c06e885f104601bc06680a984ba17e2047c65701ba217c4118170803f007c35780dd10be0fa4217885d0fee1b3c01e931500523314218853d157a094c47f85630a662b14315928524ea11142c28e4f216d021e21790de8093007c33084a91c2e012477080a70e1d01be00c828c80c3167c01e40598d7223ca017d527085e10dc52f802f0be9004600882791d8900461a6817702d605f413c8f7f1ff2410400890c280ab004c02a86b300b237a46198b2900661b942f082712972209c14780bf10aa071424d834707ba358202cc01300aa1acc00c80e301ba05e429c86cb10be21a44308eb310461f1c035842f086e297c35685dd0bea30b46f18b251ab61b948f38704809f15ecabe40339bca004c01e80591b5a013c6b29033006630e437385a9296900ce00980330ae600f46e58533165e1b9c02c8dad206629bc0308d2b032601bc6f7812f12d64b4c2d7961322ae25b4678406f80662cbc009803d1b9614cc02c8dad20662daa030cdad002600f42d486e7194a40cc53783cf07d221bcb038cf1100e37bc7ed8365255a163410e85af21ed00ce009803d009e32940d98033125501666f281ef1bca004c01e8dcb0a6615cc02c8d2b165e004c01e8193009e35946528061041e46f2030c013007a40cc4b285d680b33794009857314de2cf402783730351013e1ee8ca51a5637940378889007a2cbc6259209211604cc09b40338d664ca4019856f04a6359437391eb1b5a16a4420884b01da2f4a019d329165e29bc027854900661984056813d28ea4f5412f404f82822cba019c6e71b5a00cc2d48fb4808b1acc437403394de1a8c11e853914b24492017c5dd1719008e18f83250559004608b8fd2801f15c4027915f00461204129800f267a446c9048507008a00d407c802f084200cc008957d00261dc4af58f430166061c099892b140e2cf4317852901a20a6c800866500b22e6479d82ab154e14dc23190591d4e002472e4059807a1b9c6bd818900c21a1402c95d316a5013e0118045005e173c7964023808a00d40178023242e176c0b98eea808b01143fc80a901b201149ae800f2afa446c4c092170172094c8af87e106b203e4008817d046e0994221804f010e232c543862e808b02a406c915f22361f8407c8011242e55f400784f9011e07fc0b3804526a5023e05480d90bae170c047802b1e85023e05485d70b86457c007911b241203643f0957d01f200440c3916b008b482412983590cca06643178a87011e011479d82ab08c65b1449240d9a42e55f488d915f090202e4244845d0fc2003c1ac866501f2004400986cf086a3d049ae84310ff258f411b81730392013c7a280452aba34f2054c0f9223600448af957d001e004c01e86e70d9e42bc2e180d908ba06dc240848906b2322c4c08f4108621fe4b1e820f039206246bd93090151036606c80da810f3e14761846508c63eec043918881b342bc2e1802b1e86003cabe835904a603e400892170d86418407e813302e615142ed9685072e141c2ee85ed020a036455582ab17bd041645f88cb126616e448840fda15e170c7a1800f2afa178c1168237088600747a240f9a2be0f0420d8215215d039e20d80c988e207a2054cb3b16d22e545a994c1172d01863738b3f0b52546a02cc6e7172a2eb42d48684808b55e446888e105c623f2008c279001f003c2b8915f06d600440228481185101162b88045215e003c90b915f06d6085400980110e5a4a9c4b9862f291617bc8004045808a00442e1857122be003ca8a80590c5e2a1c2908ae280b315c48af8481002101162b885d70ae2004400785cf2a2a3cb2008c0110ae2003c8af836b042a5ba48574011801e15c48af957d0d860164a8a836b04fa48a412785db0022117400d939d003a18ba008c571008a003c02c915f242e0dac2ed86c304fa0924125824d049e3a64a8a80b904ba0b5c009803d04a606dc218826d11424d7400d8f41273a170450080c9035a06c403080a901ce3a5478a8f1f1dbe3ab477d855109ce3a140fa80ef0021039ea1280f91f1e3e9c7e182a901cd) (ReplayFast.packedGroup 6 0x11409e8936808b00640a9804702920194a38834510561dfc15683df0131008e00c8023008a054c0d181fd025901160a985df00d604b40529399004e0204033863b07be0112011c62d02a6068c08d804f0cce008c013404f834600640a985df029251c402c862d00f6208c4258279023624dc03283450d0e27340818177009d016600c80592356011a011c019029251c441082790bbe0fd405283df00b64324011804702ae019a011c019029251c4415877f04f2008c03d81610cd2411c0bb805f03e23b4c57880f30289046e316814904f5013e027815302d2046c2be849102920ca40ae411ba61e540c992811b0afa2b1a0b4d325270d04b6444812d00a1052e46b8018820706bc06e4007882a1bc40818307000d04b60528f470e8a052a030c061025604b4b08412f9e7e061a03ec07d0255047e00f8548816b16a406c4087803e018200ac02900a20b5c00980b30dd2005406e8169016a1c14a8788310f7e021c08f814f0c6a1ba409792d3014a085c0c981532c2602b436586fb0cca49b41da83b721a61a7434a8606823f005406e8051002602cc374812f100e00a42d7814f014a064cb6480fc810f014400a80dd098e021c00980b3023e2daa0b4c087002a052c02841658fb64a640acccbd1121052e00980b3032603749cc84c7003203f42998af8802b053c00980b30dd200a4028811d014a1d140c980b501fa14cc376896b0f7216bcb0980ad0d960fc400a814b13b501de22e807680e71174039407988ba01e208cc45d0231044622e8110826f111412941318b0612da01ec5a1007904ae2d2803c8253171401e4123834a00f2042c4f301090486152969e81df0cec07740e18d623b4200ac0e10029000e07a800280270f3c8f5814f003203743408027002600f424a812102a6199c7b7412181ba1a040138013007a125400c80cd129a1a0401380dd002600f48198f8101fa16bc99d411f8a6603f2066c5a9010f056401e4055803240cc8714029824202e4014802700aa021c00c80cd20f6014202ac11f00a900a601480550cba240c04e411f8b56029205cd45d005f0f7401c4029823e054c02a86eb0052004c01e85ab0172021c01780510d7a14cc1b387e3003100a600c811f02a601543758013007a16ac05c802f00a214cc138826106ca0fa4014411f823e048602a80130255047e08f803d0b56198409186f0823f004c02ac01902ca054c09b811f00aa517409491cb015501560b28153026e047c21881212a4e02a4138947110561e9496f837f025204c402a416580320594054811f0242258c01381370bc209c42fb882b0f4a01541bf4165823e5174094811f024204dc1b38963004e02ac81a801882c71a9c329415da25243fc300913082af084c0224033926a00f200cc0190065027e00c809e82ab00640aa40998032026203dc01900f5020600c8080815f00640574153803208720a4c0190cd9051e00c9586827b00648dd41378032327a095c019161d04a600c8d24824f00646c1412580323952091c0192651048600c91b0823f00648ad411d803225c208cc0190ad5044600c856c821f006466c410d80323452082c0191b8903f600c8c8c81f3006467f40ed80323582071c019199d037600c8c8081b700646cb40d98032369a066c019152d031600c8b288173006455840b58032319a059c01918b102b600c8c48815700645e640a9803230ca053c01919d5025600c8d0e811f0064600408d80322702043c01915d501be00c8b8a80d700645d8406780322ef2032c01917dd016600c8b4c80a30064564404780322d92022c01916f500be00c8b188053006456d4027804e0fa40144027803237a400c8cf70066004c01e8027166616ac9b184c70d661bb43d28fd6805300646f48019004e2ccc009803d0b5634bc0c984c706ce395402292d30769009e00c8de912560064009803d098e009c697888907ae480c6b48db30b520b62013c027002605040c64027804e00649b1803d098e0fa467b80330d6629ecaa289bd1b66198c2c085a9104a508c09980290fb6571410e402987da0fac7ec4027803237a200fc5390079006636780190072007c9f78026803f014406e801f00520064017804680a300bc00c8125003e3392017c06f004e007c0098051011a00bc035843504d9014603780270cbe1bc41e78013007a006402c80dd10be2184024879d12da0664035933700a10166013805907d2007c62a86e912c22b0c06e88610d5e0dc463d809d1931016600f8c4500320492028c01f0d5e1604686400d8c660032017c4310129009e01780e30d96006401486cf00720124028802707d628f40cb4027802600f490180e301ba218442e801f0d5e009c2c08bdb1a1a36ac63d8d931b520162028c019003e038c06e804790d21f1c9368d5a805f038c06e88690f8e217c3ce80190052007c36786af007200bc6f18d5b164a566c05a911f038251740f9402f8d9e006401c804901c6037442f801307e2011c01786610de20144072815d0b82109a028c01307ce034c053852106b500be00f86af1a0604a2014c019005e007c5488bc90052037442f86af00a22e1c009882d0079014602886cf28ba00e2028c02f003e2d7c0358d7702d900be01480dd10c2007c36786af005e006401c9203175a1604052402f803e2f22014c01900ce007c3678b750072))) (q (ReplayFast.packedGroup 6 0x15e4000403f807e01ba025c3a9000100fe000804b0012017c02e83a9000218a402f86d902e601e486880f3007e592c032403f808a44f41ac803f06060bfa01fc0450d5644f41ac82d701e62a8c031803f00e61c4c3c0807b226a090c55b80a1075e122c15b832d0646458a03dc2f305de1bc203cc0010c52322a03ac5452b19018e87c8e9b22210176025805d00c60004153862900ee59f44f88c4480d701141ac82792221018e02e82a7009601aa02ec0010c52012c02e806300d71894425868880c72d845af88db28e1017602e876d0e2a018a02ec0450002090401f805f0db6012c0358275172a0b5c998820f00b901ae007804b0d1226d4426404b800201ec15480f50aea01d403c87191002012c088912a8097011403582d7009609c409a406b800201ec154805f001201d40a0857502e6176c2188d3101ea01e438992a10e2a1db43618121048200fc3c08143067655e413a806b1a7a077c37381bd003e53cc71740758002017c0049427047e09742ba807b055203d403c83a902e61c4c2ed92a12d3a17ec03a8937029d01ee004807b0002017cb389427049e0daca8a91610db2006a03dc0f5001201bc03b854500cb000402f81610c521b642ba958d08e243e48ae9155209e00fc2a8806480ef241c000406faaaa0002035cb772846386a004c001001215d48af8001001215d42a4902d00be11c480e83a900d615442a68fdd2c3a40ba035c001008a002421885750a921a8c35386ab086a18a4035800500be0ea4037900f091239fc816811910021c64555887d273a3fea037c08b29b23a6c1b090dc80d700040048575091239fc075803b205a01cc38c880102210026000805f20621b6c07b806b203a005c73f8bd9069a483c0b58ff3000a033c7ee8551023e152443b853d2c7200247f3406ba50a0004073903080cf0114058406580e652bc08c4063807e01da02fd5810001016e90b800080ab011400083cf23d6152429d853d272a10e41138053003a5db40c34051800210b40db82152c06021a009d3bb0025003e000800f029d005600a8adc809f020c79d4045ab06000201cd38926de500a019cbc91b4606bc7c5402f8d421a949084029a8463392013ca8f11ae2c92011c0010dba1b140314019801e0002009d227010d003697089b50f422134413867f0bea199493e4001803200340a98023000200cc01481de80030004218800d00464a143158153005e043409b8e490d7a0064059801301f2177c358803904ba009c302882f106a208c3ce88410f8e03a40144027811a00043338027013a02fa01cc001086200340a9802f021a04dc3158023250a468c72480190166177c6af8937005204cc30f80de801b00340118033a4060002006c0010862003400c802f0d6200a40928855104e29cc013402f81720002012c6ab1b2247841e540238072004e00087450026009c00c802309a600a496b40238046068c009802700021d140a48019297220ac3d2816e8047004c01380010e8a052400c8431297220ac3d2828104f218cc884837f028d004e0008431001a004a00ac43513bd004e31680010e8a052413c815300021d14218842f08ae44a409b83df013d001e02f801f245100060038013004e006400080a50b520152000c00101ba41ec0354013829e00040038027015641ec00c40078032001c0008013029d001e003865f014a0054364866f0bd63e0494c81630f8a0e5a00ac00727de008c81980148047001c000836702a64fbc01480a500660d9c37480670d7a14cc4bf801880274ccc05540078072001c00980a900320f7c02740138002008c0d180a5075e1b2433787db0bd60f7c26b82b102b2196a003c05b00020ebc06e811d019a053c05280230d9219bc3ed83e11f020f7c07e85af015a0594299923d0dde06440c98051201a079c3998007288e0092000c001005e004a019ca5b0031004e0008095002602cc047806f04c648bc00c40138b520192000c001004e004c04a80bf0dca02942d480b3029601ba009c3dd004e02041f48033002600a4372807b002600cc35980290dca1bb43d28855107a21d44078fef01c6026424a8045218a267c33285af1f02054a04cc0a5015d020601383e901020264082803300261b9435980810132028c0538533263e06d406240a7805204cc08f8577024e26ec0df80c4814700cc00980290dca1acc04080990dda1f1c1fc80ec813304cc0198029014a125400c8a75056215ccaf087710d5635b2040c033002600a437280db01c61b0406c81b9003101eea11810e808b12547cd80128003000403d865f2a8a21240a9802922d20974022801880f7000400c80950b5202cc37388d700dd0006052865f00ca0fa41e7884901aa4e641d681550001019605280be807b00f4095405f80620dcc925824b1b2258e201ed43d0079013e10080a6808f13fc44840458dce0382019c3e92406013c01983ed008e004c00c805f2806048c022405f80be04a2022c3ed008e18d4a01801f00890166045921a809f0fac1f6822d10f6013a019c033045a2de2019c019008e178400986b100b200ca02fc5e10d62016608280b50dca14cc3828843014d013e6838196808f0b5c1e881b3004e197c42483e90592028c06a862d265a0f741d6800122e23edc190824726463c3c1f58844808b57e4095402380461d140a980190346) (q (ReplayFast.packedGroup 6 0x26004800e8017017406b822700165b2a004c0770132005cab38009009a10e400896ca801301dc04c95670046004c00b801900ba000401580cd018a02f4024976d019217b40c38627003604ccb2781410a8a19e40088f5b2a3a0024045830d06c64dfc006811506f604ac929807d151d008e066862f002f01dc00c8099012a10c405884890002012400a80312eda00140c381330282005c05f8d312009005e00c801704d6206c68580fa802f01dc00c9043011a1e743df926c80133ebc02b801f2c9602d4186870729e600da002c42d086a03742a4853d00ee00040248037000a002415f82c501710026216843101ba047c2a486a3000210d429e8049006e00149c98131047e0b5c016802300ee1aac0098019014e07fc01c80d5191612041d783eb23f60f3c01280a9273a06cc019800901de005c061803b022e00bc98e8e590c023982017cef3012239aa00bc089002e19f47978f1d0aa23a72004cee91e063be477b8ed71cba3bec31b8ce8800b01dc0099255085a5b7406e811f0862011c21a85490a7a1a8c0008049006e08fc16b802d00461a9c00c80a703fe00e4240802f075e0fac8fd83cf04120b1437c8007040619ec0d984dd006600147418e691dfe02447784005acee00f400280091cee39b473a80f103f2143a01ec03b022e00f43a1874b252a207409c80411cca0684733403d83f2045ca7f81e502a100ee7468e8f01223942019d425161201cc38987150f021c8494a8097000a04e408b8f511ea60c8415b402f9416017a016c16700bd008e0be805e803f027c02f401d80ca017a00bcf25155a3c52009c05f02e6017c00b8081003a4e5494b80650a92004c502401d80ee017c00b806502e600042a4945d23d6012400e8b07273a0bec062955c802f017c0c080a68027014c00e400180020064679400184f2000400c80448003004c000805d00f2444c8868083002e01ac9048ec48027000406692850c224eec0554001819a122423880cd0902017c00c804500f2017413c8cf3222604444008719221a3b1421880cd009601aca6d842d1e3201cc2a6803b00023dfc4e880b6802310c402e801080034454059961d0002010a008c0cb167a002e0058011003e047a008c00b0216004c2ed80cf01fe042403693950976008c3778661005a15240f586a323c2018c13c801119e628da008c5d1002202b4554402d801615140168177005e018a016c00b02ee0282011c0a7019e002c07f8013006a042c9ca84db01a601fc2ed9403042e18ba00fc17700b5002e053862f272a02740058063014e00b401880210fb2004c06780350cc2197400f8a450d5a008c79f8545018d008e00586610cba0fa400fc0cf01a2021c1698b668017002c0108035005a297c01887d9013a004c356854516fd002e0058013019e1514097400b805a008401a91bf148a002c37880af0145002e02d8013014e00c4067815b018e04cc00c809d006a008401691bf148a00e400f87d901a2002c800866523e248a4a7980db004654c4030803d010a044c19d81f3109e1e82011c0d3019e034402c93f28027040402d8013031e151400e401f81a65c82006c00d009e2e62009c62f014d00365938f3b002e01a2001c05f001205cc3fc80030012017c0bd803f02ee008c04f814f0d66015c00980d90a8a00ac03380490cc222141338363028200341bd87a1104e450488f80330119004e004805700be00fc0bb817b0046027c00181610096007c2a2802b0282592c378806728b6004a033ccf3008a01aa009c1f301460314ab387a10f3a0124064870d0f7e1f640099000803f002402f803f02ee05ec03a40138cca004ca8282aa802749b4033400d9bfa393400b8e408007017c004817302f6176c01f81770046027c00786b3027605040258b7300de2a3c5da83651fde1e843cd87a524a61f9c38687a723ba05345a2807d003e004c0068d3117562b8c26083fd0cfe1a246fe8e2109d60c7c001400d91ee01c4a2e862f1792095400680be80fb1b9c2d5809b1791018603e806081b300fc02f800902ee01d63178022807f002402f8177007e002403a80e11d2901d601f80750032025479280d91e4e02940718f150aa22ed206cc54f176901d601f800900ea036406f40e38a024e1a06fc0e11d2a037406f8eba81c3058402f40df812a3b7c06f80a5270e140428180aa81bf3c9478a84910aa2020408c80890ff60a2413496de81bb05cc02f40d98012035e0bb805e80eb017c0048177001200fc02f967101ba3ca404f808100ea017c52094fb007e3bec04a8f25086200241c98e9501be035c06880e5052e526c78a855100ae0364637942b0619037e02f80090a8a0e5206ec05f0096029474d4045808a511201cc0450071036e0228e348093011402440d9808a2aaa000c21500010326064800081ab086400040bd8002011405e40cda79e0002063c045018d0076000804500390316000804516dd02e60228555000102d6022934681674ec400040b1aac60002057d539000102b6022943e815742bc00040a9808a4bb2053d15f000102969408000814701141ec40a18dc6000204fc6d900010276362800081331b0c00040958aea0002047c0451ac502360228d5a811701141af4087808a0fca040c629000101ee0228cb880f301141ac406f808a2e4a032c6db0001018e370800080bb) (ReplayFast.packedGroup 3 0x334000848902be002a000c01d00ee00240018001009200540108031006a0dcc16282452daa5db4002963900a200640034005828200140c3400780120074001801f0002012400a8021006a00c4122819100ee5db41628373079e581c0528c8b0862001c012825b0a921774099800f001a0cec00885b9223e004c3728cef011e04fc6f54013a84611a403d40119a622f2c37292d7005100361868093001a34c45e587590dca073c013400d803a0aac2dc8dbe8007007403b862f0002012400480550266517400f80190a4a000c0a780c101760d8c0d781071b45)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37985 : (runProg 6 (evenMask 217) (s37985,get4 s37985 0) p37985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6643 := (m.poolC false [34, 46] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h84 h90 h95 h98 h106 h107 h110 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z7100,(R u1 Z3 1)⟩,⟨(R u71 Z740 71),Z4506,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1633 95),Z5233,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2632,Z6017,Z2632,Z2632⟩⟩,⟨⟨Z194,Z3907,Z7308,Z194⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4906 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u98 Z1856 98),(R Z5371 u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6744,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4171 u84 84),Z7501,(R u71 Z362 71)⟩,⟨Z1114,(R Z4996 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5523 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z6837 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z591 76),(R Z4334 u107 107),(R Z7693 u28 28),(R u76 Z591 76)⟩,⟨Z1341,(R Z5104 u84 84),Z1341,Z1341⟩,⟨(R u76 Z2288 76),Z5685,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3517,(R Z6949 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,Z7155,(R u65 Z22 65)⟩,⟨Z787,(R (R Z4594 u48 48) u107 107),Z787,Z787⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5283 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2662,Z6383,Z2662,Z2662⟩⟩,⟨⟨Z284,Z4076,Z7338,Z284⟩,⟨(R Z968 u84 84),Z4925,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R (R Z5403 u90 90) u114 114),Z1899,Z1899⟩,⟨(R u121 Z2955 121),Z6765,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4218 u107 107),(R (R Z7529 u28 28) u52 52),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5032,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R (R Z5566 u48 48) u114 114),Z2071,Z2071⟩,⟨Z3373,Z6870,Z3373,Z3373⟩⟩,⟨⟨Z631,Z4370,(R Z7751 u28 28),Z631⟩,⟨(R u95 Z1386 95),(R (R Z5132 u84 84) u114 114),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5730,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3568,(R Z6982 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7204,(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4635,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5319 u90 90),Z1770,Z1770⟩,⟨(R Z2744 u54 54),Z6635,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z308 7),Z4114,Z7398,(R u7 Z308 7)⟩,⟨Z1051,(R (R Z4945 u48 48) u90 90),Z1051,Z1051⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z5447 u48 48),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u57 Z3034 57),(R Z6791 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4255 u90 90),Z7585,(R u106 (R u76 Z479 76) 106)⟩,⟨(R u56 Z1191 56),(R (R Z5064 u84 84) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2128 121),Z5600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z6891 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z665,Z4416,(R Z7828 u52 52),Z665⟩,⟨Z1481,(R (R Z5166 u84 84) u114 114),Z1481,Z1481⟩,⟨(R u127 Z2435 127),(R (R Z5797 u48 48) u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3616,(R Z7020 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7250 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,(R Z4674 u114 114),Z869,Z869⟩,⟨Z1825,(R (R Z5345 u48 48) u90 90),Z1825,Z1825⟩,⟨(R u126 Z2818 126),Z6724,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4140 u84 84),(R Z7442 u52 52),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),Z4971,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),Z5484,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6814,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4292 u90 90) u114 114),(R Z7625 u52 52),(R u76 Z575 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5083 u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R Z5636 u48 48),Z2242,Z2242⟩,⟨Z3469,Z6921,Z3469,Z3469⟩⟩,⟨⟨Z695,Z4455,Z695,Z695⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5197 u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u57 Z2512 57),(R (R Z5838 u48 48) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,Z7050,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7105 u52 52),(R u1 Z7 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4524,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1638 95),(R Z5241 u114 114),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2640,Z6039,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4050 u84 84),Z7314,(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R Z4910 u84 84),Z926,Z926⟩,⟨(R u98 Z1860 98),(R (R Z5385 u90 90) u107 107),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6750,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4182 u84 84),(R Z7510 u52 52),(R u71 Z366 71)⟩,⟨Z1119,(R Z5005 u48 48),Z1119,Z1119⟩,⟨(R u56 Z2033 56),Z5530,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3328,(R Z6843 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z595 76),Z4340,Z7713,(R u76 Z595 76)⟩,⟨(R Z1365 u28 28),(R Z5111 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z5693 u114 114),Z2310,Z2310⟩,⟨Z3524,(R Z6961 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7160,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R (R Z4600 u107 107) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1703 65),Z5288,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2700,(R Z6411 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z290,Z4091,Z7348,Z290⟩,⟨Z976,(R Z4930 u48 48),Z976,Z976⟩,⟨Z1905,(R Z5413 u90 90),Z1905,Z1905⟩,⟨(R u121 Z2962 121),Z6772,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R Z7550 u52 52),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z5040 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R Z5573 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3380,(R Z6876 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z644,(R Z4386 u107 107),(R Z7759 u28 28),Z644⟩,⟨(R u76 Z1430 76),(R Z5140 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2356 62),(R Z5738 u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,Z6988,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,Z7216,(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z4644,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5325 u90 90),Z1788,Z1788⟩,⟨Z2755,(R Z6647 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z317 7),(R Z4123 u84 84),(R Z7409 u52 52),(R u7 Z317 7)⟩,⟨Z1058,(R Z4950 u90 90),Z1058,Z1058⟩,⟨(R u98 Z1951 98),Z5456,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6799,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z506,(R Z4262 u90 90),(R Z7591 u28 28),Z506⟩,⟨(R u56 Z1198 56),(R Z5068 u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5619 u107 107) u114 114),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3428,Z6897,Z3428,Z3428⟩⟩,⟨⟨Z674,(R Z4435 u107 107),(R Z7838 u52 52),Z674⟩,⟨Z1490,(R (R (R Z5172 u48 48) u84 84) u114 114),Z1490,Z1490⟩,⟨(R Z2449 u107 107),(R (R Z5803 u107 107) u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,Z7273,(R u71 (R u65 Z126 65) 71)⟩,⟨Z878,(R Z4680 u114 114),Z878,Z878⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R Z5354 u90 90) u107 107),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u56 Z2831 56),Z6728,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z334,(R Z4148 u84 84),Z7470,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),Z4975,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5490 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6818,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4299 u90 90),(R Z7633 u28 28),(R u76 Z579 76)⟩,⟨(R u57 Z1245 57),(R Z5089 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2265 u12 12) u42 42) u48 48),Z5648,(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48)⟩,⟨Z3475,Z6928,Z3475,Z3475⟩⟩,⟨⟨(R Z703 u110 110),(R Z4479 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5202 u90 90) u114 114),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 Z2525 57),(R Z5848 u48 48),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3677,Z7065,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,Z7124,(R u1 Z14 1)⟩,⟨Z761,(R Z4531 u114 114),Z761,Z761⟩,⟨Z1646,(R Z5251 u48 48),Z1646,Z1646⟩,⟨Z2645,(R Z6131 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4058 u90 90),Z7325,(R u71 (R u65 Z233 65) 71)⟩,⟨Z941,(R (R Z4915 u84 84) u114 114),Z941,Z941⟩,⟨Z1869,(R (R Z5391 u90 90) u114 114),Z1869,Z1869⟩,⟨(R u57 Z2939 57),(R Z6754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4192 u90 90),Z7517,(R u71 Z370 71)⟩,⟨Z1125,(R (R Z5022 u48 48) u107 107),Z1125,Z1125⟩,⟨(R u56 Z2046 56),(R (R Z5553 u107 107) u114 114),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3341,(R Z6847 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4346 u114 114),Z7717,Z599⟩,⟨(R u95 Z1373 95),(R Z5119 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2319,(R (R Z5718 u48 48) u107 107),Z2319,Z2319⟩,⟨Z3531,Z6967,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7165 u52 52),(R u65 Z31 65)⟩,⟨Z799,(R Z4614 u107 107),Z799,Z799⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5294 u48 48),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6527 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z295,(R Z4096 u48 48),(R Z7357 u28 28),Z295⟩,⟨Z1023,Z4935,Z1023,Z1023⟩,⟨Z1919,Z5431,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6777 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z436,(R Z4231 u114 114),(R Z7566 u52 52),Z436⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5049,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2083,(R Z5589 u107 107),Z2083,Z2083⟩,⟨Z3386,(R Z6881 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z651,(R Z4396 u48 48),(R (R Z7764 u28 28) u52 52),Z651⟩,⟨Z1464,(R Z5146 u84 84),Z1464,Z1464⟩,⟨Z2412,Z5745,Z2412,Z2412⟩,⟨Z3591,(R Z6995 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7223,(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z4652 u48 48) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5332 u90 90),Z1797,Z1797⟩,⟨Z2764,Z6714,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4128 u84 84) u90 90),Z7418,(R u71 Z321 71)⟩,⟨Z1072,Z4958,Z1072,Z1072⟩,⟨Z1960,(R (R Z5474 u48 48) u107 107),Z1960,Z1960⟩,⟨(R (R Z3092 u52 52) u64 64),Z6803,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4280 u90 90) u107 107),(R (R Z7595 u28 28) u52 52),(R Z515 u12 12)⟩,⟨Z1203,(R (R Z5074 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2198,(R Z5625 u48 48),Z2198,Z2198⟩,⟨Z3445,Z6904,Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z4442 u48 48),(R Z7851 u52 52),Z679⟩,⟨(R u126 Z1536 126),(R (R Z5179 u84 84) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2498,(R Z5819 u48 48),Z2498,Z2498⟩,⟨Z3647,Z7031,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,Z7284,(R Z162 u12 12)⟩,⟨Z882,Z4695,Z882,Z882⟩,⟨(R u98 Z1847 98),(R Z5359 u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2863,Z6733,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R Z4160 u84 84),Z7489,(R u7 Z338 7)⟩,⟨Z1105,Z4983,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5497 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z6826,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4308 u90 90),(R (R Z7650 u28 28) u52 52),(R u76 Z583 76)⟩,⟨(R u121 Z1277 121),(R Z5094 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2280 106),(R Z5672 u107 107),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3500,Z6934,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R Z4486 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5213 u107 107),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2550 121),Z5864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3691,(R Z7072 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R Z7132 u28 28),(R u1 Z18 1)⟩,⟨(R Z782 u48 48),Z4539,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1672 1),(R Z5261 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,(R Z6255 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z269,Z4064,Z7332,Z269⟩,⟨Z958,(R Z4921 u90 90),Z958,Z958⟩,⟨Z1894,(R (R (R Z5397 u48 48) u90 90) u114 114),Z1894,Z1894⟩,⟨(R u57 Z2944 57),Z6761,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4203,(R Z7524 u28 28),(R u1 Z392 1)⟩,⟨Z1129,(R Z5027 u107 107),Z1129,Z1129⟩,⟨Z2058,(R Z5560 u114 114),Z2058,Z2058⟩,⟨Z3355,Z6866,Z3355,Z3355⟩⟩,⟨⟨Z621,Z4354,(R Z7728 u52 52),Z621⟩,⟨(R u95 Z1379 95),(R Z5123 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2334,(R Z5725 u48 48),Z2334,Z2334⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7184,Z35⟩,⟨(R u76 Z803 76),(R Z4627 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R u98 Z1761 98) u114 114),(R Z5301 u114 114),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨Z2738,(R Z6559 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z302 7),Z4102,Z7383,(R u7 Z302 7)⟩,⟨Z1046,(R Z4940 u90 90),Z1046,Z1046⟩,⟨Z1923,(R Z5437 u114 114),Z1923,Z1923⟩,⟨(R u57 Z3021 57),Z6786,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4239,Z7581,(R (R Z462 u12 12) u42 42)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5059 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5593,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩,⟨⟨Z656,Z4407,Z7818,Z656⟩,⟨(R Z1472 u30 30),(R (R Z5160 u84 84) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2427 u63 63),(R Z5791 u107 107),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3596,Z7016,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3837,Z7244,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z856 65),(R Z4659 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5338 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2770 u125 125),Z6718,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4135 u84 84),(R Z7434 u28 28),(R u71 Z326 71)⟩,⟨Z1077,Z4962,Z1077,Z1077⟩,⟨(R u98 Z1969 98),(R Z5479 u107 107),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3106,(R Z6808 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4286 u48 48) u90 90),Z7615,(R u76 Z522 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,Z5630,Z2207,Z2207⟩,⟨Z3454,Z6913,Z3454,Z3454⟩⟩,⟨⟨Z684,(R Z4448 u114 114),Z684,Z684⟩,⟨(R Z1547 u90 90),(R Z5193 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5826 u114 114),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3658,Z7042,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3878,Z7293,(R Z166 u12 12)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4715,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1851,(R (R Z5366 u48 48) u90 90),Z1851,Z1851⟩,⟨(R u127 Z2869 127),(R Z6738 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4166 u84 84) u114 114),Z7496,(R u7 Z342 7)⟩,⟨Z1109,Z4991,Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z5509,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z6833,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4322,(R Z7683 u52 52),(R u76 Z587 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5098 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z5680 u48 48),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3506,Z6941,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z4492 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5218,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z6001,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,⟨Z3722,Z7084,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,Z7102,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4507,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1634 95),(R Z5238 u107 107),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2633,Z6019,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),Z7309,(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z4907 u84 84),Z917,Z917⟩,⟨(R u98 Z1857 98),(R (R Z5382 u90 90) u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 (R (R Z2901 u52 52) u54 54) 56),Z6745,(R u56 (R (R Z2901 u52 52) u54 54) 56),(R u56 (R (R Z2901 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),(R Z7502 u28 28),(R u71 Z363 71)⟩,⟨Z1115,Z4997,Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5524,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6838,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z592 76),(R Z4335 u107 107),(R Z7694 u28 28),(R u76 Z592 76)⟩,⟨Z1361,(R Z5107 u84 84),Z1361,Z1361⟩,⟨Z2295,(R (R Z5687 u48 48) u114 114),Z2295,Z2295⟩,⟨Z3519,Z6954,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R Z7156 u52 52),(R u65 Z23 65)⟩,⟨Z788,(R (R Z4595 u48 48) u107 107),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5285 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R Z6395 u52 52),Z2663,Z2663⟩⟩,⟨⟨Z287,Z4080,Z7342,Z287⟩,⟨Z969,Z4926,Z969,Z969⟩,⟨Z1900,(R (R Z5404 u90 90) u114 114),Z1900,Z1900⟩,⟨(R u121 Z2956 121),Z6766,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4219 u107 107),Z7547,(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z5034,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z5567 u48 48),Z2074,Z2074⟩,⟨Z3375,(R Z6872 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z632,Z4371,(R (R Z7752 u28 28) u52 52),Z632⟩,⟨Z1391,(R Z5133 u84 84),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5732 u48 48) u114 114),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3569,Z6985,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7208,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),Z4636,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R (R Z5320 u48 48) u90 90),Z1771,Z1771⟩,⟨Z2748,Z6639,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z314 7),Z4115,Z7400,(R u7 Z314 7)⟩,⟨Z1053,(R (R Z4946 u90 90) u114 114),Z1053,Z1053⟩,⟨(R Z1948 u54 54),(R Z5448 u114 114),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6794,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4258 u90 90),(R Z7586 u52 52),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1193,(R Z5065 u84 84),Z1193,Z1193⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z5601 u48 48),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3424,Z6894,Z3424,Z3424⟩⟩,⟨⟨Z667,Z4422,Z7833,Z667⟩,⟨(R u95 Z1484 95),(R Z5167 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 Z2437 127),(R (R Z5798 u48 48) u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3617,Z7022,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7252 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,(R Z4675 u114 114),Z875,Z875⟩,⟨Z1827,(R (R Z5346 u90 90) u114 114),Z1827,Z1827⟩,⟨(R (R Z2821 u114 114) u120 120),Z6725,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4142 u84 84),(R Z7446 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4972 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5486,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3123 u122 122) u128 128),Z6815,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4294 u90 90),Z7626,(R u76 Z576 76)⟩,⟨Z1235,(R (R Z5084 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2250,(R Z5639 u114 114),Z2250,Z2250⟩,⟨Z3470,(R Z6922 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z700 u110 110),Z4462,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5199 u90 90) u107 107),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 Z2515 57),(R (R Z5839 u48 48) u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3672,Z7054,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,Z7112,(R u1 Z11 1)⟩,⟨(R u71 Z749 71),(R Z4526 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1640 95),Z5243,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2642,Z6047,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4052 u84 84),(R Z7318 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z928,(R (R Z4912 u84 84) u107 107),Z928,Z928⟩,⟨Z1861,(R (R Z5386 u90 90) u107 107),Z1861,Z1861⟩,⟨(R u57 Z2934 57),Z6751,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4183 u84 84),(R Z7512 u28 28),(R u71 Z367 71)⟩,⟨Z1121,(R Z5006 u114 114),Z1121,Z1121⟩,⟨(R u56 Z2036 56),(R Z5535 u48 48),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3333,(R Z6844 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z596 76),(R Z4342 u48 48),Z7714,(R u76 Z596 76)⟩,⟨(R u95 Z1368 95),(R Z5113 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2313,(R Z5694 u114 114),Z2313,Z2313⟩,⟨Z3527,Z6964,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R Z7161 u52 52),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),(R Z4602 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6455 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z292,Z4092,Z7349,Z292⟩,⟨Z982,(R Z4931 u114 114),Z982,Z982⟩,⟨Z1908,(R Z5424 u48 48),Z1908,Z1908⟩,⟨(R u121 Z2963 121),Z6773,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4225 u48 48),Z7557,(R u65 Z428 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5042 u114 114),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2080 u120 120),(R Z5575 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨Z646,Z4391,(R Z7760 u28 28),Z646⟩,⟨(R u76 Z1439 76),(R (R Z5141 u48 48) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),(R Z5739 u114 114),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3575,Z6989,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R Z7217 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R (R Z4649 u48 48) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z5328 u90 90),Z1790,Z1790⟩,⟨Z2757,Z6673,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z318 71),(R Z4124 u84 84),Z7412,(R u71 Z318 71)⟩,⟨Z1062,Z4954,Z1062,Z1062⟩,⟨Z1954,(R Z5457 u48 48),Z1954,Z1954⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6800,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z509,(R Z4263 u90 90),(R Z7592 u28 28),Z509⟩,⟨(R u56 Z1200 56),(R Z5069 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2191,(R Z5620 u107 107),Z2191,Z2191⟩,⟨Z3430,Z6898,Z3430,Z3430⟩⟩,⟨⟨(R Z675 u30 30),(R Z4436 u107 107),Z7843,(R Z675 u30 30)⟩,⟨(R Z1498 u125 125),(R (R Z5174 u48 48) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2485,(R (R Z5805 u107 107) u114 114),Z2485,Z2485⟩,⟨Z3642,Z7027,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,Z7274,(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,(R Z4686 u114 114),Z879,Z879⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5355 u90 90),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2838,Z6730,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4154 u84 84) u107 107),(R Z7472 u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4977,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5492 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3182 62),(R Z6819 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4300 u90 90),Z7636,(R u76 Z580 76)⟩,⟨(R u57 Z1248 57),(R Z5090 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5655,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3488,(R Z6930 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R Z704 u110 110),Z4481,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5203 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2544 121),(R Z5853 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3679,(R Z7066 u52 52),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,Z7125,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R Z4532 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1649,(R Z5252 u114 114),Z1649,Z1649⟩,⟨Z2646,(R Z6195 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z247,(R Z4059 u90 90),Z7326,Z247⟩,⟨Z942,(R Z4916 u84 84),Z942,Z942⟩,⟨Z1871,(R Z5392 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,Z4196,Z7518,Z386⟩,⟨Z1126,(R (R Z5023 u107 107) u114 114),Z1126,Z1126⟩,⟨(R u56 Z2049 56),(R Z5554 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3351,Z6863,Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z4348 u114 114),Z7723,Z609⟩,⟨Z1375,(R (R Z5120 u48 48) u84 84),Z1375,Z1375⟩,⟨Z2320,(R (R Z5719 u107 107) u114 114),Z2320,Z2320⟩,⟨Z3533,Z6971,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7167,(R u65 Z32 65)⟩,⟨Z800,(R Z4615 u107 107),Z800,Z800⟩,⟨(R u98 Z1751 98),(R Z5296 u48 48),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6543 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z296,(R Z4098 u114 114),Z7377,Z296⟩,⟨Z1030,(R Z4937 u90 90),Z1030,Z1030⟩,⟨Z1920,(R Z5434 u107 107),Z1920,Z1920⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6779,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,(R Z4232 u114 114),(R Z7568 u28 28),Z440⟩,⟨(R u71 Z1171 71),Z5052,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z5590,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨Z652,(R Z4399 u114 114),(R Z7765 u28 28),Z652⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5157 u84 84) u107 107),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2423 u48 48),Z5748,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3593,(R Z6996 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3832,(R Z7225 u52 52),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z851 65),(R Z4654 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R (R Z5333 u48 48) u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2766 u125 125),Z6715,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4130 u84 84),Z7419,(R u71 Z322 71)⟩,⟨Z1073,(R Z4959 u48 48),Z1073,Z1073⟩,⟨(R u98 Z1962 98),(R (R Z5475 u107 107) u114 114),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6804 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4282 u90 90),(R Z7596 u28 28),(R Z517 u12 12)⟩,⟨Z1210,(R (R Z5075 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2200,(R Z5626 u114 114),Z2200,Z2200⟩,⟨Z3446,Z6905,Z3446,Z3446⟩⟩,⟨⟨Z680,(R Z4443 u48 48),Z680,Z680⟩,⟨(R u126 Z1541 126),(R (R Z5181 u84 84) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5821 u48 48),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3649,Z7038,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z7285 u52 52),(R Z163 u12 12)⟩,⟨Z885,Z4696,Z885,Z885⟩,⟨(R u98 Z1848 98),(R Z5361 u90 90),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2865 127),Z6735,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4162 u48 48) u84 84),(R Z7491 u28 28),(R u7 Z339 7)⟩,⟨Z1106,(R Z4984 u48 48),Z1106,Z1106⟩,⟨(R u71 Z2007 71),Z5499,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z3254 127),Z6828,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4316,Z7667,(R u76 Z584 76)⟩,⟨(R u121 Z1279 121),(R (R Z5095 u48 48) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z5673 u48 48) u107 107),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3501,(R Z6936 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z4487 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1600 95),Z5214,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2551 121),Z5969,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3692,Z7077,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7135 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z4547,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5278 u48 48) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2658,Z6271,Z2658,Z2658⟩⟩,⟨⟨Z270,Z4067,(R Z7333 u28 28),Z270⟩,⟨(R Z964 u84 84),Z4922,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R (R Z5398 u48 48) u90 90),Z1895,Z1895⟩,⟨(R u57 Z2945 57),(R Z6762 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4206,(R Z7525 u28 28),(R u1 Z395 1)⟩,⟨(R u7 Z1132 7),(R Z5029 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,Z5561,Z2061,Z2061⟩,⟨Z3357,(R Z6867 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z625,Z4356,(R Z7732 u52 52),Z625⟩,⟨Z1381,(R Z5125 u84 84),Z1381,Z1381⟩,⟨Z2336,(R Z5726 u114 114),Z2336,Z2336⟩,⟨Z3563,Z6977,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,Z7195,(R u1 Z36 1)⟩,⟨Z804,(R Z4628 u114 114),Z804,Z804⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨(R Z2740 u54 54),(R (R Z6563 u28 28) u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z304 7),Z4103,Z7384,(R u7 Z304 7)⟩,⟨Z1047,(R Z4941 u90 90),Z1047,Z1047⟩,⟨Z1924,Z5439,Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z6788,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4247,Z7582,(R u106 (R u76 Z470 76) 106)⟩,⟨Z1182,(R Z5060 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5594,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩,⟨⟨Z657,Z4408,Z7823,Z657⟩,⟨(R u95 Z1475 95),(R (R Z5161 u84 84) u107 107),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2429,(R Z5792 u107 107),Z2429,Z2429⟩,⟨Z3613,Z7017,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7245,Z88⟩,⟨Z859,(R Z4666 u48 48),Z859,Z859⟩,⟨(R Z1817 u107 107),(R Z5340 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2771 u125 125),Z6719,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4136 u84 84),Z7437,(R u71 Z327 71)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R Z1974 u110 110),(R Z5481 u48 48),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3117,Z6811,Z3117,Z3117⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4288 u48 48) u90 90),(R Z7616 u52 52),(R Z545 u107 107)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5080 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2208,(R (R Z5632 u48 48) u114 114),Z2208,Z2208⟩,⟨Z3455,Z6918,Z3455,Z3455⟩⟩,⟨⟨Z686,Z4450,Z686,Z686⟩,⟨(R u95 Z1580 95),(R Z5194 u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5828,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3661,Z7046,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3879,Z7295,(R u76 Z182 76)⟩,⟨(R (R Z913 u84 84) u114 114),Z4716,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1852,(R (R Z5367 u90 90) u114 114),Z1852,Z1852⟩,⟨(R Z2874 u120 120),Z6741,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4167 u84 84) u114 114),Z7497,(R u7 Z343 7)⟩,⟨Z1110,(R Z4993 u107 107),Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z5512 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6834,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4326,(R Z7690 u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5100 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,(R Z5681 u114 114),Z2285,Z2285⟩,⟨Z3509,Z6942,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z733 71),Z4495,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5220,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2613,Z6009,Z2613,Z2613⟩,⟨Z3725,Z7090,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z7103,(R u1 Z5 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4508,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1635 95),Z5239,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R Z2634 u52 52),Z6029,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3947 u48 48),(R Z7310 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z919,(R Z4908 u84 84),Z919,Z919⟩,⟨(R u98 Z1858 98),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6746 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4174 u84 84),Z7505,(R u71 Z364 71)⟩,⟨Z1116,Z4998,Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5525 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z6841 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z593 76),Z4338,(R (R Z7695 u28 28) u52 52),(R u76 Z593 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5108 u48 48) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2299,(R Z5689 u48 48),Z2299,Z2299⟩,⟨Z3521,Z6955,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7158,(R u65 Z25 65)⟩,⟨(R u76 Z791 76),(R (R Z4598 u107 107) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1700 65),(R Z5286 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2664,Z6407,Z2664,Z2664⟩⟩,⟨⟨Z288,(R Z4086 u107 107),Z7346,Z288⟩,⟨Z971,(R Z4928 u107 107),Z971,Z971⟩,⟨Z1902,(R (R Z5406 u90 90) u114 114),Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z6767,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u107 107),Z7548,(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R (R Z5036 u48 48) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),(R Z5570 u48 48),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,Z6874,Z3376,Z3376⟩⟩,⟨⟨Z635,Z4376,(R Z7754 u28 28),Z635⟩,⟨(R u76 Z1426 76),(R Z5134 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5734 u48 48),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,Z6986,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,Z7211,(R u1 Z43 1)⟩,⟨(R u1 Z819 1),Z4642,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R (R Z5321 u90 90) u114 114),Z1773,Z1773⟩,⟨Z2749,Z6641,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z315 7),Z4116,Z7404,(R u7 Z315 7)⟩,⟨Z1054,(R Z4947 u90 90),Z1054,Z1054⟩,⟨(R (R Z1949 u34 34) u54 54),Z5450,(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨(R u121 Z3046 121),Z6795,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4259 u90 90),Z7587,(R u106 Z484 106)⟩,⟨(R u56 Z1195 56),(R (R Z5066 u48 48) u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5602 u114 114),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨Z670,Z4424,(R Z7835 u52 52),Z670⟩,⟨(R u95 Z1485 95),(R Z5168 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 Z2441 127),(R (R Z5800 u48 48) u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3618,Z7023,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R Z7253 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,(R Z4676 u114 114),Z876,Z876⟩,⟨Z1836,(R Z5348 u90 90),Z1836,Z1836⟩,⟨Z2825,Z6726,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4144 u84 84),(R Z7448 u28 28),(R u71 Z332 71)⟩,⟨(R Z1099 u54 54),(R Z4973 u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z5488 u48 48) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6816 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4295 u90 90),Z7627,(R u76 Z577 76)⟩,⟨(R u57 Z1239 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5641 u114 114),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩,⟨⟨(R Z701 u110 110),Z4463,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u95 Z1590 95),(R Z5200 u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u57 Z2518 57),(R (R Z5841 u48 48) u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,Z7056,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7121,(R u1 Z12 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z4527 u48 48),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1643,Z5245,Z1643,Z1643⟩,⟨Z2643,Z6053,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4055,Z7320,(R u71 (R u65 Z231 65) 71)⟩,⟨Z938,(R Z4913 u84 84),Z938,Z938⟩,⟨Z1863,(R (R Z5388 u90 90) u107 107),Z1863,Z1863⟩,⟨(R u57 Z2936 57),Z6752,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4184 u84 84),Z7515,(R u71 Z368 71)⟩,⟨Z1123,Z5008,Z1123,Z1123⟩,⟨(R u56 Z2042 56),(R Z5536 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3335,(R Z6845 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z597 76),(R Z4343 u48 48),Z7715,(R u76 Z597 76)⟩,⟨Z1369,(R Z5115 u84 84),Z1369,Z1369⟩,⟨Z2316,(R Z5696 u114 114),Z2316,Z2316⟩,⟨Z3528,Z6965,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z7163,(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R Z4603 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R (R Z5292 u48 48) u114 114),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6471,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z293,(R Z4094 u48 48),Z7350,Z293⟩,⟨(R (R Z992 u28 28) u52 52),Z4932,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1911,(R Z5425 u114 114),Z1911,Z1911⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6774,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4227 u48 48),(R Z7559 u52 52),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z5043 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z5579,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3384,(R Z6879 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z647,Z4392,(R (R Z7761 u28 28) u52 52),Z647⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5142 u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2368 62),(R Z5741 u114 114),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3579,(R Z6990 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3828,Z7220,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z845 65),(R (R Z4650 u48 48) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5329 u90 90),Z1791,Z1791⟩,⟨Z2758,Z6675,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4126 u84 84) u90 90),(R Z7413 u28 28),(R u71 Z319 71)⟩,⟨Z1067,Z4955,Z1067,Z1067⟩,⟨(R u98 Z1956 98),(R Z5458 u114 114),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z3059 121),Z6801,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,(R Z4266 u90 90),(R Z7593 u28 28),Z512⟩,⟨(R u56 Z1201 56),(R Z5071 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2194,(R Z5621 u107 107),Z2194,Z2194⟩,⟨Z3441,(R Z6899 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z676 u30 30),Z4438,(R Z7844 u52 52),(R Z676 u30 30)⟩,⟨(R u126 Z1530 126),(R (R Z5176 u48 48) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2487,(R Z5809 u107 107),Z2487,Z2487⟩,⟨Z3644,Z7028,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7276 u52 52),Z141⟩,⟨Z880,(R Z4687 u114 114),Z880,Z880⟩,⟨(R u98 Z1845 98),(R (R Z5356 u48 48) u90 90),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2851 u63 63),Z6731,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4155 u84 84) u107 107),Z7474,(R u7 Z336 7)⟩,⟨Z1103,Z4979,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5494 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z6822,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4306 u90 90),Z7639,(R u76 Z581 76)⟩,⟨(R u121 Z1274 121),(R Z5091 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R Z5656 u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3489,Z6931,Z3489,Z3489⟩⟩,⟨⟨Z705,Z4483,Z705,Z705⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5204 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2547 121),(R Z5855 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z7068,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z7126 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z4534,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1658 u128 128),Z5256,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2647,Z6245,Z2647,Z2647⟩⟩,⟨⟨Z267,(R Z4060 u90 90),Z7327,Z267⟩,⟨Z943,(R Z4917 u84 84),Z943,Z943⟩,⟨Z1879,(R Z5393 u90 90),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6759,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4199,Z7519,Z387⟩,⟨Z1127,(R Z5024 u107 107),Z1127,Z1127⟩,⟨(R Z2052 u48 48),(R Z5557 u107 107),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩,⟨⟨Z615,Z4350,(R Z7725 u52 52),Z615⟩,⟨Z1376,(R (R Z5121 u84 84) u114 114),Z1376,Z1376⟩,⟨Z2321,(R Z5720 u107 107),Z2321,Z2321⟩,⟨Z3534,(R Z6972 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,Z7176,(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R Z4623 u48 48),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5298 u114 114),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2719,(R Z6551 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z297,(R Z4099 u114 114),Z7378,Z297⟩,⟨Z1032,(R Z4938 u90 90),Z1032,Z1032⟩,⟨Z1921,Z5435,Z1921,Z1921⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨Z446,Z4235,Z7573,Z446⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5057 u84 84) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2097 57),(R Z5591 u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨Z653,(R Z4400 u114 114),(R (R Z7766 u28 28) u52 52),Z653⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R (R Z5158 u48 48) u84 84) u107 107),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2425 u48 48) u63 63),(R (R Z5789 u48 48) u107 107),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3594,(R Z6997 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7241,(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R Z4655 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R (R Z5334 u90 90) u114 114),Z1814,Z1814⟩,⟨(R Z2767 u125 125),Z6716,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4132 u84 84),Z7427,(R u71 Z324 71)⟩,⟨Z1075,(R Z4960 u114 114),Z1075,Z1075⟩,⟨(R u98 Z1963 98),(R Z5476 u107 107),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6806,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4283 u90 90),Z7613,(R Z518 u12 12)⟩,⟨Z1222,(R (R Z5076 u84 84) u90 90),Z1222,Z1222⟩,⟨Z2204,Z5627,Z2204,Z2204⟩,⟨Z3449,Z6910,Z3449,Z3449⟩⟩,⟨⟨Z681,(R Z4446 u114 114),Z681,Z681⟩,⟨(R u126 Z1542 126),(R Z5185 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2502 u110 110),(R Z5823 u114 114),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3651,Z7039,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3876,(R Z7288 u52 52),Z164⟩,⟨Z887,Z4703,Z887,Z887⟩,⟨Z1849,(R (R Z5364 u90 90) u107 107),Z1849,Z1849⟩,⟨(R u127 Z2866 127),Z6736,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4163 u48 48) u84 84),Z7494,(R u7 Z340 7)⟩,⟨Z1107,(R Z4985 u114 114),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z5501,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z6829 u28 28),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4318,Z7668,(R u76 Z585 76)⟩,⟨(R u121 Z1280 121),(R (R Z5096 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),(R (R Z5674 u107 107) u114 114),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4490 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5215 u48 48),Z1606,Z1606⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),Z5971,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,⟨Z3696,Z7079,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7153,(R u65 Z20 65)⟩,⟨(R (R Z784 u12 12) u48 48),Z4548,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5279 u107 107) u114 114),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2660,(R Z6311 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z271,Z4068,Z7336,Z271⟩,⟨(R Z966 u84 84),Z4923,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5399 u48 48) u90 90),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6763,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4207,(R Z7526 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5030 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z5562,Z2067,Z2067⟩,⟨Z3359,Z6868,Z3359,Z3359⟩⟩,⟨⟨Z628,Z4362,(R Z7749 u28 28),Z628⟩,⟨(R u95 Z1384 95),(R Z5130 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2339,Z5727,Z2339,Z2339⟩,⟨Z3564,Z6978,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7198,(R u1 Z37 1)⟩,⟨Z808,Z4630,Z808,Z808⟩,⟨Z1767,(R Z5315 u90 90),Z1767,Z1767⟩,⟨(R Z2741 u54 54),(R Z6567 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),Z4107,Z7387,(R u7 Z305 7)⟩,⟨Z1049,(R (R Z4943 u90 90) u107 107),Z1049,Z1049⟩,⟨Z1926,(R Z5445 u107 107),Z1926,Z1926⟩,⟨(R u57 Z3032 57),Z6789,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4248,Z7583,(R u106 Z473 106)⟩,⟨Z1183,(R Z5061 u84 84),Z1183,Z1183⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5596,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩,⟨⟨Z659,Z4414,Z7824,Z659⟩,⟨(R u95 Z1476 95),(R (R Z5163 u84 84) u107 107),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u127 Z2430 127),(R Z5794 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3614,Z7018,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7246 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,(R Z4667 u48 48),Z864,Z864⟩,⟨Z1818,(R (R Z5343 u90 90) u107 107),Z1818,Z1818⟩,⟨(R u126 Z2806 126),Z6720,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4138 u84 84),Z7439,(R u71 Z328 71)⟩,⟨Z1082,Z4967,Z1082,Z1082⟩,⟨Z1977,(R Z5482 u114 114),Z1977,Z1977⟩,⟨(R (R Z3118 u122 122) u128 128),Z6812,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4290 u90 90) u114 114),Z7623,(R u76 Z573 76)⟩,⟨(R Z1232 u120 120),(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2209,(R Z5633 u48 48),Z2209,Z2209⟩,⟨Z3456,Z6919,Z3456,Z3456⟩⟩,⟨⟨Z689,Z4451,Z689,Z689⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5195 u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2507,Z5830,Z2507,Z2507⟩,⟨Z3663,Z7048,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3881,Z7300,(R u76 Z185 76)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4904 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1854,(R Z5368 u90 90),Z1854,Z1854⟩,⟨(R u56 Z2888 56),Z6742,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4168 u84 84) u114 114),Z7498,(R u7 Z344 7)⟩,⟨Z1112,Z4994,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5513,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z6835,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z589 76),Z4327,(R Z7691 u28 28),(R u76 Z589 76)⟩,⟨(R Z1312 u28 28),(R Z5102 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2286 76),Z5682,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3512,Z6947,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z736 71),Z4498,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5227,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2629,Z6011,Z2629,Z2629⟩,⟨Z3726,(R Z7093 u52 52),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7104,(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z4518 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1637 95),(R Z5240 u48 48),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2635 u52 52),Z6031,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3955,Z7313,(R u7 (R u1 Z206 1) 7)⟩,⟨Z922,(R Z4909 u84 84),Z922,Z922⟩,⟨(R u98 Z1859 98),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6747,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4176 u84 84),Z7508,(R u71 Z365 71)⟩,⟨Z1118,Z5000,Z1118,Z1118⟩,⟨Z2030,(R Z5526 u114 114),Z2030,Z2030⟩,⟨Z3326,(R Z6842 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z594 76),Z4339,(R Z7696 u28 28),(R u76 Z594 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5109 u84 84) u114 114),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2304,(R Z5691 u48 48),Z2304,Z2304⟩,⟨Z3522,Z6959,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7159,(R u65 Z26 65)⟩,⟨Z794,(R (R Z4599 u107 107) u114 114),Z794,Z794⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R Z6409 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z289,(R Z4087 u107 107),Z7347,Z289⟩,⟨Z973,Z4929,Z973,Z973⟩,⟨Z1903,(R Z5410 u90 90),Z1903,Z1903⟩,⟨(R u121 Z2961 121),Z6768,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4223,Z7549,(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z5038 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z5572 u114 114),Z2078,Z2078⟩,⟨Z3378,Z6875,Z3378,Z3378⟩⟩,⟨⟨Z638,Z4380,(R (R Z7757 u28 28) u52 52),Z638⟩,⟨Z1427,(R Z5136 u84 84),Z1427,Z1427⟩,⟨(R Z2347 u125 125),(R Z5736 u48 48),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3572,Z6987,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R Z7213 u52 52),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z4643,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5323 u90 90),Z1787,Z1787⟩,⟨Z2751,Z6643,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z316 7),(R Z4122 u84 84),Z7406,(R u7 Z316 7)⟩,⟨Z1056,(R Z4948 u90 90),Z1056,Z1056⟩,⟨(R (R Z1950 u34 34) u54 54),Z5452,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u121 Z3048 121),(R Z6796 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4260 u90 90),(R Z7590 u28 28),Z493⟩,⟨(R u56 Z1197 56),(R (R Z5067 u84 84) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R Z5618 u48 48) u107 107),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3427,Z6896,Z3427,Z3427⟩⟩,⟨⟨(R Z673 u30 30),(R Z4434 u107 107),Z7837,(R Z673 u30 30)⟩,⟨(R u95 Z1487 95),(R Z5170 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 Z2443 127),(R (R Z5802 u107 107) u114 114),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3619,Z7024,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R (R Z7255 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,(R Z4679 u114 114),Z877,Z877⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5350 u90 90),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u56 Z2826 56),Z6727,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4147 u84 84),(R (R Z7451 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4974,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5489 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6817,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4298 u90 90),(R Z7628 u52 52),(R u76 Z578 76)⟩,⟨(R u57 Z1242 57),(R Z5088 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z5645,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩,⟨⟨(R Z702 u110 110),(R Z4478 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u95 Z1591 95),(R (R Z5201 u48 48) u90 90),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u57 Z2524 57),(R Z5845 u48 48),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3675,Z7063,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,Z7123,(R u1 Z13 1)⟩,⟨Z758,(R Z4530 u114 114),Z758,Z758⟩,⟨Z1644,Z5250,Z1644,Z1644⟩,⟨Z2644,(R Z6095 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R Z7322 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z940,(R (R Z4914 u48 48) u84 84),Z940,Z940⟩,⟨Z1864,(R (R Z5390 u48 48) u90 90),Z1864,Z1864⟩,⟨(R u57 Z2938 57),Z6753,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4191 u90 90),Z7516,(R u71 Z369 71)⟩,⟨Z1124,Z5010,Z1124,Z1124⟩,⟨Z2043,Z5540,Z2043,Z2043⟩,⟨Z3339,(R (R Z6846 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z598 76),(R Z4344 u48 48),(R Z7716 u52 52),(R u76 Z598 76)⟩,⟨(R u95 Z1372 95),(R (R Z5118 u84 84) u107 107),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2318,Z5703,Z2318,Z2318⟩,⟨Z3530,Z6966,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7164,(R u65 Z30 65)⟩,⟨Z798,(R Z4608 u107 107),Z798,Z798⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z5293 u48 48),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6475,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z294,(R Z4095 u48 48),(R Z7355 u28 28),Z294⟩,⟨(R (R Z996 u28 28) u52 52),Z4933,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1914,Z5427,Z1914,Z1914⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6775,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4228 u48 48),Z7561,(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5045 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z5582,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3385,Z6880,Z3385,Z3385⟩⟩,⟨⟨Z649,(R Z4394 u48 48),(R Z7763 u28 28),Z649⟩,⟨Z1447,(R Z5144 u84 84),Z1447,Z1447⟩,⟨Z2401,Z5743,Z2401,Z2401⟩,⟨Z3589,(R Z6994 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7222,(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R (R Z4651 u48 48) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R (R Z5331 u90 90) u107 107),Z1794,Z1794⟩,⟨Z2761,Z6713,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4127 u84 84) u90 90),Z7416,(R u71 Z320 71)⟩,⟨Z1070,(R Z4957 u107 107),Z1070,Z1070⟩,⟨(R u98 Z1957 98),Z5462,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3071,Z6802,Z3071,Z3071⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4278 u90 90) u107 107),(R Z7594 u28 28),(R Z514 u12 12)⟩,⟨(R u56 Z1202 56),(R (R Z5073 u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2196,(R Z5623 u107 107),Z2196,Z2196⟩,⟨Z3443,Z6900,Z3443,Z3443⟩⟩,⟨⟨(R Z677 u30 30),Z4439,Z7845,(R Z677 u30 30)⟩,⟨(R u126 Z1535 126),(R (R Z5178 u84 84) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2489,(R (R Z5817 u48 48) u114 114),Z2489,Z2489⟩,⟨Z3645,Z7030,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z7283,Z160⟩,⟨Z881,(R Z4688 u114 114),Z881,Z881⟩,⟨(R u98 Z1846 98),(R (R Z5357 u90 90) u114 114),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u127 Z2862 127),Z6732,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4159 u84 84),(R Z7484 u52 52),(R u7 Z337 7)⟩,⟨Z1104,Z4980,Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R Z5495 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z6823,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4307 u90 90),(R Z7647 u28 28),(R u76 Z582 76)⟩,⟨(R u121 Z1276 121),(R (R Z5093 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2279 106),(R Z5657 u114 114),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3498,Z6932,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z4484,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5206 u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2548 121),(R Z5858 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z7070,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7130 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z781 u12 12) u48 48),Z4535,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨Z2648,Z6247,Z2648,Z2648⟩⟩,⟨⟨Z268,Z4062,Z7328,Z268⟩,⟨Z954,(R Z4919 u84 84),Z954,Z954⟩,⟨Z1893,(R Z5395 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2942 57),Z6760,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4202,(R Z7520 u52 52),(R u1 Z389 1)⟩,⟨Z1128,(R Z5025 u107 107),Z1128,Z1128⟩,⟨Z2057,(R Z5559 u48 48),Z2057,Z2057⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4352,Z7727,Z620⟩,⟨(R u95 Z1378 95),(R Z5122 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2332,(R Z5723 u107 107),Z2332,Z2332⟩,⟨Z3545,Z6975,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,Z7181,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),(R Z4624 u48 48),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5299 u114 114),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2735,(R Z6555 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z298,(R Z4100 u114 114),(R Z7381 u52 52),Z298⟩,⟨Z1044,(R Z4939 u90 90),Z1044,Z1044⟩,⟨Z1922,(R Z5436 u48 48),Z1922,Z1922⟩,⟨(R u57 Z3020 57),Z6782,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4238,(R Z7578 u28 28),(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5058 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z5592 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z6886,Z3412,Z3412⟩⟩,⟨⟨Z654,Z4403,(R (R Z7768 u28 28) u52 52),Z654⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2426 u48 48) u63 63),(R (R Z5790 u107 107) u114 114),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3595,(R (R Z6999 u28 28) u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3835,Z7242,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z854 65),(R Z4658 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z5336 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2769 u125 125),Z6717,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4134 u84 84),Z7428,(R u71 Z325 71)⟩,⟨Z1076,Z4961,Z1076,Z1076⟩,⟨Z1966,(R Z5477 u107 107),Z1966,Z1966⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6807,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,(R Z4284 u90 90),Z7614,Z519⟩,⟨(R Z1229 u84 84),(R (R Z5077 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2206,Z5628,Z2206,Z2206⟩,⟨Z3451,Z6911,Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z4447 u114 114),Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5188 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5824 u114 114),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3656,Z7040,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3877,(R Z7290 u52 52),(R Z165 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),Z4704,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R Z5365 u90 90),Z1850,Z1850⟩,⟨(R u127 Z2868 127),Z6737,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4164 u48 48) u84 84),Z7495,(R u7 Z341 7)⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5504,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z6832,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4319,Z7673,(R u76 Z586 76)⟩,⟨(R Z1282 u90 90),(R Z5097 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5678 u107 107),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z4491 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5216 u114 114),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5987,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3716,(R Z7080 u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7154,(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z4590 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5280 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2661,Z6359,Z2661,Z2661⟩⟩,⟨⟨Z272,Z4071,Z7337,Z272⟩,⟨(R Z967 u84 84),Z4924,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,(R (R Z5401 u48 48) u90 90),Z1898,Z1898⟩,⟨(R u57 Z2948 57),Z6764,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4211,(R Z7527 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,Z5564,Z2069,Z2069⟩,⟨Z3372,Z6869,Z3372,Z3372⟩⟩,⟨⟨Z629,Z4364,(R Z7750 u28 28),Z629⟩,⟨(R u95 Z1385 95),(R (R Z5131 u48 48) u84 84),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5728,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3566,Z6981,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,Z7202,(R u1 Z38 1)⟩,⟨Z811,Z4631,Z811,Z811⟩,⟨Z1768,(R (R Z5318 u90 90) u107 107),Z1768,Z1768⟩,⟨(R Z2743 u54 54),Z6633,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z4108,Z7388,(R u7 Z306 7)⟩,⟨Z1050,(R Z4944 u90 90),Z1050,Z1050⟩,⟨Z1928,Z5446,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z6790,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4254 u90 90),Z7584,(R u76 Z477 76)⟩,⟨Z1187,(R Z5062 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2126 121),(R Z5599 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3420,Z6890,Z3420,Z3420⟩⟩,⟨⟨Z663,Z4415,(R Z7825 u52 52),Z663⟩,⟨Z1479,(R (R Z5165 u48 48) u84 84),Z1479,Z1479⟩,⟨Z2431,(R (R (R Z5796 u48 48) u107 107) u114 114),Z2431,Z2431⟩,⟨Z3615,Z7019,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,Z7247,(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,(R Z4668 u48 48),Z866,Z866⟩,⟨Z1823,(R Z5344 u90 90),Z1823,Z1823⟩,⟨(R u126 Z2807 126),(R Z6721 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4139 u84 84),Z7440,(R u71 Z329 71)⟩,⟨Z1088,Z4968,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5483,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6813,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4291 u90 90) u114 114),Z7624,(R u76 Z574 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2210,(R Z5634 u48 48),Z2210,Z2210⟩,⟨Z3458,Z6920,Z3458,Z3458⟩⟩,⟨⟨Z692,Z4454,Z692,Z692⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5196 u90 90),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u57 Z2509 57),Z5833,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,Z7049,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3903 u84 84),Z7307,(R Z190 u84 84)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4905 u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u98 Z1855 98),(R Z5369 u90 90),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6743,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4170 u84 84),(R Z7499 u52 52),(R u71 Z361 71)⟩,⟨Z1113,(R Z4995 u48 48),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z5519,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z6836,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z590 76),Z4328,(R Z7692 u28 28),(R u76 Z590 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5103 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),Z5683,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3515,Z6948,Z3515,Z3515⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4499,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5229 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z6015,Z2630,Z2630⟩,⟨Z3727,(R Z7097 u28 28),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37985 ok37985)
