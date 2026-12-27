import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28205 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 9150485886046581620800) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 134703462613062) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007157) (lf 7453277321781414592534) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 10469408796) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 1103469879031496716) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509764628) (lf 6125039683181291503624) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3227913) (lf 891813892027105312) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1103473178505953306) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772459235) (lf 122054918144008) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 118759605190694) (lf 3359031) (lf 3359031))) (node (node (lf 85231410240267290920763402) (lf 8634031084182186917932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 1103492970520854566) (lf 13356277955) (lf 13356277955)) (node (lf 15638241481) (lf 675621313334919188) (lf 15638241481) (lf 15638241481)) (node (lf 3391851) (lf 130854635896942) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204359) (lf 15704612970) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 9150639019429028773972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 16443441232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 1044917583902015510) (lf 7986798679) (lf 7986798679))) (node (node (lf 11611021453) (lf 981870486713958428) (lf 11611021453) (lf 11611021453)) (node (lf 846771849111306380) (lf 137998105182220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711885001) (lf 855775197792616456) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 8781559994178788212768) (lf 3178773) (lf 3178773))) (node (node (lf 10537312389) (lf 15704342586) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1103472079396962336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076773038304280644) (lf 6272586616372495335436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 8560199068592405823526) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 136347495383092) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 134701583564842) (lf 14295802051) (lf 14295802051)) (node (lf 1126029114627145898) (lf 7305658332095684329492) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3506553) (lf 1044946176573243466) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 119855827861556) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1130488177992351752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 6272523563778688778248) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 7453250302382673575962) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302667) (lf 9150539909450900865052) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1103489670777962516) (lf 12819226791) (lf 12819226791)) (node (lf 1810525) (lf 104465953783816) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 891813892295540772) (lf 3490077) (lf 3490077))) (node (node (lf 12416376981) (lf 136352864600136) (lf 12416376981) (lf 12416376981)) (node (lf 105565801250972) (lf 134705073881120) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029942616103) (lf 828753600296828940) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 122058542759978) (lf 3244369) (lf 3244369))) (node (node (lf 8117414155484147122316) (lf 1035953265466703924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151028807) (lf 1130534360165761072) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023)) (node (lf 3506559) (lf 111063425744970) (lf 3506559) (lf 3506559)))) (node (node (node (lf 73735) (lf 1035933476740448320) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1103492968507588616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (node (lf 3129462) (lf 972888580521803802) (lf 3129462) (lf 3129462))) (node (node (lf 3288473609) (lf 125355869110316) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 138001058545686) (lf 1466419) (lf 1466419)) (node (lf 122610177917086) (lf 7305793433487435923464) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244331) (lf 8560181053094384680996) (lf 3244331) (lf 3244331))) (node (node (lf 14564139169) (lf 136354743648356) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389105) (lf 134704671260708) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076843046387410583718) (lf 909831587729326092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 882802289357127728) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104918) (lf 8486529194683838267446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 134706147819630) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023669) (lf 1044957169273602068) (lf 2023669) (lf 2023669)) (node (lf 1026906486276390940) (lf 122059078893638) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1116998268757917760) (lf 12013838499) (lf 12013838499)) (node (lf 972888033719779464) (lf 134705074192454) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958517) (lf 101165136740374) (lf 958517) (lf 958517))) (node (node (lf 614411) (lf 109961632350236) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 1103473177566429196) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406084) (lf 7305631303900850290696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 909831589071503392) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 119858981978166) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 138001058578458) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504007363) (lf 1044953869933412360) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 891817190964641830) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 9150566939844758159404) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 134704671277094) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 7305604288900155785236) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 118760410644548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 94567328546860) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 1117018059967332438) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832672909) (lf 134706147213392) (lf 14832672909) (lf 14832672909)) (node (lf 16712130743) (lf 855771900465643546) (lf 16712130743) (lf 16712130743))) (node (node (lf 6346382602072256233604) (lf 7822239228152575868956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1103512759985618956) (lf 3288719399) (lf 3288719399)) (node (lf 1558296054712647754) (lf 972868788104249352) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3162391) (lf 855775199671664676) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 12885606464) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 1130500274231050272) (lf 136902151184567) (lf 136902151184567)) (node (lf 107598678076773038304034852) (lf 7305604284502109274124) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 1044926379995037734) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 1117002666804314164) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576645) (lf 138003608846378) (lf 15369576645) (lf 15369576645)) (node (lf 7315693613) (lf 7453250299084138692628) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 130854232637520) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 100064886734902) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1130493675550572552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 7453115184498247565320) (lf 16040714443) (lf 16040714443)) (node (lf 958573) (lf 104465953931290) (lf 958573) (lf 958573))) (node (node (lf 1433735) (lf 8486484144393913319452) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 134705073782804) (lf 35737416622125) (lf 35737416622125)) (node (lf 761941) (lf 101164197216264) (lf 761941) (lf 761941)) (node (lf 3293473) (lf 122058140057636) (lf 3293473) (lf 3293473))) (node (node (lf 14563942551) (lf 126458065109076) (lf 14563942551) (lf 14563942551)) (node (lf 105565935550638) (lf 1103475378200330276) (lf 105565935550638) (lf 105565935550638)) (node (lf 108203214782563847118798918) (lf 855777397084340236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 909820588586516522) (lf 3424597) (lf 3424597))) (node (node (lf 2214846487) (lf 1116992771199549494) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 134703463465030) (lf 56630687883331) (lf 56630687883331)) (node (lf 1949928) (lf 891794095449096212) (lf 1949928) (lf 1949928)) (node (lf 10470088732) (lf 14497071184) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 134704671031304) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 675614716265152520) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 738678305187987488) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 12214255668) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 1103490770423824406) (lf 3557187603) (lf 3557187603)) (node (lf 23623073872) (lf 999906878543134728) (lf 23623073872) (lf 23623073872)) (node (lf 3178801) (lf 118758262308900) (lf 3178801) (lf 3178801))) (node (node (lf 972878685320429716) (lf 1026915279751774252) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557171361) (lf 1103512761596231716) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 7453376395475658784780) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 999907980739133488) (lf 3514795) (lf 3514795))) (node (node (lf 4362346513) (lf 1116998268757737530) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 134703731949642) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007219) (lf 7305631311597431685142) (lf 2007219) (lf 2007219)) (node (lf 1116978478823964700) (lf 1044957172629045318) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548899) (lf 14630871130) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8412697192288196706376) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1130534361642156102) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 118760007712790) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 134702523580428) (lf 103915460059277) (lf 103915460059277)) (node (lf 47834326425623) (lf 999887087333539848) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 7453376406470775062560) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122323) (lf 136351656640566) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 1130512368456482842) (lf 135802505339063) (lf 135802505339063)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 882796791798988838) (lf 3506491) (lf 3506491))) (node (node (lf 981870491076804746) (lf 9150620983040286703660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 1130534359494672422) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 855771900062990356) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473779) (lf 108863999836230) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 954857688331354156) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 9150639022727563657306) (lf 125355869642884) (lf 125355869642884)) (node (lf 14765605004) (lf 134705745428584) (lf 14765605004) (lf 14765605004)) (node (lf 1693419988264583272) (lf 6493992588950267789338) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 1035913683047759900) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1130491477332590612) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350171) (lf 765686708812726280) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 7305676355290286866468) (lf 3293463) (lf 3293463))) (node (node (lf 10256777044239291965446) (lf 128655746220096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 32439015923739) (lf 138001461280800) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474179749) (lf 855771899526119436) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 972874287944171562) (lf 3293511) (lf 3293511))) (node (node (lf 103914654638221) (lf 1117009263874179124) (lf 103914654638221) (lf 103914654638221)) (node (lf 14295801989) (lf 138001461411888) (lf 14295801989) (lf 14295801989)) (node (lf 61030076833871) (lf 104465953882132) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473789) (lf 130856783380590) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221568645) (lf 1035927979182309430) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1130500272620437512) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 5682263782215928414216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056413) (lf 118759605092378) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 11543150636) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 1130534358286712852) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810651) (lf 1071957875511640072) (lf 1810651) (lf 1810651)) (node (lf 3162407) (lf 118760007827492) (lf 3162407) (lf 3162407))) (node (node (lf 10805747849) (lf 15301640278) (lf 10805747849) (lf 10805747849)) (node (lf 105015575691422) (lf 138001058660388) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407277777063) (lf 828759097855049740) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 1071978768514269226) (lf 3408215) (lf 3408215))) (node (node (lf 12819112095) (lf 954863182332723254) (lf 12819112095) (lf 12819112095)) (node (lf 113812943986883) (lf 138002266783818) (lf 113812943986883) (lf 113812943986883)) (node (lf 1900720) (lf 8781541973183208931348) (lf 1900720) (lf 1900720)) (node (lf 85770967089180) (lf 972886384317087812) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1122313) (lf 1117009265149542484) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 1103509461182251016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 828747002958528520) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7453232291282698944544) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 14227767348) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 134704671146006) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 891787498379329544) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 972870989140803622) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 8633895976193365557292) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 1130500274633703462) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1621361843598295112) (lf 972888579582279692) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3457381) (lf 8781560002974881234992) (lf 3457381) (lf 3457381))) (node (node (lf 12953329823) (lf 1117009263874179130) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 16443441342) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 7453223278585886048278) (lf 2023603) (lf 2023603)) (node (lf 11543863340) (lf 1044953874362597450) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1204357) (lf 15435874311) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8412697198885266473044) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 134705074225226) (lf 14698504387) (lf 14698504387)) (node (lf 8121147447) (lf 999907978994302998) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652990688889487364) (lf 7822194192156302082076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 1103489670241091596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1540295949585793046) (lf 7453223270889304653832) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3244303) (lf 8560181050895361425440) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046450943836164) (lf 704570) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 134704671178778) (lf 135802505322663) (lf 135802505322663)) (node (lf 59930430971973) (lf 7453151215494289850380) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 999907980068044838) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236557) (lf 100061329932340) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868501719538221060) (lf 138001461362730) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407411765419) (lf 7305649324896429572116) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375481) (lf 1071965575314260038) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 1116987273641295879) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 1103463281693196296) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 138004683014254) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 7305658335394219212826) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187975) (lf 8486403079600620503068) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1130496974890811412) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029675162) (lf 7231916385199915925512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 855780697229885476) (lf 3244315) (lf 3244315))) (node (node (lf 12282224791) (lf 119860189937736) (lf 12282224791) (lf 12282224791)) (node (lf 1414162721943142426) (lf 1130514567882424352) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099005867796758692) (lf 828752500785184780) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3244363) (lf 118759605223466) (lf 3244363) (lf 3244363))) (node (node (lf 6936696433977169445004) (lf 136347495612468) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 43435608825923) (lf 138000521101360) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449927727) (lf 891817189756682260) (lf 7449927727) (lf 7449927727)) (node (lf 3383707) (lf 909835989131280454) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 125353654517818) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 138001461084168) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 7453376403172240179226) (lf 1810621) (lf 1810621))) (node (node (lf 2214731789) (lf 109962706092076) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 1103473178237517846) (lf 12953460909) (lf 12953460909)) (node (lf 1810589) (lf 118760007598088) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 7453376408669798318116) (lf 3309863) (lf 3309863))) (node (node (lf 14563844233) (lf 125358956118106) (lf 14563844233) (lf 14563844233)) (node (lf 175926222913568) (lf 1103490771363348516) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 104465953816588) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 101166881570864) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 1026920777310191670) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278150) (lf 16443441336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811091) (lf 8560199058696801173524) (lf 811091) (lf 811091)) (node (lf 954848892238331932) (lf 122058944675908) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1188989884648439812) (lf 1117018060974129252) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926672416811) (lf 1130484879725854732) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734814781461) (lf 693629114774667272) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 7305703374689027883040) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 15435874356) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1103469879971020826) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181492323) (lf 909801896888844296) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 882806693175001126) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 9150449846254446313516) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 138001461329958) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 1044912086343876620) (lf 16712016103) (lf 16712016103)) (node (lf 3424615) (lf 111063426596938) (lf 3424615) (lf 3424615))) (node (node (lf 12953329809) (lf 1117018059967332410) (lf 12953329809) (lf 12953329809)) (node (lf 128107668906183) (lf 134703328395332) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859795) (lf 855775198732140566) (lf 1859795) (lf 1859795)) (node (lf 1105978) (lf 130856380121168) (lf 1105978) (lf 1105978)))))) (node (node (node (node (node (lf 286725) (lf 13422911560) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 8043735284817523802176) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 138001997496390) (lf 128106595131529) (lf 128106595131529)) (node (lf 991349) (lf 792716003158392854) (lf 991349) (lf 991349))) (node (node (lf 106507) (lf 100066027552796) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 1130491476795719692) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530437) (lf 6272613635771236352008) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 909828290536620064) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362289702) (lf 1130494776270176282) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15369789635) (lf 1044909887320621064) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 122058140074022) (lf 3408183) (lf 3408183))) (node (node (lf 85232590831888008332066826) (lf 9150539918246993887276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1130514568285077542) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899593) (lf 6272586620770541846548) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1026940568519524438) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832722117) (lf 16443490384) (lf 14832722117) (lf 14832722117)) (node (lf 7986798647) (lf 1044953870872936470) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246853) (lf 1026906483658752028) (lf 10537246853) (lf 10537246853)) (node (lf 846773498580074636) (lf 134704671064076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 136354006204616) (lf 7231871349203642138632) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195157) (lf 118757993873440) (lf 3195157) (lf 3195157))) (node (node (lf 14295474325) (lf 16643981370) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 1103473178908606496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076773038304280612) (lf 6493947545257412608012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457347) (lf 8781559997477323096102) (lf 3457347) (lf 3457347))) (node (node (lf 88521223397517) (lf 954868679756480564) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 138000118448170) (lf 15369543875) (lf 15369543875)) (node (lf 9224444022773874507946) (lf 7453232284685629177876) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539321) (lf 14497022032) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 125353386082356) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1103469878763061256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 828739306377019400) (lf 7449731143) (lf 7449731143)) (node (lf 1121530463204868280) (lf 999892586099720218) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1433739) (lf 981870486714236956) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1103492969312894996) (lf 16040452263) (lf 16040452263)) (node (lf 761947) (lf 882806691161735176) (lf 761947) (lf 761947)) (node (lf 3178785) (lf 909828290805055524) (lf 3178785) (lf 3178785))) (node (node (lf 14563860629) (lf 14227783764) (lf 14563860629) (lf 14563860629)) (node (lf 106115691372719) (lf 138003608764448) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273252903) (lf 855775198061051916) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 7453376411968333201450) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615890572) (lf 1117018059967332404) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687899719) (lf 16443228344) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411994831) (lf 7453367392674450538516) (lf 131407411994831) (lf 131407411994831)) (node (lf 3539327) (lf 118760813346890) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 1116998269764829248) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 1130514566271811592) (lf 96218878664867) (lf 96218878664867)) (node (lf 5839151171) (lf 7231799291609604079624) (lf 5839151171) (lf 5839151171)) (node (lf 3129454) (lf 999910178286026778) (lf 3129454) (lf 3129454))) (node (node (lf 5435957257) (lf 126455380754476) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 134702926315542) (lf 3691421747) (lf 3691421747)) (node (lf 14966964382) (lf 7453367386077380771848) (lf 14966964382) (lf 14966964382)) (node (lf 3260715) (lf 909817290051633188) (lf 3260715) (lf 3260715))) (node (node (lf 14564139145) (lf 128658296356966) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389089) (lf 134705073913892) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266164902) (lf 1044939576550686732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 7453376415266868084784) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 8634103147273783115830) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 138004682702958) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 7305604289999667413014) (lf 2056437) (lf 2056437)) (node (lf 1053928083772227612) (lf 122060287819846) (lf 1053928083772227612) (lf 1053928083772227612))))) (node (node (node (node (lf 548875) (lf 14228217940) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 9150611986836148224064) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 138003609075782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2040053) (lf 118759605059606) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1103475376589717516) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 7453205256490795139080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 118760007794720) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 138001461231642) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007331) (lf 1071975467697684488) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 909831589474156582) (lf 3391803) (lf 3391803))) (node (node (lf 711654513434574986) (lf 8486529189186280128556) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 134705073930278) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 7453178241490100633620) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 122058945527876) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 819749699509993516) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 1117019159478976598) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14765605060) (lf 138004682096720) (lf 14765605060) (lf 14765605060)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943))) (node (node (lf 253969) (lf 8412535038512355262492) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1130534357749841932) (lf 7449485359) (lf 7449485359)) (node (lf 1558296054712647706) (lf 999890385868472328) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3211543) (lf 7453232293481722200100) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 134702523744288) (lf 16711622839) (lf 16711622839)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 122060287557670) (lf 3211591) (lf 3211591))) (node (node (lf 121506572230805) (lf 981901273039798324) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495621) (lf 1103509463463952426) (lf 13490495621) (lf 13490495621)) (node (lf 1639370194860933164) (lf 999892585697067028) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391869) (lf 14899937464) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 954863185889493046) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1103473177297993736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 630578719991365640) (lf 14966972615) (lf 14966972615)) (node (lf 958557) (lf 891813891624452122) (lf 958557) (lf 958557))) (node (node (lf 1695879) (lf 9150566931048665137180) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 138003608666132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 761885) (lf 118759604944904) (lf 761885) (lf 761885)) (node (lf 3195173) (lf 1044936279626416164) (lf 3195173) (lf 3195173))) (node (node (lf 12416376969) (lf 128657088397396) (lf 12416376969) (lf 12416376969)) (node (lf 105565935550622) (lf 1130496975964553252) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214755541699262988326) (lf 7453250294686092181516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 972888581595545642) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 8412580088802280210486) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 138001998348358) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973810352) (lf 972886381095862292) (lf 15973810352) (lf 15973810352)) (node (lf 10470121500) (lf 127556100358224) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1237127) (lf 1053952273028038728) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 138003205914632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 972859992011096072) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 972867690203217952) (lf 3219847) (lf 3219847))) (node (node (lf 9731940489) (lf 475188) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 1103492969447112726) (lf 3959873587) (lf 3959873587)) (node (lf 23623073824) (lf 8560172030501967134728) (lf 23623073824) (lf 23623073824)) (node (lf 3211569) (lf 1044925280483409956) (lf 3211569) (lf 3211569))) (node (node (lf 972878684649324680) (lf 1035922479140732972) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288670369) (lf 1130534359360454692) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 891789697402585100) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 909823887121399856) (lf 3375461) (lf 3375461))) (node (node (lf 10625612834976808796176) (lf 1117002666804314170) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874309) (lf 138002266832970) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056439) (lf 7453205264187376533526) (lf 2056439) (lf 2056439)) (node (lf 11543085063) (lf 118760812445770) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640199) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 9150566955237920948296) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 111058526797898) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 991351) (lf 882787995705966614) (lf 991351) (lf 991351))) (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 138001058463756) (lf 103915728511141) (lf 103915728511141)) (node (lf 65426780905495) (lf 8560009900915381501960) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 891800692518862880) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 12885426234) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 909811794976522266) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930430972003) (lf 828743704692031500) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522875) (lf 7453376409769309945894) (lf 3522875) (lf 3522875))) (node (node (lf 981871590588432522) (lf 9150638997438796218412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530236715075) (lf 1130500274902138922) (lf 55530236715075) (lf 55530236715075)) (node (lf 13355938164705535475786) (lf 7305631310497920057364) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506547) (lf 118760544862278) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7158066364012550996100) (lf 981879286095626284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9150639028225121796196) (lf 1368103) (lf 1368103)) (node (lf 120959836651660) (lf 134706148081774) (lf 120959836651660) (lf 120959836651660)) (node (lf 1693419988264583272) (lf 7453223280784909303834) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647215) (lf 1116978477548388380) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1103472078591655956) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 972870987127537672) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 7453250307880231714852) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279781031942) (lf 136352327729216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627285393450) (lf 1103489671583268896) (lf 172627285393450) (lf 172627285393450)) (node (lf 1099005867797004484) (lf 7305631306099873546252) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3342663) (lf 891813892698193962) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682637) (lf 119852807929908) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543813) (lf 1130512369932877872) (lf 15369543813) (lf 15369543813)) (node (lf 7449960527) (lf 891813891221798932) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 909834889619652676) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 1053942377691824182) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 134702523547656) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465225) (lf 5903624711100845686792) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 122058139975706) (lf 2056381) (lf 2056381))) (node (node (lf 7600842271574581133446) (lf 100067101294636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 1130488178931875862) (lf 11879702701) (lf 11879702701)) (node (lf 14832853149) (lf 891817188951375880) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 122058542710820) (lf 3211559) (lf 3211559))) (node (node (lf 12416458901) (lf 15435874390) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 134702926430244) (lf 1581121) (lf 1581121)) (node (lf 135805324288199) (lf 855780695619272716) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 104465954111536) (lf 3424599) (lf 3424599))) (node (node (lf 14966595743) (lf 8412670160794827784246) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 12348989520) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974947) (lf 909808493958610964) (lf 974947) (lf 974947)) (node (lf 85771235524636) (lf 999907982081310788) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1188959098322862084) (lf 136348770959446) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 1103512759717183496) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 855768600722751496) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293443) (lf 747685504442744864) (lf 3293443) (lf 3293443))) (node (node (lf 11879456905) (lf 704564) (lf 11879456905) (lf 11879456905)) (node (lf 100067571941522) (lf 138003608682518) (lf 100067571941522) (lf 100067571941522)) (node (lf 7181475939) (lf 972886380290555912) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 828759099599880230) (lf 3326257) (lf 3326257))) (node (node (lf 32437673631771) (lf 1116987273641410604) (lf 32437673631771) (lf 32437673631771)) (node (lf 869299194036617376) (lf 101166210785318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257893) (lf 999910177346502668) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 1044931877553176624) (lf 3506533) (lf 3506533))) (node (node (lf 10805813393) (lf 136347495612474) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125765) (lf 16846143678) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056419) (lf 738672807629848598) (lf 2056419) (lf 2056419)) (node (lf 1105972) (lf 1071975472126869578) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 9150566961834990714964) (lf 55528894275619) (lf 55528894275619)) (node (lf 15772246211) (lf 138003609108554) (lf 15772246211) (lf 15772246211)) (node (lf 974951) (lf 909809593470238742) (lf 974951) (lf 974951))) (node (node (lf 9887652997286160605194) (lf 8412490002516081475612) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846773498580123812) (lf 1103490769752735756) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 136903762026697) (lf 738665111048454152) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 909815091028377632) (lf 3260687) (lf 3260687))) (node (node (lf 10537312403) (lf 14630469690) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 138003608715290) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 59930430971941) (lf 7453160222693544607756) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 909818389563260966) (lf 3440961) (lf 3440961))) (node (node (lf 15944730714125) (lf 1026920777309929524) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 1103489672254357546) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030764498763978) (lf 7453223277486374420500) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3408249) (lf 111063023091786) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 1116987274648551468) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1103464381204840456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 5460866824533992112136) (lf 5436465223) (lf 5436465223)) (node (lf 136904835801273) (lf 7453232287984164061210) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302673) (lf 9150485866255372320796) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 134702523645972) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029609626) (lf 7453277314084833198088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 792723699739787300) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 125357748158536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 134700912476192) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 855774098549407756) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 122058140106794) (lf 3342667) (lf 3342667))) (node (node (lf 8117288054694580748428) (lf 1026940568519524404) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47833655337027) (lf 134705074012208) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040943847) (lf 909831588266197012) (lf 16040943847) (lf 16040943847)) (node (lf 3408255) (lf 108864402489414) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 128652189450298) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861283) (lf 1103489669972656136) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 7453151213295266594824) (lf 5839167571) (lf 5839167571)) (node (lf 137455329837244) (lf 891797393983979546) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1103475377260806166) (lf 11879686289) (lf 11879686289)) (node (lf 14967062734) (lf 122058542481416) (lf 14967062734) (lf 14967062734)) (node (lf 3326247) (lf 891802891542118436) (lf 3326247) (lf 3326247))) (node (node (lf 14564139157) (lf 136354072559706) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421881) (lf 909817292534661156) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394310) (lf 891813890684928012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440987) (lf 118759605272624) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 1053942375477067830) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 16443490488) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 8781559987581718446100) (lf 811059) (lf 811059)) (node (lf 85770967367708) (lf 1044942872669454404) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1188989885118226438) (lf 1053968765970890854) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 24741897609229) (lf 1103464381473275916) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879364) (lf 972862191034384392) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3383707) (lf 7453277327278972731424) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 15704342580) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1130491477735243802) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913024067) (lf 999910177078067208) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 891813892429758502) (lf 3473717) (lf 3473717))) (node (node (lf 50029859659795) (lf 8412616112101741101100) (lf 50029859659795) (lf 50029859659795)) (node (lf 5033730115) (lf 1103490771497566246) (lf 5033730115) (lf 5033730115)) (node (lf 15638257865) (lf 1071975467966119948) (lf 15638257865) (lf 15638257865)) (node (lf 3457383) (lf 14497071288) (lf 3457383) (lf 3457383))) (node (node (lf 864779649745649808) (lf 1117019159478976570) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502125705) (lf 134704671522884) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859763) (lf 7453232285785140805654) (lf 1859763) (lf 1859763)) (node (lf 475147) (lf 127558247841872) (lf 475147) (lf 475147)))))) (node (node (node (node (node (lf 548869) (lf 14227767303) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 8412670166292385923136) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906121) (lf 118760544313414) (lf 128107668906121) (lf 128107668906121)) (node (lf 958565) (lf 891813891356016662) (lf 958565) (lf 958565))) (node (node (lf 221195) (lf 10469457948) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 1103472078054785036) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510599237829) (lf 6493974564656153624584) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293449) (lf 101165807829024) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362289686) (lf 1130496975293464602) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15369789603) (lf 1071931485487497224) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 1044936279760633894) (lf 3424567) (lf 3424567))) (node (node (lf 87421711769747) (lf 1026915279752052780) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624729795) (lf 134701315129382) (lf 13624729795) (lf 13624729795)) (node (lf 16712016073) (lf 828747003763834900) (lf 16712016073) (lf 16712016073)) (node (lf 3342701) (lf 909834889216999492) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 1117012562409111638) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713357) (lf 16846143568) (lf 13624713357) (lf 13624713357)) (node (lf 7986667575) (lf 6272613645666841002010) (lf 7986667575) (lf 7986667575))) (node (node (lf 11610988677) (lf 1035913683047710748) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 134705073717260) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 7453232278088559411208) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 1044923081460154400) (lf 3227925) (lf 3227925))) (node (node (lf 14295408773) (lf 109964048269376) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1103475377931894816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678058756990325784612) (lf 828747003226963980) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 118758396526630) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638235) (lf 1116998268757737524) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182403) (lf 134704671309866) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742821) (lf 747678907372978196) (lf 7315742821) (lf 7315742821)) (node (lf 3187075) (lf 14899675216) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 136348502523956) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 1130491476527284232) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 855760904141242376) (lf 13893198023) (lf 13893198023)) (node (lf 2056427) (lf 7305703371390492999706) (lf 2056427) (lf 2056427))) (node (node (lf 1695883) (lf 1116978477548617756) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 134700107169812) (lf 16040583343) (lf 16040583343)) (node (lf 6241869909) (lf 891813890416492552) (lf 6241869909) (lf 6241869909)) (node (lf 3244321) (lf 101166076264484) (lf 3244321) (lf 3244321))) (node (node (lf 10805764233) (lf 119860995244116) (lf 10805764233) (lf 10805764233)) (node (lf 106115691372703) (lf 1103509462792863776) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808365639) (lf 7453232280287582666764) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 891806190077001770) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 1117019159478976564) (lf 1302559) (lf 1302559)) (node (lf 47834057990211) (lf 16845881528) (lf 47834057990211) (lf 47834057990211)) (node (lf 1076488969238724782) (lf 882786896194338836) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1105931) (lf 122059348230218) (lf 1105931) (lf 1105931)))) (node (node (node (lf 319495) (lf 1116998270033264704) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 134699301863432) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151123) (lf 7305586267904576503816) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 7305649331493499338784) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 128654404042796) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 138001461198870) (lf 3959857203) (lf 3959857203)) (node (lf 122610177917086) (lf 882780299124572168) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309867) (lf 972888581192892452) (lf 3309867) (lf 3309867))) (node (node (lf 828750302433935496) (lf 136354877866086) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691323553) (lf 138003608797220) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7453367388276404027404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 891809488611885104) (lf 3440993) (lf 3440993))) (node (node (lf 4362346527) (lf 9150611981338590085174) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874311) (lf 138001998397510) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007267) (lf 7453178242589612261398) (lf 2007267) (lf 2007267)) (node (lf 1053928084040663068) (lf 1044953874094161990) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 286739) (lf 1106006) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 9150639008433912496192) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296258696) (lf 1103509465343000646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007269) (lf 122058139942934) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 10469687324) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 1130496974353940492) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 720650712538939400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1130511268944838682) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772442819) (lf 1044957168468295688) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 118760007843878) (lf 3440955) (lf 3440955))) (node (node (lf 8043492070650799079562) (lf 8634103141776224976940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 138003608813606) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801099) (lf 6272613642368306118676) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 1071964475802632260) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 94567328596012) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 1117021358502264918) (lf 125355399856260) (lf 125355399856260)) (node (lf 120959836651660) (lf 16443490520) (lf 120959836651660) (lf 120959836651660)) (node (lf 136356019617974) (lf 7453205266386399789082) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 253963) (lf 8486322014807327686684) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1103466581033435156) (lf 3154468903) (lf 3154468903)) (node (lf 1558296054712582170) (lf 855777396815904776) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3227927) (lf 828755800930730020) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 125357211287616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 138001058627616) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425509) (lf 6272613637970259607564) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 828759099868315690) (lf 3227975) (lf 3227975))) (node (node (lf 103914386186381) (lf 1026937269984591924) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377215173) (lf 1103512761998884906) (lf 125908377215173) (lf 125908377215173)) (node (lf 1957999) (lf 7453277320681902964756) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 127557845844072) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 981884783653765174) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1103475376321282056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 972854494452875272) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 909828290133966874) (lf 893021) (lf 893021))) (node (node (lf 1433759) (lf 9150611967044938924060) (lf 1433759) (lf 1433759)) (node (lf 1369121227842879504) (lf 1103509461987557396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6241820701) (lf 122058139828232) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 891817190830424100) (lf 3227941) (lf 3227941))) (node (node (lf 14563860617) (lf 136353669906516) (lf 14563860617) (lf 14563860617)) (node (lf 105565935485086) (lf 1130500274499485732) (lf 105565935485086) (lf 105565935485086)) (node (lf 128108608643271) (lf 972870987395973132) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 999910179359768618) (lf 3539285) (lf 3539285))) (node (node (lf 10805829787) (lf 7822320307239519846454) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 111063023394890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1949872) (lf 999907978860085268) (lf 1949872) (lf 1949872)) (node (lf 774704906874748956) (lf 14899937470) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 1368199) (lf 1117002667811340360) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438154) (lf 134705073684488) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295916691) (lf 999881589775319048) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 828753601639006240) (lf 3227907) (lf 3227907))) (node (node (lf 10805715085) (lf 12885426228) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 1130514567211335702) (lf 3691405347) (lf 3691405347)) (node (lf 23622975520) (lf 8781532959386884407304) (lf 23622975520) (lf 23622975520)) (node (lf 3244337) (lf 855777398829170726) (lf 3244337) (lf 3244337))) (node (node (lf 972878685320429704) (lf 1116987273641361452) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 869299194305118384) (lf 1103475378334548006) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755017) (lf 972886380558991372) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 972888581998198832) (lf 3391845) (lf 3391845))) (node (node (lf 10805829789) (lf 981901273039798330) (lf 10805829789) (lf 10805829789)) (node (lf 44535120437257) (lf 16443228240) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 720658409120333846) (lf 2023651) (lf 2023651)) (node (lf 11543830572) (lf 122059347329098) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 1035944469373567060) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 134703731048522) (lf 14698537163) (lf 14698537163)) (node (lf 8121147495) (lf 891795194960723990) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 128653330300956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 134702926233612) (lf 97318390243469) (lf 97318390243469)) (node (lf 1540295949585891398) (lf 6125057697579801018376) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3162383) (lf 972886381901168672) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122309) (lf 13422362682) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 1130514567479771162) (lf 135802102669479) (lf 135802102669479)) (node (lf 59930162520133) (lf 855765302456254476) (lf 59930162520133) (lf 59930162520133)) (node (lf 3350935) (lf 891803991053746214) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 900819985864507444) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 134702523826218) (lf 55531042021443) (lf 55531042021443)) (node (lf 13355938164705535475754) (lf 7453205263087864905748) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539315) (lf 122059079745606) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1089541) (lf 1035922481624170540) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 1103458883646619656) (lf 30239724199971) (lf 30239724199971)) (node (lf 14765555852) (lf 138004682965102) (lf 14765555852) (lf 14765555852)) (node (lf 206716307161204) (lf 828753601236353050) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81605370723245044590002182) (lf 8486367050803601473564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1103473178103300116) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 999892584891760648) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 972870989006585892) (lf 3162395) (lf 3162395))) (node (node (lf 10671546515) (lf 116561655005256) (lf 10671546515) (lf 10671546515)) (node (lf 172627285393434) (lf 1103490771094913056) (lf 172627285393434) (lf 172627285393434)) (node (lf 1099005867797004452) (lf 7453205258689818394636) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162443) (lf 909828291207708714) (lf 3162443) (lf 3162443))) (node (node (lf 103914386137229) (lf 125351037157428) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670170696942895236) (lf 1130514568956166192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960495) (lf 909828289731313684) (lf 7449960495) (lf 7449960495)) (node (lf 3539325) (lf 118760410693700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074117765) (lf 105562176487482) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 138001058430984) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436416017) (lf 828743704423596040) (lf 5436416017) (lf 5436416017)) (node (lf 2007261) (lf 909831588668850202) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 11543199788) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 1130491477466808342) (lf 12953460911) (lf 12953460911)) (node (lf 1810645) (lf 909831587460890632) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 1044939578161299492) (lf 3227943) (lf 3227943))) (node (node (lf 14563942549) (lf 15704342614) (lf 14563942549) (lf 14563942549)) (node (lf 21475369008) (lf 138001461313572) (lf 21475369008) (lf 21475369008)) (node (lf 128108608413863) (lf 7453277316283856453644) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 891813893100847152) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 8486457137089800208438) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 16443179088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 972888580119150612) (lf 974931) (lf 974931)) (node (lf 819740903416971292) (lf 972888583340376132) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1130534357481406472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 7231817306008113594376) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7305676353091263610912) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 14630469684) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1103509462121775126) (lf 29140480991253) (lf 29140480991253)) (node (lf 6778806339) (lf 999907978054778888) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7453277330577507614758) (lf 3375413) (lf 3375413))) (node (node (lf 50029859676187) (lf 8486367059599694495788) (lf 50029859676187) (lf 50029859676187)) (node (lf 869298094524989600) (lf 134702523793446) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 136904835916005) (lf 118756651696140) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 122060287639600) (lf 3539301) (lf 3539301))) (node (node (lf 12953329821) (lf 1026940568519524410) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147973) (lf 138004682752110) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056403) (lf 972867689532129302) (lf 2056403) (lf 2056403)) (node (lf 1138740) (lf 14899937360) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 9150611997831264501844) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772377291) (lf 1044946172076949578) (lf 15772377291) (lf 15772377291)) (node (lf 974935) (lf 972888580253368342) (lf 974935) (lf 974935))) (node (node (lf 95118293082253) (lf 8633850931400998748188) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 909804098395127820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564368585) (lf 972867688592605192) (lf 14564368585) (lf 14564368585)) (node (lf 3293455) (lf 972888580924456992) (lf 3293455) (lf 3293455))) (node (node (lf 14295408787) (lf 15301640250) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 1103509462390210586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731139018789) (lf 675616915288408076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 972888581327110182) (lf 3506497) (lf 3506497))) (node (node (lf 18143888187405) (lf 1035927976698888244) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495683) (lf 1103490771766001706) (lf 13490495683) (lf 13490495683)) (node (lf 1126030764498763946) (lf 738671708118220820) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3424633) (lf 118760813297738) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 105562176487476) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1130485978969063432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 5682227753418909384712) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521933528) (lf 6494019610548032061466) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 134702926299156) (lf 12819226795) (lf 12819226795)) (node (lf 9224362949183415074970) (lf 792708306576998408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 972874287541518372) (lf 3375389) (lf 3375389))) (node (node (lf 10805764245) (lf 126457259802696) (lf 10805764245) (lf 10805764245)) (node (lf 12953559197) (lf 137999447359520) (lf 12953559197) (lf 12953559197)) (node (lf 57731273482311) (lf 7305649320498383061004) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178833) (lf 909831589742592042) (lf 3178833) (lf 3178833))) (node (node (lf 8117414157133615939732) (lf 1035947767908483124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56629748359235) (lf 138003608895536) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040943823) (lf 104463537405972) (lf 16040943823) (lf 16040943823)) (node (lf 3441023) (lf 118760544911430) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 136348770959418) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1103490769484300296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 999880490263674888) (lf 6107603027) (lf 6107603027)) (node (lf 25636552814) (lf 999907979262738458) (lf 25636552814) (lf 25636552814))) (node (node (lf 5435957261) (lf 11543429164) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 1130496975025029142) (lf 12953460881) (lf 12953460881)) (node (lf 122610177917086) (lf 1044939576282251272) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162411) (lf 972886382169604132) (lf 3162411) (lf 3162411))) (node (node (lf 12416458889) (lf 126459138850916) (lf 12416458889) (lf 12416458889)) (node (lf 106115691421873) (lf 1103492970386636836) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394278) (lf 909828289194442764) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 909831590145245232) (lf 3490139) (lf 3490139))) (node (node (lf 14966579351) (lf 1116992771199778870) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 16846143672) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 118757188567060) (lf 679987) (lf 679987)) (node (lf 981870490002604060) (lf 1044953873959944260) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 13490069641) (lf 1117021359777448042) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964965) (lf 1103466580496564236) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879316) (lf 999883788798607368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3178761) (lf 792721500716531744) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 16643981364) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1103472078994309146) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6913024035) (lf 8781559980984648679432) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 909828290939273254) (lf 3506485) (lf 3506485))) (node (node (lf 50031738740763) (lf 9150485875051465343020) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 1130512369261789222) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 7305586274501646270484) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309929) (lf 14899724472) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 1117021358502264890) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 138003609059396) (lf 128106595147913) (lf 128106595147913)) (node (lf 1728691) (lf 747680006884605974) (lf 1728691) (lf 1728691)) (node (lf 1138746) (lf 127558248759400) (lf 1138746) (lf 1138746)))))) (node (node (node (node (node (lf 155659) (lf 14228185172) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 9150539929242110165056) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258756) (lf 134704671539270) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 958549) (lf 909828289865531414) (lf 958549) (lf 958549))) (node (node (lf 352267) (lf 105563585773596) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1130493675819008012) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 7231844327605877866504) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 118759605141536) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 12214517814) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1130500273828397082) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772475619) (lf 122060287311880) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871))) (node (node (lf 120407194837147) (lf 1116987273641639980) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 137999850012710) (lf 14161600707) (lf 14161600707)) (node (lf 1117020816129425608) (lf 855768601528057876) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 107764488208452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 94567060111404) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 1035953265466703958) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832722061) (lf 134705744511056) (lf 14832722061) (lf 14832722061)) (node (lf 16712130791) (lf 828750302701420570) (lf 16712130791) (lf 16712130791))) (node (node (lf 11611119757) (lf 1116978477548339228) (lf 11611119757) (lf 11611119757)) (node (lf 3288719403) (lf 138003608600588) (lf 3288719403) (lf 3288719403)) (node (lf 51133398212635) (lf 747672310303211528) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 1130496975696117792) (lf 12953526455) (lf 12953526455)) (node (lf 107598678076771388835266596) (lf 855768600991186956) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 122056931409958) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682651) (lf 1035937872303685684) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295834821) (lf 134705073963050) (lf 14295834821) (lf 14295834821)) (node (lf 7315742765) (lf 855777397621211156) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 127555697705040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1103472077786349576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 7231754255613330292744) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 7453277323980437848090) (lf 2056411) (lf 2056411))) (node (node (lf 1302663) (lf 8412697168098940895260) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 134704671129620) (lf 1450033) (lf 1450033)) (node (lf 6241869853) (lf 909828288926007304) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 118759605174308) (lf 3277089) (lf 3277089))) (node (node (lf 12416458903) (lf 125358553464916) (lf 12416458903) (lf 12416458903)) (node (lf 864796144030826654) (lf 1130534359092019232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 828755799320117260) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 972886382572257322) (lf 3391829) (lf 3391829))) (node (node (lf 2214846491) (lf 1117021358502264884) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 134703329247300) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040927409) (lf 7453376399873705295892) (lf 16040927409) (lf 16040927409)) (node (lf 105562176487435) (lf 1071967774740168778) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 581639) (lf 954873081225707592) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 137997836746760) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586627) (lf 7453160220494521352200) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7453223284083444187168) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 136350985551916) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 1103489670912180246) (lf 3557187619) (lf 3557187619)) (node (lf 6241787937) (lf 972885280778911752) (lf 6241787937) (lf 6241787937)) (node (lf 3326251) (lf 999910178957115428) (lf 3326251) (lf 3326251))) (node (node (lf 972865490509791368) (lf 136355146301546) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557171377) (lf 1103509463061299236) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 882782498147827724) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 972886382974910512) (lf 3490145) (lf 3490145))) (node (node (lf 4362346525) (lf 9150639002936354357302) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 111063426048074) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007251) (lf 693636811356061718) (lf 2007251) (lf 2007251)) (node (lf 1116978478555529244) (lf 1071975471858434118) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548883) (lf 704523) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 8486457146985404858440) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1103512763877933126) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 909831588400414742) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1130500272888872972) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 972865489569316872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 882793493264105504) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1103490770692259866) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442787) (lf 1071978766232567816) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 7453367402570055188518) (lf 3473723) (lf 3473723))) (node (node (lf 981871590655615114) (lf 9150611975841031946284) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 1103512761730449446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 828750302298767380) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 909835988728627270) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 900814492534374444) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 9150612001129799385178) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13557596300) (lf 16846143704) (lf 13557596300) (lf 13557596300)) (node (lf 2039929) (lf 6272631660065350516762) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 981870486714007580) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1130488178797658132) (lf 7449468971) (lf 7449468971)) (node (lf 12765561280206010400794) (lf 7453250292487068925960) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277079) (lf 855777398694952996) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044682629126) (lf 126456722931776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 134702926397472) (lf 136352328261814) (lf 136352328261814)) (node (lf 125909316706469) (lf 828750301761896460) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 7453277332776530870314) (lf 3260743) (lf 3260743))) (node (node (lf 88521223348365) (lf 1035944469373550644) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674949) (lf 1130534359763107882) (lf 15369674949) (lf 15369674949)) (node (lf 7449960551) (lf 792714903646765076) (lf 7449960551) (lf 7449960551)) (node (lf 3441021) (lf 127558248497256) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 1026920779927552054) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1130496974085505032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 999876092217098248) (lf 16040845519) (lf 16040845519)) (node (lf 208914994790492) (lf 101165405175834) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1695903) (lf 9150638988642703196188) (lf 1695903) (lf 1695903)) (node (lf 1369129474381430800) (lf 1130531059751780372) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832853205) (lf 1044936277747367944) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 909831589339938852) (lf 3309861) (lf 3309861))) (node (node (lf 14564139159) (lf 14630469718) (lf 14564139159) (lf 14564139159)) (node (lf 864796144030826654) (lf 134702523777060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777095) (lf 999892585160196108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 8781559999676346351658) (lf 3359063) (lf 3359063))) (node (node (lf 10805829783) (lf 8486403093894271664182) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 134703731900490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973810352) (lf 8560181044298291658772) (lf 15973810352) (lf 15973810352)) (node (lf 774704907143184412) (lf 130856783429742) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 1053936882281627786) (lf 138003608567816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7305658338692754096160) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 13422362676) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 134700241387542) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 7453376393276635529224) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 7453250308979743342630) (lf 3260721) (lf 3260721))) (node (node (lf 972878685320413320) (lf 8412535047308448284716) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 869299194305118368) (lf 1130496976098770982) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500738633) (lf 999907978323214348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 999910179762421808) (lf 3424613) (lf 3424613))) (node (node (lf 106113677910173) (lf 1026937269984591930) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 16845881424) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 7305649325995941199894) (lf 2023635) (lf 2023635)) (node (lf 11543085067) (lf 122060287852618) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1117009263874195540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772278987) (lf 134704671572042) (lf 15772278987) (lf 15772278987)) (node (lf 8121147479) (lf 972886381230080022) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 136349911810076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511117) (lf 138001461116940) (lf 103915728511117) (lf 103915728511117)) (node (lf 1540295949585891350) (lf 7305649318299359805448) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3211535) (lf 999907979665391648) (lf 3211535) (lf 3211535))) (node (node (lf 10182836931262867980292) (lf 14227767354) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 137999044706330) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930162520101) (lf 7305577262904345001996) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375425) (lf 972886382303821862) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236565) (lf 954863182198259764) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 138001058709546) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355929156955920744490) (lf 720657309608706068) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3252619) (lf 1044943977549987910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 1053936880133685292) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 1130480481410842632) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 134705745477736) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 855775199000576026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187979) (lf 9150449837458353291292) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1103475377126588436) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675210) (lf 828759097586614280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 12282159251) (lf 13422477384) (lf 12282159251) (lf 12282159251)) (node (lf 172627285327898) (lf 909815093511405600) (lf 172627285327898) (lf 172627285327898)) (node (lf 1099004218327990436) (lf 720652911562194956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 101166478917674) (lf 3195211) (lf 3195211))) (node (node (lf 121506572181645) (lf 126450683002932) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 134701986218032) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 101165002522644) (lf 7449927759) (lf 7449927759)) (node (lf 3359103) (lf 122058945577028) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 116557561364538) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 134702926200840) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252492816) (lf 7231790284410349322248) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007229) (lf 7305793443383040573466) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1103472078725873686) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 104462732099592) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 7453367401470543560740) (lf 3260711) (lf 3260711))) (node (node (lf 12416360585) (lf 16643981398) (lf 12416360585) (lf 12416360585)) (node (lf 21475368992) (lf 1103489671851704356) (lf 21475368992) (lf 21475368992)) (node (lf 131407143526567) (lf 972874285930905612) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 909828291610361904) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 9150539923744552026166) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 16845832272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974899) (lf 999910177883373588) (lf 974899) (lf 974899)) (node (lf 85771235573788) (lf 118760409792580) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 9740205138888510980100) (lf 1053967666459263076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1103463281961631756) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995624981) (lf 7453178234893030866952) (lf 51132995624981) (lf 51132995624981)) (node (lf 3449251) (lf 7453250305681208459296) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 15301640244) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 1130534358420930582) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6778806307) (lf 8560181037701221892104) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 104465954029606) (lf 3391797) (lf 3391797))) (node (node (lf 32437539397651) (lf 8633941012189639344172) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 138001058676774) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 122055186579468) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408231) (lf 108864403341382) (lf 3408231) (lf 3408231))) (node (node (lf 106113677893777) (lf 1117012562409111610) (lf 106113677893777) (lf 106113677893777)) (node (lf 110514274869385) (lf 1103490773510832196) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056371) (lf 828753600967917590) (lf 2056371) (lf 2056371)) (node (lf 12214951990) (lf 127557845188688) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 9150621005030519259220) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 1130534361910591562) (lf 129207314768067) (lf 129207314768067)) (node (lf 974903) (lf 118757322784790) (lf 974903) (lf 974903))) (node (node (lf 10537279629) (lf 9150359765465805717532) (lf 10537279629) (lf 10537279629)) (node (lf 846773498580123788) (lf 134699570298892) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16711885013) (lf 828753600028393480) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 999910178688679968) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 15435874362) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1130534358689366042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930162274341) (lf 6051225687487578062860) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 999910179091333158) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875768844) (lf 5771837492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 117111478853827) (lf 1130514568553513002) (lf 117111478853827) (lf 117111478853827)) (node (lf 1126030764498567338) (lf 828753600833699860) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3449251) (lf 122059348181066) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 116557292929076) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1103466580228128776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 5903588682303826657288) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933496) (lf 855777398023864346) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 138001461182484) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956382669815962) (lf 972874285662470152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 104465954013220) (lf 3440925) (lf 3440925))) (node (node (lf 10134659209) (lf 128656283091016) (lf 10134659209) (lf 10134659209)) (node (lf 12684992669) (lf 134704671227936) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616135) (lf 972867688861040652) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 118760007876650) (lf 3211601) (lf 3211601))) (node (node (lf 8117414157133615939724) (lf 1117012562409111604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 1130531061630828592) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 118760007696404) (lf 16040943791) (lf 16040943791)) (node (lf 3473791) (lf 1044943977952641094) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1105927) (lf 105562176667712) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1130512367248523272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5704933443) (lf 5903633718300100444168) (lf 5704933443) (lf 5704933443)) (node (lf 25636552814) (lf 909811792493494298) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214731785) (lf 119858310889516) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 134702523662358) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967062686) (lf 1071961174046523400) (lf 14967062686) (lf 14967062686)) (node (lf 3195179) (lf 999907979933827108) (lf 3195179) (lf 3195179))) (node (node (lf 14563942537) (lf 128658162139236) (lf 14563942537) (lf 14563942537)) (node (lf 106115691421857) (lf 134701180911652) (lf 106115691421857) (lf 106115691421857)) (node (lf 8781695141208057757862) (lf 101164465651724) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 118760007925808) (lf 3539291) (lf 3539291))) (node (node (lf 14966841503) (lf 8412697182392592056374) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 134705745166440) (lf 44535120453701) (lf 44535120453701)) (node (lf 13651122103079349665842) (lf 1071938082557263892) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1026906486007955484) (lf 118760544010310) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 900799099506311300) (lf 94568469331996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1130488178260787212) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 6051252706886319079432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211529) (lf 104465953980448) (lf 3211529) (lf 3211529))) (node (node (lf 5570224147) (lf 12214288438) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 1130493676758532122) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 118756383260680) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 101166210482214) (lf 3522869) (lf 3522869))) (node (node (lf 50031738707987) (lf 8043735273822407524396) (lf 50031738707987) (lf 50031738707987)) (node (lf 97322144410151951708749891) (lf 909818392046288934) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16712016101) (lf 7453160227091591118868) (lf 16712016101) (lf 16712016101)) (node (lf 3359083) (lf 127556101013608) (lf 3359083) (lf 3359083))) (node (node (lf 2617548835) (lf 8486403099391829803072) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906181) (lf 1103509465208782916) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224480056518695862450) (lf 7453250300183650320406) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 12886040640) (lf 130856783642734) (lf 12886040640) (lf 12886040640)))))))
set_option maxRecDepth 524288 in
private def p28205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191487bc29f0546023c15e90f2a1e302b43298645016e02ec05e834d05ae43c414f90f5854643ce1038270a1e3028405647298f4a1ca2877c7a70d2d43b60e882b721d70d941a640ad815a2f8a874c34d01a6439e1a9843703d602d485f86c2a1cb191c0c7c08d031d436e2fb85eb00d601b41908676815b436c55580ad17820d841a690e381760b7a555c1d106c60d32056c66b175e02b413a8b6b04ee2aac02a808b054e436c3238b47219a438c0ca80a9017642e40c782ff061e0c3458f8af7172203f486cc20321b1438e11882a7069a437e1a990dea1c3075c85550db815a19ac5d780bd01860a9415b8bc104ea09dc5b58aab00aa02a40ca90db06920d4c1b18b4721bf039486681eb0d8e19c437782cea1b719ac5d780ad056e2f0413a8b6b04ee2aac1608b9104060a9406682ff061e436c57b50dd80ca08ec36886670cfa038486690d9000201ca86dc055044e00b48558b1f039603f486cc065025a08ec35787870dad435e096807321ab1aa4869c7a50cf943263d386a2a17b0c341a850b186c62f8a81ec7b90f151fbe1b08be28cd71914208c08f0cd50d2e07b80fd2161096e048903c846719d436c40ad815a08c60ef8c38815b08c432288e511aa1fc48648baf04b2096c1a582330b4a13cc3f587ef0c8e237c05685f70bd642f41a4834d05fe0b0415b8b9106422f0411d86d50cde1a6420880b501ca03845a3815d14e9104620886630b2643463dd87818f5a1e0285ecbe306a6191447288d50fe243245d782590fd61fbc05683611782429e85e8c2a8463191447288d50fe243245d7825904b61fac3f687ef0c8e237c05686530ca2076c8628b1f02f208c443f8b47037e06f485390d102820dd2868c1db056e03bc1a880d305fe0c5c21b8b91185608ec07390cf8db202d433a869ca14f429c1a450c58c8e4312864c6450cd70af413640ada19a2d1c0568b1f03962bdc118c1a117c508a6114801b046106861878363069102b68668b47038a02b40558647011a063c0d0819503462b44555803f012a1a2c33586eb219a2d1c0e280af015643241a6835306ca0b2c5e050cd838a191c0e381c9163e2bdc04690c4a197080c11d50c9838a191c06884e51871431e8538af6a18b04240c950c38596430605a86e9217f1e9434a50bd8c8e191407482cb0dd2199c34a80b5087210ec60850bb81ce30aa60fc053015130466089055183d19de06380c906a10d2e1a58676a17302ec05e83508bc70814123434b8bc60d2a4bec0692179178e33b85eb0bc625f4195863e92fb19dc61a863b17c519de2e485810b9242fc3228993186a25f485d8a750ae6264427c861b21721de433b87bd0cbd42e62b390b90a9142ee41d90bb217b194c85e50bf8ace42da85ec07f02c6057c05d80bd01e60dd41a650bb8be6178c02780510a6d42e61f38c2aa16f184c32f900f0c6142d6037838107ad42ce00e8031044d42c68558b1ea15f186c856c65f0cf71edc33d87a98f52193a299c3a90a6542ae32390a9811a064a808c6132021429e1878be2a14b159c2e442338c8e30e40ef823301a213821a5c349065a2f8a1a4c34b019a0d22851c645058a1714850c0cf06991c1e30783a709aa1222119c1df04660d4233cc6790e0d41fe83f8708841f083c10885fea13b182c1968640846708cc4c786358c06184c83b87b70cf61e6431a50778c2619824c6c79b0def1eb437b498b8f3a19dc38d8354930b199c4bdc73d08ad08ce84e898503be426427184db0c3a111c22786470cc21ef433b87530ef208cc250897a846718a430583290c7e159c1199077131508ce30e83c3213e12642ec812b0a92152c2d78233131a0c842fd859aa13f18841e18494a13b18a484dc60b0656190284cc1df211a0d3284bc6290c160ca432050738c1641ca84ad0430065424e33d8716a123187c33047018f721c02847c4d70cb5423606884e2a117128483850898b0a1722843c4d30cb542160f38356a107048c0de46f98df20d5c33b871aa1031edc83fc7b90de941f617c90458c9e411437c507b8c0618d283cc4d10cb51e3e3c785de8e931e7c3a450778c1615e4313863f06c2173a83ac7450eaf1ee43ab50738af218f2838c60b0b0a18f2837c6770e0a0c12836c4950e8a1d3e3dc874ea0d71e7c37c506985ba0b5406950258be617948125067867a196a832c2bd04d1418e26a83af08554186268841d0855417e3ce879f0ec941763068532a0b7187c18150598c0e116c23d5057840e0a341345055812211141c28420a0a733fc1f28cf2a0a31b44827c7a50dd1413622581dd09b9412e03783d2a0931e1c35750478c9e1dbc822c79f0f5d410e104820b0bfd4106037844507a540fe048864514de40f62238420a07701bc31e862707b540e62e485d1057240de22780d2a06b041c239503383a61372818c0b9018e07ea321c60b0c8540be03480f300fd100e034840300fd137e39487a50e79136e26f80cf09b540b632783550f561eb438c502b89b240a619f865aa04f17d42f39025867a408e26c865aa04312a480fc64f0eae40763dc87a8a0370afc1365019841a09a280bc6030c66148c80ac79b0edb1eb43b65013898612aa808c6330cbe403e3cc900d8f721eda805c6030c3218d2804c46b08da00ca803c2eb0665401610682bb049d400e261900188c212a2318c6030c61) (q (ReplayFast.packedGroup 6 0x37c0e481eb025a4424362518d8f0e1b8a8c5c7430e2a1a4a1e9c38107a5462637287610d21461e077829505bd44ee04580ef052a44ea8c2d0ed160d460e3ce871aa303083415d8270a2ff191c26d517d856a091a8bdc64f0f361eb43d54c35816a30d403a5179828204f41b745e3856a178a82fd05f09d545ce15b9172a2ef0d841a446338c2618ca8bac1d121da4384882802d003243e41135173858a17328b8c7bb0eb31eb43ac516f8b5a172a3cec79f0f3945b634e80b4a2d72c2c8628ae4a2d32b848b3d0c5161141de3aa87690f812556322892112aa187433087bb0f5a1c2c83b47478f5a1d1a8b2c60905ca0be2827c6dd209e0b2a849c36116111c261aa90930e11458e30e8660a2c30b9417b515f83ae0d42862c1d5218945460468647006e00e454b8abf020606a40c850ef85d60cd2863c0ed218d41de19a82e511f51ede3dc87b720ed29e6582858f16291fae877866b22a217ac2fb82c506a229e48af8321218a43346178653058e0d341ba835321b6191c46a88df0fe21fac8b080d303ee21fc27081791635458621b844f02fa430c0748c2482fb05f458d515f858a45441a88a7921b619ac322831722be17141248437089e00b487090cd21be0d4418b834d06a62b840318b9717ae0a9c07490c2a2bf154416385d0a2a329e40ef8bdc985f0a9c1548b6e983f113c2704ab183b60c3c1a84aaf81d644b2541c10321c129e616385cd058a2aac32986512292075c0ef8a79037a056c6174a7990fe033c05d80c114f229fc5538b1b03322d0a53fc0bb0182307a53cc6510c8e191453c80a9003a015c210842a94f32a0c5578a79032e29fa557c19d03322aba541cab115f6066c541514f82f22d2e3048b4aa2930d44193834ca1df0b1c2e64b39967207245764b4b85ca453a569d14915a6071c56a4a8d838a2c9c0e381c9160a431456e46df84ba02d487786de950f1e9436e466f96962a1c546466780ca0aac05a86990cde1b5434a86670dd2454257bc08f057a1914136827104e607f457b5151a2a2432a8aec2030a8e090a8adc0b522b343ec86551578f2e1b525a5c27f04ee2d2a8aac6c522a71e5c340514780ca451a8a8c2ff069243fe1a982ce8267018c05a90ff0265453e17b907f066945363dc8708a297033c1a851498392072c57d510d8dbe44341664a8784ea2a1a8a3c03900e545162fb85eb03a22aac1908350a2871e9c34550c1a1820b328a0c2ff219544fe323864516062c542a39055162140762ef864f203a1e2a33dc67b0cc1300e601913da266309281ec5df207a1daa89dc055015144e604380650406447c12e86d3226f1e9c36f50fba1f61b5289ac065223d44ce225911ca2631a543d28688a25f036c13f82cca25b022c02580a8a25704fc0de50d38ca61944025804d038119d636886d90cce19d433e873121a544a634c80b4a1a7434c03b5127816a0f3c34c91258f2e1cb2891c6d1223d448636c87610e6106865a181a117b9447e101823ca23b191c272511b805a09c288cc0650c8a08ec86581fd1726445e15e82709653441459451158c8e19142208443176a41545d950c5811a4312889d0551815444603980010259443e345910d8f4e1baa885d0ff016919c633880b4a2131e5c35650ff8d5a43ee3cb86988ce319c434d50f18cea1bc286fcb1b21bb072c57950d3800a0f3a866c085010e2c12863c08b035e307a85fc7a50d5142ee031803b01be01cc853c0b5186b42fc33e47ef858201b4186824686971e1c35d40ad8ca6191405690fb01160d2c11882c10fde0a6c106827097230d4c0f54b4786c20c341a4423186962dac5c881ff00ca02b41398653046202ac05781c5219a2d1c8768bc105360af41a8834d17c70bfc1a9910284630d2c5b58b9103fe019487d808b21e202b45f18bc1056e0a2c5d78087055a30d41188351069a0bfc1b0823b0daa1e5c86d869901a610dc05a4c3597c62f0487690bb168d19c633886af02592f8e1a58b6b172207fc87d808b015a09cc3298645058e0a6c15e8271005a438458f8085186a2bdc0728b4715562f8a61ac2bd0c8a43ec0458271004643c421b823101a52bde1548065016a430c34c83530cde0d2436a82ff04750d2e118834a95a30bfc1a4434ba1f602b414a8bc1051e2ebc153808704e60d2c0ca90e5163e2b441608351069a0c5c1a98af700c6072c8534ad197c62b445a3816118692b4687d80ad052a2f045688a75051e2ebc5c88065054e021c13990cd218e0d241a990a6a163434c3684ad1869606548728b1f17c605740ab8b47032e2b421a5d0fb21ba2d1c8828b1f21620bfc86f8a7500c202b414a8bc1051e2ebc15390ff0cce1aa436890cb17220c5c57b834b220f072c09650ffa16243ec05682951782437c53a80e100c243745a3828f175e0a9c13985f70bd619f4374807321fe0b2c01c835315a20d340a982c1064144160d190e4a16343745a390b1069143fe030813d00e600e456850dfa1ba2d1c0ae8be2a1bb437453a8be302c630d286ed0fb015a0a3c5d790ff05822e4414a8bc1054e431c86f8348a18f43ec056829517820a3c5d78203054e0bfc86e90c6a2070b2c828823aa2031e9436850ff83c643ec05682950ca60d441a6832706e91fbe15b82310fde0d3287ec7a70d6d43ee05690f9056e43ec118834ca1f702b43f790f98ca6) (ReplayFast.packedGroup 6 0x1b62396c2c30e592d461619112956301848e7472d8b8a15442e846d9857217142e3856082eb45fc0ba42cb83c244720d0c645057e17142a785d082fb191c0f08c1e82eb191c322817502fa415460582cb0e5a2fcc35790dd038e0682357cc390db20abc221808500c2080c2a3878c859705d461c86450c8e05f482a8c0b08862ea435782cb17e51abe5d480e10d5e0acc5de417d82fa1cb60718c248dd30acc8db417d82ea30e460d844117e60b2c5d4858f02fa1b665c691770b9905f60ba8c3905962ea404281710c8a1a745de866702fa248234ec1e1056e1cb41a642cb810a07840308645011e460415e866b171a09c41a8834d04e60ac40fe82ff06a608ec36c86d10ec21e9434e86e9016a0b2c0e38bbd21da2d0a39ec0b50d2a1e9439e83e708ad22160568bf48d5f038406b80e317462ee48db8aa089bf00dc04c417b856a17320bac6470c8a05d4048905508921084605837707062ff41f1817b184905fe8a986e082f7476421d80e30c8a171429d845709be1bba0bad1d91836309421c80e303c201840bd8175175205fc05790dd038e2fcc5a18351069a43b417f831706a62ef41678b8c82ff19142e2853b183610e4071808503c201845f983510d5e05fc6059113171a0ab45a8417f887201841be817e8ddf01840bfc3e7079d05d63228c2501c605fc04281e100c2194c047918104da09c45c682730046081c06982db177a0a8c15490c1013a05d4442417b98363094062844d18160df41f38bf302f62ea43778ab121b90b3e16790ca8ddf07841a683e71836038c04280610dde0a9c5de872d86c22f72377c43913091abe17f8c1b0872038c04280610e5a1cbc3cb87870d321abc05a82ad171a0c5c8ce8af282f707841a882ff184a038c04280610c8a46041388b8d03fa081c5b2803b00ee19f43d28665002605ec3774985816a261434a4a8f81c2035c54750d983c20d4417f85d1176a154415390d9170541a6834836121b52aae328843082ff05e40bf915b155647661628bf295572bcc0f08bf306a20d3417f8353231e2d0c5558bdca3af09d43f5515b97e60b14558cab117b91bbe612808508721bbc5d482ad22b51bbe6128439081e02143288af70dde2ef28eac08f0c8a0afc13880310c8e112421051d381c62fba8e7c00500e91a7e34f80b4a39b46b45cc4c2b887230aa608c6470c8a30428e1cb99055e2fd28d3c061025d2c7e2b9822c94f3255453c8b1e977f0bfc12341e18c8e136c5df81e117e645de5a38bdca22b454c3a051138c8a473a5dfc5cd177e0782828c69501692efe8e685d0975f43345828b5184061e322d8cbbf0a9e2eca0f0c1e103b616c45f94b4d97ea0ac45bc4acba226306a0f0c1e10b622bca3c6d0cf047916c60f081df03ba2b92120c241059f414416741e1819a04ac0f0878d0b612a9e16c866a8f1b074c0ef8b308de31eb43c685de8ddf46dc21845b197e645145a141e183c2077c5d78b8d03be16c437886c70f0e1bbc5de80df05520b3a378c1c501be07ac2d881df2396018458d8085154e1bb437887970ec22ef4340869d055201ec05a845318492a9e0ca81df032e06645de8aa715960aa4165827314fd16c62d882ff1527077c8bb8bdc8b63472c0e28b6b15262c1c58483610b612a4e0e28b6b01be018404280fd233a463c35486af032a06643d287870b6219f434d86d715fe2d341b08a9295ff018457f4a93952644ec5a8511185b20dc25d7c353175e0bfc1a481e1a396078c095917f03c12ebe1a985b123a52bfe01d80728b63037c8e581c516d616c45838baf15fe469c58282ad21ad2ebe06f91cb038a033c06680610c8a07fc86b911105621d8458f86d9175d16c60e28b6b23aa037c030919d0d521e9433e85b1151e00dc0394b6b81be0aa486b45b180c207148ce86af0f0e1b5c35487a50cfa037c06780cd0c8a16c486b80730562000c01d8b6b175f08fc29d85c496d72ebc8d38b6a8b6301840e2919d0d5e1e1c37186d70d36021406f80cf017603343228203055a02d4121853b05be1714139825d238616c40ef8bf4969b071406780cd0c8a2d3410182ad016a090c88a853b0b8a2f028eac061038a47548ce86a90f4a19f435787870dae037c0e280cf019a018432290d700e60aa415682b1000600ec5a6823f236e14ec2e28baea3ab037c8e581c5019a435c15482ad160e46dc58251d3971a077c5bc51d1854e2ec28e7c5590b89473606780cd0c8a15442e250d780c244443b086d90476003400190d6a223018434286b1222143ee87d8240a39707640eb8bf2a39302d434a87a50dd20b3a8e3c353238b09cc16f51c3855a080c04386450d361b5c05a82430a7616c42e28c38a3830adc8af50f38ec21b925a6c645169a2e4c04790f2a37f0c3c8bb51bd857217128d3c207234d1c9e3cb8726a37708a411691b9840e0a7a399c7150e6546de0458645051609b2898d131016946d602a828f2367081c11351b18d2e02d28d7c2b90b9146b60479180a357460c1ac51a981de0b7a8d3c645011e0a1c13751a5a2aa07aa8d1c2d9053d1fbe10287eea343018406b809500ea467e8a9868ca33b03f4096519b8986118425545e380da178a8ccc1d7056e0d328cbc0a7054118ce3018632a32b0cd42eb8660a30319148c05193a18a17dc2f5816515060c7a8c8c7bb0e171eb4385518f80c2))) (q (q (ReplayFast.packedGroup 6 0xb041a8830d02ea45a2547c647011a07840c980f7005a43940ca82cb05820d4418b82ff069a0d4c8d6806d00c243b45658add017e10dc04390e9016a2a5c56a46d9859609040f0866785820d4418681751611090616585f70bd6090433390c5151e1a568cc91c106c20c82333c0e101be0b2c0ba918515f5090616581e10c8e17dc2f5864504820a941a6835106a60bfc333808d218a43940c991450642065401680f706c209c45e28adc8ccf0b2c0f082a5069a05d458182a921262c1a120c2cb03c2191c3228abf011a064c01691170cce0b2c0ba8955048216cc05642418cce10dc3238abf011a07840c980f721ca065416590c50d16191416285c5069a0d448a2835305fe2b74120843f21b22bb2333cabf05962b8415e8667010e02245cf466782ea255434582cb157e2b8415e82c5157202b403080b50d2a1e9433e86d90b1e199c5c14ae18c8e02340f0819301ee00b48728195218a0b2c0308645069a0d448a2827106a60bfc56e8087016a1a5434c87a50f2e1b0c35681eb025a2b5255fc68b02ea2c1c58a8b03157e10e458b4abf82ea2c5404482cb03c2018405a8af70d3229e45828797058a1b548a083508d170b2c0ba81e10bee17ac15b834d06a20d848b38320859705d40f086470c8a2c2c0468193005e2b940ba82cb12aa1a2c5bc91ad1732163c4428bf30e5b113c3964a9780c21a643cb86ad177e04b2345c08902ea45ac5858647011a07840c98103157e43940ca82cb151e45448a3867f0f4e1a2c57081c91662441404b8a9695c30b2c5d881751616191c04681e10326040c55f8a8f228e19f43d286950552022403080b5086e2b82586c5cd08921cb203bc6450c8e41540ba81e100c211248ea8c1b005e0e0c8558b0d160e2c44866803d07c6038403b867d0f4a1a5405a843b162d2ca62208c2a964f09cc1664ab9976a2e4c2c78bc0951f078406f80e116522a3a36cc647011a07840c981031572451c5b742cb82ea25540f086470c8a1b645858885011a064c01782cb0b1e2b965f58421088e2fca165c2cb05662e62565c6530ca2191c5654a7982ea29e256ecadd231e2c9a508c5550b911b660ba81e10ca6194432382b91616023487281930042040c36c8a109597023487281930042040c508ca1101a52a860ba81e101be035c0718b3d1542441458b4a1181de03d40e146af8e5219f2165c17503c2191c3228b0b17320234165469d82ea07843238645162a2e7c165d11b032505d60ba80e101c62ee4165817501be2cb2165d1d302eb0b2c0ba85cc834341542b2417d80c22d520bac175059605f45c3869d0e5905f60be86af054e07840d082cf858a0d4417f834d06a6018416746af83420b140be817503c20d4417f834d06a601843228ba3011e46043358271170e09cc0fe82a9220506860ba8bee82fb05d41658bb882eb05d421d843d08722b2c0be8c1082eb0b2c2e681750596078435782c506a20684396830d15c906861658a11168e090461782a903422df25a3c44f089a302a508cbb3089a06845a8824116e22e4a357c17503c2191c570844d17c905d616585cd0d5e0f9c16581750c8e19142d68b47058a17142e8857b0ae615e42b38a11142618148084b478d5e2e5a396c6450e591abe16585cd168e03440f0844f0d5e2fcc61c90dc8d5f113c5a380d103c21abc1a8830d17b91abe1f382cb010a018435791cd168f0b2c5a385cc84632d345fa8230968f034416581e100c2113c5a380af17e62e345de834d06a20d4c17f8b55059e2ea25aac0d1018a1914138826d03fa09cc8814b47889e0344165808503c201845a3835105fe2e345de82a9016a45645aa4bc5985e2dc61568b7096ab191406880c503c20d341a98b5504da09cc03080b50d321e5c36a90c303c203441a882ff018a44645b84b5580c22e4c5b782a923912d1e06880c507ce0b2c04280610c8a2d1c5cc8271040e2de45d88b55055200ec61a4b4787ce0b2c04280610d5f47444c242cb83c20b2c87d84370c8e1384612469d889e3092165cbc50d3a1abc5a382cb17b92f163578b9783c2191c570c4e117e51cde045809108611abe34e82b5235a078439b90ed06a22d1c88982ff062e1abc57280ad010a01845cb82af016a1a643cb86ad233a2b82572c44d17951abe39b869d03c20ad48769113235a191c57284db0d5e2ea2572c7370d3a2d1c2278bdc8e6f1cdc5f9844b17c91cde34e81e10e6e072c5e28ae48e6f1a748d686d9238605d40428061016a1a5c3d3873717e6111c5f5837d08252f165e2806d062645f4016813a8db3113c5f9469d83c245dc34e843721f6300c89e86d8980702b42218c02a1f710dc21d911d15951a7687d917703c2447434e50fba1f645dc15b81e1069a0d8434e913317952cb60f082b7069a0d848768b2ca1f745dc0f082b7069a0d8487690fb038e2cb287dd1db22ee02b415b81e1069a0d845bb81e122ee0adc1a882ff010a0184158854721f602d28edc44f0d3a45da8ecc2ad2195473e3d38736a36f023c15980d2a2ef45fc5f94acb8c8e191421c8acaa2b70b6c06945b180c2456a120c1e100c21914162834d06a217141a982ff0ba214ec2b3854f0b6209045be515b80ea00141e6511382e2071c5698b3118730c5c1a84c1b8c8e19145fec09108412fd615582b116e12d9603682b501a51b662f985eb0c8a) (ReplayFast.packedGroup 6 0x1236307848c8b3f19142cf45a38c8a168a2cdc6450b3501fe034807e8c7f182c31f46418c1619020c6c08d0319062e046818a832302340c844bf8c8e12fa1ebc06f07ad0f6603783d88327103c0c94a798c4e41ca53ac385208129ae027902e94cf01b48024a6380ee29d252fc07714d5294603b8a62949f01dc52f4a4980ee2942522c077149d290603b8a48947b01dc5224a3780ee28f239dc077146d1b7603b8a40816b02d47858f5d14ce3a2472a8f3d17ce29bc66a86a30da336ec0a08f788d6b413c12e46a381ca071c10180850552019407d81970072451c33e867f0f4a1e9c33286b50da21b7435180130e76060c88f90cb04ba046427d84670662188c13c84c9203929be0a58f7894cf051c7bc4a59a34a01ca340c6e10f2e1a0435b4a5598b6066c624473b810a03ec0cb81808dcb143401946d59b6a1ade070914683770cec14d41b9837619640dc45338a6606640cb8d188a6734d40cd8d9487a3052c72640b5816a3c2c7ae8e551e7a0aa404282030d523a2407283d11ac209dc0cc825d0dca1d843488095007e36ec0ab8f7887a33de472a86a91d12021429980e507a114ce02580eb17d209cc13a912d1d9e13641678157037a0cf41978227045214142c1853287a3080c15483d08d5305747bc469982ba3cd234ac1571b150f4e0ae8e4c816b1a547858f5d1caa3cf466a8e0f1ef202d410182a900ca2f9c1e9869781fa072c042867d0f4a1aa436e91a704ba09e480184c3203d0f4e070807b1f820f9c7e28fb900de112c1e940b583960384101808505521cec7448697032a065c6dd83d101c2080c1548065011609cc13a8ecf00aa02a405c80bf1f821adc3cb8699016a10ec7dc86d507b701941e983db0cfa14ec3d291228dab00c4017822f20c604a21e9c07300f600f41ee83d31f651ade03286810daa01ec11e83dd07ce14ec1ec8fb88d2f03f40e5808500ca060c35c86b70f2e1e9c340869700f602d42298fc08e7703f40e580e104060214154873b04ba1b843cb8681228e25560a98dba8e7703b40708085011609cc13a90c71d9e36ec02a9147015219f40ca87a50d6a060a396c377078e14ec21b86d99ec61aee03783da8d2b3c2c7ae8e551e7a33546b082a9010a080c070827707a3443412e438f83a6138a129d18d0d75064e8bb85f70bd6064c86286948327064c8bb82b715260d420c9d177056e17dc2f581930642076c1a68aa70db2064c328843101e645dc2f585f70642436c87686530ca2094c8bb81db056e03cc04580d3009617dc2f985f5052a01fc10b813700660f441ce838e8dd31c5439d46d98d3a064e0c99177056e0d841a680bb018e03048df86510bee17cc2fa86d91556012c8c3807f02ae085c0868033073a10aa36cd177056e0d841a681df04611ab63d286b48d4f03e4096469d80ee295234dc20504591a2e09b810c8cdf0f948934421811e406a18bc2bf0b890b3e034804f00fd0b2e04786530c8a43d413642598d3602d2129d12b2259090610b8032846301dc53741e187fa01fa0c9c6e9155505f6898809882eb01dc52c40ad80ee29140738a6680ef0784165807702ea0b041a6835106a60bfc18b80ad02fa43b45698241088e2b2a0bec0ad161a05d2056c2cb02ea07841608351061a0d348d6865302fa02b41ba910521f2064c3f591750cdd064e0ba82cb015a17340f0817d011a0b0403690e5069a194c1a8830d06ea07dc069844f177902b60be82cb02ea07841608351062e0bfc1a68353235a43b456582590482113c056417d859605d40f082c106a20c5c8d6807715a6437c53c90ed0e5905d616581e10c8e1914118809102ea43140c9802f08420344223834d06a245141a982ff048105d611880910d1601dc05580af059605d40f086470c8a2c0c5838253160a0af41a6835104e20d4c17f803102fa1082129c68b02ea2c1c58186450c8e08c482a8b11081e01dc05880ab015e0b2c0308253015a44fc88f867507ce2c5a129c077015602bc16581e1059d08c616581e10c8e1914118808d032600b488b8647046202340f08193003200b4862868b059605d44aa8253015a2ae412c910521f21fac113866e8ccf1e1c353425980ee05d44aa8a8d0b1e2ce2129c2cb03c2431432382c5069a0d448a2835305fe307c120c647011a07840c980f721ca06548628af3231e2d0a118c68b00ee02ac05782cb02ea0784030864516062c1c118808f0cd60af41388273069a0d440fe8be2846305d403b80ab015e0b2c0f08a79059e2c1203bc241154201dc58682cb04822a8403b81e105820d4418b82ff069a0d4c8d680910c8e43b411890e503262a3c565819501ee112456e82af015908c60f082cb1542199c03bc2410122078432386450d1601dc0c9802f0842034421b844904622b8203bc2410d1619143239055059605d403085f30bd62c0c5888b07055201dc05685650886151c5d7881d15ed090655082cb048207841608351061a0d348d686530d3a094c872825903ea0dd212cc25303c20b2c1a8807121da464a129c2cb03c20d340ba895514f22c14153825904a62c1c356906905b220b2356c44f16351a76165824103c20b041a8830d069a01b403086530c8e1b6404690e5032603dc547837503ee034c21b86ad016a021c044869c8d5b0b2c0f082c106a20bfc03086990f2e1ab409682cb03c2)) (q (ReplayFast.packedGroup 6 0x1a040aa8f9c8d032df434082330d0a1b52340cb7d0d02015453780ed04060a9c11d91350c46080c03282a7010e2f346da80fb0d6e00e433e867f0cca2a1c86484fb04ba09841398331015206545bfc11716fe04625bec68100aa0d8c0a9814702c22df4119868517312df653780ed03a203841018065054e021c11d913505fe188c5cc867d0cfe2a1c864825d04c209cc19880a9068e06541628b9f01f600e408b86650232182455084fb16f92e7e6bf8ddb03961cd421e8dd297331adc6ea468194de3b0c53780ed01c2080c03282a7010e054c0a38b5b0d02366c6f8819504e603ec35b8039039602a433e86650e6a007402b9101086e3b5c89a83790a761aec76c4b9781c21adc039803d1b852e4e298842a96b7080c03282a7010e1a0413a8d9b16b603ec35b80390cfa19fc8808a870cca432411d913504c213ec08b81190c460cc45bfcaa116fb117c33986f48d03038410182a7160e09743408d9a967b09d47614a5586f20f3a1e5c3cb01d23a6c52a80e919f12956074815d1f350f2e5768203054e2cf41e58d35191609dc12e90f30d222df469a853316fe36521e5c20300ca0a9c0438b93189209dc3c4825d0a761b8487991090d22295409e8c67039603f4097916d079610dc67786bb06ee0e04009804319c529566248a5516fe316a5c9c15d040635745c6c27716612e1e01f819b01292dfe01f809496fb055c7414b3d95da080c59e8c8b01d62cc41398275155e399c5bcc4d916e30b3c11483a908552d46113820b0b411ec610182a704ea1ec235ac08706a61ad41398aaf09b20cf40de4b3d95da2cf45a84b6f87020fd41da4b6b80aa03b414c8b55836202a25a8c0ed167209cc13a8c9900aa02a40d881b314c2294432d4b47858a0d3a59ecb3d02ba2d1a5a6d0470a4d2d1e1398aaf036206cc5e78bd10cb52d0e16280d2967b2bb459cc20316630a9c3d84b2d836a2c6e0db865a962f14c41da4b158eaa1e12588c11908ea128a347c0fd038e1a3434791090d8e04b40f58b0385fe0d4c1a34aed95da39c45798ca516063bf2586c1c7032e00e452c4b039606368c0ad8f1c961714c41144b09860619e42ef469787020ed212ac0fd038e0a9c33e86ad0306060412a8696960f080401d8b0584ba05fc0394b0381ca071c5bf82a7032e03ec01c80730cfa19fc34286ad219243c40c1811908ba131425487570f5209e41664afb8082080457bc09523120972579cefd02c63c72576cefd02c23c72572c2ff061e2aac6fd4ae18c9e2b7638f835695ab01cc569d0d515552b2e21e845694df0384153827504021ec6886825c816b3d7405a8f3c8be31e543b384e8816b3c2c05a82ff04060aa42f887b10dc2455c11d47b9a14e1ada3dac67f2286025a3d9c3f907b11aa63548cd48f63097413b8d608be317c47ae46d1836a196a2f8cf3d1e1617c405a82ff0f6233545f38e551d121e3c35186d11c1d1ec610182a905fe45dc0768be915721b4c89b825d04e609d4767805501521ebe26c86d78362196a2f8ca6f1e1602d417f8e0f1e7a3954191cab90dae4124555431b863617c419147ada2420f3a3d5c1531df91ad615386b482fb020c0be478d80ca1e3233ac0670ce91e9e0e490ba8f4b019c8ae479f810646823cbc60b20751a9e0e486a683c301bc0f047938392469a3c7c1c916d51bbe21d86ee89bf020c26f4789855a44e23c3c059044d1e0e323903e80e70184039407980c201e203ac06100e901ee030807a8a4b181429245278c0a149a0c0c085030108ee032823a8133020c04c425f810e097a12ec08704b9060e0428182879f019c1e74095810602521e6c067079908fe032823e84870194121423d80ca08f2097c063025d04c60318130825b018c09644138112104a04bc083012d026e041809a85f7182417d42f98c120be217ec60905f91206303848088ff181c23f447d8c0e11f217bc60905ed0986043826088f7181c23d45298c0a14a2290c6050a41148e30285228eff1e7c3c747798f3e1de23a9c79f0ea51c163cf87048edf1e7c3b747698f5a1e4a336c7970cd91b363cb86cc8d4b1e5c35247358f4a4142332c7a50cc91c863d287348e3f1c8438f47138e421c4a37fc7210dfd1d9e3b487668ebb1da43ae47558ed21d523a5c7690e951b063b486c086ff1e241bf477d8f121e0a3bdc7890ef51dc63c487708ce71ee433947158f721dfa2d5c7150b551d0e38a87428ec31d843be46cf8ec21b3a363c7870d8d19a63d386688e4b1e9c39246cb8f4e1b2a327c7b50c9d1e563d9864e8f271eac32747918f62193a3c5c7af0c9d177e3ca85de8f0b1e4c2ef47238f22177a339c78b0bbd16ae3c285aa86ff1c8c1bf40138ce6004a336c66d002519a633480128ccb19940094a5981be018452c4abf80c2071c0708039032e296255cc06523b12aae07e8063220d2a9e036917c954318248b04a97811e4192549c08f20ad2a3e02e84028a6b183429a424780da091a2cec6450b39093e036824e849701b4125424980da0922126c06d049909c6047827084d3023c134426b811e09aa136c08f04d92a36047901884df023c137463d8c1618f2245c60f091512e632384b88b4319142d044bb8c8e12ea25ec647097912de32384b687ab01bc1ea413b80d604ea054c08b015114e630685388a6f183429b448f8c1e123a244c60f0911) (ReplayFast.packedGroup 6 0x21403286a10d5a1cd40c184a5086e2dc47b74afb84f62bea585c1611ed92bde3468096953b00dc06b8af68db3066c07d803701ae080c04282ad00ca01cc33e867f22022a1c33290c9157244d412e82610c4613ec13d833116fd1a5613c80b50d6a0aa436c80e5153a3904695820304ee097437091530d2a31dc576c03700e51a561548e411a56080c34a80e5033a00fc5764a9d96162a746a58037033203943da807296630b941994a9d8552080c54e803716612a7654e86a31a32056c6b84b0b96162de46574b3d8282346259cc25d21e61a4404d4b1389aa122a585c20316162cf45898c4918ce00fc0a08c5a9627055c59c803f16252cf6585820305522cc46248b138296346a585c203055201945898b0b01fa02140728c4904ee06645d8825c9617055c1018b39007e2c2a59cc0e5171a3462589c20305522cc4624815716252cc6072819915d92c4e10180e503c60aa42998aed1617058c6b84aed84ee2bda36cc6b504f21b647208d2b040609dc06d8b308db31ad413c80b502fe352c73b815d195e036c15486d9028e37fa36cc03700e619f41b181d1010a01940e58ad50e6a0bfc7a4843d168e3d3a35ace3b15da3bba13cc0b5167209e477a8e471e5e32ec35a8e7b0db23daa55fc031045924868258f628d431a84361811703d60bdc37b87b98e320d52396c2ad04060194039867d22021cd4332872d22691b6606f81c70db238040a78f6c8ec3153c35d46d981fa021436c80391b5a056c7b646d9855a080c03280730cfa440439a8665226a10dc21d83770db11ad672380851e5e051c0a98e011b5a072c01c86b48db314ec36c46b586c603b40e8808b1ed6038c156806500e619f45cc873501922ea213ccb39016a09e47778caf0d6a36a40ad8f4a8d6b3d240708e41010a0aa4032808b0ec239dc0e38abf0d6e0d4c33e87350d6a1ece05e878781760d323b0c0e11c8202141548065011603b435a81471bfe072c3dc46b5967a10ec0378f428ae30a6432d42798ae203b406a8bb304062ce43b086b5162631dc72f82791b1629bc5988e3304e61e1c10585a111f62d2c490427984060a9c35b867d22022a1c11d825d04c209e41758335229a139c3d446b58ae203b43b080d5017602f45d982a7167202d435a8a6f0f66056c54782731fd62d6c7f88b3700e600f47ea8b0b1dc91ece5df8bb516b62ee43d9812b17811ece0e380ed0f66059a5dfc0bb017a0a9c55f86b706a62e5e5cc867c8f67035405f8065054e021c5cb867d22021cd489a843b0a761ecc6e34b9781aa02fc03d8b9707ba0f9c6e38ba38702412a5c9c2ff065d2d6e06a80bb017a0a9c1f8807b166f19f45d186848ec305fc716457197662ce42b88c77177e362c0ad8e608ae32cdc5d986b50ae2014c02a8b5a8ae32f140a0815b151e09cc0548195036e2f2c2b88b93045115c670e80e51fd62f4403d868504aa1d8430186050ae230725e8c3f11fe12f2e5378ee4978b03941018b5b166209cc05484d908562c2c2e84bc19baa053c6bf4bb598261a8c6e94b379766080c1538b3902fe31dc7168a6f02a6051c0b08e331b16379459b805500721adc07c82730cfa19fc0548a87219206545da4bbf84060a9c01c86b714de19f433f8e3322022a1c8648055047644d412e82610c4609cc5a582eb01520cd40ca870d022e1c1407c830496b729bc5ad81971b352ef6305865a977330743518dd8976b09845a5811697672bb471d4b399672058c7b64ba99752077c7b74ba9886e10f406982c51ee12ce659c8b7982c63d2a59ecb3d1687077c7a64b3d886e10f406982c51e9d2ce659c8e3b1cbe080c59e804b01d609cc13a80a916f238ca59ec0e916612ce603886b48f6305fc3d88aec951f039459c47b18406012c3d88273015213642158b3d151e174259ec203167a1ec60728b308d6b2bb405a86b5017a02ec0758ba906a11ad605a8aed02fe1ad4072815714c229440298b3904e62cb405446c9886e10ec21e8cfb19de33f40ef806f16851ad635a80eb18b6065c36446b581ca078c1018065054e021c35a8c5b032e03ec3d88c9900aa2ec412e8273015213640de833d17520d225d8c1c70dc644dc1a591b1030610dc2528cfb16e3077c26e46b5811603940f18203054e012c35a814b02c62ec412e827304ea02a426c8b711be22b441914bb180d203940e38065054e021c3719137069646c45d7c1c7175e065c07d8183094a2ec40ef8fee976310dc06982c5176210f47f94bb189ba3fb25d7c4371ba610f46eb8ddb03be2d0a364c0bb017a03940e38ba9068e0d4c36481ea97530bfc187832318cd1b2605d80bd054e1b243618ba3a1e243fc5cc468187021aea1e5c023044d05fe576820307960384340817f171a34d25cfc073006e35725ccc203220208ec582c2ff068d05fe34083cb01c22bb410182a702fe054c6ae8277006e2c120bfc68107962bb40bf8161166e09dc6b84b3784060a9c12e86e122a62e620bfc203054e35746da82770d6e05fc12e46818d022cdc741815b1d39094e0c0825304c12dae26a865a966f1a041e58a6f1cce015459b8aed040601941538087016a365407d86b7007219f433f9101150e1994864823b226a097413084fb05fe188c139833116fe065485c80a88d030f2c5768681016906ce0d98b6b0cb52df68a980748dab0e041ea468196fa)))) (q (q (q (ReplayFast.packedGroup 6 0x66404b43c5855a021c03286e1226e454c8ab91b100e601ec89a8437007a00dc1ee83c10a76359436a8d6884bf026c006820b06963de415683d1078a3a245f38253028236ea129c2ad0406021c03280fb0072065c03982530cfa19fc19886ad220219948648183157244d427d84670c46097c5bf43c580d60ab4101808700ca431c6dd80fb007201cc33e91010e6a199489a843706ee0f1c1ed8fb8872b066c04b434b9c1e1ad4744834b1ac200dc0cc8ba900e50d2e35a82ad072a435c07e83c51d9e2fa4180834b00ee0b1c8c3913b01a20ae47e384d90da2065474482ad0406021c0328dbb00721a8488087350cca44d422183770a651ad61ca8f7901fa0f147678be70d6a358436c89548d6b2fa403b81b2878b0ab4101808700ca00ec57f867d217e440439a8665025e44d421b8377078a14ce29d86bb1f710d2e1a982ad1ef20dac1b38e89161a36ec35a8d6106960f461398295160e3b3a1a5cbe900ee014c58d80a88417003404d8787041631dc1e880f3056e0ab4101806506960b7c139825d0dc244241e98e6303be2b947168d8b068e0bfc353434b86c23932105c20b017603cc15b834d06c2331a105c20b0696319c8df8cc68697331c07e82b7055a080c043806506c20d2c6248b5b191606645d8853286970d840e582b7055a080c043806506962cdc8d84533965a0b7a1a5c08b0d9233e2105c2b70696024c581853303b6052c371813f0372082c0e38e8284170ab457d80690406021c0328ec3009e3a0c49086c303d60d4c16f8273041609743f2913701a610dc8d84921810e2a1c39a825d086e09cc06980290fca05fc11546e382962c2a299cb03055a080c2998baf1606080c1568b830a662c2c57d80691672381c00b8029056e0ab41018ec31d06089c139825d0dc21b8c88486c712412ce65c182b7055a080c043806501a610dc39a91b10d8644dc12e8273171a0b7c5c88dea96170664741453381260adc1b0815705be14cc1398b38960705741b282b7055a080c0a882df04e609748798691170e36d21a5c14506962c0c8df8d5c9607076c03482b7055a080c04380650116052c06984371d06071c581916d04b2065487986c703d6471c12e434b855a080c1a58d1b1aba0adc1b082df04e60974370910915560bfc5858d7286972e0c1a58b811c0e022c03482b7171a2ebe0ef8f9e971b0ab4043806501a610dc894910915560bfc5c68e8297030d2c5c04b8d81a6439c1a34b819d06065c7ce81591b690d2e0458b8300d20adc1568203010e01941b0815705be058c139825d0dc644dc1a591b1086e034c0ef808b00d22e025c1c1c7039637aa5c0cbaf1d3d05160a28b5b02ba381a5adc1d106ca0adc1568203068e0bfc55586ab166f0b7c89b8b2d84e60972581c069010e022c55780d304e610dc36f4af380ca1a9c358823315710f461e88de495cb055c7264a9d85720b7a3c3ccd51ef2058c7e143958396383a0bbc1c71d11003604d8e3b1dde2bcc65281771a8a0e5400682af1e46035c01b87b51605003604d8f0b165a0adc3c3800c8f571ed403a400d9dde026c71d8af3194a05dc6a28f0b072a035c5728e71165a0adc01b87ab165a071c1ca82b701ae00dc030808516063c8c16f8273153a025400686890d5a1cd40c18443094a3c7c78981df209a1a3c6fd4b2d86c23bf2572c09b15e605dc6a28ae51e152c0e03a85c71e420fc478d4ae59c7632941ca80d703a20d9407a82b7006e0b7c13980950d1a44241a38ae51df91eae33f9143238a02521cac199033639c43d58da282ef026c077808b15e6329471d8b831dde2e045818e7102ee3c2c15b8395007600e47558da3165a44ea1cac0df038e01840428a5900e60d4c33e9153217e0e546fd8aab05fe3c7c585c1df068d0e5603581db01a610dc89482af1e460ee478f425f89862c1c13e902082ef037c0778061010a06540cb913b1b463aac0298201007602a403982730cfa19fc54386cb04be08840bc81770cca0a5c5c18b810cb613542688429128a0e547874b0396063bf20d9c1b322752c0e5798ca501362c0c0d78da300722cdc33e8b0a966f38ec1b590bf1e160adc0e88ae5068d2c0e04d8e3b15e63c2c1b281d1056e329489d8eab0076051c6fd8b03160a2b52585c0731607038c78d4a8f852e196a105c5a1041614041164a6f83be0ee2490c1eb16062aaa3d8c5bd01a509e619f82a0813709e47ab827901363cd235ac0370332296234ac44b0d750ee6162903684ab112c1ec417f8a02168205ac6a50d19026e13c8e4d0d6a080c15480b504ee0974879869101b605fc0cc809a816b09e472682791aba05fc35a8279016a0ee4663869504aa381c0a18f9c84ab1a540298a6f01ca3b0c12a80bd01763e6c5ad8fa11f3a1ec4039807b007a0f9c7c28f8f0a62121c5b747b181ca0aa459b42558d2a014c5e680e51f362a3c13980a9032a0954039807b1f3e00f41ee83e71f0a3e3c396c3810d47112c8254695979a1a8c6da43b981d61ec413cc0b504f21a5477a8e471e5e35540428b0b1cf6071c06c8b8d197600dc1dc8dad0282380407e872c87730ab41018199006e036457d81c7010a019407d825306621a84332873506ee10dc5d4807507ba0ee44904ba981b21ed25c6c1571aaa3bd41568e471cf6066406c8afb1b5a00fc77a82ad038e080c07d82530662) (ReplayFast.packedGroup 6 0xb7a608c61b0cbd302e07a8c0383a2034a5fac0f517e7074c0694bef889a0f621e4c2b3050e081c134413381fa072c03191b1225204cc33491570792090a3dbc7b70f312fae279852697d345ec80541af835e0f325f3d17109552f9615b82de97c7445422b4bd184ee1adc8cf8094979b1d9c3ca4bcb8cd219fa5e2c05d0a6208b25e0c62b0bfd2efe16b833b01420a7a5dcc0d1017e092400d807e82130754084813a96f311145bc41318392442c098479d899213a43b187650e8e1e74240847d07c217543184bb5a0d61c6a5d9c4d9014e070a5d8c37503b62ebe15b83508a8b151424a4ba989e2148a5cfc45b08f92e3622d8b8c9733458c5cbc4eb17231d9c3e04b8da2c611f43a487bc970f18a42bf863e9707040c0c54b8188d21c1a5bfc46909112a4e15f8a9296f30e141ea4b5b891217d432d4b438c8e196a59ec60b20512ce62f9865a966f1d2c3ca4b2d898613aa58dc4cf08d2122a586c46909192c2e322865a960f160482e4b03814e10d257dc46915e70ebc2464aeb85c60c12572c79b0dc92b462778ac3875e14da53fc5010b352556268841d096d248636087948f57141401947898cba1e1e2d685c88e6311743ad87118e9211f2372c61320f50af615e834c8dc70e6c392873e8db3049c24646d18a0a140c01946c988d212da35ec2d322b5100e26284028d6b460c1ab46a98246122a350d14d0d791a660ad81bc8bbf0b642e6433985ca0ce2299c49b20e112be8bd907a88cf1e7483d445f89e6165a201c45d095d0f6e15e915e87a70194398912504660026894800904790f4604484410e690f1e00c8226878b134425e43c187020fcc82543b980b208b21cac03f00c603641c386a7071342fc3444387833a02521a5c60d04590cc6283859a860300f41f181b3879e06be357807483030754084818a828f03cc0a2c0510805010e06e8043013104f628786e481ab129426e409b87120e1c2ff400d827a003404d8caf01c63d2204dc00d027a026c73b80e71e91026e34c800d827a03540718e5f027a0354006809b028a038c06f8e9b01c63e6c0a381d106ca0adc70d8b050645051609e80d501c63f0206ac13d01aa31dc1e98e2d01ce397a06ac13d01aa003404d8181028a06bc0d98c4901b2322c6638141066106ce0ab8151072906be0a281af198e054c0d941af82ae03541a581af06010e566ae80d91d0505160a28c5b198e03541ca8c8b06c246fc6338ad115e50e56663814706632d6c633414581aa0514198834b9d06039c7cd433182c63a740738fea86030744129c36503f506ce64580e719f1060609e86a91d12039c7e0413d801a026c09e81b30662060479a420b856e03d41b282de830339040c08da90416352c01b80730cfe450c1298096841736a40a08dff06c20adc8c38eb300762b5417f8b43068d060672080390416352c0cd91bf1bfe2b541808180841700e4039867f2192390407d8361056e461c759820b022e0bd40c091bf1bfd060601c80730cfa1ab485f80fb039604bc0c0818306661c443ae9002841700e41b082b70416065c6ff8e7715aa07445824331827a3cf2129c19902a639da11dc1ff15fe42c411d420b828e39dc0cb81411b5106ce09e8caf16f23cd209ec00d0136082c09e81b304a634ac01b80730cfa393410182ad150e097413982b706c2438c5cc42538366393415b8361230e38cc15b82ad15fe19f45cc81df1cc506ce12981c7038a0adc0d983311a6a00dc039867d22022ae417f8350866306cc1a58253038a0adc1568365066106ce1a582530396071415b8077055a022c077839507720d945cc867d00f60f1c1e081b308960f141f391871db106ce7738c1903650f1e7618aeb03650f167718c1503650ee6077808b038e02c40e282b7055a2e0c74f806b07820ee42258ea11d363a442a383e70cea44d21cac1c7038a0adc1568aff0cfa2e641b28e828697094c0e581c7038a0adc1568361173219f457f8073006e00e41a58b3d1a350d2e1b082b7230e37c40a38e6684c30fd41ea425384a60d2c1308b9f0cfe450c6ae81731d050d2e1298261056e0ab41b281d106632e6433e8b9e84c3080c15683c504ba09cc15b8361237e0b7c05d8b99068e19f417f8073064600dc68d425384c20ab4198867d04062a1c12e82730d061b1c880807715720bfc1ca8e83069636d45e6825286970adc0778053015206540f58353068e077c1a543c180d6076c0694395866219f41568203150e097413980ef056e0d8416f434b94fe06dc0da8c190cb50cc657f82b700ee01ec1988ec322760a548c3835d09b2196c306822886630f7407782b7055a080c043806506c2461c16f827304ba1e2489b853b236210dc1e083d91db1098615b82ad06ca07445cb807715fe01cc13080391d8606cc89d81af1585098657f8365056e01cc01c918702a6366a09ec13d1ca905de1b3865a827b082c006809b027a03bc0bb8d6084bf00dc1f687aa82ef3de45f386d91b76056c7e14173806e0f1a09ec20b001a0ab4101809b069604ac09e81771ac200dc039867d0cfe2a1c8a1826102e6025a0bbcbe702ee0ab4101808700ca0f448638dbb01f600e4039867d0cfe4404543866521922ae489a826109f6188c19881730232117c2ef8679060904f604d800d04160d2c12f8d61006e01cc33f9143072a36ec09e8e89078f)) (q (ReplayFast.packedGroup 6 0x31661ee8069004a00541f383df18b137c66eb8cc49bd71d1c3b184c909d506ce00880030365324e037806919260f946444de585be17426edc6771002374e6cd8dd2900336b425088009b830cec16c83749b6b0f9c1f6857f076a3e0a62ccdb51985315e0378c5707ce0fb46e04c5780de01a462c83df18ad3766261867a9baf0f9c1f68f829bab18a4194863e9ba701bc0348d0d1fd20fc467a4d0d87ce0f946864dc380de01a468383e71fc536b66cd867700de01a46838fe307ce01bc0348dad100136ee6cd8cf49b6b15fc1da430186f20c026d6c585081919de6cd86769b53215c17b4da7818e01bc7ef85471f922d1c7fc4da3867a203233bc6771fe9366e0658d95818e138a406c64720f119de33b80c70196138c31d8fa48cef128424f86770c72203233bc0c70196138c6c886771ef93646314863e9b1f42446c6c3551b171c7c3e14d87867e029c1514bb3867e2eca6c2cd6922c92036037806d101a200440384c908b613a43b187650e8e1d4c82c909f072e206c40a8d8389fe15826b9c015004608b258ac621162a427a6a2c6571a8916c6341872f07ce16c233ac675047935860ff8d5d856208f26a9c44d07a930e61608c389a9302fc05e85c484a703d4129438d871a17fa6a3c0eb00fd34ee3c8877d0b2534b640a821d0fe534863cd876d0a411c1e24d87069a33215c17c4d138bb60bea688c39717d313cc2904bcd8baa175c6b944798bb211e42934b8d89922e32549c50102fe2a4c2cd4af9883a10ca216c4ff08592b9626184a8955b0cfc053829e90ef18246c3485b90a60a1242cc531085d0a1614287fc906702440478832909f024404584d5086110b62bb905c850b0a142168824909b211c08987e8909709fc6a3482d89e2181480e47e58122023426984ba8faf189c31f442d8fae031406180c1085a13741a88f7c8fc300a4123442d8fae35943ee863f0c821344048808b0fc20ffc21647e18122022c01580170afe0ed421947dd818a0304048808d0bde138c25f47d5979a13aa3c2c7850f9f1d2c23d42858f9e022c046882d050a1f5419e88588fab1f3c41687d5050a35943ee84c30c062fa4048808f0b4e16a43f2817f0fc10a166b082848fa7136421842858fae1f5430c86030116023c3ec84c90fa641ec3cd86f70ed22a84142827d1a8d1f56301808b011a213c3ea833d10b6212c26487950e9607d40df81b909a6043c426485b867a022c046885989ae3572419c5ed0b4120b626587cf0c060244047882d1066186483d879b0f321da480685a70b5221dc2cf85ad0cbd20ce2658603109e1da457248318ed21e6c319482d8996180c41687690f36402c3fb482d8122023c0bf85a7104120ae6c78d850332344a414c79b0dee45923ebc32d104a1f5c41688530f9f20ac419873705d618643e784d510611f3e3e7882902260be437f87a320f520ce4158619067a216c41884c920f61e6c3a381f5011602340df81b909a6043c6bf883290af1dc437d482d8fae20b4429c33b1a31212617182f88faf0cb4412885310921f5c19e900b10b61e6c42c885690b7022c04684d70246070242cc8590c0613243b447d790b2180c3eb84cb17d12166048808f0b4e16a442d817f10b1214e6b08aad1a221f2c4298d2115f1214e3e583631a9205e440884cf10a634b2688caad065a20946b080c3005209cc048808b002e023c12b8d1106c2304c69d817f0b3e08ac2e385bb1aa6358e40b8569103d354e6b1827b1da934ee3f28c991a4313544294d11955a196406180c11a220d441b84d1184e6022c00b802906c634841138d3a955b360c6888aac9a93023c0468e3e9a5b022c0478da71a92066c3e54d2184f609d46a94d1186d20d8c1b5802904e602440458017011e089c6968d2102fe344469d4d87a08a2a82696c273002e00a4113808f1d5e3444691c60d0cb52ab66b08d831559348612b88209a3f1bdc5504aad955a022c047808d06ce347c6968d210116023413d82751a4534b61ad8d2d0f95347e1ad83670f9609cc00b8029044e347c696c1791a5a326269dcd3b04ee3ae2696c8531a5735944084d118fea087440b4cfd89e6148a57cc08f1a562be40cc819b1b192be6695808b011e34440cb8d2c955b0244046865b0bce33f425e87cb1022022c046817914fa2ab40ce8af89b07030c060835122ed35fe22e847c909b11f422e884c9acb024404684cf1ac9358626c8d609ae711f46b8c2f91ad31bfc3a64d219a4209fc71e4d1f8116023c0468d1f1c5e09dc7184d6588d212f26b0c33d011602346aec1f5037d355600b8029044d352e0608027027535161a582a09a6b1df43874d318f221dc42904d2b8116023c0468d211c4a06746c14d278542346e00b802904593466045808f2345329632c91789933022c0468ca5193236440cd8d309a2b41bc3de4ca5994a38a2429c027002e04a2427c091011e169c2d4884f10a533f601380170c1e04a2677c03700ea467c26f484f82fe213a671c1f506dd32ee3bf87bc8e231c443c54caf966e11ea652cd87033a349a64cc19703323452645c2bb041a092263bc3ef0a3a24ea633d0d50259316e15a8c1c9893174c2ec8494986b182437b8769050a0bf2617c5a70b5e42ba615c5a704ae1ea48a68332984b084c10a85fe983b08141244c1980ca07fc332426187020982609c0f506d6) (ReplayFast.packedGroup 6 0x35fa411ce8507ce3a02400ce8d07ce3a3a3f6c3e71fad1f9e67987db9fa20fb47ef47a78dee21223cec06f00da3c5a1dccfdf07e23f92115c06904560ee46cd8c5c8d8f0f84672456389e6169429143b984560ee2229c4ff0a690ee6003806919fe01a4003815b199108ae11583b902b6114a1dcc5630ace08ac00380230d8e1ce43ce86330f361e843d186f70ece1c7c27684e90982130c26587a704320ee417e884116fe20fa3e4c4f10a411e9e06f806d00d6387c7928ee9039200ec0ff807314b219f41a9910106aa01b4792806b1c3e0aa43c7823d05fe369a39cc67710450ee629883b88d8f001c36345638456114c003856302b61b1e0378fde8ac7114c115815b07d2032c6ca8ffc845708ac2b183e91b3637822b1c0cb018e01bc2718dcc8abf158c2f6855e8457001c0378dc908a6001c1f18dc504560ebc3638d731b391b1e0368da500d636042b386770d8e36bc3e288230c66171c3d08ddf0ece110c15887a709d91b1e01d8ddd00d6360433b86c706a6208c31987a10ece13b427481c909962962363c06d1b4a0aa407081ff00d6360406381611b2e1e3c57f82ff0cfa36f48808b47047a151c6ef422b8cee08aa229c0071b6e114c0aa8455800e3e8a229c06b00d205b41ee86770946121c1e8c06f000e0d6e7c882e987c63e1a129c025002a2c5a115c8230f3a201a003c3dd0cee01bc0348369000e33146eb8f93045636cc24384a28457001c037836900d233147c98dd707e201ac702845308aa0f7433b80c7021e00e407c822b0cfa19fc3429143219243c47bb82e91ab60d6c0b28253032a2c421adc06b00de3814034810f00da3bec05c805f002a3d5415482cd04e602a42128f8f01121cd40e581650346392a174c06900de331401c80c70046025c26f8195033a09cc7408a9704a63ccc13b8f54845701a40378cc51f2e2bfc76081998a6235ca003c36900de01ac00381991afa0d6c70c419987ba19dc22a836918a2001c17484a302c20fc422980cb018e01bc3ed8c571b9a373c6c98483090a137425281990456003c00080fd1b1212d46e384130fc61ce2115c06f1b26005401183d115fe3664298822b17661f221e8c4a5039201b40378da1018e017c33e8683217e1ab4363812d030607ac6dc82ff1b120d4c5a384b51ba2371c15883d08fc7454c039419980de06543f18d170332362425a84308fc7031c010842503160f123edc3dd0cee11541b48c51000e0ba4251847502c20fb4063806f004200e407c835b1d2e3f4c0e48483090a02d46b787db032a065c72e8425096e06323edc06d00de3c6401c80c902321a9433386c50d0607ac57f86b706a63b7c8c38f68816b067405a435b98a20f7433b845506d2001c17484a30c1e05841f683f10fda032c06384dd099e196c23484cf091a0ebc1ad87db084a20023edc06f086212d420e87db0fbf1f7c715819b1a651f7e0ce81971a511f6e3f387df0fc618cc27985a51a410d6e40084b5084a06e2174c3ed07e20f743f680cb018e01bc0358069004a00546038dc31fca3f446e5816709ba00e458d84d1076a14c476e8aff0cfe450c7de83632062196c0ca81b1012e35b2003c15318a20fb41f8836908a611541ee867700de009400a815b1fca3f4474a84e7104e0ba40038fbd076a0d6c091885f03ce1f6a413c0cb018e056c6e184dd06d201bc2688c070fda196a174c06f02b630140358e171fa2043c17487510f3618cc42287d105f21bf437f874b0c9e41644378123075e1f9c43c81e70b52218c19d883a8fa317742eb849485d3072408786f70e8e1da482c87d105fa0be457f82e305d2319a3e8c83f02460ebc3e8884303ce16a441e833b104d31862148a8e95e713545794c598c26197262ac41d0b35314e14b82de800f01ac0378e1700da3c5c01185110a623b7401d8aff03fe19f433f90bf0d961e4c110800704e61e9c7de82ad152e3d1a628c36900d201bc6dd4c3d8cee128a1b4cdd307be0f9c33b80cb018e01a41b48ce7198633a461e84dd08d2133c0ad848c987b01a41ef83e719ce0f7425147f386fa104a1b4c3dd0cee0da425187f29877031c01090a8900313440638021078a10c43fcc1ad03150da63f683690fe7366c6e147ed8196031c034864709c208c21b4c48510020f7c1f3860f0ace114c22a86770cb60da419f87f910461fcc3f683af05ca18cc69688558f3620a637b82f686d319dc2b38487090a0da4307865b0f92031c05c81fb0906121c33b806d00d601a402f8021068209cc0c58829187a0a5c1488425078a21546408c5f190631bc6428087055a072c86048558196031c034819709ba31f2414c06918a6079c431883d10aa1f36414863286d3183c32d80c7017201a4010801506d20cec19e80a903161f3461e8c53187606646284c3d987a30fc0cd8c6e987b06740cb8c3c8f9b1f9c3e887cd0c660ebc3cd87df0eda310e10e85a90a5120061ef83e70c1e114c22a80c7017201b4035806900be008400a869d193e31846618487090a315462c8cb71002196c19d833d0152062c6218c71007e066c04b81cb226132de22a806900d6318462a80f90d3a183c23a81652062065436b8c43007e02d604b80b50231316603480830112310c2128cc690030ac41548cd10b8e32da33bc6771b5a376c31d8801093e0f740378069004a005462c8db51989))) (q (q (ReplayFast.packedGroup 6 0xaa433e9153217e44043c983c3077e002236bc1c901be0f741f183e7034e01dc07c805f033226347b086b7055219f48a987c5225242fc1df879289db0f8c1f383e909da1b5c6b381991af11b5e06f803907ba1b5c03944ed81be0fa41f3803901f201b402f87df0fb63ca42768eea8fbf0f9c06580c709c635da3edc63b01be0f7401c80f9033a01cc33f90c916211e761398b928daf06745e844ed810613b2367c3dd07c60f9c0d383e9007203e4037806d00be20047398ea50d9e34dc04180d7033239a4276c1ff09da2bfc1dd8bca8d9f1b3c0cc8e688d9f01b4739803900ee017c0ff8425131a3a6c73e808906fa2f2c35b44ed83fe020c06b8aff0cfa42fc8808c19025e0ef4057823c86d304cc1ee8369090a30f21e8c68300e50da61dc83e907ce0f8c099835b07ba3f6c31d84d50945069e41f8bf882671ce4115813307720fa41f3810f00d601a431981670f42078c3b384ec826708ac087806b00d2059c1ad806906d203240638cd9160a0d6c1dc884300d233fc11580f908760da436780c7017207ec1e881330dae29a452f805f0ce2072c63d81a70cb51b5e036806919520aa41588cbf0b8e342a367c06914d2297c06e80e9189a32fc3f1898c87a3020c0428c4d034631ea1b4c06906c633620d2ca5f0cb504ce21d806d00d232a406480c7004606c40d2833f189a31ec1348083007e037465982ad040604cc5828cd886b70d6c03483b906d2332211ac03f010603e40e48c8701b21a3434491090cda1cd411a812c86b70f4407083b907ce3d641e880df01ae0ee41f380690d3a02e4037801506b62f546af88230852196c14b8b5488ab1b3c11043d187720fa41f3806f07a20d6c7d38aff03323b121e8c3b907d20f9c7d3867f07a2115411583b907ce450c01c80c7004210946af8097032a066c0c58e4e88ab08ac1dc83e700d6382407c806d1dfe115433f90c90cfa00e41ee805f1f3602241be8c19196e3b1479b825308ea121408c8195197210c2347cfb11f3e163c79d43b9877201bc0038f9087731a3c662806f0fbe29647b38a5907ba1f6c41f868f0456331401c806f00d2293c05c8025002a038457480f910c60ee43ce82a90d6e19fc34290c90d9643c40cc8edd03fe10a454b83b50a22088413986d701512a5e05c801508ea04640ca8ad4877301bc1dc486380de0ee4070803900de1e7435b867f228606646b6806f004602645a3827304ee218c54b8eb095d301bc0358e1694b30584347409584fe0252431c06f1d991f6e3478cc500de05843ed47df87ba01bc3ef836b00de01a452780c9018e02e43f1865b18260cfc0fd47e3818e02e426c81fa8fbf20fc431468f998a08ac037868f1d02296473c87df00de2cd40348a4f131a10a457447df80de00e469980d70fbe2bdc0378d3301ae00e43f14ae99d1a0fb474947df80de031c01081950fbd2966115806f0d1e3314063802114b2065457487df83161f7a574c22b198a1a3c0378a59032a01b473786b70d0a43c415480e10172005456acb2701512966037806b1bd203e40368e6f0d6e19fc36590c90072046423a8e9300da01bc73783dd0192009400a802307da0fc44008e9904a60ed4732851103fe0884139827504d239d2347cb0f0d1e331411583dd00de01b403580071e2a38547b286b717a23f7a347c22b198a2c3c56a868f15d229641a98ce095d301bc0348a4f00d62ba48114a598072072452c4ce1821e032405c8bb305bd1a3e5878cc50456043c037806b00d2059467880071cb61a3c1b08fba8d1f01ac0378e1500720324063805f0d1e19f485f8ce10d4d1a3e035806f1c2a037c06480c701722bfc76d82df052a09cc6b580950d1e3eea678c021018e062a5e8c0f9007219fc864811908ea30f2587c22b018e01bc0108195032e2c3c0c58e5a961f08ac0638195004233141f68b0f031a067456a806f00d2293c5e88a9b20f133ae268843097a32b546628bd1018e00840c684d100de01a4527842510c6196a5e8c0c700420634268806f00d2293c1ee842b107e196a587c19701be01bc0348a4f00da01ac02f8b0f0fbe38e47258de31cae072421484251cb2263404484391c8a1adc15490a695ab2f44662822b000e037c01c80c9018e01bc0358e151cb607240cb8a5915aa0d4c6704bd180de1fe45e880071ad52f461158cc5018e0084003818b00da01bc78a80c90172008c19f833d04d23d145e882df1ec933865828fba97a3067406f803917a11fe606380210ff12e4e5c9839498a7032405c8c5299a301bc00a802306962d621e5c0150795331e06480b902ee0b7a662c06900de001c6784c87833a321a65cc0b9002a0a3c0544cb7810e080c3344c89807e321e06c8096816b036405a4c83a0ba31c62fc848c98c701bc0348c87191a0f7c64446c780de01a43638ce119e20fac67b46c78d8e33ac1ef8d0298bb0f7c6534c4798960f7c6234c5799720f7c65e4c5180d601a463183df18d11b1e1f286c6980b13642464b4784fe026258bc4ff20b92a3e38f8354931b032405c8177151e0b7a43cc257200d185e30b907a90df18c44c682f890bf0f9c7d148439086217a431cc0107da2fda42fc06f00d2414c684484387ce0fa47fb484184061e323dbc7b70c6520fe01280150c1e18341da483da3ae291241dc0cb00da01a40128c1b0327064c5284827898a) (ReplayFast.packedGroup 6 0x312e3018605138521b6003886c90d7001c43548458c0618244224c4783ae0d32620c10f05f130fe1d487c6987b46ac83d445f8b4a117a61dc61f0cbd30e60f680d29837043c0b881c0982741fc5984bd188920afc5e84c0b842a081c29a4beb86760b64193836c97a309c40188bfc973f420432f442d875210b25c9c39120b92e0e83d88238f361bdc3a3882290ab21543194b718df221225a3c57509fe2d1a398c73116692c5e2ba8b1696ab2cdc23f498b8432262a5a3c6270ab52cd622e8ae4960b044c5824b2788f612541ef84e8961f11745878402962340348b14b0fa0ea11ea582c1e710922ed41ac4b03a01a424257cc01d04592bde2f0865a95d311242e64ae78786152256ac57f0a692a5e0898782951b1d3437f884894b30ecc1128536881716041d4840a949f180c30389b0931b0734069498b858e0a8a43fc3b3086904c6031813090cf12046b482fc90c7001c4334843841a0aec138483f865e05a241dc1cd03f5208e23e881b8bba0be240ac2bf0b99201e1978bd8812b039404a45b181c616c21b5c0f506d520060208b468ff3169468847e389a22be23efc2b718150e1e01f8386895b130c256425f81ba097a3d2c2af0f491e7e01b879e834f10e40d3419983b206623edc03f190d1f1e26c8b028f8b16945f5479d83b630e23c1c4c9173d1a9e03186a683c303cc0f044df81ae137a03bc0770f05063e32391cb031d1b5e0258d468d9f0aec54646cd889e1b1e15f80d28d8b112c1e046c3840a091a33ac2b5049913b601680190459121612682c302f503b60768b5486d70dac0fd43db840a092a1dec5fd06410ee686a8074836706cc33a4369889e2dc21adc05902510a3631584ff0ab5094e0898b8c846b07645c1417d81ba10f40be422b8a1600ca0d3c37b082506662238133896a1382041c50d0836166a035c87f112208744404025856a0922004c5471ab9001e03583b90012001c01283e71c3d0096035806918d5001e035806900120d6c1dc8007004a058462f402587ce01ac0b08dec800f06640358069001228dc1dc822b07ba001c01c83e307ce0fa40d382350cb6134461d84d507ba01b403581331bfa388468e8de70846094c0418c8701f6386c0128df2846b08d42148132846b0f741f181a70469001e004806b00d2001a11ec4d9038506661ad806b00d200241dc822b0332001e0038c688333058432c865700d601a451b803907ce0fa40998e21033237cc6f680df15fe19f433f9143047a380c4c68cc71a3a09cc1c3423da20201ac0368dfd03fe0aa411e83bd012a34743fc8de7010a03ec60c4095833a025211ac06b00d228dc32d41a780d620fc57341778d1a1b34110413380d631441f183e71c25032e26a848c81730f7c68040b5898a117423d405f8cba403c83d40258d120df460c4015931618ca004c22b07720d6c0998009034e02e4003828d07ba20fc0b08069004a00540bb83b5090a02d411a8cf9191a312c02f80e507b5031e119823c80bf03e403483db03920df421f80890196031c034805f05520da48e78d0101aa104a11ac06d00d2329a05ac01507ba00941da847501f201b4034803f046a02d4640423580d2017c646803f010603e40e480d9046a321a1edc98d197905de1ee8677075e128a05cc3dd0266069c01280cb183620fc004835b02c208ac07c83b900da01a402f8423084a0f6c05c8177000e329c64681c9033a036464482358d1a450c8848369025e02cc1dd823482ef002403484ec817305dc06480b900d2021c0418c410cb61ade14482de87b7069c212800900d20f6c04184ec87b7069c212813300120d6c0b083b9045601a41ed8c8d190a30fc21d8c9301d21adc0e58c9118de12d461d46b7807e01a40368c810552017c0be827f033231fa1edc1a7084a002403483db09db001c62543db8392002411580f9077201b4034805f033a03646449143000e0da465382a919790f2e30784a286cf089c29b428d8192031c8a49176834f00241dc806907b6069c0418085188e1fe463c83df18e9069e1ed83b90012069c034836718ae0aa4099835b02c2318c07281c9045603e402f8369000e33941468379008e32da146c06900be33946588379008e19a40ff8c9b051a0f2a1edc3b90012069c034836718ae0aa4099835b02c2318c07281c9045603e402f800719ca0de402386b707b613b41b481eb196e19a40ca819d196207fc6238cb919350f6e0348087010a1f1c6588c79064e0f6c1b846b78192031c0348353069a335a1b4c6ab06d246c2276c6c50d86442439a8369877e04ba1b3c00902660d6c0b083b90456318c363863b06d220ec03486570cb20d9c6298cc70f3a311a1b4c06900120da41dc806900121b1c2e386b710760f7c532865b09da15cc40a839709aa201a35bcd0507be33b2276c3b90012069c2a3881a86d3001c67241a780da01a462e8ca280130ee4115803902660d6c0b083690d9e037c276800900e60f9c1f1806d1e2203e406580c70cfa42fc39087931e4e0eec1df842509ba3c6c25284128013037c1ee83e307ce069c03b805f00121adc3e286d7131a3d823e2c07715fe263475d46d780be00241ee83e307ce069c01c807701f219f485f8793077610944c68f6b1d76022460c46b780be00241ee83e307ce069c1f480770dae3dcc14a8cc68013072406f80f90d6e)) (q (ReplayFast.packedGroup 6 0x2114045805704c214ac29882730746218c26c84a321320f5c36b860d057a05fc547800706120c4410b85ff006611c481a8e1f03da06c41a68815054a06ca15ec6d70c1a0af420881d10e7a29fc0da881490c7428c2e6484580ae098425184d90746027c298852b04e61b5c0458e2d1c5e001c4ba82170066046c09b8e1f064a068c2f7810c800f218c422800710d221ac2648c2e9c5f09cc13680d107aa0a9406682bf0dae138c0d94e2d8dae022c3068a7f0b7a16fc40a8e2b1aa606d407680230e7a034a547cf5b1d8e09d479c43159342095c4e34261814e098407782df05720c542e4468f9fd234347fd43158dae029c02b826101de109416f82b503260acc0bf82b901a2033406483a3075e1364163860d0ace14ac298865b036a03b421284e300ae1b5c0458e2f0066085c177832f062a1a3c4c943158c6642dc3d18a8f0629098613085d09c5716842df82689c4b14042d091b30a690986212826092ef06b432d497585de38aa40ace250cb5098613085cc862b25d44bb4261814e205413085310a56183456183a300ae136436b8e2d01a2033c227834d22ee196c0d681b501da12ec718802d094611cc719824d041e0c547bd4e338946085c177832f02dd38c641780570dae022c0198e2f894605bc70f832e9c5b015c26c882f0dae022c2e282c3058a45dc32d81b501da128c0b3816f065e0c2c1208e1f826e059a40ac261014e205413642618a6214ac0538057011618343228a7f0b4216f42df826104d2008c26c8ac3013e196c06981b501da322c36b873d838a128c70f8ccb1f3a3d6c7c98f011f4601840708089087e0aa439e4e2b85e200ca714c2c304913896851917680bf184c02f44419c3e05ba0d9cfff1eea3fbc7f18f2b1a0e3fd4220854701c206ca710c1c3038207b48544e1f865e387609c81669c37029c3e941078e0a1ef2082c105020e17fa6ffc4a10c7930e63098dfe83e707cc61c4e1783a20d3270ac4d90865304e6098aa09c2718347094dcb9b9630ea709c33f0c8a408a23fc4e30971027604e81be85eb0bd423f4e0f88ba13146dd4e07843a35ca417c007105d165e128859683670f9c0d94a2b8c3628aa2cbc40f0b2d381615b834e9c07087446d4e018f7a30ea6ddcdbb0f5137fe30e861f13b937f66c5865e9ae315f431e4be78c3a11845f3865c84b310f415782588a1335c4291422b8a1208aa6fdc3a7085537ce1d0848c892f41dc24b44af8c0a12ba6edcddb2335261607389849b5313244a24467a2c6119c3de47c59b521f126f6c76f20d60bf417b810f0bb6149c2464deb85c6187c3bf4de98b5216944c944af843a12ba67eccfd0c65379e07482ab218133f680a8cfc9bc7189c2bc863e9bc318742308be70cc1377e051823c9bbb16146c94ddb82e206f26e9cb970cc1338e1968ce2994f189c6534dd189b22ef2293c3910a4d2b7656e916292ff13244bf4dcfa122372e840838c92eb16bc4ba4dc989e616526e3c4c9098626aa6e2c21d1b5233f25dacbb505f1370e1d38d8c871711241c58bfc9b7b417402e82268f131eec3c44a1f8ae6287a6ddc75709551d263ad874901691e2630e87889b2712846c94db9805a00c4239469982c21a626dac0bf09c536ce3dd865c9b5f1da43dd86629b5b0b0c1234bc18c1a13fc5e044af8c9e1bfc17b85d7095d369e22e84aa9b4b1414113487f89b2028c43f4da18dae05926cec4db1f552c3e2628b0e9437130c50d43678062007428183669063180c4184d9b811a022c0e04d978c1241f26cac49f1b270cb43214d6b89ae35aa6c6c4d7024612742474c4188b217746204d899b1a197a6c0c5610aba35fe226904a9afb363461d4c41988212326b5c49f1ad535e638c83589aef09fc17e4d738c66405c3cd85db105135c62eb8da89adf3f647f083e31a0135ae091848e924318244904b27964e17226b3c629093e426a689d06b1a25142e315850b0bfd35762618a2e9a8f034405f82df0b9934ee02980ef015134de26184cb119534ce10e88de9a5b1354694c1230919345e835876f05f6345c2934d2189fe15cc82e4d1d8996233268bc391021e1232688c4490b9d34261ab8d8b212134162d7859321a230424bfc4c312fd32a61638ca88ff316a43b447738ee62fa23e7c3970ff21dce3e787729a07087446b4cf98cb210d267bd04717d133ce02e83b499e316bc6084ced83ea06f2672c251054133862c286428ab717842f2855a998f32dc63c4cc597fa11242e44cbf8b0a12843214cbd9ae2120265cc2e30c4619ca573c4f90b5e2b9a3d5c5390a6a0ecc3d54cb7a35e1742593d1bd0ba11d2e3b387550e96187422d8b26951b2a343c14b8786562e1a657c607195d32ce3148ca29963181c8224b7183ce2dc2654c1e306b1329e2bc8ca3865618fa5c1c113099a2e0a64dc5ad0b99324e16385ce992315ec2e44c8d843a0e3617182f687170e2c1c64c898afe17222f1c57318fe157c2e7828d0bc5321e10c8c7e8b2713e42d78592990b0b7c5744c8183ce2b8242bc85705f52e0e5e68b8298ff13fc2b985349037206c23f4c7b9bd61e0a59bcb37090131e622485c495bb2b743e14c758b4a19ea637d0470a4531ae0b0832098d313cc2d28d3a98c715b44ae4c5f8c3a19ea62ec7bb22c5315e147843498a700bc5fe46d989aa0ec436c44678c26119a628c33b1779) (ReplayFast.packedGroup 6 0x40d74a1f809e4252141ca1f050630d46bc4a1f8ed21e2c38c906b1aee0d623fcc6050ff127ee27489f7972219824e3c607166d0b5e16b82d101a52716089916493270ae45fa4991976a0d5a4c4c1e7099613aa4bbc2a305420b4413846cf8b3a1b3c2b2486d811602442194869811a024425e4815826e0c821d2c503074a417218ed0ed22ed098687e867e834b184c18e4007800e069426b82608f53170414f47498a0a088c29a41d5908617042ae41b1981609c20d2c1b1067e001c0ea8c7f0ae6088c0d2829f0b9e17062dd85c104e10c5e0e690a883ab001c26c84350362001c19f81a5053e07542988e1b0b9e34442cc8316834b06c400381d50c1a29ac26c833f094606920eac4d9067e1834151873d05b606cc1d9807f0e7600b432d864703aa1a740a98e208e7b0a84151853705a6141428082708e770a8415182d304e11cc63a48b348e2b2e7c55046f98b7e21a42e6466b8cd61742239ca4908e61cea331c2e50669164e1288171066d0f1e13a8354862b0e94235848c857b0ebc690427f8b7616720d8c1b109b2001c130c3af086906ce3228d22836325dc13f8315000e183438a81b31a4231fc27f839107660e8c10c83c7044e098410285930cc6191c0d8850b0579164e4b9897912da0b945a584c910ce1be423f41b38e2a25dc13f84d9000e239c0d98539086608642078592836710441c8894d09921cf42ee81b28e2b136400387310869164e20882610992164c4e28c2f138d164e4b385a70f521e2c38a906b0b262a844fd47318ae625dc13f83910e62205441ec4c912992056208873d0bba06cc5108c2f143d1cf64918c2b12cd1cc62088973130625b44c8899309920b9430d84f90f0a116c4c3466384c213240d9845d0e7909fe4bb850104fe20f429a905d081e107402e91b30b3a16b433146f982e2043c515427f89b2001c21889f712ee0c54003840f0122107420b8a4f0df217342df8599102a06e40878731094609fa425cf2d10963ab2398c98313121324398481590da07ca37cc7eb0df2138440a4a4f883a103c2808537072205c44a68b0f12b506b604881ac84ff09fc7988d5704f63af2515c1e3037109fe515827504fe3532515cd3f04ee3ad24fbc531086925de4bb85d10ace25dc2e685ad216d25de18a84b30df21fac251886b89c63f32159c2b304d912ee27184ba89670344259486985660ae42ce48638b5a017a331c6630f761d644a68b3512b520f6280883c908b3d4c6ac827f1d7d20f629a8e25105f017482e47eb819a438a37cc7b317c919ae6a48a9c8bc7171c53f44b3817e0b7a239c66b0fd609dc52243c78bf608246de436783ae42a21b1c02d078d0c5619e80070c1a136432d81f503ab06fc0e18a8322ed06b61c18032825f03e409740c985b20a8a003c007035a136406441b7862a25b2064c33d0dae183432d869d148245dc1b08363149203240ea81bc819345dc32280c9014e09bc41e41ad800e0cf436b860d035a06dc32d869d03ab056c52f41ad800e136402a833d0c1a196c0d680a7044d06b619e8ced019300b48709176800f001c064836703aa06b42fe8d2c83ab135c3068b390a6d06b60538055000e0324113802d040a11cc25984d70dae068c0d490a9091a123c0eb81d50bde06b40b244b38c1a0324003847309ae0d9c36b84b30bc61834118865a8d33159c3db44b388e6135c26d84b309ae2d6a259c6991ef911ce26b84691a510d9e00384d70192183432981b5067e123424784590bde17e42fe846908d614dc82e8219236a159c2398a930b3a103c2d690b70cc61eec37b875911fa2a841b3447388e612cc3d986f908551cf64df898913ee090451846f997fa173406882de89670154113820509b63df40d6c1ad065d11fe37c82f688231824527431d8c3a28aa184c31d035b053c19240a38582092204fc1a3035205ba003c73d0822134c32380a7019234843068007013e028c20a830905be196c06682b7035a11fc259881589463f32184c055044e1b5c18484a31f9a1734185c2c50b890c2610286470966410c251862d09c6426417f81d303ba0c22051c4d30855001e0648d21014e1cf400384110616022c30685370bf214140518815082a00cc2fc84d3031212e42fd84e303ba046c0864007800e20ba40ac4d30c8e25dc25e473d8822029c06485010a6e10741884185830a06f40e7810c8823104418580a70192027c39e426184c2260a3c7c61f15d51cf626c842b17fa034464245e383be1384068834c88e70e2c2154411814e0324280853720ba0c442078567043246d42ce85ad216e198c3dd86f70eb223f417b8aa10bba0d9e57289f68623140453f85a1040e38aa185c0a701920d9a184cf0d1ebe3364745878f1c2109864f88a211362090612b8c128193029c064857318fe015c113809f1bca00c406885c12096178a0d8c5ef1b01059e31589750bfd032613082730192174465b91a88193098413980570dae18342958531036203bc16f84d9084a0ebc1d180c905660ad415b81930cb606d407680570dae022c2518f7b065e059c1858137048106c621283af03620af6197834909463dea0d8c3af0a56015c045860d036201b41d1897509b20af418c8863058217fc623834d0492077c01684bb08e50af6130827303621b3c29884a31ebe3b4413a8f3e836732bc2d389668363))))) (q (q (q (ReplayFast.packedGroup 6 0x16942d4883704fe20d20dcc4a7001a205c2b78803001a09cc40b8603002e023c014822d037230d413c827f058e11fc41085a520590d1e1a38810894f214c3ff447f8122292426584c90fb10d3e26a83af10d909e6045808f04f106e66b1800d909e0032061c09101160ea4217400d801a030c062802b0fb6155a061c0c303720d1e26880c1818a0304048808d097506e643e80c5018221d427088710c0e024404681b90fd20d1c42e81791cc6162c70743478fd2022c0138017011e02347218d4f033604a46d541b98122022c3e940c3801a031401586bb001a0314048808b14f20f0421740b78986317a040c4cb1901007e1728990801b0034412801f0c5239ca00fc7fd094e06e43e587f7018603041758347003e086404084dd193102063ff81e308fe1fd200fc0c3094e03041a38d4b0ffe0d3c0dc87cb003e031405b87e10ace020426e8c9903c6058453c863d103e18442a08dfc837313740dc408180c202440458081011e02347768e371a863c2c6fc8f091d52080406b803701fa0fa41be8b3489bb043c3fb801f0182031405b80c30fc2159c3fa82e305f21bd480687011876416c2d685410abe207a0dcc7f70ffe007c06080c5016e030c3f0808b011a159c0dc81e30fea0b8c30f83571bfa1c6c2d687050abe416c2a0881e897f03140608d6509b90d3e25385670c7e1f7406080c509ca030c1a78f7c894f159c6ea885a849f035c677400d801a209405b80170ace01fc84584a11066399c2e4400d894e207c00684a71cd2159c2a18825018603040148dd5069a0924650400d894e39a43158543001a093c25f887a8cdf0cb431f44bf818603041a884be849f0244047859e801b214430f80c30052093c06280c10122022c040808f011a16b42e28589001a10fc1a8885b10c237f46228c73195a071c06c82ad108118ae0618029049e03041a88ca08aaf024404785a0897f030c062808f0b12171425f8cad0b1e337a25fc09119a9129e06180c119b6129c3158350894f12fc7388c6d19b639a406180c10ace1f941a88ca30a0e14ec048808b0102023c046887510fa21cc2498cfb189e31f465a843f06fa163c0e584a71a1e155c65582ad0cde27ea3f2c5670ac2336c73784bf1ce2333225fccdb012202342b38d651cea12fc3f285ef0bf21584737863f10e621c43f48253108d31b606280c109c631b466d80c1004e04ec1878ccc9cef121c1da466f80ce03743374cdb99b639d606280c109c539ce2b38ca29ce3031406084e49cdf030c06090bc9cd3031406084e319e9399e06280c314f21712730d13b0ba10bce018802f05e52a3e26a83af151d310e1e28c43096d397e26184cb115d3976047809102fd396e2828223158537f66fe835697a32f441ab4e418c1a3902727ca711c9e309a72cd19f09bd38e61f783f107d22fe471c8c009caf0f9c5ac42858cae023c045829f0509395608988829c9f0f9c606482987ce301a2edc76d1052176c2924e4d896a40ca725c65508692ede07180e1176d15765b2855c847f07fc11f4e479792391621d8456957f017455f83b49c830a541144e3f8bb60bda71ec60d009e08b410382290cae1b5c535829e9c77195c1fe81e10dae0a7a290d03d0a4138e602e86968d5f1abc03c4e3381c6003a67bc5a519ed1a5e306860f0d2d38c60679038909b043c32a86570c16183c6cd884d10e121a632a85e7018a21a426e4e2f8ba619d42e54e2d8c1e0cfc8474235878a08d425b4e2b89aa0ebc2444993889e264a632c06100c6019c6324e078c2616a47034e278c1e191c267865a892f116c30e849722c5389602d84889c2b41646dec45b20d909fe283827e9a4b38546de8d248ddb1bb41664e1f8b760cc270ac19d1a4938467bb85431ded002e2a1800a9bf7035c03a4de5857e09c2384c709200d372626a848e9a5f181c26687689a4b34bc0cb8d249b7b066c7134d7992c223f410e88e68fc31f840694d77807601d26b9c37d087e0f3a621c1d90315215e42b8c428f1b013c82e822c8577083415d824687a711141c286ba80170f4c1e7800b00221e32183c06300ca0c1a097d1090cda118c0974d57883a0f122e9c2c3049914266b985d30a11185e3cc86169a9b10e422b4cbb997619826a4c645177934a626a84349a2b141c2ae4d1195d216f42cd4ced8ef61efa587c4f30ee21df45878522990b0cec8884c718c3e312e68a9090988f07448754c35811e022c14e87f08de703a416684570e861bca615c03901f6065c06f818304c201d23edc5070d750f3621f837d079909b607d81c7030508561368269042a166a1c4c7db07121a9a612c5010b392f465e88718981745946b487828773037c353803907711ce631a873897d3187468a91628f4f1e9c3dd4be58b3a094419c41af888607fc0d746a989ae1aa25e8c70b0cc52f2e26884b8976b05e48cd4b9f822621225bfc45b092907ae06f81eb22aa01d25adc4cd09012ce661d810720b52cde1728672966b2f2c03a4b0f949e0864128829a95d70b642e84ae585b2172a549c74720b12a3e63885369507309413845598ab238a204ac03f0129297e0538e14949f16946e44a4989aa37ea515c59917a120062d28be88f5b036c400438781b20e1a3c9c4cf16fd19c63048c4a8b63018c33841af8a8e1eb4004400f87da00f403a40018b620f9c8248793001e) (q (ReplayFast.packedGroup 6 0x183402e822d040a07f4011860f050e162c0108273026e0d6c6778a8b151229dc156803900ea19f43438a870e86097422b810d0b122a940588a7d04b6129461541378caa195c1398195037e1e7c0868741026b454c03d410d88ae2a9421b81d9015503de3078b2116ae2a143cf8195033a2acc059c05b025102be013829516ae1094013829516ae015c010860f16ba010c03a80391566029c094404388722f8a013c2d305b209cc01e802700860a545af83ed00ea454c3438741015e35345ae40af852a2d7c010874316c602bc22b843d16d20da45a940af894a12d457e81c70c1e01d4615867d15661ab40298129032a060c5b080fd02862b5a021c3911c95009e01e8b211676461c1f68a81004e010a055c60d0cae0b6c35e91b70116349a013cb7d0d19008630684ed015600840ad8b61034600840558153004e038c06f8b3a804f0b643058021065e0bfc055815b020604040d18b19015e2bc45698d768043068c01080e317a90086055810103460b6416d860d09da2d3c0598021004e1af407b80710c16183c0b686b717a903de08d81fa81672f0c0ef8bda8157068c30684ed01662acc01c80aa8167068c01d80ab848617a42f38135021a0b6430581a300e207340b2832f05fe071405580f70c1e04dc25183dd016601d46338aee830b156450840b385a600b412185e90bce04d408681d70bc20b6430581a300e207340b2832f064a09240ec86570caa06141ee857b0f0e02ca121c60d09da068c0558021004e1af409b843704862d7c55980390d620f2e30583ca8487068c0558021004e1af409b860b0c1e090c35bc4a3034600ec21b86b187ba19de5f180748487068c01d80f701560b4c01080270d7a04dc0178019005a0b6c121867d0d621adc6008c230cee111c2bd8c15049202241be8c1917091ade22683f90b911ac621b860d0c16183c1da8bf918ee309c2c3853b060230042258c2284872bfc0d1413781c6037c59d816117a902ae0d180710c1a13b407b82d916c200ec0f082ff026e05ac57880ab025a412434180af00ea038c61040af834600bc00c860d0c1e0f741da8bfb07da3082055c2ff015e02ac11d8bf1061a2e220f0c60b100d068e30684ed00320084013802d05b60b4c16c81a300fe0f7412185c703c215ec202814704921ac435e8437035e03dc305832f02ba052c17f8c21180e2bc46198b89167e151c15880e7039220742d846b18c1a13b42f085e90c16179c09a81af065e055c3588324835f2d3c5e38be117922dd41bc81ae8d63075c08646018c160cbc5e4854316e9090e16d81a30486058c0ac867717b5090e16d824287d7052c5ec42438b9200840138c2d14de2fc2119c2330a82150c6074233971e14fc5bd41a394ca0064017860d0c1e068c1da823307fe29a2119c2330042009c12141a387d608cc16c82db0042009c16982730346090e2e4899314d9068e52d8697026e00b42f085e90b8e29cc21e81a30af6092430041a38d2e04dc51d82ff0c1a182c2c3853b048629741bc83cf0e561cbc8a1904900862aac51a8a3f034620ea121c1370bc217a4121460186420fbe0b08a6887d708cc16c80190d2e04dc017860d0bc217a4305860f07ba0fac1da858714b60f7c52e824394d21554635423385b2006434b813714760bfc30684ed148e03dc017860b0c1e290c1f783dd07d60ed42c385c7039204b452d853b14e61ac41ef823314ba155452582b103fe090a1f7c60107dd1a5e305832f14a51806534815b14a50fbe52180e70c1a13b452382db05a629b433b85c714e610f41f7873f08ad0fbe5398a39005e008401385e50bd2179c139913722860e1c51a828b0b3a2934157820104ba163c530844704b6034c25a8135021902ce30684ed016600ec1f740b381c61834276860f0c0209cc56480750cfa19fc3438a8722861b2c3a18b4116c60e1c552828b174e080422b8221016610e426e8c6904b919de01080270bd2179c81c81dd03b20432317d18b08ad0fbe01c8ab283ab0b6c1ee83eb07de07546138bf918020fa42578a648adb322c62d82a083ab18bc2b683ef07d60f7432a86570b9229945fc8e390c060a840ea84308c5f0fac61343ef87d618bc1f78c268c5f0fac2b68a648c57182c1978bde8b1700c400e8d4489bf450c26f456d87d630840b18bd487d715b41f583ed186229c40b18bde8adb0f742b686d70b16180c5ff83f114b5180e02b86968b17393c1f283f114b915b62e483dd0caa183432b860f05a615b42af8431054216641c183b5003609c20eac5990bca17841c086971aa6006c0ea456d97fe0fc452d8bfb02c62f1a2afc6550c1a183c02e843107060ed2272c6270b763452270c675057609fa26ec4c90996222a0c5c4e10182034a085c10b03150d1e4768d03125900ae2308494802f005c83084da802f17242de8cb70ba219dc00b834703b2034c077819900550d1e26d84d10b92136c20e85bd196e17443228347177912fe195831a805733ac2704017802e00ac72e84bf076912ee07984af80a201fa253c3eb1fbd0d1e25e84e30bde17e405d863f0b420cb435b4279803600c41da41b99a020fa47f0400d801a06e413c83470c5e207c63f82190fea1ff45a581790f96030c0034279801a06e42b680c3100506e63fa800d102e06e43f88347098615a413c84ae88ff08741204279811e) (ReplayFast.packedGroup 6 0x11342e4405d84ea0b32029c4b520a9009e01387ed19cd009e1ef83e319fd0086692882a801f1364215400b801e002c0108a4307de003c0108a528047161c2e44021801600840ae8163167d00860058b2b02be2f62005c00f05b2002c17f8697004205640f0402185b2182c00582ff065e2aec13980211522003c34b8bd5070e1a4c3a180d90c160cbc30781e109460fec1ee8e4680430b64305800b05fe0cbc007869700d20b6c02581e101562f0a005c1e3001e0b64005805d00461a5c0108165061a295a010c2d9001e008c02e8a3b14ca1a5c013800b00da00842f085e90cae0b6c169815b063e022c07b856d0492014c01884370d7503de1228184811717842f4805d05b2003c0118697004e056c18f8a3b14ca002c03680210cae0b6c52e843b00a615b4122808b00b20d2a045c00b05b2003c01186970cae15b41228027054217042e4857b0795014e0e480e70c1e022c14580530352293451f808701fa16c41578a7314de29b2011c02702b2002c011802702c6017432b80f705762a9c56f8b4f15760a845ca81fd00c603e435380450dae021c35583fb080219a45e48379178d03de005802702c6017403686550bc217a416d831f0156012c058c051086902ae0b1807f080a17245ed8a6f03be21a2011c04f00450176013800f029a0172013cbd90c160b64005832f061a2fc2011c60d0d35002e007800b14962e240b18b748017003c0058023004e01760a78a52804f003c5344023801605341f5400b84e6002c013802300ba058c56f839502b2058c55d405d82c62a42011c02700160b6413985e10bd2078401181570641009e005800f0bc217a416c82730d2e28ec51a8321072a043451c402395462bc41ca8ac68017003c2f085e905b2008c005802706421a5c36b83fb17b1009e2f485e5052a0a2c10b85e10c160b6419783250b92003c037828b0042113405581d7004e28ec5268323147d009e037808b0caa012c36b83f700660e14215400b804607542f485e5052a0a2c10b800f00420b64013805d016228ec5268a6514ba072415680e70876002a058c08b00d2012c36b816300660e74203405d94e22eac57a8c27181a055c04382ad0392039c21d80b11599009e2f085e50ac217a4190862b0c022432011c0230b8e0a54145800f0bc217a416c83210d2e1b5c0a3805d07ba06ba011c0230516171c09b800f01ee051c02e802681ef03dc086c15b14d101760258e3a804f04dc30685e50bc2182c2b28587004e03dc202805c81ef28ec5268a651472072404380e7087a02c607c85b080bb01945d28c0718422bc404387a50876039c0e490ce804f055c0ad84088047171c0078a730dae1014619400f8042182c16c8023004e0a2c02e832f05fe003c186830f0162037c08685c701ee08ec09bc2ad05622eb207bc0df00c22db456c80f7170a2e3c04381c920920962086c0b101be017416c860b065e003c187830d05fe009c14580230076008413981d51aee19f433f90bf22021b2c07b823b047e0ac429d81ff157208845d585430a3a2eb45ce8b9b089a1a0207bc60f15b21a9c5558ab5160206a402940b180ba0b64305832f001e0c3405882ff004e0a2c0118b2516460ab411d80e31675003e0588b2f00ba2fc40a78ae300ba2fc40ad8abd01be008c07b8201010e17a42f082d90c1601741978bf1029e0c9403682ff004e022c01d80610042183407c86a70d564124334868306ee01d41ee81d50b0e09142aa803300ae2fb400783e717ed03de2f485e105b2182c02e832f17e2053c192815b01620bfc013828b004600ec3068adb156e2c9435380df20921a0c03a83dd03aa161c2aa8ba107ce2e72058c05d02c2009c053836b03a22fc2057c8291841017602e82d305b202bc0f6834d178502be02e82db05b207ec0e88bc280bb2cac06f8023004e0a2c5ca8201007609cc039867f0d0e1b2c3a1822100ba2f1c2128bcf17aa10e422b83dd07ce180c5e4405d8a3a2f7c2e38bd517c20fb45654027804600ec16c802700ba038c03a867d217e02bc548860b065e02c417f8a77154605840a78a810d4e29ea058c15b154502be02e80e3004e071202ec10d004f195c01182190542008432a860d0c1609cc1ee81d50b8e161c29d8027153e30a402e8b8500da155410682bb18020bfc1f18bf9184210c40d6805b158a2f54189816115de0e2459d405d9ac2137c36940278c1618341ee81d50b0e171c01180e307ce009c57f82731cb1009e29d8aa9153615545448aff21623582011c0f7015e02c409b80e301ee02bc3068d1b004e0b4c0d180231532003c343874308ae10dc21d8aa519a22fd2011c0f7015e04dc0d180e30c1a183c02e822d040a2a240118aa90b9210f45b7845715361d042a3912522a62ac4377402381ee02bc306805d045a195421880231a36009c22487df1529068e09b827301c633ba09bc1a3026d07161398cee834702bc07b80b0826f03dc086ca9f04e6093a029c053025103de14a80af804e0b4c6238b52804f0b4c16c802701be035c59091871501009e01380af07ba03dc14a8b5716be180c72b40f787ba19540588b5f07ce10c453a8b5881630f7432a855f086902be16982d904e602bc5af918719de2a7a057c0270042183c13980af01ee02c45998a990f3e06540ce835b158102c632a8273086202c46778a808163))) (q (q (ReplayFast.packedGroup 6 0x8aa1e5c7390795096639c825886271ce418941d58e7207520b3c73902cd1b4639c86d083171ce40c548378e7238c216bc73905ad07ce39c81f2835b1ce40d648358e7225d23d5c7390f551f7e39c87de8d7b1ce435e48338e7229ba069c73901a500ce39c803290571ce4804482986aa09441638aac8d9f0cf46e845078a0e1b3a412c33d09b235222b4c5691279208609e85fe903b133c57d413d8e7204f226fc3a109bd0c5e39c80a71b0e0b4c16d84d9176607040468e1b082e105439d802d062d205e1bc83989023116c21c480782262a32401c4cf16190f1e1e390068fff0cfc14d461985c618620fbc6270c8102760fb809c8ffb25044b0856b12c91fde2b38aea8b8317042c347f3875e135464147f199620be42ee8b548fbb141410285348f530b9437b8aa10de2086427785348f1b136421a41af8dae10ba046c08d1319036e06d8d5f01d2354206dc0db01ba3d620c2c2751a7100960278205004a01fc05e80bf183a06bc0c28ba30f19129e1f084a6851b3f747f283df1fed06be0278205004a01fc05e8c1d035e29ac11682270dae1f743d441af809e009403f80bd183a08140d7828d009e009403f80bd183a081458f47e994522e3450e448d82f237821add009091900961ad87e9040a1e34102802486b716041ad47ed88e211bc019478d809e08b427f878c804b009471485ce851b0814146822c8fd3081402783a904591a6e027822c86b7013c34d42ad86b602cc29b426180aa08b2101c203055a0972039c26d04c201ca287c50f04ce1672366c08f0d99075e0eb810a8fcf183c5b541af835e01fa3f2c44f0b9901ce01c80df00e50a9e04382a722511f866f4898f0b4e28ca149c6590cae194c2b88293086a14c42e847dd98fe15cc3ecc2930ba11eb60b88bd08f4f118458a468b85e21a2a364c33f112d088624e82208d6b181467b43358e161d6419a85dd20250a4614882990a6e10942d046198c3221ba2d1c7ad221e44ba135c26b0b9916463af875d0e261f048ca458da2e60d3215ac24919160ad414e4129805e0074094456f8cc2044c3d34467840207fc778445781ae2bb204cc0d901310fde2fd845685f7186c0f38dfc85c31ad4372401f8226007a109c219169508260cb8356819735a417d401f83ce007a037c635093a29d46bf83d72096112c233821305de17ec10485a3093e31fc2c6867105c21f641fb8d7f14ea412c22582e1076e01bc2b780c50195163624f86c912b5119e24e8a7507ae387c233849d093e01bc82580c50fb61642065c5fd0986418c0658a2912ea18142c6459194ea412c22580d1018a35fc17085fd076e01bc83180cb12ea09c4338863507ee15bc51484c30b1b30e463a456f987215ba1fbc671145a28cc47d89e709860fdc6e7456f88c212543a887590de2400c2c685911ea1119e24e904b14ea112c3648939093a29d4825844b0d9201bc24f8d7f018a1f6c1eb8e1f0fba418c3db856f08ce288a3eec6c90bfa1f840658a3101a21f741388fc50b1e3d023f0c5fd01963f3c3eec0cf01a203144ba83508fb7047409280328fb31354243842a8f97071c615465d8c3a19723d8c43f0fe509a62f282688f4b191462844e58af213923cfc4d51be511ce87c847283770b640dd4037806e37ea136c19704d91b2626786c880d301a450f47858c0e1e123b9c33b12ed1d2e21e8de68e6716943b9472f8b4e3712395c6091bd5032619d80c88e2313146d3450b85de142a383c56f18c51bbe53a84308d8f166c2d0844d0d8d06ae0f88372831b076408181ab03190ef62f783bc804f009c3f346df9be23e42134c5ed0bf617cc134422b824e047c11546db85820932299c7070bde14ca2c1c583075241742f68dfe8da71d1c3c446cb875e35aa35dd1630d6f2e444c446b18afe3752356c579065a1f5a355c3c31c291a9e16c91bb01911a5e3138b471b06114c16186c28d2712745c04683867a389a300c4c90e95174e0f38d088b2b18741aa8d8b0cc1162e1cf84888b13131c0bc8dba8adb189c84e42438676090a2b2c11316b5157e00b8b26886708745d4441989a210641d184328ab3379414e45558a02001c28ec3a9160d137e26a8488896b021c36f42f380b639da04dc2f3013512c617282fa88af0c7c19082c1035110e63038710886f0bac37842f58e8e182417a86f087ef18748b18c5f08c21eec28b86f087df18243c8864f0ee21bfc71f852287d708342fc8d56879704f42d04001887600020f0c501041a04343f1820700aa0a3c0f0439d8aa2174a1c4c3a90a7109de049827710950dde21a84d117fa10ba1b5c5951a6a0cca137c33b1c4d09a604d83d6810700c4134826f057e020a191c50f04190c4e2df87b081970ec4065430f8b763242155c33f037909ae14e82a30cb228ac21842598122111c5f942478bde17f418f424385b20db211fc171097a103c682423b899a044c6c2848084430e9c6e442178b5a2b92107c42d000d083620e85a083c302a405e906104d5076e2648a1a83ab0b1460141cda27613648339186834703940d141c5882e0cc20d7c0bd048d0636258818c8353083c12441a3855644a20c2c3fd0aaa2ee41ec413788760f7c52a410d8a0214da07bc4471c9901e65e58bfc800b1b6c88087330cfa0f3c002807881ab038457f40ab83b604ea02ec2a700b9022e06a81a680db) (ReplayFast.packedGroup 6 0x1dfe3e1916289df0b9430e84cb02f211845f38bb50b5a1d6c3af877f0e2613bc5f248cf919e044c5104ad9955e29523f1c3910fc52b4e2658896959313245104ac5822625324aac9830226227a20bc5a9082d1cc63e38e1b0722103c398485b898636a22ecccaf0bb2216a3b5c61b0c3a254a20dc605083510ce32684c9128623c42198b110ed51c1e493839712491bf62648ab1043a23c2350c6290c161c1c18d4345868a12c410c82a30536024c128819f0d422cc21a2c6f50dfa45343608b31033e0944049829e8303355c4aa818103b2042c18f41ef867a0d140f74ac3872e16fa54ac4c91361281e2648a068d9b16a436647cf88b61f3a41bc33d03ea20da519ca330cb91b3610e8a948d57116c31087848b7f186c355420d88b6427a0c5c95518aa08346ab8a3503b21b320c3cc551aae25542de85bf030e28d40c5478b832e466a20bc21d0f15085620b82148f1718143c54a038992280a283c5071c3d02c636b80b100fd2b0636b8434903b20742154abd9c52316c2e64a898626177a132c0cd019e1712117c2651559003e544800e840f08bc1038b50827b17e409e81891aad280e2618a02957705840ad8bb28f171e2c6898a949057314c854482190562082074ce5303963832070c0e901c2332255cc5eb15ed20de0908dde8e2300c457c4235883a08d22c5c1790e2107ce19d81f2895b05e425643b189aa12741d8858a878b13c441b41f389a2107440685e70bca12dc1e28c5503b207cc189486f86760b64437481b8f361e8c37b870b0e3e08223c8c11305fa147c40d4433929210cc46d44df8c1e1e42235c46b09bd1486302852081ff018c07f41c39b36070a236c33f08d90a4628082908197133406549fb8c3a27ea0e6ce41039923fe17182e511fd21be2ef85ad10dd2ade64d8c588a0f29d428340a9867e02a2411c0d12141047e2fc811f18090fde2fc85f307ed041608282ac8fcb1f94271445782262f344118630839f396422b416f8cb20a8a0b5c16f02d6073c09d4ab588b62232410c64510412ac626488da95532de46a9859e954f15ec2e74aa584a2103c0bf4a8185a617322bbc577150120761e9840680ab207402a4a278c3a186c5134aa38c0a2d3254fc3130b39295652a842a951743bc545900687d709441f54a9b8b523762545c25102e20faa4e3c3a71a511e4626a8b0a8a1b2a2c62644a797de172223cc647210d106e3c889c7195e1dc423c40838a1a020c20d41b983720fc46868cf4851b0a342538fd707ca3f4254cccdd1f960f9c7df4a958c0a31ba20dc41b0b412a2e5458d748dbb071c0e486dd218a28da548c02f0769141e2dd8506951b141429b4a8b87ce35b253fca7517de29fa542ca85193d14fe29f85410a863e6229fcefb0a7e3c1a544ca7505d12a1e13f8c250b0d217e7c9885f19952a1677d83e71dfd2a0653a854f14fd02e667480b919e929f62ce859f012204f253dcc9d1dd20f9c76e47db80b60ed236fc0ab19490d6e3ed836e85d31b7c1ad82e919911f5e2ba87d686b7375c1ef8cc2862b03448a540a98c8e134c6914055951e0d3c1d784d5062a10d402a835b1cb602a405f8bfd20c529de0c480328413198c104916493030d3c5478ac3023a0494368489d913a044c4c04a738dae0a8a2cbc0070a3a049c282887f0b2e089a537c6d7028e0a8a52ac3d30811200611185368b2f30fc00343898b2e2002093c5810711047e093811f0da11ff65478ac3024e047c1a786d08b2f08641c885968f3f182459b4317867e0c5a04ec33b013915a62b487fc8e731874015400181be0002281c0bf0e71063e2818a54825f11ac3cf404ba1a600640c786530ca2191c025804d1c4103fe07f812e850718241414a5f80c22cd234bc5750d2d09de1638276906f182465c4739818a20da2cbc7390b2e297a532c4c913a527b626189ec94c3077c5d7458988c216223edc16d015605bc080816c83e307c4642458b893a122c24e858b0fb528162648a0493c721fc6d2851c92e31834833496f93c625bc2d2897093c7169c2d489e28f2712743c94a4b874e29245c08a4a94bb13340898cbc846b08d458d4a578b5a324c1aa4a55874641720f9c0a10861070e0f981c2949b0ebc82e4a4ba0aa101a521c4c91291102e205805507a610ba51fc98911111eae29c83a30f550e961d283af0fe6417428287da83f702fc06781fa8e0f091c0d441ef83de0dba2b4c7070ad21c1c49d4215842a167a11ac469099e08d251dc5a511c928e669988f4946b02ec6da46a786761a9a239c19308e528ce54987ba946316ec2e4448f89aa0ec4245848907421f6a1d8c4d508d620ac3ed83b1091d28b627181d90979287e43190a484c30a6c130829e9437002c3f54a119c4a122a4f3c1df01a5131e263848c902b0bc440a4993868a034a065c45b0226032c23e4991843233924c6c2190e7125de8488179066a1eea4bac6451c5921f630f867a90f70cec5854875a2de30ea170c1e705c121c62fa87e690df16945874869867e218605384d9037d11b6053846c90b71814698485186761f9a1a0c3410cb5117e12b845e88db135c58d848b08da3882427c2e50e5d21060878840906b20d41904841976632a46c3483b99fa23ea39cc33f232d0d6e39c835a8d9b1ce4366408d8e7202323f6c7390fd91f6e39c87da8d8f1ce4363422b8e72)) (q (ReplayFast.packedGroup 6 0x36b2056cacf159a196a04ec11b0182040c04e80ad10f2095c38481870e261f0c09382c70afe21d2081c103011d061e31a883c824f030408d809d015a095c38482c710f21c3c3be870d0ede040c326822309e6293c2d685cb0ace070429140ad820602b447d4103815a040c09380c10236027443c870d20d607045504127813a0304056885b020608041208c87148502b642d811b0182107405685ad0b3e09448489191200d046e0c9885b024e046c6594127824e287c41e4127813a09cc26e8187000e278c09341878236061c04e81db047e2a54172821d16961cbc609817107d62b220edc09d0c66381c3cc87a3011e403438f8a5718b1061e3db82ca8237046c2b387b71079046e2b385790afe061c04e82730865023e08d808e8383027413986fd030d046e31a811b03822a5208dc4c109ba216c323897102360b2c0e0c4dd10b6191c36741878992251a08dc4c109ba0cf442d8647177a027411f821d204a409c08d8567109e062c564411b8982216c26e9027204a061c26084dd067a216c3238bbd08f20274139823f1592095c0e085cb0566046a0e0c09d04e608fc56482570842046e1148b48820713244a540c18992245a04ec85b0236137404e8103156213040608327014e0cf40f781c105ae105470d41c1a1ee0db208dc103156213040e0409d9562040c260811b013a070606081f28363107470d411b823618d40ed409d9562046c08181b10c6a2bf430f8ac9047e07042b3809d02e243bc38987c3042e197a0e0c64d09ba2ac40e0811b020618d457e900704a20d620e0c4f30e1a1c3c3b7877d0712158a04ec11b15fa130426e8ab1014e040c19e8861013a070408782af04b20b445568d8704a2086411f8a950962401a12cc2591c3506c608184dd156206c408d82cb14ca287c14542af82061374260902709710a2e08d810309ba2ac40d882cb03ea2ecc0878619044713244d6411b8446040c30584dd067a046a111c10309ba130462881ed814e45dc16c90f88207040c0f6828b044507b6081822303da137405382af067e130418e82191b0e002c5a1885a863b19342848dc70c66405432685290fc620ea18bc2e50c661f3442a875d0f4507b626481ec8597132450e42af943e0a2e50384dd067e130454a8213047f13244f84223820618d4264898284030b94260864d0c96186c2d784f918221eec38586f10cc6116411f41ed89ba02a419f84c1140a27bc10989ac8327132448241038c161374260810302362cf43238193099227b20c9c4dd09822cf43238dc709ba130459e86470da6280a08dc4dd08f225fa081c4dd067e2ac2056c61f0cbe1eec3858a8a811f13244d140778be629640548077031e14d482e83a91cc2194c047807f097602f4165829e811f191c3228cc522ee11cc3f7869c80ef194405680770a62315a03bc645015a210c32985f30a6e0ea41d18a6f011e0a8c03b8192811f023c050828b22ee326c58f8a62815b17cc329827302060a8429b829b084a051c18e9177032629145288a41015a046c3ce85c704022ca44428a370b1e0abc03184b482371b7451e4103820617cc8bf82310a3a1b5a081c5310ca210d2054c60d067e046c5d98861020640ac054836722ed046e70980a709b20cfc0f6887f0fa61cdc08d81c1062e088c20c84491912165a08dc7c70746136439b811b0806089220cc82b083229da0d8c1b1080715fc2cb41b183620d6616c8aac8363384c0d882bf15c90bf619f8b0a8507271437a8757229a100c5528338833f0a0c0cf86bf0d822484835871d05fa0a041ac475d84321c7c42046d38da6043c8b286f50dee453438c882916611b4e26c80a7067e2ecc0e081e30f591abe0bc83348427029c10987190dee1c2c8b28c1b0cc5084e1ab835503c60b1c4308d8702e2084a2a8c6070fe1137e32384d11a45110e2c08aea823f001c2c0811e85870cec26f401189861e543ea875d03c6376a004c55105863072002c6d320b1000e2218547000a002400880030d5e0f3a597ce95191e0f9c7514b2b81be469403d4b25894a136a4aac95512d92c8e1148d7916cd2c7e4198230963301fc85c9176962f127c49a41078c3e0c0c08390908d8713fc2ba86271b021b0c06882c320962d1a588cb170d8a1a5a3c8c7470dee34bc266879081e303c40a242098e3e1bfc389820880f7037c03d4b0f8b022c3c29b81470b992c3e53585cc8dc735341bd86e28abf15fc2af4b0d80ce022421f912896031d0c577483b8a1220ea0d0c38b03412bfe6a985c895fb13244eb4afb8752001a57cca75216a10aa57bc21d05ca1f12578c54f17dd2bbe1ef8e4495cf12846d04abd869245da548c3f107ca334a400c01915211c1e383892c8f57181455e466b8cd632223b9c3d71f2517162cc85c48ac315ec2b0474987b22fbc6a346d1891a27e208fc3ad023e417205cc0b91add12c683f84b0844b1d2401982250f55029600d8225076602940868772817302e41f383ed1fa510b6282880088170d8c36840698b02183421683a9024e14740c783630bf217cc2f686d100d2102a413c5af0b4e42b2347c61d19e233b4573458b8226162a277c4ef0fc1162e2c59075104d06e60dc868e95db1804571c7c122c52b7e2808c5495b709a485a905c8d8f11143634835809e053441a4abd8c0e18244d64205840a2af2510c3130b91) (ReplayFast.packedGroup 6 0x1b2c0cc819d093e066c0918b1b127223bc49b8609127611b446c861d15350676477891505ca24dc3048935013a067449d81a38c3a116c8b1867b19761eec28a8a92833b24d449b845b11de2454304819b0c3a458c3dd84030f51066e0cd89251112079c56e8936833724dc44488ef0336094c49a419b8336066423a8b16833706642b6893d065a190c2bf893b126e425c481861f11de0b8c44486090996066c49a867b0b52169446c82c3127d066e26584f108b61aac416851f019506660cd88ef1282287c0d184d5033a0af41d7893d0c2a18c43cd87990dee06620ceca1f0c661e843b38925147e067449241a39282287c492893517062224003819d9276381c46c83171229066e4a08a1f11de250430986330f361e6437b819b1276001c4448b83126a13541d78199922a31040cc419b928223bc3198799201a381c46c82d9156d0666550879f04322b420c9c5af0e2906362988429019102262bc808918fd061e2bc8a308307063c11241818af216ec27284e10b9505ce2ba8a791a421a5c1f983810d86114a09ec4d508d60f5c7f184db08d2062c508813d046905562c788fa826f0824327413582261542099c82f0a6904be2d788fa824f009c0b082e8823701dc6914117917627ac4d4914f1425040e0bc8282811b033c05d80cd03a6023403c40f792ca255c1e1894081c723a4469821d121503766bc8b4e81af01ac0f38346815735e47654097899a115a049c3190351024630e86070cf5022e54c8a911f760fa466b404d904a0ca40c040198c86161403f8019009a02ac0b44089831e1b0a037c57315d500fe27c85af007d01861fa90b480b723fc17c403f8b4e095c175836a806f38447bf400d817a0ae42ae4001801a327c01f83dd0002367c01c8eff01c601d43438743006e046a01fceff006e3bf401f8ef9001a327c719867f00b63c0a01fc03f0702412c01f844b1e0500fe01f800d801a01bc7364043889e0c2a01fcc9f150a00046cf8039006e3bf477d843f1dfe038c33b400d9e023c0c021800d00c200fc54286d71a81018678180371dfa010c77d843f06fa018439f8eff01ce3532030d1cf006e3bf4592841280b7473c59281a6801b01841ee80371dfa010c77d837d087e00046cf818708020ffc77f8c9f1e0a039c01c8075001a19f439483cf00b614fa030cef900863bec77f80e700c2101464f81271c65018677c80371dfa3bfc07383dd1df63c140308e3503b22bbc3a0873f224a473c09b81a70a7e129460f4061806e3bf477f80e70002367c5b98aef032e071c07d804706fa019c04487410e7e449435287270cda43f41e68137022e0e6c17384f703061184310851909ce4072021c1e3006e3bf43628ef91dfe039c03083dd07f6327c0218e3280f728b426d40618896412c00086c5006e10bc09784a3085613448268ae6806f3c0c01b8efb00f639b478080011b3e29d403083dd07f638d464f8b250f9501860ec8060806f01ec73680931c6a071c0428f0301163bfc01b8ef90122061c04b82a501a6077c77b409787be10ec03389848127022c78181d90265022e2238f0280f702440c38eff00f63bec222808b01a6074477b408b81223c0477f807b1df6111453a83f91dee0b1406e407b806e3be40378c9f1c661a1c3a180e3006e2bbc77c406f82be3c0201bc0011b3e10946a08037033a066c7368e3501ee3c0a01fc0011b3e067401bcf01006e024c01f8efb03b60fec53a842e807f3bfc0008d9f007e10ec0378ef907be025a037c037030e100425740378002367c01f8c9f006e3bfc64f825f1df22dd45bb83dd150a0fc478290b50aa615342bc83810946120c03785fe80c3112c0994037806e035c3da40019e023bfc081815502b2050c7368c9f1bee000477d83f307f23be47828e330cfa1c84781807b00c238d203dc44b033207640458efc80c338cc33e800d1df6072403080e7030e021409a87351e0610f403d4135830e0a9477b8f030896279a000c1551cda050c6fb81c902b2327c0308eff01ce040c1ee843b1e0606341ff8f05001a064c71a8085026a1a340d18ef3000205cc6a041a3830e068c03dcf0700b720cc77b400182b2327c0aa8e6d028637dc0e48eff01ce040c0008f03031a0ffc0c98e35010a0f7407e8f050722124424984a1038202745b9807b0cfa1ca485f8aab00b63a9c01d81ef084a3bf20f7c09d06fa35cc52f853d05da1e1433986171299016e1ee82c700b6072489d8295032a10941d48b2b040e40b450f87e0826b04d464f41939e0a327c08183dd0332076477e8135001a061c3a08b0d054a034c2278acb1e0d06360a18df702aa39b477f8159193e3c0c21d80e716e63be401e8e3306f20c0433e867f217e064c71a818d033210aa0c9c0010922124c030808501fa2aac33482ed09fa2c22081cf010206055473641039e02056464f81031df23bfc0c98ef91dfe38cc343874301be391477d8a750235040e78081c102aa39b40ac8c9f01be07bc77d8eff150a10ec78181f30fb60e0c26d8efd094a040c3d841f3894615fc6448017089e1f5c59341ef9e02076e3628f0283833c0424e8eff090e3be40c9847502b2327c01e8e330cfe1c9440b83991df60dec53a8efc83270fb40ac8c9e81bb1f7c2e7409781ba18bc04b4187946a3c0a093cb010d0d046e6a68efc82071c844bd40c18fba)))) (q (q (q (ReplayFast.packedGroup 6 0x171c2ac406f85b21734575827700de2efc0508a2b10b20322037c06f10a602940b68bea814b0b642e685ad00de2bac2c084030d6209dc19d860d017e16f42268077014a196c03f818d085a37940dd8219064e0ba402f811680df2bac2ef833b0236063422182d900de15cc13d81af08860a0c2b9827717de049c642836901710a2e36b80c88507110c0cc427b857e2ba42e2406f84ee0b64306833b053e01dc2e6806f0cb6109c0bf8265183e09ec162835084f7090c64281611f9909de19d84de81970b8c4a480cb112506e60dc82598c6a25920dcca6b058e09642bf8adb037215fc281855e8403087410042719b2e177421c425f8112241a12cc9cf1172269c5078b0513fd095e04488f284a702244a1421594d612ec29c4105842a009a07fc60d0209021604280fe848302142d8423f810a3062098c085026108f60428668846b02143324227810a1a7a009c08500250896042866c8447021486042179f0e14c4762421582b60ba2106c8cd12ee27e2099cde30c1615fc31f8aeb1b4617bc2f68ad502660d8c11391b3064613446218415164d06760ce8b30840f127c00c42018b520fba0fcca831b7209c20fbc21d083507ce2cc842e83ab212c13b827b1d6d07460b5869a83572b1447e40879f5e150c7ca40238b5a008a042c0850f76458c4074085810a021c38583370ff50676389877e8317034410a416d8686264a0b5d1b9054505a649981e7112d04f64998081112d040608086a280330cb400c410188961a542be879681e31354438848a81db1884312890c80af0ed402b82a2807f012c58c401981e223cc32185850afe03c4076803f0ace07dc84b81990fea23dc1e18019033a220434788d1099623ec2d4813d102223c2078c6430afe1614076856701e224ec080816912a1040632085ef0bda062c6ce40f18c8217bc078816b0c860064076803f0c2217b42f59097035604040b6419d848637040e8819d06a1040630482e30ace105c08088dd111a246419d82d91b82078c1a241018b0a066427881010f4e062c46f41ab8c82190c01f80ed0b0a17bc078816b033218442f58567082e040446e868f11c905b62b38101082e234a0b4c68f12bd03c60fb8643212e16140788199216a217a095c33d19c503c60a380f1028a42e41b940ed8c8615fc32085ef01da05ac095803f03ee190c0b48567082e25720b5c4c1091202720b4c6410c2217ac0fb88e302030cec5de8dc109820832076c1f701da238c321857f072204ac01f856703ee425c486895d05c6087442b40ed867619042f58643212e182c0768169035605ac628902b08520404059816d09da0a8c1b28f7a82d706ac0b486430b0a190c19d80ed212e20040b541ab8afe190a0b4c6410bd62142095c16903ee04ac4d786410bd617bc71584d513823144302896b0b521b3c45284cb18bd05a60fb89b6825707dc4db8b8d007f00fc0fb88f9025600640b4803f03ee190c2c291630f8225240898601117105a601f810f03ee088c1038a14807f085c01f894302571904087820081db051c0788374807f190408785ef162608d40ca82170c8217b40fb8643212e03b4000803f0b5a16bc2a3894b0b0a166c53a8f92807f00fc095836f013a078c5cb865c825700fc10b810f1016425c18a90b9025607541c78fb08257425c5d88168807f07cc10b810f0c8623c4171833b122e236c01f894b03560d7c0b4812b17d106ae7c085c710160dcc0d581f9062503b61ce8a670db60f6c1258675044a006c0168373067603b453e823d0b5e3e0211ec8fb108a227211ac019042e190408785ef1626222a112c6db0cea0db210bc217044723cc0898217111a006684b833d03ea338c1ad837501e6006210bc475013a19040878611092e04ac0b4820d83c6374a0f9d09711d2043c32085ef162607ca103c641040317bc58941f38c86161432086110bd607dc84b820113a227544e683c30d9e22a40f9812b09321d5457142018c8217ac84b81130d9e220a0f9c10f03ee190c84b81f3132e26644ce8169099a078c27587650ea608342c2899483e7425c089890483df28a43688a2e83bf20cc1b840c39496271c2bd8ad880d3030c03441db8c9e2a8c37f8e3e83b313c436641d38c4e35c20e3c78b165906f6194869c8127130c6d7408f8a022932026c62921360224026809d094206643d5808f15da251a047c4a103322bb46598567094206646538949078613c440288090c3a16548b18add13f619ec3de81e50b521de43a58548809b18a43d5809d0c16329c2508cb3065606642b3808f037a2bb44788949122e13c434782e50f4e252c58a89450c8a209422c804d09a210746218343012620520dec19912ba247447b89470d1e302c4af8113104a2242047c199124e1c1c2df892e8113127c044857f0c3a19843e085c90ba216b416381bd0c02023a0decd89124d023e25081988113160c35883530afe0664044861d037a23e41e1832d093e18fc04788f10bda2e4c70a41bd8c12187435880890afe0cb424f863f15d602742f785ed0f12417429a81330e8e1d641c891b3044e0d8c82c80291292236c413894b0796062c20790031289027e26c81bd047a1b5c04f810915cd03061ce80c0833717b40cd41c58aae2a7a080c1010dbd07061a783a4834f170c0e2419d858a2a020cdc5e507ed06660cd8199033a) (ReplayFast.packedGroup 6 0xe3c3f2837103ba0c941978bc28093136c006403b80061732004c0150006195c2e885cd0ace15ec00485ad090a322c14d80ad0c1a182c85b8d788017002c00a803b07f229a201dc0030ba1002e00a80030ba20fd41fc857b176e17341ee860d00760f4c388800b00ea1a1c3a1801507ba30846a68c16802b000c2e685d10c16183c57880150332182c30784a3015d00f62a78586801b000c2e885cd0c1a0034388803b045209cc0048c2314da2eec6048b8b05520f9c21d86f2807711343b0400d801a00f4305803b0006174430685870b9a195432b8c2d16c60ffc6bc842b04f60a6a01ec00310c6173201dc0030b9a16b42e885670c1a182c2dd857b033200ec85b89608077182c307805f129a259c04e87ce801b182c00185d10ace1834307895112ae23cc4a18097111a381c6c388dc801700ec52d8049148d000e00180b100da000c0068a750caa002c377400d8006182c307800d00060664305860f07ce128c610403b807a00ec5ab40b181e602c2036c0030c16183c00ac4a314d100362518c068017180c21540038006195439b40038c6a000c00a832700160372001c00d000601b42bd824c8007003400a80c101960fe42e383dd01a6294c0008bc900062f82069c01500160d8431a860d0452182c6bc8b52818300342028bd9002a0d84006840517e101b616a8015801a01b43058567058e18340058229023602b41a380151af102b65a7830d16a501b600580ad02360b7c2f085e90f6601b2056c5e10bd20adc08d806d86122fc2029c40517b100361ee800d00a601b407980f5081a0b7408d82ff0016183430582291af203745238b2102b6053c060406d80a601b4029800d0c16286c056800b09662a745b2855b04662592056c00b0219014e3c3805e801b0034090865514620f4c340842a801b0f7432a86570bce003450f8bdf186205841fd83f302b6053c5a28a7117fe02b457a803d0772072417f862b06a607ac0cb8c37163a112c029807a801b0034036c60d0c16002c6bc822901ba0d845a9400d80da003407780d3070a0ddc1e08a351859034e32a8430801b01b450d85e50bc2034c0068b268243033c05f8a2081bb1834305822901b902c632a80b08237286c305832f1c0a2f0a086c60d0c162c8a065cbd906c22fc2060cad707722aca010c15902be1b5c01040938c9e40846ec80930e26103c2eb85ad06660cc40aa40b983ea3702059c7bb212102ae19f80a705fa02ac00585e51b0e05ac68881c302420d2a055c2d3045d0296266813481170cfc109408989fa13ec22a8012810f212c0ea81851aa1015e11480aa806f33cc02b4017970e160c043857f002e00dc31380a4806f02242bf8087002e00dc31e8b110cd5022619680870266136a043c08b003202e40a486b10afe04246ca80371b260cb431f85ed15aa0d8c82e85eb031e1b3c059808905aa073410c817307ae38bc0008021010e254c45280cb115902e6045857f1b2a00dc6c9832d0c7e17b456a836320ba17ac36780b3011208540b2820b1ef9022e2bf8cb3011200dc2bf81730b06129c10a87eb1c0a022c0cc40898afe174201bc0a9006e00a42f680b90a7218f403783af0ba20b1c5c38088817300dc29785f30a0218342fd85ed017232241c580290ba20a5421740b9806e17cc3069079006e14042fc8659017212dc01b84ff0a0200a46638c88806f00a429a87d9023602a403780290a6a41745c38127031e108c2e883c902fe04341a48c89018217442c18535025e189c57f81b91f9a18e401b412f8ba20b1c044863c824f01dc5de411b8052293208bc06f065e04341a48f7c821b02e4306880d09b502e6014829318fe02962818b268113022412f8257014a094c582888c814b0224494402d82c620d2014c0a5005a00a429880b9050e0a3c0f985cc817300b403b80290a5a18342ce817f0b8e196c213829e814b00a42988659053210d2016c6990ae615fc4b280a900de00b404cc8a7134a04bc17d402d8afe15cc4b285810ace00b44f589fd0d1e27ca016c5730afe259403785810ace00b45008a0d0d1e2822046c61b032500b6014821915421bdc38c83570afe02a40378168805315cc086808d151a045c04c81470b020234018857307ae15fc086898101722a3408b809900de171c28281fd005a00a405485670a220294150865908620ab408d8415024d046e1398177058e027435e844103c643b408d896512a618cc3098c3d0f4227fc300892682ef35ec7f38d0b1ff20f9c127411b9b7e3cfc2d785b904ba23ec46786e70b5620c2052c581011a00c42b983d70afe04344c080b9151a045c04c85c705a614140168029015201dc30682891a4641e421181f909b618b422886bd055a387426d90ed1f990266151829d0cb2098c2e68c7908610236086808d19f21cf2046c57f021a160405c8573056a01bc28882730a560e8c1d990b5022e1cec0528659161e046c14487370862049c20a87ed0d7a02340cc850d14f62cbc020846702ee0262093cbfd04b6208c7e6411b821a045c05285cc822f16042bf8117086210740d9826b0b8e0a2454341178cb2108c2f182a2821b16042b9810d0a6e09a408685810dae15fc05c8027033104362c0810d0afe15cc0378117052e173405c82650fca16347e641178852046a086c0770c1a043421482910cb502e64c084a2814b)) (q (ReplayFast.packedGroup 6 0x3438f846906aa262c6f6408b814e135c19f808b0366165456e9163058e078c3dd870b0099022e26b808a81eb03d427985a5032e06bc49482e50c3a135c8b1819d19761ef41288459131a345a0cfc1e7033d07a63dd8660802318d400840578c6a015a04cc635013106ae31a81aa827b18d409e41df8c6a255207bc63501ed077631a8d78836f18d40db41d58c6a2b4a0e8c6350fc1073631a86c8839718d442341c38c6a20e20e0c63510e506fe31a8864837b18d450b41bb8c6a27720dcc63513e506ce31a89b8835f18d44f441a98c6a225a0d0c635113d065e31a89a4832718d44d041918c6a26c20c7c63513ad063631a8982830b18d44bc417f8c6a25ca0bbc635139105d631a89f082e718d442e416b8c6a22da0b4c6351165059e31a892282b718d44c341558c6a255a0a8c63512d904fe31a88e6826b18d445341338c6a23f2097c635126504b631a8910824f18d446241258c6a2532090c63511810476341800c823718d44b3402d8ad60662012c02500590436234800c820b1b5c53581d080b30eb45838059081503f6401800c81eb07b471640eb87ae29d470f40b9867e027a01fc4b7001900464e1860913f228a401f800d0172004446684ef0b110046514803f001a357405c80fd143a270c30480eb14160cf409184d701ea004207ec9f9138603ac505858b119a0cf426c809101eb03043f040b9807e35740068a2901d6282c05c89e51bc208340b881f510d102e60758a0b067600fc26d800d064e2f7405c87e7143902e60758a0b064e27e44e1858b0172233201fc9f9145200fc68e8647138603ac50584d1013e0cec4c7861d0c12458c0ce867b0f7609f468f40ef8c3e15ba075c9c313f20b94514861d0b2a198416387bb0f861bdc385820915420ccc466821904a209d43ff898e807f00fc5058a2922c61f0c38f87bb0e161bdc0ca89c306aa0d5c0f181e913f2198c5988aa101d609d40068d5d131e1b24514846122c61eec3ac8de1200205c407784d7210503be51491630f821d9c3dd8747143a1fa4300811508f61b8c27440eb894a27e437b916504da1ae407d8aa1008a134c08781710556263c352870b05ca18240ca811901ce1da413e833281cf11d404e4027804e10240cc40dd8012027204dc00d0c8e030a001c0030135034e0018c6081a3000c0d440cb80062032063c00302cd030e001902a8163000c3d740ad8006142a04fc0030cb500262998dc3001212744e380b1155e0c3c04f4009815a1a4c26a83a710da0ec42168671093a12242fa84591b86271c215840f0186031c31a80030692136c0068d37001240847db851f0ae23b4a063c00310f5030e1d384d50856271c349849d091211ac5fe85f50fce0a5c57440c180062c2a057c003068102b600183a709aa12746c68221023a122409285ef0bf217f405785571042271c21580ad0b32099c5578d3b154e2952056c0af074e135424e827f103a159c05640af815e02c61d38d8d093a135406140af893a0e9c26a848908d608843c980af085629545fe8157027e054406880cf048e37041a640af80060e9c24e879309aa21b424784890bfa17e42fa85ef048a068452440ad874e3634110811d0f2612740c882ff013e055c09f81511f5a39447c48e0b1d0e0ff40e580fd025a3e8c7c986b301ce2c0204fc3a709aa295204bc3af0332418c53a810480fb15dc53f405f89a20032009c0c7002500fe0018da2801b003401f401585d20662006c05f002a005c00c800d067a01f40fa832d1b8208a44ac8a39013e1b3c0ac8a4080fb003400a805f007e01d6367804b8652006419e81bd0096057c4be836e80bf00546ee803f807e24aa026c1bf0b260a7a01fc8f5007e013402f8a391b9d00fe00a804d05fe0d4c00684d9007d01b6304887c807f0cfc59e8ab90692422c01f8174809b0054026890880bf005400b895880a70e5c0cc403b822631ea006c03b001a01366b3804d129d010e0728222801b242400685d3111d0036006892a807700344958043007622bc72f81e720be1b92024c029038100ee01d88a105c226fa01dc03b0087232c0f38add144900ee447881b0dc9003600680158c6a256a006c04306523774103819900a6081c4a28043040e37740cc800d013a0ca41cb803b0476246a006c049001a017c60581130029017e00b89f4808718d44ad8ddd0332081c196804300a726cc4d5809d002e378c4dd8ac31379010e00b80430092288c4ef8807118d012610380171431010e1038945040e02741968ddd03320e5c01d8a5d05c6242201dc8c30b7e378c4644015802e231a006c0171445002e2a38d5a801307bc4664003807600240058163185a00240058657001a1834114804f0696055c001816b029603ac68d815d004a010c2f085e910660c9400a400d80860024001800d080a1742006c863001a213400480030c1a195c3058b611af20a8c0758c2d10662fc2006c00b0012058c00640438012000c32b804914e6010a024ce3d0011010e004800b02c62d84431860d0c1635e200ac00900fa002c0a581630006195c305883f050a077a006c157158d002e001800b0ba2014c004400b8c16183c2518bd8801319542f38009001a000c2e6844f00f5002602480030b9a005400585e50bc200242b0800d00be1074021405f801a000c2e6844f001217842f486570c16) (ReplayFast.packedGroup 6 0x135c055808a80530044011802900ce16a410e80a700ee030400381b903c209640b98dcf02ee130c037810d1a5a1b6405683a100ae00cc11581890d1503061f781eb03b5029e014801100ce087404bcaa10dea40348b1815480cf009c0118029032a06140bf815b00ce001c23a8add0b2a458c0ce81e501ca1eec37b870b15424594331804501f6002408c82130d4a0a9a014c02901320542014c193004e065c00381b30022019c05384c315ba16548b1800901ca079416487bb03c2084c0cc82270f0209643748059082600a2011c023012e0744054c011004e181409e40a78ff2317204bc0070012075404b80f7002216a43028e1f081e06c43fc81e92041025e0ad80970c3a27da04bc027030a26240d040238046025c0b44023813207540088605000e02a40e68023014e08243af864f0b4a046c70f8059081e12b2011c027000e002412c81e1125208243e18023182102a6054806f02aa131c0d440a98fce001a053c027025d025e01381b90c3a06bc35b8660801b001c08684d50c0a00340d8867b00f7169408d4059834e015202bc10d1a56031a013c007004e0af402b80110b5219c40b6800703aa130c08e4057800e030409f405589aa04340d8807b007b06c40464027804e015c00383af00aa355401e805909aa2b0404b800680ab015c4c08006807b001c02b803d151d00ae0f0802a807b01540038057014e14c407e858121660f5c10c840303aa0964188840f09aa2bcc560845909521d6c8358753015200f41938014815306440d94055800e015c053840300a9029e02b87f3000d0236086822e80af001c23a805701ea15a202bc057000e030400885a9027d015e02b80070182002412c801109e2077429187750dfe08a42c38259094e3b8409981e1071a06ea02bc00701820c9c00485870ad2015a03bc009000d01a6066908c800f05542088007013a317a026c60708b61874339402988be046a00fc1790259001e00f8007002216a40bf818d0052056a00fc0070022169408d8027003e01340b481b9035e05d40f38124809b05d470d87310361007e013804d125201a400f807680d31b4c03b404d804e01a44938add22c616540f181e70f760b1c09081cd0e161364053804c80d3001c00880298c9a192403b82e50345001e081811b0b4e01dc00380a915f6100c107817f0a72096410c808c800f001c081811b0b4e01dc034801f0052045a00fc1b9024e06f400f8928822f045c09081838d76249a08bc45b030605a430e9163022e1eea0c1c1130f06302c3a381af0ec62622034c077031a056c0c781a0800f040c08d85a7004e05fc0ad818d00ee01a400381df1815049601d8076820704940c1855500ee14040cf81b9024e040c11d81b107220c4429b419f80ee06ac6058166831f19340898c0b02fe067c0d741839cba01dc0548167035204940c1810300bd060e2808a59138a040c37a81b1229a16841288267067205c40c7800d030600ca129c1e702d108567c581f11999082e7d28ccd03e63e520f7c21503de082c6644215842a333a127c05f036210aa122cf871992090e0fc8f90825b130c096833503d317540f4423583c238520c8c1e10e71063e0c781910019031606780bf018a1b1a119c2350d1106ae0d581a8845f054c01f41db8c0a076a01ec03d05ed088e086815309150886486802d121508560f98fa683330eec0cc4213877e0662106c3df0331082e1f2819883f30f8c0cc41f387ce06620f8c3ed033107be1f4819883db0e4c0cc41eb87c206620f0c3c30331003625e800c836310740064191883e00320c7c46f0019060e238800c82a7133c006406f8c8e0032034c06f00d1047e00b811e801f003c0cc41178c121ea2048c4c9012104162648a32813302643388193020a024c006811703620752049c077098637642ea8092820b041408bc0990ce201dc3b487bb22c606ca082c27303aa041404e40938126069204cc0a9026a075403b80270092065c2088c8080ef01dc0c781950c9a026401381510b52004408b841d15be078483185ad072206cc5198190822f054c0c74099832e063c0f38add036501de0c781950396046c2d385a502a2004403b8027022e00a40a98183013211c41788bc104b1063e09a81eb031e046a0f5c5a70b4a05440548010831f191409a818f002216a40618150831f155409a4153801a19340c9848d036504b62c884aa820b022c0a840f181222412065c133002e23da01bc8b1114a22d401b87b88143101c1468198807b0b941718176806f1c2c37b8aa113222cc2013c0a1007a0b6403780370196009a01bc0c101420cec16c806f006e00c413085cd0b821742065c0c10142128a01ec33b00de041414540278b9a174401e8026818309bc050833b05b203042e6836909aa027c87c86d7046103061218c850676054c0b080f0814307ac08d833b018213640f5811b014207b40f8833b019604b20b6cc5f02a904b60f5811b014207b40678853067605b4060800d031e04b409980ef035107b64298a8881430b642e681eb023601bc5df80a103da07ca0f5c2d90b9a01bc00885d10ace21bc2d681eb04b21efc60841ed87561a9a0f5c57b15d5063e26a818f024225dc0ba40f580120492045c0a700920cfc26b811b0022169433880f5011607aa0c4c189001907ae0dc81930c3a458c6ec87bd0f86))) (q (q (ReplayFast.packedGroup 6 0x126c00340a78032240204cc0191259025e00c8926812b00644434093803223b2047c0191261023600c89ca8117006416f4083803224ba040c63b000d01f6320800680f7006446b40778032244a01cc51b0071019e02a88bc80bb0154445405980320d22027c0191251011e2d485d8808301644404017800e32fc00b80411f21005e00b844b1f4901060038041002e02fc1678cc904323e8c24f83b703de07e41228217157d005e0038017000e0174000806500823e8c24f8abf0e2208a47c3904b04e63e4400a8379029a056436b815f009e38246db8d5f1d0a08b407c8047070e07f4119405d800e01046f182048083001c00b8ec500820174664806711e6254410e88dc80cf001c00c8fa3093e02745e984e90be21d8c033874720b2378c3a4824280bb001c00c8fa3093e1b5c0af8e8501ae01463c68051100209e40d687d280833b147d1827300823d6402e8d5f01b60a740e78cc9029a05640af8e091b6e3a141ca809505fe1a4415d90f100020aa4166405d84e61b5c0038cc901aa1a1487880e11bc601741668f370552322c00040418082357c003829717ae2ef402f8b251f49010600382731d8a3e8c0208de305b60b4c03b814d02b2057c25d807f1c1236dc7428f870036007407c838704920f5c34480011f220de411f4077839e332203ac00702a60434244839f03a604041e9808c80231cb4008406f99c2001a035c49f000d016600c88ed0d76001c00c8017099624a44da81e70c0a267c8428ae10e321c5c2d286af201a23ec02c876b0cc1015600c8183128501260038017128d0066003832d000e01bc0038049013a377402b80550032252400b807b128e236c01681d88033001c024809d1bba006403a801700d501d600380750c4a377402b801900aa1d143a6874f0dfe2e7c44981e116fd01d600380751bba015c00c8055009201dc482890d110603b40f08dbd152d01de0038017000e37542b38049013a377402b801900aa01dc22d806b0e8a1d3c3b5807d092a08040f0895c80fb1d3c8068049013a015c02a807b0ed6197446a88e30a8a1e7a03bc00700ae37542b38055009202744a4894700f6076446d406b80d6015203ac00700df01246ee801900aa22344a189190476014c006895080d7416454b80531121019e46d85a9128d012e29580fe8033001c19e806709b21b3c025812b03ea20dc00c837480ab001c037806b00ea001c035833d03ea0cb41ba8837025601bc26c86cf0033001c00c897d00a901be0358067800e1b3c2c2806680d701dc03586ad000d01ae037806b009200344da809d000e0cb403d406f800e01ac024806f002e26b2037c00700d601bc1c88017136a228c4e08969144e0784266845b0c0e2dfc61787510ea623ec3a387590eca11f40e3824e80df001c03584c9002e26d44e08a27046901ae0038049013a0cb46f1807700fa014c03580810fee1e9462888fb00de1174399408180a623cc04085a9012102064b5861d046901ae003832d00ee01f4029805f164a3e2c003807d003201dc029805f016a1d143ab8b25065a378c2888049157e10a485a80c911e6466c0b8820b1d920084035407d809223c203dcdc103c62e6203bcddd000d019e00385eb0cdd015e6f1800680ab001c1ae8bbd14c208c2024c207000d00f67c68fa9041a3e6201cc51910cd00ae7da8fbd03f23362014c579000d009e53c800680472244496890b16e223da00fc585000d003600b8007803e00340248006803f0034013801f000e002426a81970c12061449481bf057a047c011825915f2075459281e1185e3e547f1811b02c600a200fc01f00470034003834f02a601bc013811f015d007e0068007003e0ebc00484d50046169c08d82bd164a2b0407b8029801a001c1d78009011e01f47e98cf503e23f82011c00702b61874006834f00120af408f8259034226243b287530055007e011801f0372064c30e86090cf5007e0068007003e07040d98609026e047c093401f898e317c304801f0269008e0ea800d000e008c0b9811e804707540068007003e025c10c87fc803f003400381cb023d004653a808c801b009c0068029002224a40b584c7035d0046014800d0022008c00f81b88047075426380548023008c0148133001a0044302812702d2118430e82e522c632ec3dd85150a26145c2ed4023805202a2006c00d0046026401c4023800e002426a8023004e00f402c90990ad22be42c38fbe801b009c01481d5001a06bc0dc805584a62e62006c027005207540088605000e003430e81a51252049c02c807b0101003600681710cc61c4c019c7c30cc100a60148099006600e601181b3032606dc8b187bb0f7a1c2c3a987d1066500ce0148099000e015401480110c0a024c0c94029806600a4003803900ab01542de818a8073001c00480290066020c0758023164a3e5401c86a90bde141c2b485871fd100e60ca800708ea048c6e6816302c2053c67a8e971c3200e406f80f90232199c1e84033805225d400340298052001c08d808b0022059c2d28605006611fc05b815a80670b942798605000e0434696839115ee070c0ad87c50c3a165456e819d1976086c10f80e508ca118c11e86eb00b900a601381af05ca001c4948023002200cc0c285a9043a0bdc43b86fb0dea130c3b8874f021a31242938d2c8047008c0148033800e) (ReplayFast.packedGroup 6 0x6a00bc787003e14ec2d780030032005c00dc033121d005e00685ad0b5e000c3c38019002e01a400d80590a7616b448780e30a1e334c125802e803700542e6814700b2045a00bc787002e007c2d780030f0e006400d890f001a08a400a85ad0a1e2f1402c802a8037005403e401780321e1c00b80030b5e16dc2dc80d7002a009400e801b00421b5c01881e11cd637d469f80d9026100c66cc8e651bde34f407c80d903920902012c53b004a325c533824b049a07841088031019a07144ed403387b209a4062402f8a8e3282012cc950a8e325a003c019014d000e00380030125001e0348003000e00343c3856711ee16a484887bb0eda1f241c8805311e2035402040078006032c00185b70b72186c30284f1000e009403180370e3210dc47540258c3600cc18282eb11d5001e2db85b90bba186c62580630079000e2db85b90c3600bc001803500ca010a001c2e30c36182400184f1004a1bc43818307000e007c395870d078a1bd4391802f0b5e16e42d6808f00ee0c0c18290071542459411b854701f2094412e821f0b3e1b84207822503da0dfa012c007002a00bc00182e30b5e14ec22c804b012e1354027848b0912118c232810f004a0e440308d19021e159c278861b0a4a007c10f821b03c200744248c650df61bd4112877b229a1b842a58203200e01da01fcb030de9001e0598003000e186c171860909e21bc437b8849021e015c027846100d6088a003c00700ca00bc2db85b90c36010a003c00305c600fc82d87050e36001c1aa403f80060b8c30d8069007e025c027802d80a600b4278845b0d561934290403f800601a401684f105c6182430d853b009e07842a587770de211642308153007e01ac7f240698b5a032202fc04f08c2116c04b80a9044601d40128fe50922388a02bc0970097116c027402f80060b8c64685a9043a1bec37a87710e022ea42a0905a8007015c00682ff00b2012c17182730b5e14ec114895f123a191402f905b0a82151c037802f00d2094476a8ecd002e007c0018aa880df1c4c3e1909080d30bfc01782751b1d017e38187050dee1c2c38d83c70719012e0258057801a026201bc357006e0d52025c5b70b72186c0068813008700cc3c7803d9a12363c01bc1c9008500ce33c8032806b0b8c083402f9216401c48e400195760002012c141000100860a58000803b055c000401b82ba000200cc0b70001005e0578000802b0204000400f80020584013400789e20b8c30f86091b9e42440838c711976342410d821d043e001a005c4f105c6187c10f821d043618246c79091020e31c465d8d09000f1eec11c81c901ca1bdc42480850dd9000602b801900de02d4000800700160184039400b80de002c00c8139016a000434e8015002e003c592844700be1f9421880d301c1005e00c800b0272138c007c00100de02d4105400b80de02d4000806b0016005400783d907ae04a407a81648017006403780b50002001c34e806b015a002c0b2804b09b2027c0da801900de02d40008007015a01ac34e800b02ca012c3e98383001a0bca005c0190016005c01791730635005e17785fd015a0344714817a801700640568321063e0b040764001803201bc0a6819b016a1b5c056800101d60c7c1238bb9191617dc17780f71c5202f40668069095e01fc00e859d085e1e3408580788003009403780b5018e037c08183d900de02d436b8019029a066c257807f0036003405680a306420ef40008035003a01ac217878d19f203ec0eb802101d201e421a86f90016171c2cc816f010e3e2c44d80531131002e00b80650b9a00f4163808b056209cc01b817d001501ce00b8255042900be00c802f00dd00960068024805f052408c402580de01ac05a8019015a2afc3888d1b07ae009400a401980de02d4017801900de04240a48143029a01646608e491b6201cc73f402f80de2c9400c814d00ae082c1eb83d9005e033c09d40b18b5207da028c0530ac9006602b806f016a006426c80510d3a003404f80b90452016400b84850162038408e80ba8163000402c869d00323d4c75f82a90b46356405881b502c90146037806b003202d400686d700a10066037806b001a0304079801880b72764046803b83ce00ea00cc09d00ba006402984810e9a1bfc02d8b8d11e503ce0608057013a0174079811b0226174c049411b911a224c448862503c2014c70a40f39caa23a2060c0b500dd02ee7bb81f3198101f605d82ce80df009c03780c100fa02b407985cd15e2005c7c9811b041a3e240a290b91ef503ce060806f002e046c07984bb00fe3e2400e820d0ee504765bc86d50855046e08e811b00c23e4a08ecf8903e2332a08dc1f319950466076831a807f29d412a803e817f3f2466c81f31f7902ee05f8119217202ec4354119815a02dc03e41179f7a3f241068fb4806302ec01380bf09c600c41ea8ff51a0e07cc7f1405580aa22fa025c12900961f6a011c0ab01ad006600c8022800f32cc0034037803200da081c019104504060c3800681ff060400340fd80322af207dcd91000d03de350800681eb00640fd40ed8032385a075c4bf000d038600c84b281bf00643d940db9bfe001a06bd08b000d03566b580068193422400340c780324262060c643000d02de1958006816b128400340af8c6e001a056c629000d02ae31380068153)) (q (ReplayFast.packedGroup 5 0x182443e85a711c1000600380270002003a004c009001e00ac0048053000a002c00e80b0801700740038101001600143048a3b10f9002601280070202001400480190b4a00a400e806c800f000c016800312ba006400b800f000e014c00c80050006243440c82e30026187c6be8c3b1b962ce4010811502220aa43dd809b0022131422e84f505e90026004894a805b00244a4402980122412012c009128d006e001801a801f003c44880190012003c03380050226001c5b8805b0009003e0078019002b00240018055000a224c077890c801f002402e8009013a04040028053001e005444a81130072029200ac00900a6027400285a5014a2ad4657400f8012027435a8005112a29741718019121d002e00c8014800f02640018007010600140048101012e023c04a85a5099a044c138400781320014003800f0202023c03b84f305ca002c087847f176601ea005c009012e002c17c40078106000e0168007000a00a400680030032242a001c00d1026000c1398c3b1b961eec37b8b9f1092224402281110136022422e8024805b002400380050c12186c001800d0132238400c890b1afa372c140809d215900a60048049000f0024001861b000e025c002805d122e1b4c70187148017013c02686f4800f0014001861b0016144429d8019000e088402980e704021ad4469890f0c8a030c44187911b65001e00c8003000e039c483800901e21464082400781ae17ac00c8907000e037410088d30076030c441400b800600a42788005001600946e580130a3611dc036400b89e2009400f80030016017a014c0050052000c027800b8016372a014c623000a0b8c016402580061cac70040058012024c002802511e200a406588f900a6000c60887c30e3e02748428031005e2202018c00911e200142b3804711a1001600288f2805f0024478802b8e62026a002c00911e2009404e800d000a23da012c02311f2000c00488f30c3a007c478865d020a1ef41c88753016a2dfc1db80a0803b002404e4013807e2122008c1ff0025002600c800900d60164015802500b2088c008801d017d00ae26a805909120434012cb251f9900160298004802f005c0148786802f000c4ae80170c3e000c2d6802504e6206447c80830056258c2da85b3008500ae47c850f123e020c40f80c90da6224c104874d005601444a4402b80d6123a012c003002e008647c88e3043a373a00bc003002e006e4f080ff004e02344cd806b01fa27644e98091007625bc06188aa802f000c4868015804e01ac07f890f120a241c2d2809080071e1c00f87870032005c0018071002a016405f40038a7601a42d780030032) (ReplayFast.packedGroup 1 0x18001003e006400280db0156000406d8015121a17ac0618020800b00040118003001a2572000c00d000e04040048001003a00644af80050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28205 : (runProg 6 (evenMask 217) (s28205,get4 s28205 0) p28205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h31 h44 h47 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28205 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4142 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R Z6634 u104 104),Z1859,Z1859⟩,⟨Z2965,Z7242,Z2965,Z2965⟩⟩,⟨⟨Z194,(R (R (R Z4905 u20 20) u84 84) u90 90),Z194,Z194⟩,⟨Z1089,Z6042,Z1089,Z1089⟩,⟨(R Z2162 u44 44),Z6780,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3353,(R Z7446 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5089 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z6242,Z1355,Z1355⟩,⟨(R u121 Z2538 121),(R (R Z6875 u47 47) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R (R Z7593 u28 28) u44 44),Z3572,Z3572⟩⟩,⟨⟨Z620,Z5273,Z620,Z620⟩,⟨(R u65 Z1689 65),Z6426,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2704 120),(R Z7048 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3803,(R (R Z7740 u28 28) u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4176 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z5784,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,(R (R Z6674 u44 44) u104 104),Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R Z7285 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4944 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1127 u118 118),(R Z6084 u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2288 76),(R Z6809 u31 31),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3412,Z7478,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1391,Z6294,Z1391,Z1391⟩,⟨Z2581,Z6920,Z2581,Z2581⟩,⟨Z3620,Z7621,Z3620,Z3620⟩⟩,⟨⟨Z679,(R (R Z5338 u90 90) u93 93),Z679,Z679⟩,⟨(R u102 Z1743 102),(R Z6474 u104 104),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2770 u118 118),Z7100,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3863,(R Z7757 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4282 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5968,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z6719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u128 128),Z7337,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z5019,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z6138,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2348,(R (R Z6839 u28 28) u31 31),Z2348,Z2348⟩,⟨Z3456,(R Z7524 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5136 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6338 u47 47),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2620,(R Z6961 u28 28),Z2620,Z2620⟩,⟨Z3691,(R (R Z7657 u31 31) u47 47),Z3691,Z3691⟩⟩,⟨⟨Z703,(R Z5403 u90 90),Z703,Z703⟩,⟨Z1771,Z6532,Z1771,Z1771⟩,⟨(R u120 Z2858 120),Z7145,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3885,(R (R Z7782 u31 31) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4452,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z6006,Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7384 u44 44),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5067 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z6196 u28 28),Z1235,Z1235⟩,⟨(R (R Z2451 u112 112) u127 127),Z6856,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3521,Z7550,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5181 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1637,(R Z6386 u44 44),Z1637,Z1637⟩,⟨Z2663,(R Z7003 u31 31),Z2663,Z2663⟩,⟨Z3756,(R Z7707 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z754,Z5494,Z754,Z754⟩,⟨Z1821,(R Z6566 u28 28),Z1821,Z1821⟩,⟨(R u121 Z2949 121),(R Z7170 u47 47),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4100,(R (R Z7824 u47 47) u104 104),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4151 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5623 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u104 104),(R Z6642 u47 47),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7252 u28 28) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4909 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,Z6050,Z1104,Z1104⟩,⟨Z2183,Z6786,Z2183,Z2183⟩,⟨Z3372,(R Z7455 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5094 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,(R Z6256 u28 28),Z1368,Z1368⟩,⟨(R u121 Z2547 121),(R Z6879 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7598 u31 31),Z3589,Z3589⟩⟩,⟨⟨Z632,Z5290,Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z6434 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z7061,Z2719,Z2719⟩,⟨Z3830,(R (R Z7744 u28 28) u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4192 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5805 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1968 102),(R Z6686 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z3048 121),(R Z7298 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z294,Z4956,Z294,Z294⟩,⟨(R u7 Z1135 7),Z6098,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6814 u44 44),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3422,(R Z7492 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,Z6308,Z1427,Z1427⟩,⟨Z2586,Z6925,Z2586,Z2586⟩,⟨Z3642,(R Z7625 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z683,(R Z5361 u90 90),Z683,Z683⟩,⟨(R u102 Z1750 102),(R Z6484 u47 47),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u62 Z2790 62),Z7112,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R (R Z7762 u28 28) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4316 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5976,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z6725,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3188 62),(R (R Z7353 u28 28) u31 31),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z328 71),Z5031,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,(R Z6158 u47 47),Z1184,Z1184⟩,⟨(R u62 (R u48 Z2360 48) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3473,(R (R Z7528 u28 28) u47 47),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5152 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6354,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2634,(R Z6973 u31 31),Z2634,Z2634⟩,⟨Z3710,(R Z7673 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z710 7),(R Z5429 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R Z6542 u28 28),Z1779,Z1779⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7153 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4050 u20 20) u84 84),(R (R (R Z7787 u31 31) u44 44) u104 104),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),(R Z6014 u44 44),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2115 121),(R Z6759 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7406 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),Z6206,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R Z6860 u47 47),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64)⟩,⟨Z3545,(R (R Z7557 u44 44) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z595 76),(R Z5202 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1644,Z6398,Z1644,Z1644⟩,⟨Z2668,Z7016,Z2668,Z2668⟩,⟨Z3763,(R Z7715 u47 47),Z3763,Z3763⟩⟩,⟨⟨(R u48 Z778 48),(R Z5519 u93 93),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1828,(R Z6578 u31 31),Z1828,Z1828⟩,⟨(R u121 Z2953 121),Z7195,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4116,(R Z7830 u47 47),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4160 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5681,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z6652,Z1885,Z1885⟩,⟨Z3018,(R (R Z7261 u31 31) u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4915 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R Z6062 u28 28),Z1110,Z1110⟩,⟨Z2204,(R Z6790 u47 47),Z2204,Z2204⟩,⟨Z3378,Z7468,Z3378,Z3378⟩⟩,⟨⟨Z450,(R (R Z5100 u20 20) u84 84),Z450,Z450⟩,⟨Z1374,Z6268,Z1374,Z1374⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,⟨Z3595,(R Z7607 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z650 u93 93),Z5305,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,Z6448,Z1712,Z1712⟩,⟨Z2738,(R Z7073 u31 31),Z2738,Z2738⟩,⟨Z3839,(R (R Z7749 u28 28) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4216,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5833,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6694 u44 44),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7309,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4974 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z6112,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2325,(R Z6824 u104 104),Z2325,Z2325⟩,⟨Z3428,Z7505,Z3428,Z3428⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5123 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1464,(R Z6316 u31 31),Z1464,Z1464⟩,⟨Z2602,(R Z6937 u31 31),Z2602,Z2602⟩,⟨Z3649,(R Z7639 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z692,(R Z5380 u90 90),Z692,Z692⟩,⟨(R u102 Z1756 102),(R Z6500 u31 31),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2837,(R (R Z7128 u28 28) u31 31),Z2837,Z2837⟩,⟨Z3877,(R (R Z7767 u28 28) u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5988,Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z6732,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3198 126),(R (R Z7358 u28 28) u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z6168,Z1210,Z1210⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6847 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3498,(R (R Z7535 u31 31) u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6364 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2646,(R Z6982 u28 28),Z2646,Z2646⟩,⟨Z3718,(R Z7686 u47 47),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z739 71),(R Z5464 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1792,(R Z6548 u28 28),Z1792,Z1792⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7157,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4058 u90 90),(R Z7799 u44 44),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨(R Z1075 u93 93),Z6022,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2128 121),(R Z6769 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7417,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z6218 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),(R Z6864 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7574 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z599,Z5218,Z599,Z599⟩,⟨(R Z1656 u128 128),Z6408,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7023 u44 44),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3780,Z7722,Z3780,Z3780⟩⟩,⟨⟨(R u76 Z790 76),(R Z5549 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1837,(R (R Z6586 u31 31) u44 44),Z1837,Z1837⟩,⟨(R u121 Z2957 121),Z7209,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7838 u44 44),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4169 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5762,Z864,Z864⟩,⟨(R u102 Z1902 102),(R Z6662 u47 47),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3022 57),(R Z7275 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4927,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1119,Z6070,Z1119,Z1119⟩,⟨(R (R Z2214 u44 44) u47 47),Z6800,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3385,Z7472,Z3385,Z3385⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1385,(R Z6278 u44 44),Z1385,Z1385⟩,⟨Z2572,Z6895,Z2572,Z2572⟩,⟨Z3615,(R Z7615 u47 47),Z3615,Z3615⟩⟩,⟨⟨Z654,(R (R Z5318 u90 90) u107 107),Z654,Z654⟩,⟨(R Z1734 u38 38),(R Z6460 u31 31),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2761,Z7088,Z2761,Z2761⟩,⟨Z3858,(R Z7753 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4245,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5958,Z935,Z935⟩,⟨(R u7 Z1981 7),(R Z6708 u47 47),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,Z7325,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z319 71),Z4997,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z6124,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2344,Z6831,Z2344,Z2344⟩,⟨Z3445,(R Z7513 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5130 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6328,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u118 118),(R Z6949 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3665,(R (R Z7648 u28 28) u44 44),Z3665,Z3665⟩⟩,⟨⟨Z699,(R (R Z5388 u90 90) u107 107),Z699,Z699⟩,⟨Z1766,(R Z6516 u104 104),Z1766,Z1766⟩,⟨(R u63 Z2843 63),(R Z7138 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3881,(R Z7776 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4400 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5996 u31 31),Z1038,Z1038⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z7377,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5061 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1223 120),Z6182,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6852 u31 31) u44 44),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3505,Z7546,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5166 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6374,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R (R Z6992 u28 28) u31 31),Z2658,Z2658⟩,⟨Z3735,(R (R Z7692 u28 28) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),(R Z5475 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),(R (R Z6554 u28 28) u44 44),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2945 57),Z7161,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4084,(R (R Z7809 u47 47) u104 104),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4686,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1080,Z6032,Z1080,Z1080⟩,⟨Z2145,(R Z6774 u104 104),Z2145,Z2145⟩,⟨Z3339,Z7437,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6234,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z6869 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z7589 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z609,Z5245,Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z6416 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),(R Z7029 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3787,(R (R Z7735 u28 28) u31 31),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z801 76),(R Z5575 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1852,(R Z6610 u104 104),Z1852,Z1852⟩,⟨(R u121 Z2961 121),(R Z7218 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7845 u44 44) u104 104),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4144 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5609,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R Z6636 u104 104),Z1860,Z1860⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7243 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4906 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1092,Z6044,Z1092,Z1092⟩,⟨Z2164,Z6781,Z2164,Z2164⟩,⟨Z3355,(R Z7447 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5090 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6244,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2541 121),(R Z6876 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R (R Z7594 u28 28) u47 47),Z3574,Z3574⟩⟩,⟨⟨Z621,Z5275,Z621,Z621⟩,⟨(R u65 Z1692 65),Z6428,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2706,Z7056,Z2706,Z2706⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4182 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z5790 u107 107),Z897,Z897⟩,⟨(R u102 Z1955 102),(R (R Z6678 u47 47) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3033 57),(R Z7288 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4946 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1128 u118 118),(R Z6086 u44 44),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6810,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3413,(R (R Z7479 u44 44) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1392,Z6298,Z1392,Z1392⟩,⟨Z2582,Z6921,Z2582,Z2582⟩,⟨Z3627,Z7622,Z3627,Z3627⟩⟩,⟨⟨Z680,(R Z5342 u90 90),Z680,Z680⟩,⟨(R u102 Z1744 102),(R Z6476 u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2771,Z7101,Z2771,Z2771⟩,⟨Z3864,(R (R (R Z7759 u28 28) u44 44) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4290 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5970,Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6721 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3123 u128 128),(R Z7340 u47 47),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5021 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z6146,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6840 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3469,(R Z7525 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1584,(R Z6340 u47 47),Z1584,Z1584⟩,⟨Z2623,(R Z6962 u31 31),Z2623,Z2623⟩,⟨Z3696,Z7667,Z3696,Z3696⟩⟩,⟨⟨Z704,(R Z5406 u90 90),Z704,Z704⟩,⟨Z1773,(R (R Z6534 u28 28) u31 31),Z1773,Z1773⟩,⟨Z2863,Z7146,Z2863,Z2863⟩,⟨Z3886,(R (R Z7783 u31 31) u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,Z6008,Z1050,Z1050⟩,⟨(R u57 Z2097 57),Z6756,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7385 u47 47),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5068 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z6198 u31 31),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6857,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3522,(R Z7552 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5183 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1638,(R Z6390 u47 47),Z1638,Z1638⟩,⟨Z2664,(R Z7007 u31 31),Z2664,Z2664⟩,⟨Z3759,Z7712,Z3759,Z3759⟩⟩,⟨⟨Z758,Z5495,Z758,Z758⟩,⟨Z1822,(R Z6568 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z7181,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4106,(R (R Z7827 u44 44) u47 47),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4152 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5641,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u104 104),(R Z6644 u47 47),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7253 u28 28) u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4911 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z6054,Z1105,Z1105⟩,⟨Z2185,Z6787,Z2185,Z2185⟩,⟨Z3373,(R (R Z7457 u31 31) u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5096 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z6260 u31 31),Z1370,Z1370⟩,⟨(R u121 Z2548 121),(R Z6880 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7599 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R Z646 u93 93),Z5298,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z6438 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,Z7062,Z2729,Z2729⟩,⟨Z3833,(R (R Z7745 u28 28) u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z5809 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6688 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4960,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z6100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z6815 u47 47),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3424,Z7495,Z3424,Z3424⟩⟩,⟨⟨Z493,(R (R Z5119 u20 20) u84 84),Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z6310 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2589,Z6926,Z2589,Z2589⟩,⟨Z3644,(R (R Z7627 u44 44) u47 47),Z3644,Z3644⟩⟩,⟨⟨Z685,(R Z5374 u90 90),Z685,Z685⟩,⟨(R u102 Z1751 102),Z6486,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7115 u47 47),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3874,(R (R (R Z7763 u28 28) u44 44) u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4332,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5978,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6726 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3189 62),(R Z7355 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z329 71),Z5034,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),(R Z6160 u47 47),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R (R Z6844 u28 28) u44 44),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3489,(R Z7529 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5153 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6356,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2637,Z6976,Z2637,Z2637⟩,⟨Z3713,(R Z7674 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),Z5437,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R Z6544 u28 28),Z1782,Z1782⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7154 u44 44),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R (R Z4052 u20 20) u84 84),(R (R Z7789 u31 31) u104 104),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z6016 u44 44),Z1072,Z1072⟩,⟨(R u121 Z2117 121),(R Z6760 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,(R Z7407 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z6210,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),Z6861,(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,⟨Z3546,(R Z7559 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z596 76),(R Z5203 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1649,Z6400,Z1649,Z1649⟩,⟨Z2669,(R Z7017 u104 104),Z2669,Z2669⟩,⟨Z3775,(R Z7718 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R Z779 u12 12),(R Z5530 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1830,(R Z6580 u31 31),Z1830,Z1830⟩,⟨(R u121 Z2954 121),Z7196,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4121 u20 20) u84 84),(R (R Z7833 u44 44) u104 104),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4165 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5685,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),(R Z6653 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7267 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z247,(R (R Z4916 u20 20) u84 84),Z247,Z247⟩,⟨Z1113,(R Z6064 u28 28),Z1113,Z1113⟩,⟨Z2209,Z6791,Z2209,Z2209⟩,⟨Z3380,(R Z7469 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z459,(R (R (R Z5102 u20 20) u84 84) u93 93),Z459,Z459⟩,⟨Z1375,Z6269,Z1375,Z1375⟩,⟨Z2561,(R Z6891 u28 28),Z2561,Z2561⟩,⟨Z3596,Z7612,Z3596,Z3596⟩⟩,⟨⟨(R Z651 u93 93),Z5308,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1715,Z6452,Z1715,Z1715⟩,⟨(R Z2740 u61 61),Z7075,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3840,(R (R Z7750 u28 28) u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5858,Z917,Z917⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6698 u44 44),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7314,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4977 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z6114,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,(R Z6825 u44 44),Z2332,Z2332⟩,⟨Z3430,Z7506,Z3430,Z3430⟩⟩,⟨⟨Z519,(R (R Z5125 u20 20) u84 84),Z519,Z519⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6318,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2607 u118 118),Z6939,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3651,(R Z7645 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z693,(R (R Z5382 u90 90) u107 107),Z693,Z693⟩,⟨(R u102 Z1757 102),Z6508,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2839 63),(R Z7130 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3878,(R Z7770 u31 31),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5990 u28 28),Z1027,Z1027⟩,⟨(R u48 Z2035 48),Z6733,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z3199 126),(R (R Z7359 u28 28) u47 47),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5058 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1212 120),Z6172,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2384 126),(R Z6849 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,(R (R Z7536 u31 31) u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,(R Z6366 u31 31),Z1606,Z1606⟩,⟨Z2647,(R Z6983 u31 31),Z2647,Z2647⟩,⟨Z3719,(R (R Z7688 u28 28) u31 31),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z740 71),Z5467,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),(R (R Z6549 u28 28) u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2939 57),(R Z7158 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4060 u90 90),(R Z7800 u47 47),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4616 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z6026,Z1076,Z1076⟩,⟨(R Z2131 u107 107),(R Z6770 u31 31),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3325,(R Z7418 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6224 u47 47),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2512 57),(R Z6865 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z7578 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z602,(R Z5233 u93 93),Z602,Z602⟩,⟨(R Z1657 u128 128),(R Z6409 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2693 120),(R Z7024 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3782,(R Z7725 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5557 u93 93) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1846,(R (R Z6592 u31 31) u47 47),Z1846,Z1846⟩,⟨(R u121 Z2958 121),(R Z7210 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7839 u44 44),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4170 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5766,Z873,Z873⟩,⟨(R u102 Z1903 102),(R Z6664 u47 47),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7278 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z271 u38 38),Z4931,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1124 u118 118),Z6074,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2282,(R Z6801 u104 104),Z2282,Z2282⟩,⟨Z3386,(R Z7474 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,(R Z6284 u47 47),Z1388,Z1388⟩,⟨Z2573,Z6911,Z2573,Z2573⟩,⟨Z3616,(R Z7618 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z657,(R Z5321 u90 90),Z657,Z657⟩,⟨(R Z1735 u38 38),Z6462,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2766 u118 118),Z7089,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3859,(R (R Z7754 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z5962,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),Z6713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3117,Z7326,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z320 71),Z5000,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z6130 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2345,Z6833,Z2345,Z2345⟩,⟨Z3446,(R Z7517 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5132 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),(R Z6330 u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z6950 u31 31),Z2613,Z2613⟩,⟨Z3670,(R (R Z7649 u28 28) u47 47),Z3670,Z3670⟩⟩,⟨⟨Z700,(R Z5391 u90 90),Z700,Z700⟩,⟨Z1767,(R Z6522 u47 47),Z1767,Z1767⟩,⟨(R u120 Z2852 120),(R Z7139 u31 31),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3882,(R (R Z7777 u31 31) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,Z5998,Z1041,Z1041⟩,⟨(R u57 Z2086 57),Z6742,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7378 u104 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5063 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),Z6186,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z6853 u31 31) u47 47),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3506,(R Z7547 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5170 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1633,Z6377,Z1633,Z1633⟩,⟨Z2660,(R Z6994 u28 28),Z2660,Z2660⟩,⟨Z3737,(R (R Z7693 u28 28) u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R Z5477 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R (R Z6558 u28 28) u47 47),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2946 57),Z7162,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4086 u107 107),(R Z7810 u104 104),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4696,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1082,Z6034,Z1082,Z1082⟩,⟨(R Z2157 u44 44),(R Z6775 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3341,Z7438,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),Z6236,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2521 57),(R Z6871 u47 47),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,(R Z7590 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z612,Z5252,Z612,Z612⟩,⟨(R u1 Z1666 1),Z6422,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2698 120),(R Z7033 u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3789,(R (R (R Z7737 u28 28) u31 31) u44 44),Z3789,Z3789⟩⟩,⟨⟨(R Z808 u112 112),(R Z5579 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1853,(R Z6614 u44 44),Z1853,Z1853⟩,⟨(R u121 Z2962 121),Z7221,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z7846 u47 47) u104 104),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4149 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5611,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1864,(R Z6637 u44 44),Z1864,Z1864⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1095,Z6046,Z1095,Z1095⟩,⟨Z2173,Z6782,Z2173,Z2173⟩,⟨Z3357,(R (R Z7448 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5092 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6248,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2542 121),(R Z6877 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R Z7595 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z626,(R Z5279 u107 107),Z626,Z626⟩,⟨(R u65 Z1698 65),(R Z6430 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2709 120),(R Z7058 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3817,(R Z7742 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z5794 u107 107),Z909,Z909⟩,⟨(R u102 Z1957 102),(R (R Z6680 u47 47) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3034 57),Z7295,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4947 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,(R Z6090 u47 47),Z1129,Z1129⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,⟨Z3415,(R Z7481 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5115 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,Z6302,Z1393,Z1393⟩,⟨Z2584,(R Z6922 u28 28),Z2584,Z2584⟩,⟨Z3633,(R (R Z7623 u44 44) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z681,(R Z5350 u90 90),Z681,Z681⟩,⟨Z1746,(R Z6478 u44 44),Z1746,Z1746⟩,⟨(R u62 Z2777 62),(R Z7102 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3866,(R (R (R Z7760 u28 28) u47 47) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,Z5972,Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z6722 u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7346,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5027 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z6150 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2354 62),(R Z6841 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3471,(R (R Z7526 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5149 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1585,Z6342,Z1585,Z1585⟩,⟨Z2625,Z6965,Z2625,Z2625⟩,⟨Z3707,(R Z7668 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z705,(R Z5410 u90 90),Z705,Z705⟩,⟨Z1776,(R (R Z6536 u28 28) u31 31),Z1776,Z1776⟩,⟨(R Z2877 u127 127),(R Z7147 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z3903 u20 20) u84 84),(R (R Z7784 u31 31) u47 47),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4464,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R Z6010 u104 104),Z1053,Z1053⟩,⟨(R u57 Z2099 57),Z6757,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z7404,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5069 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z6200 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6858 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3524,(R Z7553 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5185 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1640,(R Z6392 u47 47),Z1640,Z1640⟩,⟨Z2665,Z7010,Z2665,Z2665⟩,⟨Z3760,(R Z7713 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u48 Z768 48),Z5497,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1824,(R Z6576 u31 31),Z1824,Z1824⟩,⟨(R u121 Z2951 121),Z7182,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4108,(R Z7828 u44 44),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u104 104),Z6646,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7254 u28 28) u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z6056,Z1107,Z1107⟩,⟨Z2187,(R Z6788 u104 104),Z2187,Z2187⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R Z5097 u20 20) u84 84),Z436,Z436⟩,⟨Z1372,Z6264,Z1372,Z1372⟩,⟨(R u121 Z2550 121),(R Z6881 u47 47),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R (R Z7601 u31 31) u44 44),Z3593,Z3593⟩⟩,⟨⟨Z647,Z5299,Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z6440 u47 47),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2731,Z7070,Z2731,Z2731⟩,⟨Z3835,(R Z7747 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4200 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5812 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6690 u44 44) u47 47),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7301,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4961,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z6106,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6820 u31 31),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3425,(R Z7502 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5121 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R Z6312 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2590,Z6934,Z2590,Z2590⟩,⟨Z3645,(R Z7633 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z686,(R Z5376 u90 90),Z686,Z686⟩,⟨Z1752,Z6490,Z1752,Z1752⟩,⟨Z2825,Z7122,Z2825,Z2825⟩,⟨Z3875,(R (R Z7764 u28 28) u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5982,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6727 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),(R Z7356 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z330 71),Z5045,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6162,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u62 Z2367 62),(R (R Z6845 u28 28) u47 47),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,(R Z7532 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5155 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6360,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2642,(R Z6978 u44 44),Z2642,Z2642⟩,⟨Z3715,(R Z7675 u47 47),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z733 71),Z5444,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R Z6545 u28 28),Z1787,Z1787⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7155 u47 47),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z4054,(R (R (R Z7791 u31 31) u44 44) u47 47),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4506,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u93 93),(R Z6018 u47 47),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2119 121),(R Z6761 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7413 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),Z6212,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),Z6862,(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64)⟩,⟨Z3547,(R Z7569 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z597 76),(R Z5206 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1654 u128 128),Z6402,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2674,(R Z7018 u44 44),Z2674,Z2674⟩,⟨Z3776,(R Z7719 u44 44),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z785 76),(R Z5543 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1831,(R (R Z6582 u31 31) u104 104),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z7197 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4122 u20 20) u84 84),(R (R Z7834 u47 47) u104 104),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4166 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5756 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1899 102),(R Z6654 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3020 57),(R Z7273 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z268,(R (R Z4917 u20 20) u84 84),Z268,Z268⟩,⟨Z1114,(R Z6066 u31 31),Z1114,Z1114⟩,⟨(R (R Z2210 u44 44) u47 47),Z6793,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3382,(R Z7470 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z460,(R (R (R Z5103 u20 20) u84 84) u93 93),Z460,Z460⟩,⟨Z1376,Z6272,Z1376,Z1376⟩,⟨Z2566,(R Z6892 u31 31),Z2566,Z2566⟩,⟨Z3613,(R Z7613 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z652,(R Z5315 u90 90),Z652,Z652⟩,⟨Z1720,(R Z6454 u28 28),Z1720,Z1720⟩,⟨(R Z2741 u61 61),Z7076,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3841,(R (R Z7751 u28 28) u47 47),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z35,Z4236,Z35,Z35⟩,⟨Z928,Z5954,Z928,Z928⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6700 u44 44),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7322 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4986,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z6118,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z6826 u47 47),Z2336,Z2336⟩,⟨Z3441,(R Z7508 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5128 u20 20) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6322,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2608 u118 118),Z6940,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3661,(R Z7646 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z695,(R (R Z5384 u90 90) u107 107),Z695,Z695⟩,⟨Z1762,Z6512,Z1762,Z1762⟩,⟨(R u63 Z2840 63),(R Z7131 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3879,(R (R Z7772 u31 31) u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4370 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R Z5992 u28 28),Z1028,Z1028⟩,⟨(R u48 Z2048 48),(R Z6738 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z3205 126),(R Z7364 u31 31),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,(R (R (R Z5059 u20 20) u84 84) u93 93),Z334,Z334⟩,⟨(R u120 Z1217 120),Z6176,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6850 u31 31),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3501,(R Z7537 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z6368 u31 31),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2649,Z6986,Z2649,Z2649⟩,⟨Z3722,(R Z7690 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),Z5468,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R (R Z6550 u28 28) u104 104),Z1814,Z1814⟩,⟨(R u57 Z2940 57),(R Z7159 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4064,(R Z7804 u44 44),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4644,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,Z6028,Z1077,Z1077⟩,⟨Z2136,Z6771,Z2136,Z2136⟩,⟨Z3326,Z7427,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,Z6226,Z1296,Z1296⟩,⟨(R u57 Z2515 57),(R Z6866 u47 47),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7582,Z3563,Z3563⟩⟩,⟨⟨Z603,Z5242,Z603,Z603⟩,⟨(R Z1658 u128 128),(R Z6410 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2694,(R (R Z7027 u44 44) u104 104),Z2694,Z2694⟩,⟨Z3783,(R (R Z7727 u44 44) u47 47),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z796 76),(R Z5560 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1847,(R Z6600 u31 31),Z1847,Z1847⟩,⟨(R u121 Z2959 121),(R Z7211 u44 44),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z7843 u44 44) u47 47) u104 104),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4171 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5777,Z882,Z882⟩,⟨(R u102 Z1905 102),Z6665,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7279 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z287,Z4933,Z287,Z287⟩,⟨(R Z1125 u118 118),Z6077,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u76 Z2283 76),(R Z6802 u44 44),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3388,(R Z7475 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z6286,Z1389,Z1389⟩,⟨Z2576,(R Z6912 u104 104),Z2576,Z2576⟩,⟨Z3618,(R Z7619 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z663,(R Z5322 u90 90),Z663,Z663⟩,⟨(R u102 Z1739 102),Z6466,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2767 u118 118),(R Z7090 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3860,(R (R Z7755 u28 28) u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4262 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5964,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),Z6715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u128 128),Z7332,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z6134 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2346,(R Z6834 u104 104),Z2346,Z2346⟩,⟨Z3451,(R Z7518 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5133 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1542 126),(R Z6332 u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2616,Z6952,Z2616,Z2616⟩,⟨Z3689,(R Z7654 u31 31),Z3689,Z3689⟩⟩,⟨⟨Z701,(R Z5392 u90 90),Z701,Z701⟩,⟨Z1768,(R Z6524 u47 47),Z1768,Z1768⟩,⟨(R u120 Z2854 120),(R (R Z7140 u31 31) u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3883,(R (R Z7778 u31 31) u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4416 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z6002,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6745 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7380 u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1228 120),Z6188,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6854 u31 31),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3517,(R Z7548 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5178 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1634,Z6378,Z1634,Z1634⟩,⟨Z2661,(R Z6995 u28 28),Z2661,Z2661⟩,⟨Z3739,(R Z7699 u31 31),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z749 71),(R Z5479 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R (R Z6560 u28 28) u47 47),Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R (R Z7163 u44 44) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4092,(R Z7813 u44 44),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4716,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1083,Z6038,Z1083,Z1083⟩,⟨(R Z2159 u44 44),(R Z6776 u47 47),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3351,(R Z7439 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6238,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2522 57),Z6873,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,(R Z7591 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z615,Z5256,Z615,Z615⟩,⟨(R u1 Z1672 1),Z6424,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,Z7046,Z2700,Z2700⟩,⟨Z3799,(R (R (R Z7738 u28 28) u31 31) u47 47),Z3799,Z3799⟩⟩,⟨⟨Z811,(R Z5582 u93 93),Z811,Z811⟩,⟨Z1854,(R Z6620 u47 47),Z1854,Z1854⟩,⟨(R u121 Z2963 121),(R Z7222 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z7849 u44 44) u47 47),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4150 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5615,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1865 u104 104),(R Z6638 u44 44),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7251 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4908 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z6048,Z1103,Z1103⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,⟨Z3359,(R (R Z7449 u28 28) u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z6252,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2544 121),(R (R Z6878 u44 44) u47 47),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z629,(R Z5283 u107 107),Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z6432 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u84 84),(R Z7059 u31 31),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3823,(R (R Z7743 u28 28) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4190 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5802 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1959 102),(R Z6682 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z3046 121),(R Z7297 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4950 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1132 7),(R Z6092 u47 47),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2304,(R Z6813 u104 104),Z2304,Z2304⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z484,(R (R Z5117 u20 20) u84 84),Z484,Z484⟩,⟨(R u76 Z1426 76),Z6304,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2585,(R Z6923 u31 31),Z2585,Z2585⟩,⟨Z3635,(R (R Z7624 u47 47) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z682,(R Z5358 u90 90),Z682,Z682⟩,⟨(R u102 Z1749 102),(R Z6482 u47 47),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u62 Z2781 62),(R Z7109 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R Z7761 u28 28) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z5974,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z6723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7347,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z5030,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z6154 u44 44),Z1182,Z1182⟩,⟨(R u62 Z2358 62),(R Z6842 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,(R (R Z7527 u28 28) u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5151 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1600 u93 93),Z6348,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2632,(R Z6972 u28 28),Z2632,Z2632⟩,⟨Z3708,(R Z7669 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z707 7),(R Z5413 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,(R Z6538 u28 28),Z1777,Z1777⟩,⟨(R u120 Z2911 120),Z7152,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3923,(R Z7786 u31 31),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4474,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R Z6012 u104 104),Z1056,Z1056⟩,⟨(R u57 Z2100 57),Z6758,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z7405,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5071 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z6202,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2469 48),(R Z6859 u44 44),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3525,(R Z7554 u47 47),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5188 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1643,Z6394,Z1643,Z1643⟩,⟨Z2666,(R Z7011 u104 104),Z2666,Z2666⟩,⟨Z3762,(R Z7714 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u48 Z774 48),Z5504,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1825,(R Z6577 u31 31),Z1825,Z1825⟩,⟨(R u121 Z2952 121),(R Z7183 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4114,(R Z7829 u44 44),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5667,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6650,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7259 u31 31),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4913 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z6060,Z1108,Z1108⟩,⟨Z2188,(R Z6789 u44 44),Z2188,Z2188⟩,⟨Z3376,(R Z7463 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z440,(R (R Z5098 u20 20) u84 84),Z440,Z440⟩,⟨Z1373,Z6266,Z1373,Z1373⟩,⟨(R u121 Z2551 121),(R Z6882 u47 47),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7606,Z3594,Z3594⟩⟩,⟨⟨(R Z649 u93 93),Z5301,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,Z6446,Z1706,Z1706⟩,⟨Z2735,(R Z7072 u28 28),Z2735,Z2735⟩,⟨Z3837,(R Z7748 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z5826,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z6692 u44 44) u47 47),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3071,Z7308,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R Z4971 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z6108,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2320 u61 61),Z6823,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3427,(R Z7503 u31 31),Z3427,Z3427⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5122 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6314 u31 31),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2596,(R Z6936 u28 28),Z2596,Z2596⟩,⟨Z3647,Z7637,Z3647,Z3647⟩⟩,⟨⟨Z689,(R Z5377 u90 90),Z689,Z689⟩,⟨(R u102 Z1755 102),Z6492,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2836 63),(R Z7123 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3876,(R (R Z7766 u28 28) u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5984,Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z6728 u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7357 u28 28) u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z5052,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6164,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u126 Z2380 126),(R Z6846 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3495,(R Z7533 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1604 u127 127),(R Z6362 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2645,(R Z6979 u47 47),Z2645,Z2645⟩,⟨Z3716,Z7677,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z736 71),Z5449,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z6546 u28 28),Z1788,Z1788⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7156,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z4056,(R (R Z7795 u31 31) u47 47),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u93 93),(R Z6020 u47 47),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7416,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z6214 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,Z6863,Z2507,Z2507⟩,⟨Z3548,Z7572,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z598 76),Z5216,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1655 u128 128),Z6404,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2680,(R Z7019 u47 47),Z2680,Z2680⟩,⟨Z3778,(R Z7720 u47 47),Z3778,Z3778⟩⟩,⟨⟨Z787,(R Z5545 u93 93),Z787,Z787⟩,⟨Z1834,(R (R Z6584 u31 31) u104 104),Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z7208,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7837 u44 44) u47 47),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4168 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5759 u107 107),Z859,Z859⟩,⟨(R u102 Z1900 102),(R Z6658 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3021 57),(R Z7274 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4919 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1116,(R Z6068 u31 31),Z1116,Z1116⟩,⟨(R (R Z2212 u44 44) u47 47),Z6799,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3384,(R Z7471 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,(R Z6276 u104 104),Z1384,Z1384⟩,⟨Z2567,Z6894,Z2567,Z2567⟩,⟨Z3614,(R Z7614 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z653,(R Z5317 u90 90),Z653,Z653⟩,⟨Z1726,(R Z6456 u28 28),Z1726,Z1726⟩,⟨(R Z2744 u61 61),(R Z7077 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3854,(R Z7752 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z5956,Z932,Z932⟩,⟨Z1977,(R Z6702 u47 47),Z1977,Z1977⟩,⟨Z3106,(R Z7323 u31 31),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z318 71),Z4989,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z6122,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2342,(R Z6829 u28 28),Z2342,Z2342⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6325,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2611 u118 118),(R Z6941 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3663,(R (R Z7647 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z696,(R (R Z5385 u90 90) u107 107),Z696,Z696⟩,⟨Z1765,(R Z6514 u104 104),Z1765,Z1765⟩,⟨(R u63 Z2842 63),(R (R Z7132 u28 28) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3880,(R (R Z7773 u31 31) u47 47),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5994 u31 31),Z1032,Z1032⟩,⟨(R (R Z2053 u38 38) u56 56),Z6740,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3206 126),Z7370,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5060 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z6178,Z1222,Z1222⟩,⟨(R u126 Z2393 126),(R (R Z6851 u31 31) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z7540,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6370,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2652,(R Z6988 u44 44),Z2652,Z2652⟩,⟨Z3733,(R Z7691 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),Z5471,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),(R (R Z6552 u28 28) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2941 57),(R Z7160 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4068 u93 93),(R (R Z7808 u44 44) u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4680,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z6030,Z1079,Z1079⟩,⟨Z2143,Z6773,Z2143,Z2143⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩,⟨⟨Z387,(R (R (R Z5082 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z6232,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2516 57),Z6867,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,(R (R Z7588 u28 28) u31 31),Z3564,Z3564⟩⟩,⟨⟨Z605,Z5243,Z605,Z605⟩,⟨Z1659,(R Z6412 u28 28),Z1659,Z1659⟩,⟨Z2695,(R (R Z7028 u47 47) u104 104),Z2695,Z2695⟩,⟨Z3786,(R (R Z7734 u28 28) u31 31),Z3786,Z3786⟩⟩,⟨⟨Z798,(R Z5564 u93 93),Z798,Z798⟩,⟨Z1848,Z6602,Z1848,Z1848⟩,⟨(R u121 Z2960 121),(R Z7217 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4132 u20 20) u84 84),(R (R Z7844 u44 44) u104 104),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4172 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,Z5781,Z884,Z884⟩,⟨Z1914,Z6672,Z1914,Z1914⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7283 u44 44) u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4935,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1126 u118 118),(R Z6082 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u76 Z2284 76),(R Z6808 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3390,(R Z7476 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z473,(R (R (R Z5110 u20 20) u84 84) u93 93),Z473,Z473⟩,⟨Z1390,Z6292,Z1390,Z1390⟩,⟨Z2579,Z6918,Z2579,Z2579⟩,⟨Z3619,(R Z7620 u47 47),Z3619,Z3619⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1740,Z6472,Z1740,Z1740⟩,⟨(R Z2769 u118 118),(R Z7097 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3861,(R (R Z7756 u28 28) u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4274 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),Z5966,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1990 7),Z6716,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u128 128),(R Z7334 u31 31),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z6136 u31 31),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2347,(R Z6835 u44 44),Z2347,Z2347⟩,⟨Z3454,(R (R Z7522 u28 28) u31 31),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5134 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1546 126),(R Z6334 u44 44),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2619,(R Z6955 u44 44),Z2619,Z2619⟩,⟨Z3690,(R (R Z7656 u31 31) u44 44),Z3690,Z3690⟩⟩,⟨⟨Z702,(R Z5395 u90 90),Z702,Z702⟩,⟨Z1770,Z6528,Z1770,Z1770⟩,⟨(R u120 Z2855 120),(R (R Z7141 u31 31) u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3884,(R Z7780 u31 31),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z88,(R Z4434 u107 107),Z88,Z88⟩,⟨Z1048,Z6004,Z1048,Z1048⟩,⟨(R u57 Z2091 57),Z6749,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7383 u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5065 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R Z6194 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6855 u31 31),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3519,(R Z7549 u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5179 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1635,(R Z6382 u104 104),Z1635,Z1635⟩,⟨Z2662,(R (R Z6996 u28 28) u104 104),Z2662,Z2662⟩,⟨Z3741,(R (R Z7701 u31 31) u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z751 71),Z5482,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z6562 u28 28),Z1819,Z1819⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7166 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4098,(R (R Z7823 u44 44) u104 104),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4904 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,Z6040,Z1088,Z1088⟩,⟨Z2161,Z6779,Z2161,Z2161⟩,⟨Z3352,(R (R Z7444 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z6240,Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R (R Z6874 u44 44) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R (R Z7592 u28 28) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z618,Z5269,Z618,Z618⟩,⟨Z1680,Z6425,Z1680,Z1680⟩,⟨(R u120 Z2703 120),Z7047,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3801,(R (R Z7739 u28 28) u31 31),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z814 1),Z5593,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1858,Z6622,Z1858,Z1858⟩,⟨(R u121 Z2964 121),Z7232,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4140 u20 20) u84 84),(R (R Z7850 u44 44) u47 47),(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28205 ok28205)
